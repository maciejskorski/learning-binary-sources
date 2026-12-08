"""Reproduces the numbers quoted for the 4.5% example and the min-entropy bound.
Run: python3 scripts/reproduce-numbers.py   (standard library only)
Setting: order d=8, bias eps=0.05, confidence 0.99 (delta=0.01), trace of 10^6 bits."""
from math import log

d, eps, delta, N = 8, 0.05, 0.01, 10**6
b = 0.5 - eps
C = 2.31  # sup_d B_d(0.05), certified by certify-hit-constant.wl

def kl(p, q):
    return p*log(p/q) + (1-p)*log((1-p)/(1-q))

def solve(f, lo, hi):  # bisection for an increasing f with f(lo)<0<f(hi)
    for _ in range(200):
        mid = (lo+hi)/2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return (lo+hi)/2

# 1. Exact coin KL in the two-point test (3.90%)
rhs = (1-2*delta)*log((1-delta)/delta)
g1 = solve(lambda g: (N-d)*b**d*kl(b, b*(1+g)/(1-g)) - rhs, 1e-3, 0.3)

# 2. Midpoint-source bound (4.52%) and length for gamma = 1%
def n_mid(g):
    q = b; qp = q*(1+g)/(1-g); qm = (q+qp)/2
    L = log(1/(4*delta*(1-delta))) / (2*max(kl(qm, q), kl(qm, qp)))
    return (1-2*g)/(1-g) * (L-C) / b**d
g2 = solve(lambda g: N - n_mid(g), 1e-3, 0.3)  # n_mid decreases in g

# 3. Min-entropy: additive error 0.01 bit
eta = 0.01; v = 2**(2*eta)
n_ent = d + 2**(d+1)*rhs / (-log(v*(2-v)))

print(f"rarest window mass b^d        = {b**d:.3e}  (about {N*b**d:.0f} visits)")
print(f"exact-KL two-point bound      = {100*g1:.2f}%")
print(f"midpoint-source bound         = {100*g2:.2f}%")
print(f"bits for gamma = 1%           = {n_mid(0.01):.3g}")
print(f"bits for min-entropy 0.01     = {n_ent:.3g}")
