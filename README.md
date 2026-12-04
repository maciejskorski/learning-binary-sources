# 🎲 Learning Finite-Memory Binary Sources

Code and supplementary material for the paper **"Learning Finite-Memory Binary Sources"** (anonymous submission).

## ❓ The question

How many bits of one trajectory are needed to estimate **every** transition probability of an order $d$ binary source to relative accuracy $\gamma$ with confidence $1-\delta$, when each next-bit probability is within $\epsilon$ of $1/2$?

## 🎯 The answer

$$
n  \asymp_\epsilon \bigl(\tfrac12-\epsilon\bigr)^{-d}\cdot\gamma^{-2}\cdot\bigl(\log d+\log\tfrac1\delta\bigr)
$$

- The cost is driven by the **rarest** window of $d$ bits, which is seen only about once in $(\tfrac12-\epsilon)^{-d}$ steps.
- Accuracy costs $\gamma^{-2}$, as for a single coin.
- Estimating all $2^d$ transitions at once costs only $\log d$, not $d$.
- The upper bound holds for $\epsilon<3/10$, the lower bound for all $\epsilon<1/2$.
- No mixing time or spectral gap is needed.

## 💡 Why it works

1. **Overlap of coins.** Two starts of the chain can be merged quickly because their next $d$ bits overlap; we compute this overlap sharply, and independent coins turn out to be the worst case.
2. **Waiting for the first visit.** The expected wait for a window is at most a constant times its mean return time, uniformly in $d$, exactly when $\epsilon<3/10$. Above that, a chain with two "sticky" regions shows the wait can blow up.
3. **Many visits to all windows.** Window frequencies are no more spread out than those of independent biased coins, so the union over all windows costs only $\log d$.
4. **Lower bound.** Two sources that differ in one rare transition are hard to tell apart; hiding the change among about $d$ equally rare windows forces the $\log d$ term.

## 🔐 Application: are published traces long enough?

Setting: $d=8$, $\epsilon=0.05$, confidence $0.99$, a trace of $10^6$ bits.

- The rarest window has mass $0.45^8\approx1.7\times10^{-3}$, so about 1700 observations.
- No estimator can certify better than about **4.5%** relative error.
- A 1% target needs at least $2.3\times10^7$ bits.
- To resolve the min-entropy rate to $0.01$ bit, any method needs about $2^d\eta^{-2}\ln(1/\delta)$ bits, here about $1.2\times10^7$.

## 🔤 Larger alphabets

With $m\ge3$ symbols the necessary length grows like $m^{d+1}\gamma^{-2}\log(1/\delta)$. A block argument gives an upper bound of order $b^{-(d+1)}\gamma^{-2}\cdot d\cdot\log(m^{d+1}/\delta)$, where $b$ is the smallest allowed transition probability. Both bounds are exponential in $d$ but they do not match; the sharp rate is open.

## 📁 Repository

```
appendix.pdf   supplementary appendices (proofs, additional results, larger alphabets)
scripts/       symbolic checks of the constants (Wolfram Language)
```

Each script exits with code 1 if a check fails:

```
wolframscript -file scripts/certify-logd.wl
```

| Script | Checks |
|---|---|
| `certify-gap.wl` | exact formulas for the overlap of coin sequences |
| `certify-hit-closed-form.wl` | closed-form bound on the hitting-time constant for $\epsilon<3/10$ |
| `certify-hit-constant.wl` | table of the hitting-time constant for several $\epsilon$ |
| `certify-logd.wl` | constants in the lower bound with the $\log d$ term |
| `certify-majority-binomial.wl` | binomial steps for the sticky-chain example |
| `certify-minentropy.wl` | divergence formula used for the min-entropy bound |

Requires `wolframscript` (Wolfram Engine or Mathematica).

## 📖 Citation

Anonymous during review.
