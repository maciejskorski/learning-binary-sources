(* Exact certificates for the constants in thm:logd (lower bound with the log d term).
   Run:  wolframscript -file scripts/certify-logd.wl      (exit code 1 if any check fails)
   Pattern: assume the constraints, certify the inequality, i.e.
            Resolve[ForAll[vars, constraints => inequality], Reals] must be True.
   Constraints: 0 < e < 3/10 (e = epsilon), 0 < g <= min{e/4, 1/12} (g = gamma), real d >= 16 (Fano part), delta <= 1/4.
   Notation: a = 1/2+e, b = 1/2-e, perturbation b' = b (1 + k g), k = 11/5;
             kappa = (Log[3]/(2 Log[4]))/(k^2/2) = 25 Log[3]/(121 Log[4]) is the confidence coefficient.
   Result: theorem constant c = 1/20 (the optimal weights give 0.0826...; A = 1/6, B = kappa); upper bound K = 8 (m + B_d) (unrounded K_star = (c_g m/(5a)+B_d)/Log[7/6] + 1/Log[4], c_g = 2+2g/3 <= 8/3 < 3).   This checks the algebra used in the proof, not the statistical model.
*)
ClearAll[e, g, d, u, v, x, y, t, bb, r, f, minimum, m, Bd, Aa, z];
cons = 0 < e < 3/10 && 0 < g <= e/4 && g <= 1/12;
a = 1/2 + e; b = 1/2 - e; k = 11/5;
kappa = 25 Log[3]/(121 Log[4]);
h14 = -(1/4) Log[1/4] - (3/4) Log[3/4];
cert[vars_, assumptions_, ineq_] := Resolve[ForAll[vars, Implies[assumptions, ineq]], Reals];
f[x_] := (1 - 2 x) Log[(1 - x)/x]/Log[1/x];
minimum = Minimize[{f[x], 0 < x <= 1/4}, x, Reals];
checks = {
  (* (0) inf over delta <= 1/4 of kl(1-delta,delta)/ln(1/delta) = ln3/(2 ln4), attained at 1/4 *)
  FullSimplify[First[minimum] == Log[3]/(2 Log[4])],
  (* (1) KL(Bern(r)||Bern(b)) <= (r-b)^2/(2 b (1-b)) for b <= r <= 1/2, and the value at r = b (1+k g) *)
  cert[{t, bb}, 0 < bb <= t <= 1/2, (t - bb)/(t (1 - t)) <= (t - bb)/(bb (1 - bb))],
  FullSimplify[Integrate[(t - bb)/(bb (1 - bb)), {t, bb, r}] == (r - bb)^2/(2 bb (1 - bb)), 0 < bb < r < 1/2],
  cert[{e, g}, cons, (b (1 + k g) - b)^2/(2 b (1 - b)) == (k^2/2) g^2 b/a],
  (* (2) Regularity: b' <= 1/2, b' <= a (P_j in the class), 1+k g <= 1.165, a/b <= 4,
         decodability b'(1-g) > b(1+g) (accuracy intervals disjoint) *)
  cert[{e, g}, cons,
    b (1 + k g) <= 1/2 && b (1 + k g) <= a && (1 + k g) <= 119/100 && a/b <= 4 &&
    b (1 + k g) (1 - g) > b (1 + g)],
  (* (3) Fano with binary entropy: 3/4 ln(d-1) - h(1/4) >= 1/2 ln(d+1) for d >= 16, and the aggregated coefficient
         1/2 ln(d+1) <= (k^2/2)(1+k g) g^2 n b^d  =>  n >= g^-2 b^-d ln(d+1)/(k^2 (1+k g)) >= g^-2 b^-d ln(d+1)/6 (as k^2 (1+k g) <= 4.84*1.19 < 6) *)
  cert[{d}, d >= 16, 3/4 Log[d - 1] - h14 >= 1/2 Log[d + 1]],
  cert[{g}, 0 < g <= 1/12, k^2 (1 + k g) <= 6],
  (* (4) Final constant, optimal weights: with A = 1/6, B = kappa, Max[A x, B y] >= A B/(A+B) (x+y), and A B/(A+B) >= 1/20 = c;
         u = ln(d+1), v = ln(1/delta) >= ln 4; for 1 <= d < 16 the confidence bound alone gives B v >= c (u+v) *)
  cert[{x, y}, x >= 0 && y >= 0, Max[x/6, kappa y] >= ((1/6) kappa/(1/6 + kappa)) (x + y)],
  ((1/6) kappa/(1/6 + kappa)) >= 1/20,
  cert[{u, v}, Log[2] <= u <= Log[16] && v >= Log[4], kappa v >= 1/20 (u + v)],
  (* (5) Upper bound thm:instance, K_star = A + 1/ln 4 with A = (c_g m/(5a) + B_d)/ln(7/6), c_g = 2+2g/3 < 3 (theta = 1/6, s = theta/M):
         chord bound ln(1 + 1/(6M)) >= ln(7/6)/M (M >= 1); K_star <= 8 (m + B_d) for m, B_d >= 1;
         min{1, 4 e^{-(x-1)/A}} <= 4 e^{-x/A'} with A' = A + 1/ln 4 (case x >= A' ln 4: (x-1)/A >= x/A');
         ln(6/(5 eta')) with eta' = eta/2 is <= ln(4/eta) *)
  cert[{M}, M >= 1, Log[1 + 1/(6 M)] >= Log[7/6]/M],
  cert[{e, m, Bd}, 0 < e < 1/2 && m >= 1 && Bd >= 1, (3 m/(5 (1/2 + e)) + Bd)/Log[7/6] + 1/Log[4] <= 8 (m + Bd)],
  cert[{g}, 0 < g <= 1, (1 + g) Log[1 + g] - g >= g^2/(2 + 2 g/3)],   (* Bernstein form of h(1+g) *)
  cert[{g}, 0 < g < 1, (1 - g) Log[1 - g] + g >= g^2/(2 + 2 g/3)],
  cert[{x}, x > 0, Log[12/(5 x)] <= Log[4/x]],
  cert[{x, Aa}, Aa > 0 && x >= (Aa + 1/Log[4]) Log[4], (x - 1)/Aa >= x/(Aa + 1/Log[4])],
  (* (6) Exact mass sum (lem:profile): rho = a/b, rho - 1 = 2 e/b; with z = 2 s e/b >= 1 + ln d we get d e^{-z} <= 1/e, and e^{1/e} < 1.445 *)
  cert[{z, d}, d >= 1 && z >= 1 + Log[d], d Exp[-z] <= Exp[-1]],
  TrueQ[Exp[1/E] < 1445/1000],
  (* (7) Sharp coefficient of ln d (lem:profile, second form): k rho^{-k} = y e^{-y}/ln(rho) with y = k ln(rho), so kappa(rho) <= 1/(e ln rho);
         and 1/(e ln rho) <= 1/(rho - 1) = b/(2 eps) on 1 < rho <= 4 (eps <= 3/10) *)
  cert[{y}, y >= 0, y Exp[-y] <= Exp[-1]],
  cert[{r}, 1 < r <= 4, E Log[r] >= r - 1]
};
Print["Checks: ", checks];
Print["Confidence coefficient kappa = ", N[kappa, 12]];
If[!And @@ (TrueQ /@ checks), Exit[1]];
