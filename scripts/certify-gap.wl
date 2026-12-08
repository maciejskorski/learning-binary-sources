(* Checks for the exact formulas in the proof of thm:gap (overlap of Bernoulli products), parts (ii)-(iii).
   Run:  wolframscript -file scripts/certify-gap.wl      (exit code 1 if any check fails)
   Notation: m >= 1 integer, r = 2 eps, beta^2 = 1 - r^2, U = 1 - 2 Beta(m,m) with density (1-u^2)^(m-1)/(2 4^(m-1) B(m,m)) on (-1,1).
   Beta(m,m) <=> Bin(2m-1,b) tail is the classical identity (DLMF 8.17); it is verified numerically below for several (m, eps). *)
ClearAll[m, u, v, r, Nm, Km];
Nm[mm_] := (2 mm - 1)!/(4^(mm - 1) ((mm - 1)!)^2);
Km[mm_] := Binomial[2 mm, mm]/4^mm;
checks = {
  (* N_m = 1/(4^(m-1) B(m,m)) *)
  And @@ Table[Nm[mm] == 1/(4^(mm - 1) Beta[mm, mm]), {mm, 1, 30}],
  (* N_m/(2m) = K_m, symbolically *)
  FullSimplify[FunctionExpand[Nm[m]/(2 m) == Km[m]], Element[m, Integers] && m >= 1],
  (* density of U = 1 - 2 Beta(m,m): f_Beta((1-u)/2) * (1/2) *)
  FullSimplify[(((1 - u)/2)^(m - 1) ((1 + u)/2)^(m - 1)/Beta[m, m]) (1/2) == (1 - u^2)^(m - 1)/(2 4^(m - 1) Beta[m, m]), -1 < u < 1 && m > 0],
  (* normalisation: N_m Int_0^1 (1-u^2)^(m-1) du = 1 *)
  And @@ Table[Nm[mm] Integrate[(1 - u^2)^(mm - 1), {u, 0, 1}] == 1, {mm, 1, 30}],
  (* Int_0^1 v (1-v^2)^(m-1) dv = 1/(2m) *)
  FullSimplify[Integrate[v (1 - v^2)^(m - 1), {v, 0, 1}, Assumptions -> m > 0] == 1/(2 m), m > 0],
  (* substitution u^2 = r^2 + beta^2 v^2: 1-u^2 = beta^2 (1-v^2), du = beta^2 v dv/u *)
  FullSimplify[1 - (r^2 + (1 - r^2) v^2) == (1 - r^2) (1 - v^2)],
  FullSimplify[D[Sqrt[r^2 + (1 - r^2) v^2], v] == (1 - r^2) v/Sqrt[r^2 + (1 - r^2) v^2], 0 < r < 1 && 0 < v < 1],
  (* formula for c_{2m} against 2 P(Bin(2m-1,b) >= m), exact rational arithmetic *)
  And @@ Flatten[Table[
    2 Sum[Binomial[2 mm - 1, k] (1/2 - ee)^k (1/2 + ee)^(2 mm - 1 - k), {k, mm, 2 mm - 1}] ==
      Nm[mm] Integrate[(1 - u^2)^(mm - 1), {u, 2 ee, 1}],
    {mm, {1, 2, 3, 5, 7, 10}}, {ee, {1/20, 1/10, 1/5, 29/100}}]]
};
Print["Checks: ", checks];
If[!And @@ (TrueQ /@ checks), Exit[1]];

(* Upper bound c_{2m} <= beta^{2m}/Sqrt[1+m r^2] (constant 1): D = R - N_m Int_r^1 (1-u^2)^(m-1) du,
   R = (1-r^2)^m (1+m r^2)^(-1/2);  D' = (1-r^2)^(m-1) [N_m - q(r)]. *)
ClearAll[q];
q[mm_, rr_] := mm rr (3 + (2 mm - 1) rr^2)/(1 + mm rr^2)^(3/2);
checks2 = {
  FullSimplify[-D[(1 - r^2)^m (1 + m r^2)^(-1/2), r] == m r (1 - r^2)^(m - 1) (1 + m r^2)^(-3/2) (3 + (2 m - 1) r^2), 0 < r < 1 && m > 0],
  FullSimplify[Together[r D[Log[q[m, r]], r] - 3 (1 - r^2)/((3 + (2 m - 1) r^2) (1 + m r^2))] == 0],
  q[m, 1] == 2 m/Sqrt[m + 1] // FullSimplify[#, m > 0] &,
  And @@ Table[Km[mm] Sqrt[mm + 1] < 1, {mm, 1, 2000}],
  FullSimplify[(Km[m + 1] Sqrt[m + 2])/(Km[m] Sqrt[m + 1]) == (2 m + 1)/(2 m + 2) Sqrt[(m + 2)/(m + 1)], m > 0]
};
Print["Checks (upper bound): ", checks2];
If[!And @@ (TrueQ /@ checks2), Exit[1]];

(* Limits and monotonicity used in (iii): kappa_m = K_m Sqrt[m+1]; T/R -> 1 (r->0), T/R -> kappa_m (r->1). *)
ClearAll[kap, num, Tm, Rm];
kap[mm_] := Km[mm] Sqrt[mm + 1];
num = Expand[(3 + (2 m - 1) s) (1 + m s) + 2 (2 m - 1) s (1 + m s) - 3 m s (3 + (2 m - 1) s)];  (* = 3 (1 - s), s = r^2 *)
Tm[mm_, rr_] := 2 BetaRegularized[(1 - rr)/2, mm, mm];
Rm[mm_, rr_] := (1 - rr^2)^mm/Sqrt[1 + mm rr^2];
checks3 = {
  Limit[Binomial[2 m, m]/4^m Sqrt[m + 1], m -> Infinity] == 1/Sqrt[Pi],                            (* kappa_m -> 1/Sqrt[Pi] *)
  Resolve[ForAll[m, m >= 1, (2 m + 1)^2 (m + 2) < (2 m + 2)^2 (m + 1)], Reals],                    (* kappa_{m+1} < kappa_m *)
  kap[1] == 1/Sqrt[2],                                                                              (* kappa_1 < 1 *)
  num == 3 - 3 s,                                                                                   (* q increasing *)
  Resolve[ForAll[{m, s}, m >= 1 && 0 < s < 1, num > 0], Reals],
  FullSimplify[Limit[Nm[m]/(2 m r) Sqrt[1 + m r^2], r -> 1, Assumptions -> m > 0] == kap[m], m > 0],  (* r -> 1 limit after l'Hopital *)
  And @@ Table[Limit[Tm[mm, r]/Rm[mm, r], r -> 0] == 1 && Limit[Tm[mm, r]/Rm[mm, r], r -> 1] == kap[mm], {mm, 1, 6}]
};
Print["Checks (limits, monotonicity): ", checks3];
If[!And @@ (TrueQ /@ checks3), Exit[1]];
