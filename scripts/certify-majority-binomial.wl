(* Checks for Steps 2-3 of the proof of thm:threshold (majority chain): d odd, a = 1/2+eps, b = 1/2-eps, beta = 2 Sqrt[a b],
   q_d = P[Bin(d,b) >= (d+1)/2],  t_k = C(d,k) b^k a^(d-k),  k0 = (d+1)/2.
   Run:  wolframscript -file scripts/certify-majority-binomial.wl      (exit code 1 if any check fails) *)
ClearAll[d, k, x, m, aa, bb, ee];
a[e_] := 1/2 + e; b[e_] := 1/2 - e; bt[e_] := Sqrt[1 - 4 e^2];
qd[dd_, e_] := Sum[Binomial[dd, kk] b[e]^kk a[e]^(dd - kk), {kk, (dd + 1)/2, dd}];
checks = {
  (* ratio: (d-k)/(k+1) <= 1 once k >= k0, so the terms t_k, k >= k0, decay at least like b/a *)
  Reduce[ForAll[{dd, kk}, Element[dd, Integers] && dd >= 1 && Element[kk, Integers] && kk >= (dd + 1)/2 && kk <= dd - 1, (dd - kk)/(kk + 1) <= 1]],
  FullSimplify[Binomial[d, k + 1] bb^(k + 1) aa^(d - k - 1)/(Binomial[d, k] bb^k aa^(d - k)) == (d - k)/(k + 1) bb/aa,
    Element[d, Integers] && Element[k, Integers] && 0 <= k < d && aa > 0 && bb > 0],
  (* b^k0 a^(d-k0) = (ab)^(d/2) Sqrt[b/a] = (beta/2)^d Sqrt[b/a] *)
  FullSimplify[bb^((d + 1)/2) aa^((d - 1)/2) == (aa bb)^(d/2) Sqrt[bb/aa] && (aa bb)^(d/2) == ((2 Sqrt[aa bb])/2)^d, d > 0 && aa > 0 && bb > 0],
  (* C(d,k0) <= 2^d Sqrt[2/(Pi d)]: f(m) = C(2m+1,m) 2^-(2m+1) Sqrt[Pi (2m+1)/2] has f(m+1)^2/f(m)^2 = x^3/(x^3-3x-2) > 1, x = 2m+3, and f -> 1 *)
  FullSimplify[(2 m + 3)^3/((2 m + 4)^2 (2 m + 1)) == x^3/(x^3 - 3 x - 2) /. x -> 2 m + 3, m > 0],
  Reduce[ForAll[x, x >= 3, x^3/(x^3 - 3 x - 2) > 1]],
  Limit[Binomial[2 m + 1, m]/2^(2 m + 1) Sqrt[Pi (2 m + 1)/2], m -> Infinity] == 1,
  And @@ Table[Binomial[dd, (dd + 1)/2] <= 2^dd Sqrt[2/(Pi dd)], {dd, 1, 2001, 2}],
  (* combination: (1/2)(1/4) Sqrt[Pi d/2] (1-b/a)/Sqrt[b/a] = Sqrt[2 Pi] eps/(4 beta) Sqrt[d] *)
  FullSimplify[(1/8) Sqrt[Pi/2] (1 - b[ee]/a[ee])/Sqrt[b[ee]/a[ee]] == Sqrt[2 Pi] ee/(4 bt[ee]), 0 < ee < 1/2],
  (* threshold: a^2 - beta^2 = 5 (eps - 3/10)(eps + 1/2) *)
  FullSimplify[a[ee]^2 - bt[ee]^2 == 5 (ee - 3/10) (ee + 1/2)],
  (* end to end: q_d <= Sqrt[2/(Pi d)] Sqrt[b/a]/(1-b/a) beta^d, odd d <= 301, several eps (exact sums, 40-digit comparison) *)
  And @@ Flatten[Table[
    N[qd[dd, e0], 40] <= N[Sqrt[2/(Pi dd)] Sqrt[b[e0]/a[e0]]/(1 - b[e0]/a[e0]) bt[e0]^dd, 40],
    {dd, 1, 301, 2}, {e0, {1/100, 1/20, 1/10, 1/5, 3/10, 2/5, 9/20, 49/100}}]]
};
Print[checks];
If[! (And @@ (TrueQ /@ checks)), Exit[1]];
