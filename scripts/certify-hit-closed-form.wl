(* Certifies  C(eps) := sup_d B_d(eps) <= 1/b + (1/6) Delta^(-3/2),  b = 1/2-eps, Delta = 3/10-eps,  for 0 < eps < 3/10.
   Chain of inequalities (all but the last are elementary, see the proof of thm:hit):
   (1) c_d >= beta^(2m)/(Sqrt[Pi] Sqrt[1+4 m eps^2]), m = Ceiling[d/2]  (thm:gap), 2m <= d+1, a^d-b^d <= a^d, so
       B_d <= 1/b + Sqrt[Pi] d a^d Sqrt[1+2(d+1)eps^2]/beta^(d+1).
   (2) Sqrt[1+2(d+1)eps^2] <= Sqrt[1+2eps^2] + eps Sqrt[2d];  a^d/beta^d = Exp[-lambda d], lambda = Log[beta/a];
       sup_x x Exp[-lambda x] = 1/(e lambda),  sup_x x^(3/2) Exp[-lambda x] = (3/(2 e lambda))^(3/2).
   (3) lambda >= 2.3 Delta (concavity, lambda(3/10)=0, lambda(0)=Log[2]); put Delta = t^2.
   Remaining one-variable inequality Ht[t] <= 1/6 is certified by Resolve (max of Ht is 0.16597).
   Run in the Wolfram kernel (exit code 1 if a check fails). *)
lam[e_] := Log[2 Sqrt[(1/2 + e) (1/2 - e)]/(1/2 + e)];
c1 = Resolve[ForAll[e, 0 <= e < 3/10, D[lam[e], {e, 2}] <= 0], Reals];
c2 = FullSimplify[lam[3/10]] == 0 && FullSimplify[lam[0]] == Log[2] && Log[2]/(3/10) >= 23/10;
(* Sqrt[Pi] <= 17725/10000, 1/E <= 3679/10000 *)
Ht[t_] := (17725/10000/Sqrt[(2/5 + 2 t^2) (8/5 - 2 t^2)]) (Sqrt[1 + 2 (3/10 - t^2)^2] t (3679/10000)/(23/10) + Sqrt[2] (3/10 - t^2) (3 (3679/10000)/(46/10))^(3/2));
c3 = Resolve[ForAll[t, 0 < t <= Sqrt[3/10], Ht[t] <= 1/6], Reals];
Print["Concave: ", c1, "  endpoints and 2.3: ", c2, "  Ht <= 1/6: ", c3, "  max Ht = ", N[Maximize[{Ht[t], 0 < t <= Sqrt[3/10]}, t]]];
If[!(c1 && c2 && c3), Exit[1]];
