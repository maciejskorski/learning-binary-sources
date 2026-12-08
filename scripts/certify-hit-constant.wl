(* Certifies Table C of cor:hit / lem:uniform-constant: sup_d B_d(eps) <= table entry, B_d = (1-a^d)/(1-a) + d (a^d-b^d)/c_d(eps).
   Run:  wolframscript -file scripts/certify-hit-constant.wl      (exit code 1 if any check fails)
   For d <= D0 = Ceiling[14/lambda]: B_d evaluated with the exact overlap c_d, 60-digit arithmetic.
   For d > D0: B_d <= (1+rho) + Sqrt[rho] d (d+1) e^(-lambda d), decreasing for d >= D0 since (2d+1)/(d(d+1)) < lambda there. *)
epsList = {1/20, 1/10, 3/20, 1/5, 1/4, 7/25, 29/100};
tab = {231, 284, 371, 534, 1061, 3042, 7637}/100;
cd[d_, e_] := Sum[Binomial[d, k] Min[(1/2 + e)^k (1/2 - e)^(d - k), (1/2 - e)^k (1/2 + e)^(d - k)], {k, 0, d}];
Bd[d_, e_] := (1 - (1/2 + e)^d)/(1/2 - e) + d ((1/2 + e)^d - (1/2 - e)^d)/cd[d, e];
rows = Table[
  Module[{e = epsList[[i]], a, b, beta, lam, rho, D0, head, tailBound},
   a = 1/2 + e; b = 1/2 - e; beta = 2 Sqrt[a b]; lam = N[Log[beta/a], 60]; rho = a/b;
   D0 = Ceiling[14/lam];
   head = Max[Table[N[Bd[d, e], 60], {d, 1, D0}]];
   tailBound = N[(1 + rho) + Sqrt[rho] (D0 + 1) (D0 + 2) Exp[-lam (D0 + 1)], 60];
   {(2 D0 + 1)/(D0 (D0 + 1)) < lam, head <= tab[[i]], head > tab[[i]] - 1/100, tailBound <= head}],
  {i, Length[epsList]}];
(* B_d(eps) is nondecreasing in eps (used to pass from eps_i to every eps <= eps_i) *)
mono = And @@ Flatten[Table[Bd[d, (j + 1)/100] >= Bd[d, j/100], {d, 1, 60}, {j, 0, 28}]];
Print["Rows (tail decreasing, head<=table, table tight, tail<=head): ", rows, "   monotone in eps: ", mono];
If[!(And @@ Flatten[rows] && mono), Exit[1]];


(* Certifies Theorem C (thm:C): C(eps) <= (2/5) Delta^(-3/2) (parts 0A,0B, main), 1/3 (parts 1-3, sketch); parts 0H,0T give the simpler constant 1/2, Delta=3/10-eps.
   Overlap bound of Thm gap(iii) substituted into B_d; real x plays the role of d. *)
a[e_]:=1/2+e; b[e_]:=1/2-e; be[e_]:=Sqrt[1-4 e^2];
V[x_,e_]:=(1-a[e]^x)/b[e]+Sqrt[Pi] x (a[e]^x-b[e]^x) Sqrt[1+2(x+1)e^2]/be[e]^(x+1);
f[x_,e_]:=V[x,e]*(3/10-e)^(3/2);
(* 0. OPTIONAL simpler constant 1/2 (not used in the paper): head and tail separately. Rational bounds:
   Sqrt[Pi]<=17725/10000, 1/E<=3679/10000, (3/(2 E 2.3))^(3/2)<=1176/10000, lambda >= 23/10 (3/10-eps) *)
pi=17725/10000; ie=3679/10000;
phi[t_]:=With[{e=3/10-t^2},pi/Sqrt[1-4e^2](Sqrt[1+2e^2] t ie/(23/10)+Sqrt[2] e 1176/10000)];
Print["part 0H (head<=0.33): ",Resolve[ForAll[e,0<=e<3/10,(3/10-e)^(3/2)/(1/2-e)<=33/100],Reals]];
Print["part 0T (tail<=0.17): ",Resolve[ForAll[t,0<t<=548/1000,phi[t]<=17/100],Reals]];
(* 0A,0B. MAIN PROOF, constant 2/5: MVT bound for eps<=1/10, plain bound for eps>=1/10.
   lambda >= 69/100-203/100 eps on [0,1/10];  lambda >= 245/100 (3/10-eps) on [1/10,3/10). *)
lamA[e_]:=69/100-203/100 e; lamB=245/100;
gA[e_]:=(3/10-e)^(3/2)*(1/(1/2-e)+2 e pi/((1/2+e)Sqrt[1-4e^2])*(Sqrt[1+2e^2](2 ie/lamA[e])^2+Sqrt[2] e (5 ie/(2 lamA[e]))^(5/2)));
gB[t_]:=With[{e=3/10-t^2},t^3/(1/2-e)+pi/Sqrt[1-4e^2](Sqrt[1+2e^2] t ie/lamB+Sqrt[2] e (3 ie/(2 lamB))^(3/2))];
Print["part 0A (2/5, eps<=1/10): ",Resolve[ForAll[e,0<=e<=1/10,gA[e]<=2/5],Reals]];
Print["part 0B (2/5, eps>=1/10): ",Resolve[ForAll[t,0<t<=Sqrt[1/5],gB[t]<=2/5],Reals]];
(* PARTS 1-3: sharper constant 1/3 *)
(* 1. eps in [0,0.14], x in [1,80]: interval bisection on f <= 1/3 *)
cnt=0; bad={};
check[{x1_,x2_,e1_,e2_},d_]:=Module[{u,xm,em},cnt++;
 u=Max[f[Interval[{x1,x2}],Interval[{e1,e2}]]]; If[u<=1/3,Return[True]];
 If[d>40,AppendTo[bad,{x1,x2,e1,e2}];Return[False]];
 xm=(x1+x2)/2; em=(e1+e2)/2;
 If[(x2-x1)/79>=(e2-e1)/0.14,
  check[{x1,xm,e1,e2},d+1]&&check[{xm,x2,e1,e2},d+1],
  check[{x1,x2,e1,em},d+1]&&check[{x1,x2,em,e2},d+1]]];
Print["part 1: ",check[{1,80,0,14/100},0]," boxes=",cnt];
(* 2. eps in [0,0.14], x>=80: lambda>=Log[3/2], drop a^x-b^x -> a^x *)
ee=Interval[{0,14/100}];
s=Max[Sqrt[Pi]/Sqrt[1-4 ee^2]*(Sqrt[1+2 ee^2]*80+Sqrt[2] ee 80^(3/2))*Exp[-Log[3/2]*80]*(3/10-ee)^(3/2)];
Print["part 2: ",s+2 (3/10)^(3/2)<=1/3," and ",
 Reduce[ForAll[e,0<=e<=7/50,(3/10-e)^(3/2)/(1/2-e)<=2 (3/10)^(3/2)]]];
(* 3. eps in [0.14,0.3): lambda concave, lambda(0.14)=Log[3/2] => lambda >= 2.53 (3/10-eps); t^2=3/10-eps *)
(* exact version via Resolve, with rational bounds Sqrt[Pi]<=17725/10000, 1/E<=3679/10000, (3/(2 E L))^(3/2)<=1019/10000 *)
Print["part 3: ",Resolve[ForAll[t,0<t<=2/5,With[{e=3/10-t^2},t^3/(1/5+t^2)+(17725/10000)/Sqrt[1-4e^2]*(Sqrt[1+2e^2] t (3679/10000)/(253/100)+Sqrt[2] e 1019/10000)<=1/3]],Reals]];
