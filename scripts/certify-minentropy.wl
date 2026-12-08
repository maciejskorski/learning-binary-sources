(* prop:minentropy (fair baseline): kl(1/2, v/2) = -Log[v (2-v)]/2 for 1 < v < 2; and -Log[v(2-v)] ~ (2 eta Log[2])^2 with v = 2^(2 eta).
   Run: wolframscript -file scripts/certify-minentropy.wl   (exit code 1 on failure) *)
kl[x_, y_] := x Log[x/y] + (1 - x) Log[(1 - x)/(1 - y)];
res = FullSimplify[kl[1/2, v/2] == -Log[v (2 - v)]/2, 1 < v < 2];
Print[res];
If[!TrueQ[res], Exit[1]];
