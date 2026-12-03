(* Print the alternatives inside the Min of the bounds on the repulsive open triangle and square: the crude bound
   K, the extraction bound as written in the notebook (explicit part times the first remainder term, square with
   a fixed 10), the extraction bound as corrected (sum, M = ComputedSteps + 1, remainder coefficients
   (q + 1) q / 2, as in percolation-corrected.m),
   and the value that the loaded body uses. *)
Do[
Do[
kOT=((2d z[s])^m)(VarGamma2[s]^3) K[3,m,{1}];
expOT=Max[Sum[(1/2)(j+1-m)(j+2-m)(z[s]^j)nrBAW[j,d,{2}],{j,m,ComputedSteps}],Sum[(1/2)(j+1-m)(j+2-m)(z[s]^j)nrBAW[j,d,{1}],{j,m,ComputedSteps}]];
r1OTnb=(1/2)(ComputedSteps+1-m)(ComputedSteps-m)((2d z[s])^(ComputedSteps+1)) VarGamma2[s] K[1,ComputedSteps+1,{1}];
r1OT=(1/2)(ComputedSteps+1-m)(ComputedSteps+2-m)((2d z[s])^(ComputedSteps+1)) VarGamma2[s] K[1,ComputedSteps+1,{1}];
restOT=(ComputedSteps+1-m)((2d z[s])^(ComputedSteps+1))(VarGamma2[s]^2) K[2,ComputedSteps+1,{1}]+((2d z[s])^(ComputedSteps+1))(VarGamma2[s]^3) K[3,ComputedSteps+1,{1}];
kOS=((2d z[s])^m)(VarGamma2[s]^4) K[4,m,{1}];
expOS=Max[Sum[(1/6)(j+1-m)(j+2-m)(j+3-m)(z[s]^j)nrBAW[j,d,{2}],{j,m,ComputedSteps}],Sum[(1/6)(j+1-m)(j+2-m)(j+3-m)(z[s]^j)nrBAW[j,d,{1}],{j,m,ComputedSteps}]];
r1OSnb=(1/6)(10+1-m)(10+2-m)(10+3-m)((2d z[s])^(ComputedSteps+1))VarGamma2[s] K[1,ComputedSteps+1,{1}];
restOSnb=(1/2)(10-m)(10-1-m)((2d z[s])^(ComputedSteps+1))(VarGamma2[s]^2) K[2,ComputedSteps+1,{1}]+(10-m)((2d z[s])^(ComputedSteps+1))(VarGamma2[s]^3) K[3,ComputedSteps+1,{1}]+((2d z[s])^(ComputedSteps+1))(VarGamma2[s]^4) K[4,ComputedSteps+1,{1}];
r1OS=(1/6)(ComputedSteps+2-m)(ComputedSteps+3-m)(ComputedSteps+4-m)((2d z[s])^(ComputedSteps+1))VarGamma2[s] K[1,ComputedSteps+1,{1}];
restOS=(1/2)(ComputedSteps+1-m)(ComputedSteps+2-m)((2d z[s])^(ComputedSteps+1))(VarGamma2[s]^2) K[2,ComputedSteps+1,{1}]+(ComputedSteps+1-m)((2d z[s])^(ComputedSteps+1))(VarGamma2[s]^3) K[3,ComputedSteps+1,{1}]+((2d z[s])^(ComputedSteps+1))(VarGamma2[s]^4) K[4,ComputedSteps+1,{1}];
Print["PROBE s=",s," m=",m," OpenTriangle K=",kOT," notebook=",expOT*r1OTnb+restOT," corrected=",expOT+r1OT+restOT," used=",Bound[OpenTriangle,m,s]];
Print["PROBE s=",s," m=",m," OpenSquare   K=",kOS," notebook=",expOS*r1OSnb+restOSnb," corrected=",expOS+r1OS+restOS," used=",Bound[OpenSquare,m,s]];
,{m,1,4}],{s,{i,o}}];
