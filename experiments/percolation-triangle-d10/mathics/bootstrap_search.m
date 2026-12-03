(* Search for bootstrap constants: start from the constants of Fitzner and van der Hofstad's d = 11 proof, run
   the improvement of bounds, and set each assumed bound to the concluded bound times (1 + MARGIN).  Success is a
   pass in which every concluded bound is below its assumed bound and the technical conditions hold.
   Settings: DIM, BODY (a file in build/), NITER (default 30), MARGIN (default 10^-3). *)
Get[HERE<>"/mathics/load.m"];
Gamma1=1.01306; Gamma2=1.07513; Gamma3=1; cmu=1.0029684;
c[1,6,0]=0.008714; c[0,0,1]=0.0661; c[1,0,1]=0.108; c[1,1,1]=0.05352; c[1,2,1]=0.0404; c[1,3,1]=0.022;
cKeys={{1,6,0},{0,0,1},{1,0,1},{1,1,1},{1,2,1},{1,3,1}};
margin=If[ValueQ[MARGIN],MARGIN,10^-3];
(* The notebook clears t, m, a, b, v and others, so the loop variables have names it does not use. *)
Do[
Get[HERE<>"/build/"<>BODY];
If[iterStep==1,Get[HERE<>"/mathics/open_diagram_probe.m"]];
Get[HERE<>"/mathics/report.m"];
ratios={Max[boundF1[i],boundF1[o]]/Gamma1, Max[boundF2[i],boundF2[o]]/Gamma2,
  Max[boundF3[i],boundF3[o]]/Gamma3, mubOverMu[o]/cmu};
Print["ITER ",iterStep," d=",d," ratios(f1,f2,f3,mu)=",ratios," tech=",{TechCondition[i],TechCondition[o]}];
Print["ITER ",iterStep," f3 ratios o=",Table[boundF3[j,o]/const[j],{j,1,6}]];
If[Succes[i]&&Succes[o]&&mubOverMu[o]<cmu, Print["ITER ",iterStep," SUCCESS"]; Break[]];
If[!(NumericQ[boundF2[o]]) || boundF2[o]<=0 || Gamma2>5, Print["ITER ",iterStep," DIVERGED"]; Break[]];
Gamma1=Max[boundF1[i],boundF1[o]](1+margin);
Gamma2=Max[boundF2[i],boundF2[o]](1+margin);
cmu=Max[mubOverMu[o],mubOverMu[i]](1+margin);
Do[With[{key=cKeys[[j]]},c[key[[1]],key[[2]],key[[3]]]=Max[boundF3[j,i],boundF3[j,o]](1+margin)],{j,1,6}];
Print["ITER ",iterStep," next Gamma1=",Gamma1," Gamma2=",Gamma2," cmu=",cmu," c=",Table[c@@cKeys[[j]],{j,1,6}]];
,{iterStep,1,If[ValueQ[NITER],NITER,30]}];
