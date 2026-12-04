(* Grid over the assumed bounds: Gamma2 from GAMMA2LIST, the f3 constants c = t * C0 for t in TLIST.
   C0, G1START and CMUSTART are the bounds on the six parts of f3, on f1 and on mubar/mu that one pass with the
   constants of the d = 11 proof concludes.  At each grid point Gamma1 and cmu are set to their concluded values
   by two inner passes; the last pass reports concluded / assumed for f1, f2, f3 and mu.  The bootstrap closes
   at a point where all four ratios are below 1 and the technical conditions hold.
   Settings: DIM, BODY, GAMMA2LIST, TLIST. *)
Get[HERE<>"/mathics/load.m"];
cKeys={{1,6,0},{0,0,1},{1,0,1},{1,1,1},{1,2,1},{1,3,1}};
Gamma1=1.01306; Gamma2=1.07513; Gamma3=1; cmu=1.0029684;
c[1,6,0]=0.008714; c[0,0,1]=0.0661; c[1,0,1]=0.108; c[1,1,1]=0.05352; c[1,2,1]=0.0404; c[1,3,1]=0.022;
Get[HERE<>"/build/"<>BODY];
C0=Table[Max[boundF3[j,i],boundF3[j,o]],{j,1,6}];
G1START=Max[boundF1[i],boundF1[o]]; CMUSTART=Max[mubOverMu[i],mubOverMu[o]];
Print["GRID base C0=",C0," G1START=",G1START," CMUSTART=",CMUSTART];
(* The notebook clears t, m, a, b, v and others, so the loop variables have names it does not use. *)
Do[
Do[
Gamma2=scanG2; Gamma1=G1START; cmu=CMUSTART;
Do[With[{key=cKeys[[j]]},c[key[[1]],key[[2]],key[[3]]]=scanT C0[[j]]],{j,1,6}];
Do[
Get[HERE<>"/build/"<>BODY];
If[scanPass<3, Gamma1=Max[boundF1[i],boundF1[o]](1+10^-5); cmu=Max[mubOverMu[o],mubOverMu[i]](1+10^-5)];
,{scanPass,1,3}];
Print["SCAN d=",d," G2=",scanG2," t=",scanT," G1=",Gamma1,
 " ratios(f1,f2,f3,mu)=",{Max[boundF1[i],boundF1[o]]/Gamma1, Max[boundF2[i],boundF2[o]]/Gamma2, Max[boundF3[i],boundF3[o]], mubOverMu[o]/cmu},
 " f3parts=",Table[boundF3[j,o]/const[j],{j,1,6}], " tech=",{TechCondition[i],TechCondition[o]}];
,{scanT,TLIST}],{scanG2,GAMMA2LIST}];
