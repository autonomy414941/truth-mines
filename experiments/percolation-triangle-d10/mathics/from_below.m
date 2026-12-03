(* Iterate the concluded bounds from below.
   The body takes the assumed bounds Gamma1, cmu, Gamma2 and the six f3 constants c.  With
   f1 = max{(2d-1)mubar_p, cmu (2d-1) mu_p} ((2.1) of 1506.07969; the notebook bounds p and mubar_p by the same
   z[o]), the assumption f1 <= Gamma1 says (2d-1)mubar_p <= P and (2d-1)mu_p <= U with P = Gamma1 and
   U = Gamma1/cmu, and these are the only ways Gamma1 and cmu enter the body (z[o] = Gamma1/(2d-1),
   mu[s] = Gamma1/((2d-1)cmu)).  The iteration therefore runs in the variables
   x = (P, U, Gamma2, c), passed to the body as Gamma1 = P, cmu = P/U.  One pass concludes
   F(x) = (P', U', Gamma2', c'), with P' = boundF1[part1], U' = boundF1[part2]/cmu, each the larger of the values
   at p_I and on (p_I, p_c).  Constants that close the notebook's bootstrap give an x with F(x) < x.
   Start: P = 1 = (2d-1)p_I; U = (2d-1) mumin[i], the notebook's lower bound on (2d-1)mu_p at p_I;
   Gamma2 = 1/2, below f2(p_I) >= ((2d-1)/(2d-2))(1 - tau(e1)) >= ((2d-1)/(2d-2))(1-p)(1-(1-(1-p)^(2d-1))^2)
   at p = p_I (0.588 in d = 10); and c = the parts of f3 at p_I, which do not depend on the assumed bounds and
   must lie below c.
   The run stops at the first iterate where the analysis is invalid, when the iterate changes by less than
   10^-9 relative, or after NITER passes.  The analysis is valid when every margin is positive: the three
   technical conditions, the denominators of the bounds on f1 and mubar/mu, 1 - mu, 1 minus the spectral radius
   of the matrices B and Bbar whose geometric series bound the lace-expansion coefficients, 1 minus the open
   bubble that the bound on H' divides by, the smallest bound on a sum of absolute values of coefficients, and
   the smallest entry of B and Bbar (a bound on a diagram is not negative).  The last two are signs of bounds,
   which grow with the assumed bounds; the others are margins that should shrink as the assumed bounds grow.
   With MONOTONE = True, the run also evaluates F at each iterate with one coordinate raised by 1% and reports
   every output that decreases and every validity margin that increases.
   Settings: DIM, BODY, NITER (default 60), MONOTONE (default False). *)
Get[HERE<>"/mathics/load.m"];
cKeys={{1,6,0},{0,0,1},{1,0,1},{1,1,1},{1,2,1},{1,3,1}};
Gamma3=1;
(* The notebook clears t, m, a, b, v and others, so the names here are ones it does not use. *)
evalF[x_List]:=Module[{},
  Gamma1=x[[1]]; cmu=x[[1]]/x[[2]]; Gamma2=x[[3]];
  Do[With[{key=cKeys[[j]]},c[key[[1]],key[[2]],key[[3]]]=x[[3+j]]],{j,1,6}];
  Get[HERE<>"/build/"<>BODY];
  {Join[{Max[boundF1[part1,i],boundF1[part1,o]], Max[boundF1[part2,i],boundF1[part2,o]]/cmu,
      Max[boundF2[i],boundF2[o]]}, Table[Max[boundF3[j,i],boundF3[j,o]],{j,1,6}]],
   Flatten[Table[{beta[CPhi,Lower,s]-beta[ap,s]-beta[Rp,s], beta[af,Lower,s]+beta[Rf,Lower,Delta,s],
      1-((2d-1)mub[s]/(1-mu[s]))Bound[XiIota,Absolut,s], 1-((2d)/(2d-1))beta[PsiHat,s],
      1-Bound[G,{1},3,s], 1-mu[s], 1-Max[Abs[EigensystemB[s][[1]]]], 1-Max[Abs[EigensystemBbar[s][[1]]]],
      1-Bound[OpenBubble,1,s]},{s,{i,o}}]],
   Flatten[Table[{Min[Bound[Xi,Absolut,s],Bound[XiIota,Absolut,s],Bound[Xi,EvenTail,s],Bound[Xi,OddTail,s]],
      Min[Flatten[{Matrix[B,s],Matrix[Bbar,s]}]]},{s,{i,o}}]]}];
marginNames=Flatten[Table[#<>"("<>ToString[s]<>")"&/@{"techI","techII","techIII","f1 denominator","mubOverMu denominator","1-mu","B series","Bbar series",
  "open bubble series"},{s,{i,o}}]];
coordNames={"P","U","Gamma2","c1","c2","c3","c4","c5","c6"};
evalF[Join[{1.,1.,1.},Table[1.,{6}]]];
fbC=Table[boundF3[j,i],{j,1,6}];
fbX=Join[{1.,(2d-1)mumin[i],0.5},fbC];
fbMono=If[ValueQ[MONOTONE],MONOTONE,False];
Do[
  {fbY,fbM,fbS}=evalF[fbX];
  Print["ITER ",fbK," x=",fbX];
  Print["ITER ",fbK," F(x)=",fbY];
  Print["ITER ",fbK," F(x)/x=",fbY/fbX];
  Print["ITER ",fbK," margins=",fbM," signs=",fbS];
  If[!(And@@(NumericQ/@Join[fbY,fbM,fbS])) || Min[fbM]<=0 || Min[fbS]<0,
    Print["ITER ",fbK," INVALID ",Pick[marginNames,Thread[fbM<=0]]," negative signs: ",Count[fbS,_?Negative]]; Break[]];
  If[fbMono,
    Do[
      {fbYb,fbMb,fbSb}=evalF[ReplacePart[fbX,fbJ->1.01 fbX[[fbJ]]]];
      Print["MONO ",fbK," raise ",coordNames[[fbJ]]," outputs that decrease: ",
        Pick[coordNames,Thread[fbYb<fbY(1-10^-12)]]," margins that increase: ",
        Pick[marginNames,Thread[fbMb>fbM+10^-12 Abs[fbM]]]],
    {fbJ,1,9}]];
  fbChange=Max[Abs[fbY/fbX-1]];
  fbX=fbY;
  If[fbChange<10^-9, Print["ITER ",fbK," CONVERGED"]; Break[]];
,{fbK,1,If[ValueQ[NITER],NITER,60]}];
Print["LAST x=",fbX];
