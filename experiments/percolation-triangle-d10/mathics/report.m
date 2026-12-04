(* Print the outcome of one pass of the improvement of bounds, as in the notebook's Results section, and the
   margins of the geometric series that bound the lace-expansion coefficients (1 minus the spectral radius of B
   and Bbar, 1 minus the open bubble), which must be positive. *)

Do[
SuccesF[1,s]=boundF1[s]< Gamma1;
SuccesF[2,s]=(boundF2[s]< Gamma2)&&(boundF2[s]>0);
SuccesF[3,s]=(boundF3[s]< Gamma3)&&(boundF3[s]>0);
Succes[s]=SuccesF[1,s]&&SuccesF[2,s]&&SuccesF[3,s]&&TechCondition[s];
,{s,{i,o}}];
Print["RESULT d=",d," success=",Succes[i]&&Succes[o]];
Print["assumed  Gamma1=",Gamma1," Gamma2=",Gamma2," Gamma3=",Gamma3," cmu=",cmu];
Print["concluded f1(i)=",boundF1[i]," f2(i)=",boundF2[i]," f3(i)=",boundF3[i]];
Print["concluded f1(o)=",boundF1[o]," f2(o)=",boundF2[o]," f3(o)=",boundF3[o]];
Print["tech i=",{TechCondition[I,i],TechCondition[II,i],TechCondition[III,i]}," o=",{TechCondition[I,o],TechCondition[II,o],TechCondition[III,o]}];
Print["f3 parts i=",Table[boundF3[j,i],{j,1,6}]];
Print["f3 parts o=",Table[boundF3[j,o],{j,1,6}]];
Print["f3 assumed=",Table[const[j]*Gamma3,{j,1,6}]];
Print["mubOverMu o=",mubOverMu[o]];
Print["series margins i=",Table[{1-Max[Abs[EigensystemB[s][[1]]]],1-Max[Abs[EigensystemBbar[s][[1]]]],1-Bound[OpenBubble,1,s]},{s,{i}}][[1]],
  " o=",Table[{1-Max[Abs[EigensystemB[s][[1]]]],1-Max[Abs[EigensystemBbar[s][[1]]]],1-Bound[OpenBubble,1,s]},{s,{o}}][[1]]];
