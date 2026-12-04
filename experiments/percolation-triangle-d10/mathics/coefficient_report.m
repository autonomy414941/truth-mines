(* One pass of the improvement of bounds with the constants of the d = 11 proof; print the bounds on the NoBLE
   coefficients and the derived quantities beta that enter the general analysis.  Settings: DIM, BODY. *)
Get[HERE<>"/mathics/load.m"];
Gamma1=1.01306; Gamma2=1.07513; Gamma3=1; cmu=1.0029684;
c[1,6,0]=0.008714; c[0,0,1]=0.0661; c[1,0,1]=0.108; c[1,1,1]=0.05352; c[1,2,1]=0.0404; c[1,3,1]=0.022;
Get[HERE<>"/build/"<>BODY];
Do[
Print["COEF d=",d," s=",s," ",name," = ",Bound@@Append[name,s]],
{s,{i,o}},{name,{{Xi,Absolut},{XiIota,Absolut},{Xi,Even},{Xi,Odd},{Xi,EvenTail},{Xi,OddTail},{Pi,alpha,0},{Psi,lower,0}}}];
Do[
Print["BETA d=",d," s=",s," ",name," = ",beta@@Append[name,s]],
{s,{i,o}},{name,{{CPhi,Lower},{CPhi,Upper},{af,Lower},{af,Upper},{ap},{PiHat},{PsiHat},{Rf},{Rp},{Rp,Delta},{Rf,abs,Delta},{Rf,Lower,Delta}}}];
Get[HERE<>"/mathics/report.m"];
