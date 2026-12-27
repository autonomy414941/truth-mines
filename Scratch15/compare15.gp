default(parisizemax,600000000)
default(realprecision,30)
f(x,y)=x/y
read("loc15.gp")
prodU(E,B,t,good)={
  my(R=1);
  for(i=1,#good,
    my(p=good[i][1],a=good[i][2],X=p^(-t));
    R*=(1-1/p^2)*(1-X*a/(p+1))/((1-a*X/p+X^2/p)*(1-X^2/p))
  );
  for(i=1,#B,
    my(p=B[i][1],a=ellap(E,p),X=p^(-t),M=B[i][2],Y=1-X+sum(k=1,#M-1,(1-X)*M[k]*X^k)+M[#M]*X^#M);
    R*=(1-1/p^2)*Y/((1-a*X/p)*(1-X^2/p))
  );
  return(R);
}
torspts(E)={
  my(T=elltors(E),L=List([[0]]));
  for(i=1,#T[2],my(V=Vec(L));for(j=1,T[2][i]-1,my(P=ellmul(E,T[3][i],j));for(k=1,#V,listput(L,elladd(E,P,V[k])))));
  return(Vec(L));
}
logx(P)=if(#P<2,0,log(max(abs(numerator(P[1])),denominator(P[1]))))
sample(E,T,P,M,X)={
  my(n=#P,L=if(n,qfminim(M,X,,2)[3],matrix(0,0)),R=List());
  for(j=1,#T,listput(R,[logx(T[j]),0,1]));
  for(i=1,matsize(L)[2],
    my(V=L[,i],H=V~*M*V,Q=[0]);
    for(j=1,n,Q=elladd(E,Q,ellmul(E,P[j],V[j])));
    for(j=1,#T,listput(R,[logx(elladd(E,Q,T[j])),H,2])));
  return(Vec(R))
}
comparison(i,b=3000)={
  my(W=data[i][1],B=data[i][2],E=ellinit(W),T=torspts(E),rk=ellrank(E),P=if(#rk[4],ellsaturation(E,rk[4],30),[]),M=ellheightmatrix(E,P),R=matdet(M),omega=E.omega[1]*(1+(E.disc>0)),L=lfuninit(E,[1,1/8,0]),V=List(),A=ellanalyticrank(E),sh=round(A[2]/(#P)!/R/ellbsd(E)),N=if(#P>=3,4,if(i==8,6,5)),X=9*2^N+16);
  print(i," ",W," r=",#P," torsion=",#T," analytic Sha estimate=",sh," rank bounds=",rk[1..3]," pair=",P," det=",R);
  if(#P!=A[1],error("rank mismatch"));
  forprime(p=2,b,if(E.disc%p,listput(V,[p,ellap(E,p)]))); V=Vec(V);
  if(abs(prodU(E,B,0.,V)-ellglobalred(E)[3])>10^(-16),error("wrong bad mass"));
  my(U=sample(E,T,P,M,X));
  print("sample size ",sum(k=1,#U,U[k][3])," max height discrepancy ",vecmax(apply(h->abs(h[1]-h[2]),U)));
  for(j=3,N+1,
    my(t=if(j<=N,1./2^j,1.e-6),F=prodU(E,B,t,V),Ares=omega/2*zeta(t)*F/(lfun(L,1+t)*zeta(1+2*t)),g=if(j<=N,sum(k=1,#U,U[k][3]*exp(-Pi*t*U[k][2])),#T/sqrt(t^#P*R)),h=if(j<=N,sum(k=1,#U,U[k][3]*exp(-Pi*t*U[k][1])),g));
    print(Strprintf("t=%.7f U/c=%.10f Qnaive=%.9f Qgauss=%.9f expt=%d",t,F/ellglobalred(E)[3],-t*h^2/(2*Ares),-t*g^2/(2*Ares),sh))
  )
}
for(i=1,#data,comparison(if(i==1,8,i-1)))
quit
