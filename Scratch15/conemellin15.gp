\\ Diagnostics for the analytic Euler extraction and Mellin scalars.
\\ The split sums here use their lattice asymptotics, not finite verification of BSD.
default(realprecision,40)
default(parisizemax,700000000)
default(parisize,80000000)
coeffs(tab,L,t,m)={
  my(Y,U=1.,V=1.,den,L0,L1);
  for(i=1,#tab,
    my(p=tab[i][1],q=1./p,a=tab[i][2]*q,c=tab[i][3],ep=tab[i][4],B=(1-q)*c,A=if(ep,1+m*q,1-q));
    Y=exp(-tab[i][5]*t);
    den=(1-a*Y+ep*q*Y^2)*(1-q*Y^2);
    L0=(1-q*Y)*(1+(c-1)*Y);
    L1=(1-q)^m*((1-Y)*A+Y*B);
    U*=L0/den;V*=L1/den/(1-q*Y)^m;
  );
  my(F=lfun(L,1+t)*zeta(1+2*t));
  [zeta(t)*U/F,gamma(t/2)*Pi^(-t/2)*zeta(t)^2*V/F/zeta(1+t)^m,U,V]
}
conecheck(W,N)={
  my(E=ellinit(W),A=ellanalyticrank(E),r=A[1],c=A[2]/r!,T=elltors(E)[1],F=ellglobalred(E),P=ellbsd(E)*T^2/F[3],S=ellsaturation(E,ellrank(E)[4],100),R=matdet(ellheightmatrix(E,S)),Est=c*T^2/(P*F[3]*R),tab=List(),L=lfuninit(E,[1,0.5,1],0));
  if(vecmax(factor(F[1])[,1])>N,error("missing bad p"));
  forprime(p=2,N,my(h=ellap(E,p),b=if(F[1]%p,1,0),cp=if(b,1,elllocalred(E,p)[4]));listput(tab,[p,h,cp*(1.+(b-h)/p),b,log(p)]));
  tab=Vec(tab); print("N=",F[1]," r=",r," analytic quotient model=",Strprintf("%.9g",Est));
  for(d=3,6,my(m=d-1,k=d^(1./m)/(2*Pi));
    for(i=1,2,
      my(w=if(i==1,.0001,.00000002),t=k*w,Z=coeffs(tab,L,w,m),I0=coeffs(tab,L,t,m)[1],S0=(T/sqrt(R))^m/t^(r*m/2)/d!,B=d!*S0*Z[2]/(-w^(m-1)*Z[1]),h=t*(B^2)^(1./m)/(-I0)/P,sig=-Z[1]*c*w^(r-1)/F[3],quot=Z[2]/(-w^(m-1)*Z[1]));
      if(i==2,
        if(vecmax(apply(abs,[sig-1,quot-1,h/Est-1]))>1.e-5,error("leading ratio"));
        print(Strprintf("d=%d, -I/main=%.10g, D/shifted-I=%.10g, soluble quotient=%.10g",d,sig,quot,h))
      )
    )
  )
}
conecheck([0,0,0,-34^2,0],2000)
conecheck([0,0,0,-17,0],2000)
conecheck([0,0,0,-3026^2,0],2000)
conecheck([0,0,1,-7,6],6000)
quit
