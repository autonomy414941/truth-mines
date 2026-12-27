default(realprecision,40)
default(parisizemax,500000000)
locB(p,a,d,Y)={
  my(q=1./p,X=q/Y,P=0.,N=1-q,A=1.-Y,T=1.);
  for(j=1,d-1,
    my(U=N);N=N*(1+q-a*q*Y^j)-q*(1-Y^j)*(1-Y^(j-1))*P;P=U;A*=1-Y^(j+1);
  );
  my(b=q/(Y*N)*((1-q^(d-1))*(Y-1)*N+(1-q^d)*(1-Y^d)*P)/(1-q));
  return(1+b/(1-q^d*(1-A)/Y));
}
probe(W,B,ds,ts)={
  my(E=ellinit(W),A=ellanalyticrank(E),r=A[1],c=A[2]/r!,T=elltors(E)[1],F=ellglobalred(E),V=ellbsd(E)*T^2,S=ellsaturation(E,ellrank(E)[4],40),R=matdet(ellheightmatrix(E,S)),hSha=c*T^2/(V*R));
  print([W,r,hSha]);
  for(i=1,#ds,
    my(d=ds[i],m=d-1);
    for(j=1,#ts,
      my(t=ts[j],C=1.,G=1.);
      forprime(p=2,B,
        my(Y=p^(-t));
        C*=(1.-1/p)/(1.-Y^m/p);
        if(F[1]%p && p>d+1, C*=locB(p,ellap(E,p),d,Y));
      );
      G=-gamma(t/2.)*Pi^(-t/2)*zeta(t)*C/(zeta(1+m*t)*m);
      print(Strprintf("d=%d t=%g C=%.12f scaled=%.12f squared=%.12f",d,t,C,G,c*(G*T)^2/(V*R)));
      if(t<0.000002 && abs(G-1.)>0.001,error("target"));
    )
  )
}
probe([0,0,0,-34^2,0],2000,[3,4,7],[.01,.0001,.000001])
probe([0,0,0,-17,0],2000,[3,4,7],[.01,.0001,.000001])
probe([0,0,0,-3026^2,0],2000,[3,4,7],[.01,.0001,.000001])
probe([0,0,1,-7,6],2000,[3,4,7],[.01,.0001,.000001])
quit
