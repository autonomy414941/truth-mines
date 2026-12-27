default(realprecision,28)
default(parisizemax,600000000)
\\ Analytic continuation of the primitive hyperplane mass, finite product check only.
remgood(p,a,d,Y)={
  my(q=1./p,Q=1.-q,P=0.,B=1.,T=1.,w=1.);
  for(i=1,d-1,
    my(v=w,r=P);
    P=Q;w*=Y;
    Q=(1+q-a*q*w)*P-q*(1-w)*(1-v)*r;
    B*=1-a*q*w+q*w*w;
    if(i<d-1,T/=1-q*w);
    T*=1-q*w*Y^(d-2);
  );
  \\ second group must have exponents d through 2d-2
  T*= (1-q*Y^(2*d-2))/(1-q*Y^(d-1));
  Q/B/T;
}
rembad(E,p,d,Y)={
  my(q=1./p,B=elllocalred(E,p),c=B[4],a=ellap(E,p),val=(1-q)*(c*(1-a*q))^(d-1)/d!);
  for(i=1,d,val*=sum(j=0,i-1,Y^j));
  for(i=1,d-1,
    val/=1-a*q*Y^i;
    if(i<d-1,val*=1-q*Y^i);
    val/=1-q*Y^(i+d-1));
  val;
}
probe(n,bd,ds,ts)={
  my(E=ellinit([0,0,0,-n^2,0]),X=ellanalyticrank(E),r=X[1],c=X[2]/r!,T=elltors(E)[1],Tam=ellglobalred(E)[3],Om=ellbsd(E)*T^2/Tam,Base=ellsaturation(E,ellrank(E)[4],40),R=matdet(ellheightmatrix(E,Base)),ShaEst=c/(ellbsd(E)*R));
  my(tab=List(),L=lfuninit(E,[1.,0.8,1]));
  forprime(p=2,bd,if(n%p,listput(tab,[p,ellap(E,p),log(p)])));tab=Vec(tab);
  for(i=1,#ds,
    my(d=ds[i],m=d-1,K=(2*m)!/m!/(m-1)!/m!^r,main=(-1/2)^m/d!*(Om*Tam/c)^m*K,heat=(-1/2)^m/d!*(T/sqrt(R))^m*d^(-r/2)*(2*Pi)^(m*r/2),A=heat^2/main*K*d!*d^r*(-2)^m/(2*Pi)^(m*r));
    print([n,d,r,ShaEst,A^(1./m)]);
    if(abs(ShaEst-A^(1./m))>1.e-17,error("normalization"));
    for(j=1,#ts,
      my(t=ts[j],H=Om^m/d!*prod(k=2,d,zeta(k*t))*prod(k=1,m-1,zeta(1+k*t))/prod(k=d,2*m,zeta(1+k*t))/prod(k=1,m,lfun(L,1+k*t)),U=1.);
      for(k=1,#tab,my(rw=tab[k]);U*=remgood(rw[1],rw[2],d,exp(-rw[3]*t)));
      for(k=1,omega(n),my(p=factor(n)[k,1]);U*=rembad(E,p,d,p^(-t)));
      print(Strprintf("t %.7f, U/Tam^m %.12f, scaled mass %.12f",t,U/Tam^m,H*U*t^(m*r-1)/main));
    );
  )
}
probe(2,2000,[2,3,6],[.02,.001,.000001])
probe(34,2000,[2,3,6],[.02,.001,.000001])
probe(3026,2000,[2,3,6],[.02,.001,.000001])
quit
