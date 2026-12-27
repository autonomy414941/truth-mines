default(parisizemax,900000000);
default(parisize,150000000);
default(realprecision,34);
\\ Independent Sel_2 counts for 34,3026 from descent15.py. Higher levels are a model
\\ with Sha[2^m]=Sha[2]. Saturation through 100 is a numerical control only.
gsum(H,b)={
  my(v=qfminim(H,12/b,,2)[3]);
  return(1+2*sum(i=1,matsize(v)[2],exp(-Pi*b*(v[,i]~*H*v[,i]))))
}
htest(a,S2)={
  my(E=ellinit(a),N=ellglobalred(E)[1],R=ellrank(E),r=R[1],B=ellsaturation(E,R[4],100),G=ellheightmatrix(E,B),T=elltors(E)[1],H=matdet(G),Omega=ellbsd(E)*T^2,L=lfuninit(E,[1,0.6,1],0),T2=2^valuation(T,2),A2=S2/(T2*2^r));
  if(r!=R[2] || T!=T2 || 2^R[3]!=A2,error("rank or descent mismatch"));
  print("N=",N," rank=",r," Sel_2=",S2," T=",T," 2-adic order model=",A2," index change=",round(sqrt(matdet(ellheightmatrix(E,R[4]))/H)));
  for(i=1,2,
    my(s=2*i,direct=gsum(G,1./s^2),dual=s^r/sqrt(H)*gsum(G^-1,s^2),z=T*direct,pr=lfun(L,1+1./(2*i^2))*T*z^2/S2);
    if(abs(direct/dual-1)>1.e-11,error("dual Gaussian"));
    print(Strprintf(" direct d=2 k=%d relPoisson=%.4g probe/omega=%.9g",i,abs(direct/dual-1),pr/Omega))
  );
  forstep(j=3,21,6,
    my(d=2^j,sel=T2*d^r*A2,errs=vector(2));
    for(i=1,2,
      my(s=i*d,z=T*s^r/sqrt(H)*gsum(G^-1,s^2),pr=lfun(L,1+1./(i^2*d))*T*z^2/sel);
      errs[i]=pr/Omega-1
    );
    print(Strprintf(" model j=%d errors %.5g %.5g",j,errs[1],errs[2]));
    if(j==21 && vecmax(apply(abs,errs))>1.e-5,error("normalization"))
  )
}
htest([0,1,1,-2,0],4)
htest([0,0,1,-7,6],8)
htest([0,0,0,-34^2,0],16)
htest([0,0,0,-17,0],8)
htest([0,0,0,-3026^2,0],64)
quit
