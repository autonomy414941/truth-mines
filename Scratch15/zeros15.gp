default(parisizemax,1200000000)
default(realprecision,30)
\\ Alternating Archimedean gamma factor, subtracted at t=0.
kt(d,n)={
  my(a=intnum(t=1.e-18,65,exp(-t)*(tanh(d*t/2)/(2*(1-exp(-t)))-d/4)/t));
  return(exp(a+d*log(Pi/(2*n))/4))
}
testz(n,zlim,ds)={
  my(E=ellinit([0,0,0,-n^2,0]),A=ellanalyticrank(E),r=A[1],c=A[2]/r!,L=lfuninit(E,[zlim]),z=lfunzeros(L,[0.00001,zlim-0.00001],24),T=elltors(E)[1],B=ellsaturation(E,ellrank(E)[4],30),M=ellheightmatrix(E,B),D=matdet(M),sh=c/D/ellbsd(E));
  print([n,r,c,sh,#z,z[1..min(#z,4)]]);
  for(i=1,#ds,
    my(d=ds[i],R=prod(j=1,#z,tanh(Pi*z[j]/(2*d))),H=kt(d,n),P=1.);
    for(j=1,ceil(19/d),P*=lfun(E,1+2*j*d)/lfun(E,1+(2*j-1)*d));
    my(Y=H*P*sqrt(c)*(2*d/Pi)^(r/2),U=if(r,qfminim(M^-1,100*d/Pi^2,,2)[3],matrix(0,0)),theta=1+2*sum(j=1,matsize(U)[2],exp(-Pi^2/(2*d)*(U[,j]~*M^-1*U[,j]))),Rdual=R/theta/sqrt(sh));
    print(Strprintf("d=%.4f T=%.9f P=%.9f Zprod=%.13f gamma*L=%.13f dev=%.3g poleRatio=%.11f",d,H,P,R,Y,R-Y,Rdual))
  )
}
testz(2,18,[1/4,1/2,1,3/2])
testz(34,17,[1/4,1/2,1,3/2])
testz(3026,4,[1/8,1/4])
quit
