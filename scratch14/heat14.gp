default(parisizemax,600000000)
default(realprecision,34)
V=[[0,-1,1,-10,-20],[0,0,1,-1,0],[0,0,0,-34^2,0],[0,1,1,-2,0],[0,0,1,-7,6],[0,0,0,-17,0],[0,0,0,-205^2,0]];
sh=[1,1,1,1,1,1,4];
mwtheta(M,t) = {
  my(n=matsize(M)[1],a,H=0,L);
  if(n==0,return(1));
  L=qfminim(M,22/t,,2)[3];
  H=1+2*sum(i=1,matsize(L)[2],exp(-Pi*t*(L[,i]~*M*L[,i])));
  return(H);
}
test14(i) = {
  my(E=ellinit(V[i]),N=ellglobalred(E)[1],T=elltors(E)[1],R=ellrank(E),B=R[4],P=if(#B,ellsaturation(E,B,30),[]),M=ellheightmatrix(E,P),D=matdet(M),A=ellanalyticrank(E),z0,z1,z,raw=matdet(ellheightmatrix(E,B)),mass=E.omega[1]*(1+(E.disc>0))*ellglobalred(E)[3]*sh[i]);
  if(abs(mass-sh[i]*T^2*ellbsd(E))>10^(-16),error("mass normalization"));
  print(V[i]," ",N," ",P," r ",A[1]," torsion ",T," saturation factor ",sqrt(raw/D)*1.0," data ",mass," ",D);
  if(A[1]!=#P,error("missing basis"));
  for(j=1,6,my(t=1/2^j,u=mwtheta(M,t)*T);
    z0=lfun(E,1+t)*u^2/mass;
    z1=(t^#P)*D*(u/T)^2;
    z=A[2]/(#P)!*t^#P*u^2/mass;
    print(j," ",Strprintf("%.15f %.15f %.15f",z0,z1,z))
  );
}
for(i=1,#V,test14(i))
quit
