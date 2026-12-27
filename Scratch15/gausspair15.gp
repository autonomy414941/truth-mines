\\ A rational plane section through U and its conjugate. The other
\\ point is minus Tr(U). At a real U use the tangent.
default(realprecision,42)
default(parisizemax,650000000)
default(parisize,112000000)
ii=Mod(t,t^2+1);
gx_i(P)=if(P==[0],[0],[-P[1],ii*P[2]]);
gx_bar(P)=if(P==[0],[0],apply(conj,P));
gx_lin(E,B,j,k)=elladd(E,ellmul(E,B[1],j),ellmul(E,B[2],k))
gx_rat(P)=apply(z->{if(poldegree(lift(z))>0,error("not rational"));polcoef(lift(z),0)},P)
gx_line(E,P)={
  if(P==[0],return([1,0,0]));
  my(Q=gx_bar(P),a,b,v);
  if(Q==ellneg(E,P),v=[-P[1],1,0],
    a=if(P==Q,(3*P[1]^2+E.a4)/(2*P[2]),(P[2]-Q[2])/(P[1]-Q[1]));
    b=P[2]-a*P[1];
    v=[-b,-a,1]
  );
  v=gx_rat(v);v=denominator(v)*v;
  if(gcd(v)!=1,error("bad content"));
  if(v[1]<0||(v[1]==0&&v[2]<0),v=-v);v
}
gx_test(D,U1,U2,b)={
 my(E=ellinit([-D,0]),B=ellsaturation(E,ellrank(E)[4],100),Z=[0],H=elltors(E)[3],tau=elltors(E)[1],R=matdet(ellheightmatrix(E,B)),cosets=[Z,U1,U2,elladd(E,U1,U2)],Y,raw);
 H=if(#H==1,[Z,H[1]],[Z,H[1],H[2],elladd(E,H[1],H[2])]);
 my(n=0,G=Map(),tt=[.8,.4,.2,.1,.05],fl=vector(#tt),hl=vector(#tt),nt=0,htmax=0);
 my(PA=List(),PB=List(),PC=List(),gg);
 for(j=-b,b,for(k=-b,b,
  my(p=gx_lin(E,B,j,k));
  for(m=1,tau, listput(PA,elladd(E,p,H[m])));
  listput(PB,gx_i(p))
 ));
 for(i=1,4,for(j=1,#PA,listput(PC,elladd(E,cosets[i],PA[j]))));
 my(ht=matrix(4,#PB,i,j,ellheight(E,gx_rat(gx_i(ellsub(E,ellsub(E,gx_bar(cosets[i]),cosets[i]),ellmul(E,PB[j],2)))))));
 for(i=1,#PC,
  my(P=PC[i],tr=gx_rat(elladd(E,P,gx_bar(P))),S=ellneg(E,tr),htri=ellheight(E,tr));
  if(!ellisoncurve(E,tr),error("trace"));
  for(j=1,#PB,
    my(h=(3*htri+ht[(i-1)\#PA+1,j])/4);
    if(h>240,next);
    my(U=elladd(E,P,PB[j]),v=gx_line(E,U),degree=(U!=gx_bar(U))+1,w=log(v*v~)/2);
    if(degree==1,nt++);
    if(S!=[0]&&v[1]+v[2]*S[1]+v[3]*S[2],error("rational residual"));
    htmax=max(htmax,abs(h-w));
    if(h<80,
      if(mapisdefined(G,v,&Y),if(Y!=U&&Y!=gx_bar(U),error("collision")),mapput(G,v,U);
       if(S==[0],raw=[0,0,1],raw=denominator(S)*concat([1],S));
       write("gauss15.txt",[D,v,raw,degree])
      )
    );
    for(m=1,#tt,fl[m]+=exp(-tt[m]*w); hl[m]+=exp(-tt[m]*h));
    n++;
  )
 );
 print("D=",D," N=",n," distinct sample=",#G," real=",nt," max log gap=",htmax);
 for(m=1,#tt,gg=3*tt[m]^2*R/(Pi^2*4*tau);
   print(Strprintf("t=%.2f raw=%.8f quad=%.8f",tt[m],gg*fl[m],gg*hl[m]))
 )
}
gx_test(17,[ii-4,-3*ii-5],[4*ii-1,6*ii-10],9)
gx_test(1156,[-64*ii+86,928*ii-584],[-136*ii,-1156*ii-1156],9)
quit
