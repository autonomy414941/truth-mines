\\ Nonzero ray heat defect. Each P contributes the plane of lines through P,
\\ and each ordered triple with sum zero contributes a lattice ray.
\\ Height here uses the integral coordinates (1,x,y) at a minimal model.
default(realprecision,38)
default(parisizemax,700000000)
default(parisize,120000000)
coeff=[-1,14,-56,64]/21;
{f1(u)=
  if(abs(u)>2,return(if(u<0,-1.,0.)));
  my(t=exp(u),a=if(u<0,1/t,t),v=2*sum(k=1,5,exp(-Pi*(k*a)^2)));
  if(u<0,return(v/t-1));v
}
{f2(u,G)=
  if(u>2&&exp(2*u)*G[1,1]>18,return(0.));
  if(u< -2&&exp(-2*u)*G[1,1]>-4*u+18,return(-1.));
  my(t2=exp(2*u),a=if(u<0,1/t2,t2),v=0.,bd=ceil(sqrt(38/a/G[1,1])));
  for(i=-bd,bd,for(j=-bd,bd,if(i||j,v+=exp(-Pi*a*([i,j]*G*[i,j]~)))));
  if(u<0,return(v/t2-1));v
}
lineht(E,P,Q)={
  if(P==[0],if(Q==[0],return(0.),return(log(numerator(Q[1])^2+denominator(Q[1])^2)/2)));
  if(Q==[0]||P==ellneg(E,Q),return(log(numerator(P[1])^2+denominator(P[1])^2)/2));
  my(a=if(P[1]==Q[1],(3*P[1]^2+2*E.a2*P[1]+E.a4-E.a1*P[2])/(2*P[2]+E.a1*P[1]+E.a3),(P[2]-Q[2])/(P[1]-Q[1])),b=P[2]-a*P[1],u=lcm(denominator(a),denominator(b)));
  log((1+a^2+b^2)*u^2)/2
}
{frame(P)=
  my(H=if(P==[0],[0,0,1],lcm(denominator(P[1]),denominator(P[2]))*concat([1],P)),K=matkerint(Mat(H)),J=K*qflll(K),D=sqrt(H*H~),G=J~*J);
  if(matdet(G)!=H*H~||G[1,1]>G[2,2]||abs(2*G[1,2])>G[1,1],error("unreduced lattice"));
  [log(D)/2,G/D]
}
{probe(E,u,bb,do_pair)=
  my(B=ellsaturation(E,ellrank(E)[4],100),M=ellheightmatrix(E,B),D=matdet(M),T=elltors(E),V=qfminim(M,bb,,2)[3],r=#B,T0=List([[0]]),U=List(),ct=0,lo=1.,hi=0.,inc=vector(#u),tr=vector(#u));
  for(j=1,#T[2],my(prior=Vec(T0));for(t=1,T[2][j]-1,for(i=1,#prior,listput(T0,elladd(E,prior[i],ellmul(E,T[3][j],t))))));
  for(i=0,matsize(V)[2],
    my(v=if(!i,vectorv(r),V[,i]),S=[0]);
    for(j=1,r,S=elladd(E,S,ellmul(E,B[j],v[j])));
    for(j=1,#T0,forstep(sign0=1,if(i,-1,1),-2,
      my(P=elladd(E,ellmul(E,S,sign0),T0[j]),F=frame(P),h=F[1],G=F[2]);
      lo=min(lo,G[1,1]);hi=max(hi,abs(h-3/4*(v~*M*v)));
      listput(U,[P,v*sign0]);
      for(l=1,#u,inc[l]-=sum(a=0,3,coeff[a+1]*f2(h-u[l]+a*log(2),G)))
    ))
  );
  U=Vec(U);
  if(do_pair,for(i=1,#U,for(j=1,i,
    my(v=U[i][2]+U[j][2],h=v~*M*v);
    if(h>bb,next());
    my(H=lineht(E,U[i][1],U[j][1]),mult=if(i==j,1,2));
    ct+=mult;
    for(l=1,#u,tr[l]-=sum(a=0,3,mult*coeff[a+1]*f1(H-u[l]+a*log(2))/6))
  )));
  print(Strprintf("N=%d rank=%d P=%d pairs=%d min shape %.4g max height gap %.4g",ellglobalred(E)[1],r,#U,ct,lo,hi));
  for(l=1,#u,
    my(c1=T[1]*(4*Pi*u[l]/3)^(r/2)/gamma(1.+r/2)/sqrt(D),c2=T[1]^2*(2*Pi*u[l]/sqrt(3))^r/(6*D*r!));
    print(Strprintf("log scale %d, incidence/main=%.8g, split/main=%.8g",u[l],inc[l]/c1,if(do_pair,tr[l]/c2,-1)))
  )
}
probe(ellinit([0,0,0,-34^2,0]),[7,13,24,41],100,1)
probe(ellinit([0,0,0,-17,0]),[7,13,24,41],100,1)
probe(ellinit([0,0,1,-7,6]),[7,13,24,41],100,0)
probe(ellinit([0,0,0,-34^2,0]),[50,100,250,500],735,0)
probe(ellinit([0,0,0,-17,0]),[40,75,130],250,1)
quit
