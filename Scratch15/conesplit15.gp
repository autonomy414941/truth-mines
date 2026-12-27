\\ Height of an actual rational line cut for every ordered pair of points,
\\ including tangencies, flexes and all occurrences of the point at infinity.
default(realprecision,26)
default(parisizemax,600000000)
default(parisize,100000000)
lineht(E,P,Q)={
  if(P==[0],if(Q==[0],return(0.),return(log(numerator(Q[1])^2+denominator(Q[1])^2)/2)));
  if(Q==[0]||P==ellneg(E,Q),return(log(numerator(P[1])^2+denominator(P[1])^2)/2));
  my(a=if(P[1]==Q[1],(3*P[1]^2+2*E.a2*P[1]+E.a4-E.a1*P[2])/(2*P[2]+E.a1*P[1]+E.a3),(P[2]-Q[2])/(P[1]-Q[1])),b=P[2]-a*P[1],u=lcm(denominator(a),denominator(b)));
  log((1+a^2+b^2)*u^2)/2
}
cuts(E,bd)={
  my(F=ellsaturation(E,ellrank(E)[4],100),M=ellheightmatrix(E,F),D=matdet(M),T=elltors(E),V=qfminim(M,bd,,2)[3],T0=List([[0]]),U=List(),num=0,hi=0.,stats=vector(4),ww=[0.3,0.2,0.15,0.1]);
  if(#F!=2,error("need rank two"));
  for(j=1,#T[2],my(prior=Vec(T0));for(t=1,T[2][j]-1,for(i=1,#prior,listput(T0,elladd(E,prior[i],ellmul(E,T[3][j],t))))));
  for(i=0,matsize(V)[2],
    my(v=if(!i,[0,0]~,V[,i]),S=elladd(E,ellmul(E,F[1],v[1]),ellmul(E,F[2],v[2])));
    for(j=1,#T0,forstep(sign0=1,if(i,-1,1),-2,
      listput(U,[elladd(E,ellmul(E,S,sign0),T0[j]),v*sign0])
    ))
  );
  U=Vec(U);
  for(i=1,#U,for(j=1,i,
    my(v=U[i][2]+U[j][2],h=v~*M*v);
    if(h>bd,next());
    my(a=U[i][2],b=U[j][2],k=(h+a~*M*a+b~*M*b)/2,P=U[i][1],Q=U[j][1],H=lineht(E,P,Q),mult=if(i==j,1,2));
    hi=max(hi,abs(H-k));num+=mult;
    for(l=1,4,stats[l]+=mult*exp(-ww[l]*H))
  ));
  print("N=",ellglobalred(E)[1]," bd=",bd," pairs=",num," max canonical error=",hi);
  for(l=1,4,print(Strprintf("w=%g raw normalized S=%.9g",ww[l],stats[l]*D*3*ww[l]^2/(T[1]^2*(2*Pi)^2))))
}
cuts(ellinit([0,0,0,-34^2,0]),105)
cuts(ellinit([0,1,1,-2,0]),105)
quit
