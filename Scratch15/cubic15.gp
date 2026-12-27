\\ gp -fq cubic15.gp. Exact symbolic tests via maximal orders and lifted roots.
cnt=0;deep=0;peak=0;
checkc(f,p)={
  my(dis=poldisc(f),d=valuation(dis,p));
  if(!dis,return());
  my(ff=factor(f)[,1],D=1,h=0,et=1);
  for(i=1,#ff,
    if(poldegree(ff[i])==1, et*=1-T;next());
    my(g=nfinit(ff[i]),e=idealprimedec(g,p));
    D*=g.disc;for(j=1,#e,et*=1-T^e[j][4])
  );
  h=valuation(dis/D,p)/2;peak=max(h,peak);
  if(h>=3,deep++);
  my(rt=[0],m=1,M=1);
  for(k=1,d+2,
    my(w=List(),n=m*p);
    for(i=1,#rt, for(j=0,p-1,
      my(a=rt[i]+j*m);if(subst(f,x,a)%n==0,listput(w,a))
    ));
    if(k==d+2 && #w!=#rt,error("unstable"));
    M+=(#w-#rt)*T^k;rt=Vec(w);m=n
  );
  my(R=1/(p*T),A=1+(T-R^2)/(T*(1+R)*(1-1/p))*(M-1));
  my(G=A*et/(T^h*(1-T)*(1-T^2)));
  if(G!=subst(G,T,R),error([f,p,G,subst(G,T,R)]));cnt++;
}
{
 forprime(p=5,17,
  for(a=-10,10,for(b=-10,10,if(4*a^3+27*b^2,
   checkc(x^3+a*x+b,p);
   checkc(x^3+p*a*x+p*b,p);
   checkc(x^3+p*a*x+p^2*b,p);
   checkc(x^3+p^2*a*x+p^2*b,p)
  )));
  for(a=1,3,for(b=-2,2,
   checkc(x^3+p^2*a*x+p^3*b,p);
   checkc((x-2)*(x-2-p^3)*(x+4+p^3),p)
  ))
 );
 print("OK ",cnt," examples at p>3, ",deep," with index valuation >=3, max index valuation ",peak)
}
quit
