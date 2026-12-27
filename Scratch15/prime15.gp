default(parisizemax,600000000)
default(parisize,50000000)
default(realprecision,40)
\\ Q-level diagnostics for full factors, sign, harmonic offsets, and square bias.
\\ tag=2 is a complex character chi(2)=i mod 5. tag=4 is quadratic.
mtest(a,tag,X)={
  my(E=ellinit(a),N=ellglobalred(E)[1],F=if(tag,lfuntwist(E,Mod(tag,5)),E),r=lfunorderzero(F),A=lfun(F,1,r)/r!,kap=if(tag==2,0,1),T=log(X),w=vector(3),P=0,s=0,h=0,D=0,u=3+1.25*I,Q=0,Z=if(tag==2,[0,1,I,-I,-1],if(tag==4,[0,1,-1,-1,1],[1,1,1,1,1])),J=lfunan(F,2048));
  forprime(p=2,X,
    my(a1=ellap(E,p),e=if(N%p==0,0,p),chi=Z[p%5+1],n=p,l=log(p),j=1,b=2,c=a1,nu=1,temp=vector(12));
    P+=log(1-chi*a1/p+chi^2*e/p^2);
    while(n<=X,
      nu*=chi;
      if(n<=2048,
        temp[j]=j*J[n]-sum(i=1,j-1,temp[i]*J[n/p^i]);
        if(abs(temp[j]-nu*c)>1.e-19,error("jump recurrence"))
      );
      my(z=-nu*c/n,y=1-j*l/T);
      for(i=1,3,w[i]+=z/j*y^(i-1));
      D+=z*l*exp(-j*l*u);
      s+=z*l;h+=z*l*(T-j*l);
      if(j==1 && n^2>X,Q-=chi^2*(a1^2-2*e)/(2*n^2));
      my(d=a1*c-e*b);b=c;c=d;n*=p;j++
    )
  );
  my(tail=2*X^(-2.5)*(T/2.5+1/(2.5^2)),Dreal=lfun(F,1+u,1)/lfun(F,1+u),Jm=kap*log(2)/2);
  if(abs(D-Dreal)>tail,error("complex logarithmic derivative"));
  if(abs(w[1]-w[2]-s/T)+abs(w[2]-w[3]-h/T^2)>1.e-26,error("knot cutoff identities"));
  print("N=",N," chi=",tag," r=",r," X=",X);
  print(Strprintf("D tail fraction %.5g  P-B0-Q %.6g  Q-klog(2)/2 %.6g",abs(D-Dreal)/tail,abs(P-w[1]-Q),abs(Q-Jm)));
  my(ratio=vector(3,i,abs(A*exp(w[i]-r*(log(T)+Euler-sum(j=1,i-1,1/j)))-1)),U=abs(A*exp(P-r*(log(T)+Euler)-Jm)-1),V=abs(A*exp(2*w[2]-w[3]-r*(log(T)+Euler-1/2))-1));
  print(Strprintf("errors B0 %.6g B1 %.6g B2 %.6g  full %.6g  accelerated %.6g",ratio[1],ratio[2],ratio[3],U,V));
  if(abs(P-w[1]-Q)>0.05 || V>0.15 || abs(Q-Jm)>0.08,error("cutoff check"))
}
mtest([0,1,1,-2,0],0,10^6)
mtest([0,0,1,-7,6],0,10^6)
mtest([0,1,1,-2,0],2,10^6)
mtest([0,1,1,-2,0],4,10^6)
quit
