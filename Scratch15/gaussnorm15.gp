default(realprecision,40)
ki=nfinit(t^2+1);ii=Mod(t,t^2+1);
tm_i(P)=if(P==[0],[0],[-P[1],ii*P[2]]);
tm_bar(P)=if(P==[0],[0],apply(conj,P));
tm_point(E,B,a)={my(Q=[0]);for(j=1,#B,if(bittest(a,j-1),Q=elladd(E,Q,B[j])));Q}
tm_n(D)={my(E=ellinit([-D,0]),F=ellinit([-D,0],ki),A=concat(ellrank(E)[4],elltors(E)[3]),G=vector(2^#A,j,tm_point(E,A,j-1)),R,d,J=List(),T=elltors(F),B=Map(),H,L=List());
print(D," basis mod 2:",A," over K torsion=",T);
for(i=1,#G, for(j=1,#G,
 d=elladd(E,G[i],tm_i(G[j]));
 if(ellisdivisible(F,d,2,&R),
   R=apply(x->if(type(x)=="t_COL",nfbasistoalg(ki,x),x),R);
   if(ellmul(E,R,2)!=d,error("false half"));
   H=apply(lift,elladd(E,R,tm_bar(R)));
   my(k=0);for(z=1,#G,if(G[z]==H,k=z));
   if(!k, error("unrecognized trace ",H));
   if(!mapisdefined(B,H),mapput(B,H,R))
  )
));
print("H=",#B);print(Mat(B))
}
tm_n(17)
tm_n(34^2)
quit
