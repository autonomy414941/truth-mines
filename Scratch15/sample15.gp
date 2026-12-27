default(parisizemax,600000000)
default(realprecision,78)
\\ Numerical tests for the analytic and finite-level normalization.
\\ The 2-primary count used here is the predicted one with trivial Sha[2].
\\ This code is not a Selmer verifier, rank and torsion are also reported.
sample_test(a)={
  my(E=ellinit(a),N=ellglobalred(E)[1],r0=ellrank(E),A=ellanalyticrank(E),r=A[1],L0=A[2]/r!,T=elltors(E)[1],T2=2^valuation(T,2),L=lfuninit(E,[1,1,1],1));
  print("N=",N," bounds and Cassels pairing=",r0[1..3]," 2-primary torsion=",T2," order=",r);
  if(r0[1]!=r || r0[2]!=r,error("inconclusive rank"));
  forstep(k=4,28,4,
    my(d=2^k,u=1./d,n=d^r*T2,y=lfun(L,1+u),dy=lfun(L,1+u,1),z=y*n/(T2*L0),D=u*dy/y-log(n)/log(d));
    print(Strprintf(" k=%2d  product/limit %.13f  D=%.9g  D+log(T2)/log(d)=%.9g",k,z,D,D+log(T2)/log(d)));
    if(k==28 && (abs(z-1)>2.e-6 || abs(D+log(T2)/log(d))>2.e-6),error("normalization mismatch"))
  )
}
sample_test([0,1,1,-2,0])
sample_test([0,0,1,-7,6])
sample_test([0,0,0,-34^2,0])
quit
