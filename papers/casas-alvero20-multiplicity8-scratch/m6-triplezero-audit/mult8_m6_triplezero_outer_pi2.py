from pivot_lift_hasse_dd import HasseDDRing
R=HasseDDRing(5,7,(0,1),precision=20);R.hasse_mark=0
R.pairs=[(0,1)];W={8:0,11:1}
def f(A,D):
 X=[R.add(R.monomial((1,),0),R.monomial((15,),1)),R.add(R.monomial((1,),0),R.monomial((15,),1)),R.zero]
 X[0]=R.add(X[0],R.monomial((A,),2));X[1]=R.add(X[1],R.monomial((D,),2))
 h,a,d,z,j,k=R.evaluation(447,W,X,[1,1,1],8)
 return [R.digit(v,i)[0] for v,i in [(R.add(d,z,-1),13),(k,12),(j,12)]]
b=f(0,0);A1=f(1,0);D1=f(0,1)
print(b,A1,D1)
for A in range(19):
 for D in range(19):
  v=[(x+A*(y-x)+D*(z-x))%19 for x,y,z in zip(b,A1,D1)]
  if v[:2]==[0,0]:print(A,D,v)

