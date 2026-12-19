from pivot_lift_hasse_dd import HasseDDRing
KS=[8,9,10,11,12,13,15,16];mask=447
aa=[(29,12,[7,None,1,7,None,1,7,1]),(35,2,[3,None,None,None,17,1,None,1]),(63,13,[9,14,None,None,None,1,14,1]),(65,12,[7,None,1,7,None,1,14,1]),(80,11,[2,4,None,None,4,1,None,1]),(80,11,[2,None,None,None,4,1,None,1])]
for j,K,A in aa:
 U=list(dict.fromkeys(x for x in A if x is not None));W=dict(zip(KS,[U.index(a) if a is not None else None for a in A]))
 R=HasseDDRing(5,K,(0,1),precision=20);R.hasse_mark=0;R.pairs=[]
 Y=R.evaluation(mask,W,[R.monomial((u,),0) for u in U],[1]*len(U),8)
 o=[6]+[11]*len(U)+[10]
 bad=[(i,p,R.digit(q,p)[0]) for i,(q,o) in enumerate(zip(Y,o)) for p in range(o+1) if any(R.digit(q,p))]
 assert bad;print(j,A,bad)

