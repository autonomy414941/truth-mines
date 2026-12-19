s=open('mult8_m6_sextic_exceptional_boundaries.py').read().split('A=[14,13,9,9,1,0]')[0];exec(s)
A=[14,13,9,9,1,0]
for f,y in [(None,(0,0)),((0,0),None)]:
 L=[(14,0),(13,0),(9,0),(9,0),(1,0),f,None,y]
 U=list(dict.fromkeys(t for t in L if t is not None));slots=tuple(U.index(t) if t is not None else None for t in L)
 roots=[x for x,j in U];n=len(U);k=slots[4];Q,Qx,Qeta,H,Hx=database(slots,n,1)
 M=[];C=[]
 for i,x in enumerate(roots):
  V=(*roots,x)
  M.append([(value(Q,V,j)+(value(Q,V,n) if i==j else 0))%19 for j in range(n) if j!=k])
  C.append(value(Qeta,V))
 p,RR=reduce([r+[-q] for r,q in zip(M,C)],n-1)
 print(f,y,p,RR)

