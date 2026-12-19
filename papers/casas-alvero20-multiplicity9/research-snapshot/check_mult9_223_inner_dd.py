import ast,re
from pivot_lift_dd import DDRing
for line in open('223-inner-digits.log'):
 if not line.endswith('singular\n'):continue
 m=re.fullmatch(r'.*?\) (\w+) (\([^)]*\)) (\([^)]*\)) (\{[^}]*\}) singular\n',line)
 mode=m[1];f,g=int(ast.literal_eval(m[2])[0]),int(ast.literal_eval(m[3])[0]);W=ast.literal_eval(m[4])
 if mode=='outer':p,K,scale=5,6,-7*pow(8*g,-1,19)%19
 elif mode=='unit':p,K,scale=1,-7*pow(8*g,-1,19)%19,1
 else:p,K,scale=2,7,1
 rr=[1,8,8,3,0,f,g]
 vz={W[j]:((scale*x if mode=='outer' and i!=5 else x)%19) for i,(j,x) in enumerate(zip([9,10,11,12,13,15,16],rr)) if W[j] is not None}
 n=len(vz);P=DDRing(p,K)
 ww=[1]+[2]*(n-1) if mode=='outer' else [1]*n
 oo=[7,10]+[15]*(n-1) if mode=='outer' else [p*2]+[p+5]*n
 I=[i for i,v in vz.items() if v==3*scale%19 and not(mode=='outer' and i==0)]
 assert len(I)==2
 P.pairs=[tuple(I)];oo.append(oo[I[0]+1]-ww[I[0]])
 print(mode,f,g,W,P.reject(223,W,ww,[(vz[i],) for i in range(n)],oo,7,9),flush=True)
