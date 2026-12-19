from math import comb
import sympy as S
t,a,b,c,d,e,u,r=S.symbols('t a b c d e u r')
marks={7:a,8:b,9:c,10:d,11:e,14:u,18:r}
def jet(clip):
 C={20:[1]+[0]*clip}
 for k in range(19,-1,-1):
  C[k]=[0]*(clip+1)
  if 1<=k<7:continue
  for j in range(k+1,21):
   h=j-k; m=comb(j,k)
   if k in marks:
    for i in range(clip-h+1):C[k][i+h]-=m*C[j][i]*marks[k]**h
   else:
    for i in range(clip+1):C[k][i]-=m*C[j][i]*(-1)**h
 return C[0]
for x in jet(3):
 print(S.factor(x));print('alias:',S.factor(x.subs({u:e,r:e})) if hasattr(x,'subs') else x)
