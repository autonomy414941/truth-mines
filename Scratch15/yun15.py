from hilb15 import *
def val(n,p):
    if n==0:raise ValueError()
    j=0
    while n%p==0:
        n//=p
        j+=1
    return j
def split(p,a,b):
    h=val(a*b*(a-b),p)
    v=[count(p,k,(0,a*b,-a-b)) for k in range(2*h+2)]
    for j in range(3):
        v=[x-(v[i-1] if i else 0) for i,x in enumerate(v)]
    assert sum(v)==p**h and v[-1]==0
    assert all(v[2*h-i]==v[i]*p**(h-i) for i in range(h+1))
    print((p,a,b),'index',p**h,'polynomial',v[:-1],flush=True)
if __name__=='__main__':
    for p,a,b in [(2,1,2),(2,1,4),(2,3,8),(2,2,4),(2,2,6),(3,1,2),(3,1,3),(3,1,9),(5,1,5),(7,2,7)]:
        split(p,a,b)
