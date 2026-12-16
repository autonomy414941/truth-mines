"""Exact witness against lifting an arbitrary fixed law past a tight pair block."""

small=[(0,1),(0,6),(1,3),(2,3),(2,5),(4,5),(4,6)]
U=[(3,4),(5,6)]
big=[(0,1),(0,8),(1,3),(2,4),(2,7),(5,7),(6,8),(3,5),(4,6)]
V=[(3,4),(5,6),(7,8)]
law=[(2,(0,1,1,0,2,2,1,1,2),1),
     (2,(0,1,1,2,0,0,1,1,2),1),
     (1,(1,0,1,0,1,0,1,1,1),2),
     (0,(1,1,0,1,0,1,0,1,1),2)]
def check_local(G,M,n):
    if set(G)&set(M) or len(set(G))!=n or any(sum(i in e for e in G)!=2 for i in range(n)):
        raise ValueError('residual half degrees')
    for mask in range(1,1<<len(M)):
        S={a for j,e in enumerate(M) if mask>>j&1 for a in e}
        if sum((a in S)!=(b in S) for a,b in G)<4:
            raise ValueError('union cut')
check_local(small,U,7)
check_local(big,V,9)
mode=[0,0,0];load=[0]*9
for z,q,w in law:
    R={0}
    for _ in range(7):
        for e,i in zip(small+U,q,strict=True):
            if i and R.intersection(e):R.update(e)
    if len(R)!=7 or any(sum(i for e,i in zip(small+U,q,strict=True) if v in e)%2!=(v<3 and v!=z) for v in range(7)):
        raise ValueError('law support')
    if min(q[7:])<1 or q[7]%2!=1 or (q[2]+q[5])%2!=1:
        raise ValueError('projection')
    mode[z]+=w
    load=[a+w*b for a,b in zip(load,q,strict=True)]
if mode!=[2,2,2] or any(a>b for a,b in zip(load,[4]*7+[8]*2,strict=True)):
    raise ValueError('law loads')
# For the expanded graph, edge (3,5) is simultaneously the only
# internal-bundle edge incident to either 3 or 5. The two distinct
# external parities therefore force opposite unit-edge parities.
for _,q,_ in law:
    for p in (0,1):
        u=(q[2]+p)%2; v=(q[5]+p)%2
        if u+v!=1:raise ValueError('lift parity contradiction')
print('PASS fixed compressed 4/3 law has no boundary-preserving robust lift')
# An independently chosen law for the expanded graph still works.
good=[(1,"101010110211"),(2,"011200101122"),(0,"110012011111")]
load=[0]*12
for z,s in good:
    q=list(map(int,s));R={0}
    for _ in range(9):
        for e,i in zip(big+V,q,strict=True):
            if i and R.intersection(e):R.update(e)
    if len(R)!=9 or any(sum(i for e,i in zip(big+V,q,strict=True) if v in e)%2!=(v<3 and v!=z) for v in range(9)):
        raise ValueError('positive control support')
    if min(q[9:])<1:raise ValueError('positive control unit')
    load=[a+b for a,b in zip(load,q,strict=True)]
if {z for z,_ in good}!={0,1,2} or any(a>b for a,b in zip(load,[2]*9+[4]*3,strict=True)):
    raise ValueError('positive control loads')
print('PASS expanded graph has a different robust 4/3 law')
