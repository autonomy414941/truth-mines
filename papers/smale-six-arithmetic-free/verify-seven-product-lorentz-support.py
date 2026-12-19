"""Exact four-edge support inventory for the Lorentzian rank obstruction."""
from itertools import permutations, combinations
V=set(range(6))
E=tuple(combinations(range(6),2))
U=set(combinations(E,4))
P=tuple(permutations(range(6)))
answer=[]
families=0
while U:
    s=min(U)
    U-={tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in s)) for p in P}
    families+=1
    A=set(s)
    circles=[]
    for J in combinations(range(6),4):
        if any(e in A for e in combinations(J,2)):
            continue
        a,b=(sum(tuple(sorted((t,i))) in A for i in J)
             for t in sorted(V-set(J)))
        if 1 in (a,b) or a==b==0:
            circles.append(set(J))
    while True:
        match=next(((i,j) for i,j in combinations(range(len(circles)),2)
                    if len(circles[i]&circles[j])>=3),None)
        if match is None:
            break
        i,j=match
        circles[i]|=circles[j]
        del circles[j]
    for J in circles:
        if len(J)>=5 and sum(i in J and j in J for i,j in A)==1:
            answer.append(s)
            break
assert families==9
assert answer==[
    ((0,1),(0,2),(0,3),(1,2)),
    ((0,1),(0,2),(0,3),(1,4)),
    ((0,1),(0,2),(0,3),(4,5)),
]
print("three four-product supports excluded geometrically:",answer)
