# Exhaustive check of the row-sum parity obstruction claims (exact integer arithmetic)
from itertools import product
# GS at v=101: odd b,c,d with b^2+c^2+d^2=403
sols=sorted({tuple(sorted((abs(b),abs(c),abs(d)))) for b in range(-21,22,2) for c in range(-21,22,2) for d in range(-21,22,2) if b*b+c*c+d*d==403})
print("GS row-sum triples (abs):",sols)
# Z_101^* multiplier subgroups: row sum of an H-invariant +-1 sequence = b0 + |H| * (sum of (100/|H|) orbit signs)
for h in [2,4,5,10,20,25,50,100]:
    k=100//h
    vals=sorted({b0+h*s for b0 in (1,-1) for s in range(-k,k+1,2)})
    ok=[r for r in (3,13,15) if r in vals or -r in vals]
    print("|H|=",h,"possible |row sums| among {3,13,15}:",ok)
# Szekeres at l=201: B symmetric, H-invariant with H odd order d|33 acting on Z_67 part
for d in [3,11,33]:
    J=33//d  # number of {O,-O} orbit pairs on Z_67^*
    rows=set()
    for w0 in (1,-1,3,-3):
        for s in range(-3*J,3*J+1,2):  # sum of J odd values in {+-1,+-3}
            rows.add(w0+2*d*s)
    print("Szekeres |H|=",d," row sum +-1 attainable:", (1 in rows) or (-1 in rows))
