import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strip import constraints, span
vx,vy=int(sys.argv[1]),int(sys.argv[2]); h,V=vy,vx
c=constraints(h,V); W=span(h,V)+1
# masks for newest parity P: constraint (absolute positions, anchor parity par) -> positions relative to max
masks={0:set(),1:set()}
for par in (0,1):
    for cs in c[par]:
        m=max(cs)
        P=m%2  # parity of the max position (absolute positions with anchor at par)
        mask=0
        for o in cs: mask|=1<<((W-1)-(m-o))
        masks[P].add(mask)
with open(sys.argv[3],'w') as f:
    f.write(f"{W}\n")
    for P in (0,1):
        f.write(f"{len(masks[P])}\n")
        for mk in sorted(masks[P]): f.write(f"{mk}\n")
print('W',W,'masks',len(masks[0]),len(masks[1]))
