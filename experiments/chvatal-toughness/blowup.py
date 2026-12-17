import sys, itertools, subprocess
# L: core cycle 4-6-5-7-4 ; ears 0(4,6) 1(7,4) 2(6,5) 3(5,7); A={1,2}
def build(rcore, rear_nonA=1, rear_A=1):
    V=[]; groups={}
    def add(name,r):
        groups[name]=list(range(len(V),len(V)+r)); V.extend([name]*r)
    for c in ['c4','c5','c6','c7']: add(c,rcore)
    add('e0',rear_nonA); add('e3',rear_nonA); add('e1',rear_A); add('e2',rear_A)
    E=set()
    def joinall(g1,g2):
        for a in groups[g1]:
            for b in groups[g2]:
                if a!=b: E.add((min(a,b),max(a,b)))
    for g in groups:  # cliques
        for a,b in itertools.combinations(groups[g],2): E.add((a,b))
    for x,y in [('c4','c6'),('c6','c5'),('c5','c7'),('c7','c4')]: joinall(x,y)
    for e,(x,y) in [('e0',('c4','c6')),('e1',('c7','c4')),('e2',('c6','c5')),('e3',('c5','c7'))]:
        joinall(e,x); joinall(e,y)
    A=0
    # attachments: one vertex of e1 and one of e2 (rest of A-ear clique non-A)
    A|=1<<groups['e1'][0]; A|=1<<groups['e2'][0]
    return len(V),A,sorted(E)
for rc in [1,2,3]:
  for rn in [1,2]:
    for ra in [1,2]:
        n,A,E=build(rc,rn,ra)
        if n>22: continue
        inp=f"{n} {A} {len(E)}\n"+"\n".join(f"{a} {b}" for a,b in E)
        out=subprocess.run(['./eval_gadget'],input=inp,capture_output=True,text=True).stdout.strip()
        print(rc,rn,ra,out)
