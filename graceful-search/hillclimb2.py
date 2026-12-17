#!/usr/bin/env python3
"""Hill-climb minimizing exact graceful-labeling count (up to complement)
over trees with a FIXED degree sequence, using degree-preserving subtree
swaps. Evaluator: ./backtrack in count mode.
Usage: hillclimb2.py OUT.jsonl SEED SECONDS CAP NLIM DEGSEQ
DEGSEQ like 3x17,1x19 (degree x multiplicity). n is implied.
Logs every new best. Candidate trees (partial count + portfolio finds no
labeling) are appended to OUT.cand immediately."""
import json
import os
HERE=os.path.dirname(os.path.abspath(__file__)), math, random, subprocess, sys, time, heapq

BT=os.path.join(HERE,'backtrack'); AN=os.path.join(HERE,'anneal')
OUT=sys.argv[1]; SEED=int(sys.argv[2]); SECONDS=float(sys.argv[3])
CAP=int(sys.argv[4]); NLIM=int(sys.argv[5]); DEGS=sys.argv[6]
BUDGET=float(sys.argv[7]) if len(sys.argv)>7 else 8.0
rng=random.Random(SEED)

degseq=[]
for part in DEGS.split(','):
    d,k=part.split('x'); degseq += [int(d)]*int(k)
n=len(degseq)
assert sum(degseq)==2*(n-1), (sum(degseq),n)

def inp_of(edges): return f"{n}\n"+"\n".join(f"{u} {v}" for u,v in edges)+"\n"

def count_labelings(edges):
    try:
        out=subprocess.run([BT,str(BUDGET),str(NLIM),'0',str(CAP)],input=inp_of(edges),
                           capture_output=True,text=True,timeout=BUDGET+15)
        p=out.stdout.strip().split()
        return int(p[1]), p[2], int(p[4])
    except Exception:
        return CAP,'partial',NLIM

def portfolio_finds(edges):
    s=inp_of(edges)
    for args in ([BT,'2','0','4242'],[BT,'2','0','777'],[AN,'3','7']):
        try:
            out=subprocess.run(args,input=s,capture_output=True,text=True,timeout=20)
            if out.stdout.startswith('SAT'):
                # verify
                f=[int(x) for x in out.stdout.strip().split('\n')[1].split()]
                m=len(edges)
                if sorted(f)==list(range(n)) and sorted(abs(f[u]-f[v]) for u,v in edges)==list(range(1,m+1)):
                    return True, f
        except Exception: pass
    return False, None

cand_fh=open(OUT+'.cand','a')
def score(edges):
    c,kind,nodes=count_labelings(edges)
    if kind=='exact':
        return float(c),c,kind,nodes
    if kind=='capped':
        return CAP - nodes/1e9, c, kind, nodes
    # partial: validator portfolio
    found,f=portfolio_finds(edges)
    if found:
        return CAP-1.0, c, 'partial-found', nodes
    cand_fh.write(json.dumps({'n':n,'edges':edges,'count_partial':c,'nodes':nodes,'seed':SEED,'t':round(time.time(),1)})+'\n'); cand_fh.flush()
    print(f"CANDIDATE seed{SEED} partial count={c} nodes={nodes}",flush=True)
    return float(c), c, 'partial-unfound', nodes

def random_tree_from_degseq():
    deg=degseq[:]; rng.shuffle(deg)
    seq=[]
    for v,d in enumerate(deg): seq.extend([v]*(d-1))
    rng.shuffle(seq)
    d=deg[:]; leaves=[i for i in range(n) if d[i]==1]; heapq.heapify(leaves)
    edges=[]
    for x in seq:
        leaf=heapq.heappop(leaves); edges.append((min(leaf,x),max(leaf,x)))
        d[leaf]-=1; d[x]-=1
        if d[x]==1: heapq.heappush(leaves,x)
    a=heapq.heappop(leaves); b=heapq.heappop(leaves); edges.append((min(a,b),max(a,b)))
    return edges

def swap_move(edges):
    # degree-preserving: pick internal edge (a,b); a1 nbr of a !=b; b1 nbr of b !=a;
    # replace (a,a1),(b,b1) with (a,b1),(b,a1).
    adj=[[] for _ in range(n)]
    for (u,v) in edges: adj[u].append(v); adj[v].append(u)
    internal=[(u,v) for (u,v) in edges if len(adj[u])>1 and len(adj[v])>1]
    if not internal: return edges
    a,b=rng.choice(internal)
    a1=rng.choice([w for w in adj[a] if w!=b]); b1=rng.choice([w for w in adj[b] if w!=a])
    remove={(min(a,a1),max(a,a1)),(min(b,b1),max(b,b1))}
    ne=[e for e in edges if e not in remove]
    ne.append((min(a,b1),max(a,b1))); ne.append((min(b,a1),max(b,a1)))
    # tree check (connected)
    adj2=[[] for _ in range(n)]
    for (u,v) in ne: adj2[u].append(v); adj2[v].append(u)
    seen={0}; st=[0]
    while st:
        x=st.pop()
        for w in adj2[x]:
            if w not in seen: seen.add(w); st.append(w)
    return ne if len(seen)==n else edges

def main():
    edges=random_tree_from_degseq()
    cur,c,kind,nodes=score(edges)
    best=cur; t0=time.time(); deadline=t0+SECONDS; it=0; evals=1
    with open(OUT,'a') as fh:
        fh.write(json.dumps({'n':n,'edges':edges,'count':c,'kind':kind,'nodes':nodes,'seed':SEED,'degseq':DEGS})+'\n'); fh.flush()
        while time.time()<deadline:
            it+=1
            frac=(time.time()-t0)/SECONDS
            temp=max(1.0, 0.06*CAP*(1-frac))
            cand=swap_move(edges)
            if sorted(cand)==sorted(edges): continue
            s,c2,kind2,nodes2=score(cand); evals+=1
            if s<=cur or rng.random()<math.exp(-(s-cur)/temp):
                edges,cur=cand,s
                if s<best:
                    best=s
                    rec={'n':n,'edges':cand,'count':c2,'kind':kind2,'nodes':nodes2,'seed':SEED,'iter':it,'elapsed':round(time.time()-t0,1)}
                    fh.write(json.dumps(rec)+'\n'); fh.flush()
                    print(f"s{SEED} n={n} it{it} t={time.time()-t0:.0f}s count={c2} {kind2} nodes={nodes2}",flush=True)
                    if c2==0 and kind2=='exact':
                        fh.write(json.dumps({'COUNTEREXAMPLE':True,**rec})+'\n'); fh.flush()
                        print(f"COUNTEREXAMPLE seed{SEED} n={n}",flush=True); return
            if it%150==0 and rng.random()<0.25:
                edges=random_tree_from_degseq(); cur,_,_,_=score(edges); evals+=1
    print(f"s{SEED} done n={n} evals={evals} best={best}")

main()
