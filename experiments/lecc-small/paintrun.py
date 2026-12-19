#!/usr/bin/env python3
"""Run the exact paintability solver on L(G) for graph6 inputs (k = max degree, or argv[1])."""
import sys, os, subprocess, time
import networkx as nx
kk = int(sys.argv[1]) if len(sys.argv) > 1 else 0
exe = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'paint')
for line in sys.stdin:
    s = line.strip()
    if not s: continue
    G = nx.from_graph6_bytes(s.encode())
    E = sorted((min(u,v),max(u,v)) for u,v in G.edges())
    N = len(E); k = kk or max(dict(G.degree()).values())
    adj = [0]*N
    for i in range(N):
        for j in range(N):
            if i!=j and set(E[i])&set(E[j]): adj[i] |= 1<<j
    t0=time.time()
    out = subprocess.run([exe], input=f"{N} {k}\n"+"\n".join(map(str,adj))+"\n", capture_output=True, text=True).stdout.strip()
    print(s, 'N=%d k=%d'%(N,k), out, '%.1fs'%(time.time()-t0), flush=True)
