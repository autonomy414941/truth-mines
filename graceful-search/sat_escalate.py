#!/usr/bin/env python3
"""SAT escalation for graceful labelings via cadical CLI + DRAT.
Usage: sat_escalate.py EDGES.json OUTPREFIX [cadical_seconds]
EDGES.json: {"n":..,"edges":[[u,v],...]} (any graph; trees have n-1 edges)
Writes OUTPREFIX.cnf, runs cadical with proof to OUTPREFIX.drat,
on UNSAT verifies with drat-trim; on SAT parses model and independently
checks the labeling. Prints verdict line."""
import json
import os, subprocess, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec=importlib.util.spec_from_file_location('graceful',os.path.join(os.path.dirname(os.path.abspath(__file__)),'graceful.py')); G=importlib.util.module_from_spec(spec); spec.loader.exec_module(G)

def escalate(n, edges, prefix, seconds=600):
    edges=[tuple(e) for e in edges]
    num_vars, clauses, X = G.encode_cnf(n, edges)
    cnf=prefix+'.cnf'; G.write_dimacs(cnf, num_vars, clauses)
    drat=prefix+'.drat'; outp=prefix+'.cadical.out'
    # cadical: --proof style: cadical file.cnf proof.drat ; timeout via timeout cmd
    cmd=['timeout',str(seconds),'cadical',cnf,drat]
    r=subprocess.run(cmd,capture_output=True,text=True)
    open(outp,'w').write(r.stdout)
    m=len(edges)
    if 's SATISFIABLE' in r.stdout:
        pos=set()
        for line in r.stdout.split('\n'):
            if line.startswith('v '):
                for x in line[2:].split():
                    xi=int(x)
                    if xi>0: pos.add(xi)
        f=[]
        for v in range(n):
            lab=[l for l in range(m+1) if X(v,l) in pos]
            f.append(lab[0] if lab else -1)
        ok=G.check_labeling(n,edges,f)
        return ('SAT' if ok else 'BADLABEL'), f, cnf, drat
    if 's UNSATISFIABLE' in r.stdout:
        v=subprocess.run(['drat-trim',cnf,drat],capture_output=True,text=True,timeout=3600)
        verified='VERIFIED' in (v.stdout+v.stderr)
        return ('UNSAT-VERIFIED' if verified else 'UNSAT-UNVERIFIED'), None, cnf, drat
    return 'UNKNOWN', None, cnf, drat

if __name__=='__main__':
    d=json.load(open(sys.argv[1])); prefix=sys.argv[2]
    secs=int(sys.argv[3]) if len(sys.argv)>3 else 600
    verdict,f,cnf,drat=escalate(d['n'],d['edges'],prefix,secs)
    print(verdict)
    if f: print(' '.join(map(str,f)))
    print('cnf',cnf,os.path.getsize(cnf),'drat',drat,os.path.getsize(drat) if os.path.exists(drat) else -1)
