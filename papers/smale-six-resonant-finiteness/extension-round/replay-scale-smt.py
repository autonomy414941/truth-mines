"""Replay both exact Z3 arithmetic modes and save every SMT2 formula."""
import argparse
import gzip
from itertools import combinations
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
def run(tag,file,args,expect,export,make_proof):
    stem=export/tag
    cmd=[sys.executable,str(HERE/file),*args,f'emit={stem}.smt2']
    if make_proof and expect=='UNSAT':
        cmd.append(f'proof={stem}.proof.gz')
    p=subprocess.run(cmd,text=True,capture_output=True,check=True)
    outcome=p.stdout.splitlines()[0]
    if outcome!=expect: raise RuntimeError((tag,expect,outcome,p.stdout,p.stderr))
    out2=subprocess.run([sys.executable,str(HERE/file),*args,'logic'],
                        text=True,capture_output=True,check=True)
    mode2=out2.stdout.splitlines()[0]
    if mode2!=expect: raise RuntimeError(('QF_LRA logic solver',tag,expect,mode2,out2.stdout,out2.stderr))
    if outcome=='SAT': Path(f'{stem}.model.txt').write_text(p.stdout)
    print(tag,outcome,mode2,flush=True)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--export',default='scale-smt-formulas')
    ap.add_argument('--proofs',action='store_true')
    args=ap.parse_args()
    export=HERE/args.export
    export.mkdir(parents=True,exist_ok=True)
    f='one-heavy-unbalanced-orders.py'
    pairs=['12','13','14','23','24','34']
    found={'12','13','23'}
    for n in range(1,7):
        for S in combinations(pairs,n):
            s=','.join(S)
            run('pole-'+s.replace(',','-'),f,['edges='+s],
                'SAT' if s in found else 'UNSAT',export,args.proofs)
    for pole,J,K,L in [('12','2','3','4'),('13','3','2','4')]:
        tests={
         'AJpositive':f'(<= a{J} 0)',
         'AKlarger':f'(<= a{K} a{J})',
         'ALlarger':f'(<= a{L} a{J})',
         'KLstressTie':f'(not (= (- a{K} d{K}) (- a{L} d{L})))',
         'KLstressAboveJ':f'(<= (- a{K} d{K}) (- a{J} d{J}))',
         'KLstressAboveHeavy':f'(<= (- a{K} d{K}) a1)',
         'KLrealOrdersDistinct':f'(= d{K} d{L})'}
        for name,bad in tests.items():
            run(f'shape-{pole}-{name}',f,['edges='+pole,'require='+bad],
                'UNSAT',export,args.proofs)
    tests={
      'heavyAbovePole':'(or (<= a1 a2) (<= a1 a3))',
      'lightAboveHeavy':'(<= a4 a1)',
      'heavyLightStressTie':'(not (= a1 (- a4 d4)))',
      'heavyStressAbovePole':'(or (<= a1 (- a2 d2)) (<= a1 (- a3 d3)))'}
    for name,bad in tests.items():
        run('shape-23-'+name,f,['edges=23','require='+bad],'UNSAT',export,args.proofs)
    g='quarter-double-unbalanced-orders.py'
    for m in ('onefixed','onelight','twolarge','twosmall'):
        run('double-unsafe-'+m,g,[m,'testsafe'],'UNSAT',export,args.proofs)
    for m in ('onefixed','twosmall'):
        run('double-control-'+m,g,[m],'SAT',export,args.proofs)
if __name__=='__main__':main()
