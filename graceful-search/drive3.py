import json, subprocess, sys
from multiprocessing import Pool
# jobs file: [{"name","seed","seconds","cap","degseq","start"(path or "-"),"budget"}]
jobs=json.load(open(sys.argv[1]))
def work(j):
    with open(f"results3/{j['name']}.log",'w') as lf:
        subprocess.run([sys.executable,'hillclimb3.py',f"results3/{j['name']}.jsonl",str(j['seed']),str(j['seconds']),str(j['cap']),j['degseq'],j['start'],str(j['budget'])],stdout=lf,stderr=subprocess.STDOUT)
    return j['name']
import os; os.makedirs('results3',exist_ok=True)
with Pool(14) as p:
    for name in p.imap_unordered(work,jobs): print("finished",name,flush=True)
print("ALL-WAVE2-DONE")
