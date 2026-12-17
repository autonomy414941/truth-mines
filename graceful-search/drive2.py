import subprocess, sys
from multiprocessing import Pool
JOBS=[
 ("c36_s201",201,20000,"3x17,1x19",6),("c36_s202",202,20000,"3x17,1x19",6),("c36_s203",203,20000,"3x17,1x19",6),
 ("c40_s204",204,20000,"3x19,1x21",6),("c40_s205",205,20000,"3x19,1x21",6),
 ("c44_s206",206,15000,"3x21,1x23",6),("c44_s207",207,15000,"3x21,1x23",6),
 ("c48_s208",208,10000,"3x23,1x25",8),("c48_s209",209,10000,"3x23,1x25",8),
 ("h40_s210",210,20000,"4x4,3x13,1x23",6),("h40_s211",211,20000,"4x4,3x13,1x23",6),
 ("h52_s212",212,8000,"4x6,3x16,1x30",8),("h52_s213",213,8000,"4x6,3x16,1x30",8),
 ("h64_s214",214,3000,"4x4,3x25,1x35",12),
]
def work(j):
    name,seed,cap,degs,bud=j
    with open(f'results2/{name}.log','w') as lf:
        subprocess.run([sys.executable,'hillclimb2.py',f'results2/{name}.jsonl',str(seed),'4200',str(cap),'40000000',degs,str(bud)],stdout=lf,stderr=subprocess.STDOUT)
    return name
with Pool(14) as p:
    for name in p.imap_unordered(work,JOBS):
        print("finished",name,flush=True)
print("ALL-HILLCLIMB-DONE")
