import gzip, sys
from g6 import parse_g6
from collections import Counter
C=Counter(); out=open('hog/crit24_D7.g6','w'); reg=0
for line in gzip.open('hog/crit24.g6.gz','rt'):
    n,E=parse_g6(line); d=[0]*n
    for a,b in E: d[a]+=1; d[b]+=1
    C[max(d)]+=1
    if max(d)==7:
        out.write(line.strip()+'\n')
        if min(d)==7: reg+=1
print(sorted(C.items()),'regular7',reg)
