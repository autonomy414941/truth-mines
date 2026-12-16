"""Exact unit-free 2-factor subregion of the eleven-slot local polytope."""
from fractions import Fraction as F
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from subprocess import run
from sys import argv
import json
U=[(3,4),(5,6),(7,8),(9,10)]
sym=[p+tuple(v for g,r in zip(Q,R) for v in g[::1-2*r])
     for p in permutations(range(3)) for Q in permutations(U)
     for R in product(range(2),repeat=4)]
stats=Counter(); samples={}
result=run([str(Path(argv[1]).resolve()),'--supports-only'],check=True,text=True,capture_output=True)
for L in result.stdout.splitlines():
    H=[tuple(map(int,g.split(','))) for g in L.split()]
    adj={i:[] for i in range(11)}
    for a,b in H:adj[a].append(b);adj[b].append(a)
    R=set(range(11));cycle=[]
    while R:
        a=min(R);S=[a];previous=-1
        while True:
            b=next(u for u in adj[a] if u!=previous)
            if b==S[0]:break
            S.append(b);previous,a=a,b
        cycle.append(S);R.difference_update(S)
    dim=sum(len(S)%2==0 for S in cycle);stats['supports']+=1
    if not dim:continue
    if dim>2:raise ValueError('dimension')
    coeff={};j=-1
    for S in cycle:
        if len(S)%2==0:j+=1
        for i,a in enumerate(S):
            g=tuple(sorted((a,S[(i+1)%len(S)])))
            if len(S)%2:coeff[g]=[F(1,2)]+[0]*dim
            else:
                t=[F(i%2)]+[0]*dim;t[1+j]=(-1)**i;coeff[g]=t
    C=[]
    for mask in range(1,16):
        A={i for z,e in enumerate(U) if mask>>z&1 for i in e}
        w=[sum(c[k] for g,c in coeff.items() if (g[0] in A)!=(g[1] in A)) for k in range(dim+1)]
        C.append((w[1:],2-w[0]))
    for j in range(dim):
        for r in (-1,1):C.append(([r if i==j else 0 for i in range(dim)],F(0 if r==1 else -1)))
    result=set()
    for S in combinations(C,dim):
        if dim==1:
            (([a],b),)=S
            if not a:continue
            x=(F(b,a),)
        else:
            ([a,b],e),([c,d],f)=S
            if a*d-b*c==0:continue
            x=(F(d*e-b*f,a*d-b*c),F(a*f-c*e,a*d-b*c))
        if all(0<t<1 for t in x) and all(sum(u*v for u,v in zip(x,a))>=b for a,b in C):
            result.add(x)
    stats['even_supports']+=1
    for x in result:
        stats['positive_extrema']+=1
        if any(t!=F(1,2) for t in x):
            Y={g:c[0]+sum(a*b for a,b in zip(c[1:],x)) for g,c in coeff.items()}
            key=min(tuple(sorted((min(p[a],p[b]),max(p[a],p[b]),w) for (a,b),w in Y.items())) for p in sym)
            samples[key]=[(a,b,str(w)) for a,b,w in key]
            stats['nonhalf']+=1
if stats!={'supports':737,'even_supports':344,'positive_extrema':135,'nonhalf':6} or len(samples)!=5:
    raise ValueError('region counts',stats,len(samples))
data=[
  {
    "support": [
      [
        0,
        3,
        "1/4"
      ],
      [
        0,
        5,
        "3/4"
      ],
      [
        1,
        4,
        "1/2"
      ],
      [
        1,
        7,
        "1/2"
      ],
      [
        2,
        6,
        "3/4"
      ],
      [
        2,
        9,
        "1/4"
      ],
      [
        3,
        9,
        "3/4"
      ],
      [
        4,
        7,
        "1/2"
      ],
      [
        5,
        10,
        "1/4"
      ],
      [
        6,
        8,
        "1/4"
      ],
      [
        8,
        10,
        "3/4"
      ]
    ],
    "k": 1,
    "den": 4,
    "states": [
      [
        1,
        "011110101101211",
        1
      ],
      [
        2,
        "010111110001122",
        1
      ],
      [
        0,
        "111010110012111",
        1
      ]
    ],
    "status": "integer",
    "enumerated": 129
  },
  {
    "support": [
      [
        0,
        3,
        "1/4"
      ],
      [
        0,
        5,
        "3/4"
      ],
      [
        1,
        4,
        "1/2"
      ],
      [
        1,
        7,
        "1/2"
      ],
      [
        2,
        6,
        "3/4"
      ],
      [
        2,
        9,
        "1/4"
      ],
      [
        3,
        9,
        "3/4"
      ],
      [
        4,
        7,
        "1/2"
      ],
      [
        5,
        8,
        "1/4"
      ],
      [
        6,
        10,
        "1/4"
      ],
      [
        8,
        10,
        "3/4"
      ]
    ],
    "k": 1,
    "den": 4,
    "states": [
      [
        2,
        "011020101011221",
        1
      ],
      [
        1,
        "010201110111112",
        1
      ],
      [
        0,
        "111010110012111",
        1
      ]
    ],
    "status": "integer",
    "enumerated": 129
  },
  {
    "support": [
      [
        0,
        3,
        "1/4"
      ],
      [
        0,
        5,
        "3/4"
      ],
      [
        1,
        4,
        "1/2"
      ],
      [
        1,
        7,
        "1/2"
      ],
      [
        2,
        6,
        "3/4"
      ],
      [
        2,
        8,
        "1/4"
      ],
      [
        3,
        9,
        "3/4"
      ],
      [
        4,
        7,
        "1/2"
      ],
      [
        5,
        10,
        "1/4"
      ],
      [
        6,
        9,
        "1/4"
      ],
      [
        8,
        10,
        "3/4"
      ]
    ],
    "k": 1,
    "den": 4,
    "states": [
      [
        1,
        "011101101001211",
        1
      ],
      [
        2,
        "010120110101122",
        1
      ],
      [
        0,
        "111010110012111",
        1
      ]
    ],
    "status": "integer",
    "enumerated": 134
  },
  {
    "support": [
      [
        0,
        3,
        "1/4"
      ],
      [
        0,
        5,
        "3/4"
      ],
      [
        1,
        4,
        "1/2"
      ],
      [
        1,
        7,
        "1/2"
      ],
      [
        2,
        6,
        "3/4"
      ],
      [
        2,
        9,
        "1/4"
      ],
      [
        3,
        10,
        "3/4"
      ],
      [
        4,
        7,
        "1/2"
      ],
      [
        5,
        8,
        "1/4"
      ],
      [
        6,
        10,
        "1/4"
      ],
      [
        8,
        9,
        "3/4"
      ]
    ],
    "k": 1,
    "den": 4,
    "states": [
      [
        1,
        "011101101001211",
        1
      ],
      [
        2,
        "011020120101122",
        1
      ],
      [
        0,
        "110110100012111",
        1
      ]
    ],
    "status": "integer",
    "enumerated": 129
  },
  {
    "support": [
      [
        0,
        3,
        "1/4"
      ],
      [
        0,
        5,
        "3/4"
      ],
      [
        1,
        4,
        "1/4"
      ],
      [
        1,
        6,
        "3/4"
      ],
      [
        2,
        7,
        "1/2"
      ],
      [
        2,
        9,
        "1/2"
      ],
      [
        3,
        8,
        "3/4"
      ],
      [
        4,
        10,
        "3/4"
      ],
      [
        5,
        10,
        "1/4"
      ],
      [
        6,
        8,
        "1/4"
      ],
      [
        7,
        9,
        "1/2"
      ]
    ],
    "k": 1,
    "den": 4,
    "states": [
      [
        0,
        "020110111001112",
        1
      ],
      [
        1,
        "011110010012121",
        1
      ],
      [
        2,
        "100102010111211",
        1
      ]
    ],
    "status": "integer",
    "enumerated": 126
  }
]
found=set()
for q in data:
    Y={(a,b):F(w) for a,b,w in q['support']}
    E=Y|{g:F(1) for g in U}
    key=tuple(sorted((a,b,w) for (a,b),w in Y.items()))
    if key not in samples or key in found or q['k']!=1 or q['den']!=4:
        raise ValueError('fixture membership')
    found.add(key)
    cnt=[0]*3; load={g:0 for g in E}
    for z,s,m in q['states']:
        if z not in (0,1,2) or m!=1:raise ValueError('mode')
        G=dict(zip(E,map(int,s),strict=True));cnt[z]+=1
        R={0}
        for _ in range(11):
            for g,w in G.items():
                if w and R.intersection(g):R.update(g)
        if len(R)!=11:raise ValueError('connectedness')
        if any(sum(w for g,w in G.items() if i in g)%2!=(i<3 and i!=z) for i in range(11)):
            raise ValueError('parity')
        for g,w in G.items():load[g]+=2-w%2 if g in U else w
    if cnt!=[1,1,1] or any(w>4*E[g] for g,w in load.items()):raise ValueError('budget')
if found!=set(samples):raise ValueError('coverage')
print('PASS all five quarter-integral eleven-slot two-factor extremes')
