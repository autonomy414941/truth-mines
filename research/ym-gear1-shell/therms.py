"""Replay higher Wilson moments with the same sampler as Perimeter.md.
Each row gives normalized q=1,2,4,8 for a square, then for a translated
average of three paths, in units sqrt(b/(n q)). No asymptotic inference.
"""

import math
from pathlib import Path
from collections import defaultdict
from subprocess import run
from tempfile import TemporaryDirectory
import sys


def source():
    s = Path(__file__).with_name("perim.cpp").read_text()
    i = s.index("  vector<Q> obs")
    j = s.index(" cout.flush();")
    return s[:i] + r"""
  double R[8]={}; int m=n0/2;
  auto three=[&](int x){
    int y=next(x,2),z=next(x,2,-1);
    auto W=line(x,0,m);
    W=W+line(x,2,1)*line(y,0,m)*~line(next(x,0,m),2,1);
    W=W+~line(z,2,1)*line(z,0,m)*line(next(z,0,m),2,1);
    return W*(1./3.);
  };
  for(int k=0;k<384;k++){
    int x=int(u()*V);
    double a=dist(rectangle(x,0,m,1,m),phase(0));
    double c=dist(three(x),line(x,1,m)*three(next(x,1,m))*~line(next(x,0,m),1,m));
    for(int j=0;j<4;j++){
      R[j]+=a; R[j+4]+=c; a*=a; c*=c;
    }
  }
  cout<<(su?"SU2":"U1")<<" "<<D<<" "<<n0<<" "<<b<<" "<<seed<<" "<<s;
  for(auto w:R) cout<<" "<<setprecision(15)<<w/384;
  cout<<"\n";
 }
""" + s[j:]


def show(lines):
    bins = defaultdict(list)
    for row in lines.splitlines():
        t = row.split()
        if len(t) != 14:
            raise ValueError(t)
        g, d, n, b, seed = t[:5]
        bins[g, int(d), int(n), int(b), int(seed)].append(list(map(float, t[6:])))
    for (g, d, n, b, seed), v in bins.items():
        vals = []
        for q, x in zip([1, 2, 4, 8] * 2, zip(*v)):
            mu = math.fsum(x) / len(x)
            vals.append(math.sqrt(2 * b / (n * q)) * mu ** (1. / (2 * q)))
        print(g, d, n, b, seed, len(v), *("%.6f" % z for z in vals), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as td:
        out = Path(td) / "sample"
        run(["g++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(out)],
            input=source(), text=True, check=True)
        for v in sys.argv[1:] or ["0", "1", "2"]:
            for n in (6, 8):
                z = run([str(out), v, str(n), "72", "36", "928253"],
                        capture_output=True, text=True, check=True)
                show(z.stdout)
