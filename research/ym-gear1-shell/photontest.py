"""Weak 4D compact U(1) checks. The sampler is shared with Perimeter.md.
The sine of the signed plaquette angle is an Abelian observable only.
"""
from subprocess import run
from tempfile import TemporaryDirectory
from pathlib import Path
from statistics import fmean


def source():
    s = Path(__file__).with_name("perim.cpp").read_text()
    i = s.index("  vector<Q> obs")
    j = s.index(" cout.flush();")
    return s[:i] + r"""
  double w[4]={};int count=0;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
    Q hat[4]{};double dc=0;
    for(int x=0;x<V;x++){
      double f=rectangle(x,i,1,j,1).b*sqrt(b/V);
      dc+=f;
      for(int k=0;k<4;k++)
        hat[k]=hat[k]+phase(2*M_PI*(x/h[k]%n0)/n0)*f;
    }
    w[3]+=dc*dc;count++;
    for(int k=0;k<4;k++){
      double p2=pow(hat[k].norm(),2);
      if(k==i || k==j) {
        w[0]+=p2*.5;
        w[1]+=pow(hat[k].a,4)+pow(hat[k].b,4);
      } else w[2]+=p2*.5;
    }
  }
  cout<<n0<<" "<<b<<" "<<seed<<" "<<s;
  for(auto z:w)cout<<" "<<setprecision(15)<<z/count;
  cout<<"\n";
 }
""" + s[j:]


if __name__ == "__main__":
    with TemporaryDirectory() as td:
        f = Path(td)/"photon"
        run(["g++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(f)],
            input=source(), text=True, check=True)
        for n in (6, 8, 12):
            p = run([str(f), "0", str(n), "240", "60", "451953"],
                    text=True, capture_output=True, check=True)
            data = {}
            for row in p.stdout.splitlines():
                t = row.split()
                if len(t) != 8:
                    raise ValueError(t)
                data.setdefault(tuple(t[:3]), []).append(list(map(float, t[4:])))
            for key, v in data.items():
                a, q, r, s = map(fmean, zip(*v))
                print(*key, len(v), *("%.7g" % z for z in (a, q/a**2, r, s)), flush=True)
