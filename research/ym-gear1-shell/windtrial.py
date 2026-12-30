"""Wilson checks of the polynomially normalized two-block electric trial.
Uses the deterministic sampler from perim.cpp and the same foils-first order.
"""

from subprocess import run
from pathlib import Path
from tempfile import TemporaryDirectory
from statistics import fmean
import sys


def source():
    s = Path(__file__).with_name("perim.cpp").read_text()
    i = s.index("  vector<Q> obs")
    j = s.index(" cout.flush();")
    return s[:i] + r"""
  const int m=n0/2;
  int r=1;while(4*r<=m)r*=2;
  auto lead=[&](int x,int step,int Y){
    Q P=(step==1 ? A[D*x] : ~A[D*next(x,0,-1)]);
    for(int a=1;a<r;a*=2) {
      int l=Y*a/r, h1=Y*(2*a)/r;
      Q Q0{};
      for(int t=a;t<2*a;t++) {
        int z=next(next(x,0,step*a),2,l);
        if(step==1){
          Q p=line(z,0,t-a);
          z=next(z,0,t-a);
          p=p*line(z,2,h1-l);
          z=next(z,2,h1-l);
          Q0=Q0+p*line(z,0,2*a-t);
        } else {
          z=next(z,0,-(t-a));
          Q p=~line(z,0,t-a);
          p=p*line(z,2,h1-l);
          z=next(next(z,2,h1-l),0,-(2*a-t));
          Q0=Q0+p*~line(z,0,2*a-t);
        }
      }
      P=P*(Q0*(1./a));
    }
    return P;
  };
  auto block=[&](int x){
    Q p{};
    for(int Y=0;Y<r;Y++){
      int t=next(next(x,0,r),2,Y);
      p=p+lead(x,1,Y)*line(t,0,m-2*r)*~lead(next(x,0,m),-1,Y);
    }
    p=p*(1./r);
    double u1=1-pow(p.norm(),2), a=1, c=1;
    for(int j=1;j<=5;j++){a*=u1*(2*j-1)/(2*j); c+=a;}
    return p*c;
  };
  double R[8]={};int count=0;
  for(int o=0;o<48;o++){
    int x=int(u()*V);
    Q av[2]{};
    for(int j=0;j<n0;j++){
      Q W[2],U[2];
      for(int t=0;t<2;t++) {
        int z=next(next(x,D-1,t),1,j);
        W[t]=scalar(block(z)*block(next(z,0,m)));
        U[t]=scalar(line(z,0,n0));
        av[t]=av[t]+W[t]*(1./n0);
      }
      R[0]+=pow(U[0].norm(),2); R[1]+=dist(U[0],U[1]);
      R[2]+=pow(W[0].norm(),2); R[3]+=dist(W[0],W[1]);
      count++;
    }
    R[4]+=pow(av[0].norm(),2)*n0;R[5]+=dist(av[0],av[1])*n0;
  }
  cout<<(su?"SU2":"U1")<<" "<<D<<" "<<n0<<" "<<b<<" "<<seed<<" "<<s;
  for(int j=0;j<6;j++)cout<<" "<<setprecision(15)<<R[j]/count;
  cout<<"\n";
 }
""" + s[j:]


def show(lines):
    rows = {}
    for line in lines.splitlines():
        t = line.split()
        if len(t) != 12:
            raise ValueError(t)
        rows.setdefault(tuple(t[:5]), []).append(list(map(float, t[6:])))
    for key, v in rows.items():
        q = list(map(fmean, zip(*v)))
        vals = q + [q[i + 1] / (2 * q[i]) for i in (0, 2, 4)]
        print(*key, len(v), *("%.7g" % z for z in vals), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as td:
        out = Path(td) / "trial"
        run(["g++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(out)],
            input=source(), text=True, check=True)
        for v in sys.argv[1:] or ["0", "1", "2"]:
            z = run([str(out), v, "8", "72", "36", "125832"],
                    capture_output=True, text=True, check=True)
            show(z.stdout)
