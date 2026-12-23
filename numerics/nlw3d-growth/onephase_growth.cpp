// w_xy=-w^7: growth of the locally averaged w_x^2 for one-phase data; step set by the largest amplitude, `ref` refines both grids
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using V=std::vector<double>;
static double p7(double z){double a=z*z*z;return a*a*z;}
int main(int c,char**v){double osc=atof(v[1]);int sh=atoi(v[2]);double R=atof(v[3]),ref=atof(v[4]);
 int nx=int(osc*50*ref);double h=1./nx;V a(nx+1),w(nx+1),n(nx+1),ph(nx+1),d(nx+1),e(nx+1);
 for(int i=0;i<=nx;i++){double x=i*h;a[i]=sh==0?1+(R-1)*exp(-pow((x-.35)/.12,2)):sh==1?1+(R-1)*exp(-pow((x-.65)/.12,2)):sh==2?pow(R,1-x):pow(R,x);}
 for(int i=1;i<=nx;i++)ph[i]=ph[i-1]+.5*h*(1/a[i]+1/a[i-1]);double K=2*M_PI*osc/ph[nx],q=0,ia=0,am=0;
 for(int i=0;i<=nx;i++){w[i]=a[i]*sin(K*ph[i]);q+=7*pow(w[i],6)/(nx+1);ia+=1/(a[i]*a[i])/(nx+1);am=std::max(am,a[i]);}
 double Y=1.2*K*K/q*ia,eta=7*pow(am,6)/(K/am);long ny=long(Y*eta*8*ref)+400;double hy=Y/ny;   // 8*ref steps per radian at the largest amplitude
 int W=std::max(3,int(2.*nx/osc));V ker(2*W+1);double ks=0;for(int i=0;i<=2*W;i++){ker[i]=pow(sin(M_PI*(i+.5)/(2*W+1)),2);ks+=ker[i];}
 auto top=[&]{for(int i=1;i<nx;i++)d[i]=pow((w[i+1]-w[i-1])/(2*h),2);double b=0;for(int i=W+1;i<nx-W;i+=std::max(1,W/12)){double s=0;for(int j=-W;j<=W;j++)s+=ker[j+W]*d[i+j];b=std::max(b,s/ks);}return b;};
 double m0=top(),best=1,res=0;long every=std::max(1L,ny/500);
 for(long j=0;j<ny;j++){n=w;double r=0;for(int it=0;it<8;it++){double s=0,f0=p7(.5*(w[0]+n[0]));r=0;for(int i=1;i<=nx;i++){double f1=p7(.5*(w[i]+n[i]));s+=.5*h*(f0+f1);f0=f1;double z=w[i]-hy*s;r=std::max(r,fabs(z-n[i]));n[i]=z;}if(r<1e-12)break;}
  res=std::max(res,r);w=n;if(!std::isfinite(w[nx])){printf("shape=%d ref=%.1f DIVERGED at row %ld\n",sh,ref,j);return 0;}if(j%every==0)best=std::max(best,top()/m0);}
 double ra=sh<2?1+(R-1):R;printf("osc=%.0f shape=%d ratio=%.1f ref=%.1f rows=%ld residual=%.0e: growth=%.4f bound=%.4f\n",osc,sh,R,ref,ny,res,best,pow(ra,.2582));}
