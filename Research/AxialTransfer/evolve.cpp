// Independent time-domain check of the two input channels in axial.tex.
// M=1. The grid has no boundary in the numerical past of any sample.
// The fourth-order centered Taylor scheme uses step h in both x,t.
// Usage: c++ -std=c++17 -O3 -march=native evolve.cpp -o evolve && ./evolve 8 900
#include <cmath>
#include <iomanip>
#include <iostream>
#include <vector>
#include <cstdlib>
using std::vector;
using std::sin;
using std::cos;

static double radius(double x) {
    // x = 2(1+z+log z), r=2(1+z)
    double a=x/2-1;
    if (a < -37) return 2;
    double z=a<1?std::exp(a):a-std::log(a);
    for(int k=0;k<10;k++) z-=(z+std::log(z)-a)*z/(1+z);
    return 2*(1+z);
}

static double cutoff(double x) {
    if (x<=0) return 0;
    if (x>=1) return 1;
    return 1/(1+std::exp(1/x-1/(1-x)));
}

static void L(const vector<double> &in, const vector<double> &V,
              vector<double> &out, int mid, int w) {
    for(int i=mid-w;i<=mid+w;i++)
        out[i]= ((in[i+1]+in[i-1])*16-(in[i+2]+in[i-2])-30*in[i])/12
                - V[i]*in[i];
}

static vector<double> propagate(int m,int end,int channel) {
    const double h=1.0/m;
    const int obs=-44,steps=(end-obs)*m;
    const int mid=4*steps+9,N=2*mid+1;
    vector<double> prev(N),cur(N),V(N),z(N),w(N),vel(N),q(N),result(steps+1);
    for(int i=0;i<N;i++) {
        double x=obs+(i-mid)*h, r=radius(x), p=cutoff((r-12)/22);
        V[i]=h*h*(1-2/r)*(6-6/r)/(r*r);
        double a=std::log(r);
        if (channel==0) cur[i]=p*cos(2*a);
        if (channel==1) vel[i]=p*3.2*sin(2*a)/r;
        if (channel==2) vel[i]=p/r;
        if (channel==3) {
            cur[i]=p*(sin(1.3*a)+0.25*cos(std::sqrt(5.0)*a));
            vel[i]=p*(0.8*sin(0.7*a)-cos(std::sqrt(3.0)*a))/r;
        }
    }
    // cur(0), prev(-h) from Taylor derivatives of the Cauchy data.
    L(cur,V,z,mid,mid-2);
    L(z,V,w,mid,mid-4);
    L(vel,V,q,mid,mid-2);
    for(int i=4;i<N-4;i++)
        prev[i]=cur[i]+(z[i]+w[i]/12)*0.5-h*(vel[i]+q[i]/6);
    result[0]=cur[mid];
    for(int j=1;j<=steps;j++) {
        int width=(steps-j)*4;
        L(cur,V,z,mid,width+2);
        L(z,V,w,mid,width);
        for(int i=mid-width;i<=mid+width;i++)
            prev[i]=2*cur[i]-prev[i]+(z[i]+w[i]/12);
        prev.swap(cur);
        result[j]=cur[mid];
    }
    return result;
}

int main(int argc,char **argv) {
    int m=argc>1?std::atoi(argv[1]):8,end=argc>2?std::atoi(argv[2]):900;
    if(m<1 || m>64 || end<200 || end>4000) return 2;
    vector<vector<double>> hit;
    for(int c=0;c<4;c++) hit.push_back(propagate(m,end,c));
    std::cout<<std::setprecision(17);
    for(int j=0;j<int(hit[0].size());j++) {
        double v=-44+j/double(m);
        if(v<70) continue;
        std::cout<<v;
        for(int c=0;c<4;c++) std::cout<<" "<<hit[c][j];
        std::cout<<"\n";
    }
}
