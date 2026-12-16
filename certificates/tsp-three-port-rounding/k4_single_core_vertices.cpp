#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using I = long long;
constexpr int N=8;
using Row=std::array<I,N+1>;
const std::array<std::pair<int,int>,5> edges={{{0,2},{0,3},{1,2},{1,3},{2,3}}};
std::vector<Row> A;
std::set<Row> roots;
std::array<int,N-1> ids{};
int bases=0;
void check() {
    std::array<Row,N> M{};
    M[0].fill(1); M[0][N]=3;
    for(int i=1;i<N;i++) M[i]=A[ids[i-1]];
    I d=1;
    for(int i=0;i<N;i++) {
        int p=i;
        while(p<N&&M[p][i]==0) p++;
        if(p==N) return;
        std::swap(M[p],M[i]);
        for(int j=i+1;j<N;j++) {
            for(int k=i+1;k<=N;k++) {
                I a=M[i][i]*M[j][k]-M[j][i]*M[i][k];
                if(a%d) std::exit(3);
                M[j][k]=a/d;
            }
            M[j][i]=0;
        }
        d=M[i][i];
    }
    bases++;
    Row R{};
    R[N]=d;
    for(int i=N-1;i>=0;i--) {
        I v=d*M[i][N];
        for(int j=i+1;j<N;j++) v-=M[i][j]*R[j];
        if(v%M[i][i]) std::exit(4);
        R[i]=v/M[i][i];
    }
    if(d<0) for(auto &v:R) v=-v;
    d=R[N];
    for(const auto&r:A) {
        I v=0;
        for(int i=0;i<N;i++) v+=r[i]*R[i];
        if(v<r[N]*d) return;
    }
    I g=0;
    for(auto v:R) g=std::gcd(g,std::llabs(v));
    for(auto &v:R) v/=g;
    roots.insert(R);
}
void rec(int i,int j) {
    if(j==N-1) {check(); return;}
    for(int u=i;u+(N-1-j)<=int(A.size());u++) {
        ids[j]=u; rec(u+1,j+1);
    }
}
int main() {
    for(int i=0;i<N;i++) {
        Row r{}; r[i]=1; A.push_back(r);
    }
    for(int i=0;i<6;i++) {
        Row r{}; r[N]=-1;
        if(i<5) r[i]=-1;
        else for(int j=5;j<8;j++) r[j]=-1;
        A.push_back(r);
    }
    for(int s=0;s<4;s++) {
        Row r{}; r[N]=1;
        for(int i=0;i<5;i++) if(edges[i].first!=s&&edges[i].second!=s) r[i]=1;
        if(s>=2) for(int i=5;i<8;i++) r[i]=1;
        A.push_back(r);
    }
    for(int s=0;s<4;s++) {
        Row r{}; r[N]=1;
        for(int i=0;i<5;i++) if(edges[i].first==s||edges[i].second==s) r[i]=1;
        if(s<2) r[5+s]=1;
        A.push_back(r);
    }
    rec(0,0);
    std::cerr<<"nonsingular bases "<<bases<<" vertices "<<roots.size()<<"\n";
    for(auto r:roots) {
        for(auto v:r) std::cout<<v<<' ';
        std::cout<<'\n';
    }
}
