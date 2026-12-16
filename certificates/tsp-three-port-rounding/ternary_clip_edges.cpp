#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

constexpr std::int64_t P=1000003;
int rows[10][32];
std::int64_t mod(std::int64_t a){ a%=P;return a<0?a+P:a; }
bool adjacent(std::uint32_t S,unsigned B){
    const int n=std::popcount(S);
    if(n<2 || std::popcount(B)+2<n) return false;
    int cols[32],v=0;
    for(int i=0;i<32;i++) if((S>>i)&1u) cols[v++]=i;
    std::int64_t A[11][32];
    for(int j=0;j<n;j++) A[0][j]=1;
    int m=1;
    for(int i=0;i<10;i++) if((B>>i)&1u){
        for(int j=0;j<n;j++) A[m][j]=rows[i][cols[j]];
        m++;
    }
    int r=0;
    for(int j=0;j<n && r<m;j++){
        int k=r;while(k<m && A[k][j]==0) k++;
        if(k==m)continue;
        for(int p=j;p<n;p++)std::swap(A[k][p],A[r][p]);
        for(int t=r+1;t<m;t++) if(A[t][j]){
            auto a=A[r][j],b=A[t][j];
            for(int p=j;p<n;p++) A[t][p]=mod(a*A[t][p]-b*A[r][p]);
        }
        r++;
    }
    return r==n-1;
}
int main(){
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    int m;if(!(std::cin>>m)||m<0||m>10)return 1;
    for(int i=0;i<m;i++)for(int j=0;j<32;j++)if(!(std::cin>>rows[i][j]))return 2;
    std::size_t a,b;if(!(std::cin>>a>>b))return 3;
    struct V{std::uint32_t s;unsigned h;};
    std::vector<V>X(a),Y(b);
    for(auto&v:X)if(!(std::cin>>v.s>>v.h))return 4;
    for(auto&v:Y)if(!(std::cin>>v.s>>v.h))return 5;
    std::unordered_map<std::uint64_t,bool> cache;
    for(std::size_t i=0;i<a;i++)for(std::size_t j=0;j<b;j++){
        const auto s=X[i].s|Y[j].s,h=X[i].h&Y[j].h;
        if(std::popcount(h)+2<std::popcount(s)) continue;
        const std::uint64_t k=(std::uint64_t(h)<<32)|s;
        auto p=cache.find(k);bool e;
        if(p==cache.end()){
            e=adjacent(s,h);
            if(cache.size()<2000000)cache.emplace(k,e);
        }else e=p->second;
        if(e)std::cout<<i<<' '<<j<<'\n';
    }
}
