#include <algorithm>
#include <array>
#include <functional>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Perm=std::array<int,3>;
using Row=std::array<int,6>;
using Matrix=std::array<Row,5>;
const Perm I{0,1,2};
Perm composition(const Perm& p,const Perm& q) {
    return {p[q[0]],p[q[1]],p[q[2]]};
}
Perm inverse(const Perm& p) {
    Perm q{};
    for(int i=0;i<3;i++) q[p[i]]=i;
    return q;
}
int det(Matrix a,int n) {
    int sign=1, former=1;
    for(int k=0;k<n-1;k++){
        int r=k;
        while(r<n&&!a[r][k]) ++r;
        if(r==n) return 0;
        if(r!=k){std::swap(a[r],a[k]);sign=-sign;}
        const int pivot=a[k][k];
        for(int i=k+1;i<n;i++) for(int j=k+1;j<n;j++){
            const int z=a[i][j]*pivot-a[i][k]*a[k][j];
            if(z%former) throw std::runtime_error("nonexact elimination");
            a[i][j]=z/former;
        }
        for(int i=k+1;i<n;i++) a[i][k]=0;
        former=pivot;
    }
    return sign*a[n-1][n-1];
}

std::set<std::vector<int>> interior(const std::vector<Perm>& t,const Perm& g) {
    int n=static_cast<int>(t.size()), lim=1;
    for(int i=0;i<n;i++) lim*=3;
    std::set<Row> constraints;
    for(int z=0;z<lim;z++){
        Row labels{},r{};
        for(int j=0,q=z;j<n;j++,q/=3) labels[j]=q%3;
        r[n]=1;
        bool supported=true;
        for(int j=0;j<n;j++){
            int u=labels[j],v=labels[(j+1)%n];
            int a=j==n-1?g[u]:u;
            int b=j==n-1?g[t[j][u]]:t[j][u];
            if(a==v&&b==v) continue;
            if(a==v) r[j]=1;
            else if(b==v){r[j]=-1;--r[n];}
            else {supported=false;break;}
        }
        if(supported) constraints.insert(r);
    }
    const std::vector<Row> rows(constraints.begin(),constraints.end());
    std::set<std::vector<int>> result;
    Matrix a{};
    std::function<void(int,int)> choose=[&](int k,int start){
        if(k<n){
            for(int i=start;i<=static_cast<int>(rows.size())-(n-k);i++){
                a[k]=rows[i];
                choose(k+1,i+1);
            }
            return;
        }
        int d=det(a,n);
        if(!d) return;
        std::vector<int> p(n);
        for(int i=0;i<n;i++){
            Matrix b=a;
            for(int j=0;j<n;j++) b[j][i]=a[j][n];
            p[i]=det(b,n);
        }
        if(d<0){d=-d;for(auto& v:p)v=-v;}
        for(const auto& v:p) if(v<=0||v>=d) return;
        for(const auto& r:rows){
            int s=0;
            for(int j=0;j<n;j++) s+=r[j]*p[j];
            if(s<d*r[n]) return;
        }
        for(auto& v:p){
            if(2*v!=d) throw std::runtime_error("unexpected noncentral vertex");
            v=1;
        }
        result.insert(p);
    };
    choose(0,0);
    return result;
}

using Key=std::vector<Perm>;
Key transform(const std::vector<Perm>& t,const Perm& g,int mask,const Perm& f0){
    Perm f=f0;
    Key key;
    for(int j=0;j<static_cast<int>(t.size());j++){
        const bool flip=(mask>>j)&1;
        Perm a=flip?t[j]:I,b=flip?I:t[j];
        if(j+1==static_cast<int>(t.size())){
            a=composition(g,a);
            b=composition(g,b);
        }
        const Perm next=composition(a,f);
        key.push_back(composition(inverse(next),composition(b,f)));
        f=next;
    }
    key.push_back(composition(inverse(f0),f));
    return key;
}

void replay_triangle(bool corrupt) {
    // Cyclic alternatives (01),(12),(02), identity first choices.
    const std::vector<Perm> t{{1,0,2},{0,2,1},{2,1,0}};
    std::array<const char*,3> laws{"000002111111211","010111010110110","010111101001101"};
    if(corrupt) laws[0]="000000000000000";
    std::vector<std::array<int,3>> e;
    for(int i=0;i<3;i++) for(int j=0;j<3;j++){
        e.push_back({3*i+j,3*((i+1)%3)+j,t[i][j]==j?2:1});
        if(t[i][j]!=j) e.push_back({3*i+j,3*((i+1)%3)+t[i][j],1});
    }
    std::vector<int> total(e.size());
    std::array<int,9> rails{};
    for(const auto* word:laws){
        std::array<int,9> d{},out{};
        std::array<std::set<int>,9> g{};
        for(int i=0;i<static_cast<int>(e.size());i++){
            const auto [u,v,w]=e[i];
            const int a=word[i]-'0';
            total[i]+=a;
            d[u]+=a;d[v]+=a;out[u]+=a;
            if(a){g[u].insert(v);g[v].insert(u);}
        }
        std::set<int> visit{0};
        for(int i=0;i<9;i++){
            auto next=visit;
            for(int v:visit) next.insert(g[v].begin(),g[v].end());
            visit.swap(next);
        }
        if(visit.size()!=9)throw std::runtime_error("disconnected triangle state");
        for(int v=0;v<9;v++){
            if(d[v]%2)throw std::runtime_error("odd degree");
            rails[v]+=2-out[v]%2;
        }
    }
    if(*std::max_element(rails.begin(),rails.end())>4)throw std::runtime_error("rail load");
    for(int i=0;i<static_cast<int>(e.size());i++)
        if(total[i]>2*e[i][2])throw std::runtime_error("crossing load");
}

int main(int argc,char**) try {
    const std::vector<Perm> cycling{{1,2,0},{2,0,1}}, overlapping{{1,0,2},{2,1,0},{0,2,1}};
    const std::vector<std::vector<int>> forms{{1,1,1},{1,1,1,0},{1,1,1,0,0},{1,1,0,1,0}};
    const std::vector<Perm> triangle{{1,0,2},{0,2,1},{2,1,0}};
    Key representative=triangle; representative.push_back(I);
    int cases=0,orbits=0,interiors=0;
    for(const auto& form:forms){
        std::set<Key> seen;
        std::vector<Perm> cur(form.size());
        std::function<void(int)> go=[&](int i){
            if(i<static_cast<int>(form.size())){
                for(const auto& p:form[i]?overlapping:cycling){cur[i]=p;go(i+1);}
                return;
            }
            Perm twist=I;
            do{
                ++cases;
                Key key=cur;key.push_back(twist);
                if(seen.count(key)) continue;
                ++orbits;
                std::set<Key> orbit;
                for(int mask=0;mask<(1<<cur.size());mask++){
                    Perm f=I;
                    do{orbit.insert(transform(cur,twist,mask,f));}
                    while(std::next_permutation(f.begin(),f.end()));
                }
                auto points=interior(cur,twist);
                if(!points.empty()){
                    ++interiors;
                    if(!orbit.count(representative)||points.size()!=1)
                        throw std::runtime_error("uncertified interior type");
                }
                seen.insert(orbit.begin(),orbit.end());
            }while(std::next_permutation(twist.begin(),twist.end()));
        };
        go(0);
    }
    if(cases!=1782||orbits!=32||interiors!=1)throw std::runtime_error("coverage count mismatch");
    replay_triangle(argc>1);
    std::cout<<"PASS 1782 configurations, 32 orbits, one certified interior type\n";
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
