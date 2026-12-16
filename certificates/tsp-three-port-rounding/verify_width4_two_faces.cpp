#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using V = std::array<long long,6>;
using Mat = std::array<V,6>;
using Perm = std::array<int,4>;
using Mask=unsigned;
std::vector<Perm> ps;
std::vector<Mask> match;

long long dot(V a,V b,int d){long long z=0;for(int i=0;i<d;i++)z+=a[i]*b[i];return z;}
V primitive(V a,int d){long long g=0;for(int i=0;i<d;i++)g=std::gcd(g,a[i]);if(!g)throw std::runtime_error("zero ray");for(int i=0;i<d;i++)a[i]/=g;return a;}
long long det(Mat a,int d){
 long long den=1,s=1;
 for(int i=0;i<d-1;i++){
  int j=i;while(j<d&&!a[j][i])++j;if(j==d)return 0;
  if(j!=i){std::swap(a[i],a[j]);s=-s;}
  auto p=a[i][i];
  for(int j=i+1;j<d;j++)for(int k=i+1;k<d;k++){
   auto w=p*a[j][k]-a[j][i]*a[i][k];
   if(w%den)throw std::runtime_error("nonexact determinant");
   a[j][k]=w/den;
  }
  for(int j=i+1;j<d;j++)a[j][i]=0;
  den=p;
 }
 return s*a[d-1][d-1];
}
std::vector<int> basis(const std::vector<V>& a,int d){
 std::vector<V> rows;std::vector<int> ids,first;
 for(int i=0;i<int(a.size())&&int(rows.size())<d;i++){
  V w=a[i];
  for(int j=0;j<int(rows.size());j++){
   auto p=first[j];
   if(w[p]){
    auto u=w[p],v=rows[j][p];
    for(int k=0;k<d;k++)w[k]=v*w[k]-u*rows[j][k];
    if(std::any_of(w.begin(),w.begin()+d,[](auto t){return t!=0;}))w=primitive(w,d);
   }
  }
  int j=0;while(j<d&&!w[j])++j;
  if(j<d){rows.push_back(w);ids.push_back(i);first.push_back(j);}
 }
 return ids;
}
std::vector<V> double_description(const std::vector<V>& cuts,int d){
 auto init=basis(cuts,d);
 if(int(init.size())!=d)throw std::runtime_error("rank");
 Mat a{};for(int i=0;i<d;i++)a[i]=cuts[init[i]];
 auto D=det(a,d);std::vector<V> rays,active;
 for(int j=0;j<d;j++){
  V z{};
  for(int k=0;k<d;k++){auto b=a;for(int h=0;h<d;h++)b[h][k]=-(h==j);z[k]=det(b,d)*(D<0?-1:1);}
  rays.push_back(primitive(z,d));active.push_back(cuts[init[j]]);
 }
 for(int k=0;k<int(cuts.size());k++){
  if(std::find(init.begin(),init.end(),k)!=init.end())continue;
  auto c=cuts[k];std::vector<long long> z;std::set<V> keep;
  for(auto v:rays){z.push_back(dot(v,c,d));if(z.back()<=0)keep.insert(v);}
  std::vector<std::vector<bool>> zero(active.size(),std::vector<bool>(rays.size()));
  for(int h=0;h<int(active.size());h++)for(int i=0;i<int(rays.size());i++)zero[h][i]=!dot(active[h],rays[i],d);
  for(int i=0;i<int(rays.size());i++)if(z[i]>0)
   for(int j=0;j<int(rays.size());j++)if(z[j]<0){
    int common=0;for(auto& row:zero)common+=row[i]&&row[j];if(common<d-2)continue;
    bool adjacent=true;
    for(int l=0;l<int(rays.size())&&adjacent;l++)if(l!=i&&l!=j){
     bool same=true;
     for(auto& row:zero)if(row[i]&&row[j]&&!row[l]){same=false;break;}
     if(same)adjacent=false;
    }
    if(adjacent){V v{};for(int h=0;h<d;h++)v[h]=z[i]*rays[j][h]-z[j]*rays[i][h];keep.insert(primitive(v,d));}
   }
  rays.assign(keep.begin(),keep.end());active.push_back(c);if(rays.empty())return rays;
 }
 return rays;
}
struct Union{
 std::array<int,8> p;
 Union(){std::iota(p.begin(),p.end(),0);}
 int root(int i){while(p[i]!=i)i=p[i];return i;}
 bool join(int i,int j){i=root(i);j=root(j);if(i==j)return false;p[i]=j;return true;}
};
int dim(Mask s){
 Union u;int d=0;for(int j=0;j<16;j++)if((s>>j)&1)d+=!u.join(j/4,4+j%4);return d;
}
Mask image(Mask s,const Perm& p,const Perm& q){
 Mask r=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++)if((s>>(4*p[i]+q[j]))&1)r|=1u<<(4*i+j);return r;
}
struct Aff{
 std::array<int,16> base{};
 std::vector<std::array<int,16>> directions;
};
Aff affine(Mask s){
 Aff a;
 for(auto m:match)if((m&s)==m){for(int i=0;i<16;i++)a.base[i]=(m>>i)&1;break;}
 Union u;std::vector<int> extra;std::array<std::vector<std::array<int,2>>,8> g;
 for(int i=0;i<16;i++)if((s>>i)&1){
  int l=i/4,r=4+i%4;
  if(u.join(l,r)){g[l].push_back({r,i});g[r].push_back({l,i});}
  else extra.push_back(i);
 }
 for(int e:extra){
  std::array<int,16> z{};
  auto walk=[&](auto self,int x,int y,int prev,int sgn)->bool{
   if(x==y)return true;
   for(auto [v,j]:g[x])if(v!=prev&&self(self,v,y,x,-sgn)){z[j]=sgn;return true;}
   return false;
  };
  if(!walk(walk,e/4,4+e%4,-1,-1))throw std::runtime_error("bad forest");
  z[e]=1;
  a.directions.push_back(z);
 }
 return a;
}
std::string key(std::array<long long,16> a,std::array<long long,16> b,long long q){
 auto g=q;for(auto v:a)g=std::gcd(g,v);for(auto v:b)g=std::gcd(g,v);
 std::string out;
 for(const auto& p:ps)for(const auto& r:ps)for(int sw=0;sw<2;sw++){
  std::string s=std::to_string(q/g);
  for(const auto& u:sw?std::array{b,a}:std::array{a,b})
   for(int i:p)for(int j:r)s+=","+std::to_string(u[4*i+j]/g);
  if(out.empty()||s<out)out=s;
 }
 return out;
}
int main(){
 Perm p{0,1,2,3};do{ps.push_back(p);Mask s=0;for(int i=0;i<4;i++)s|=1u<<(4*i+p[i]);match.push_back(s);}while(std::next_permutation(p.begin(),p.end()));
 std::array<std::vector<Mask>,6> masks;std::array<std::set<Mask>,6> reps;
 for(Mask s=1;s<(1u<<16);s++){
  Mask covered=0;for(auto m:match)if((m&s)==m)covered|=m;if(covered!=s)continue;
  int d=dim(s);if(d==0||d>5)continue;masks[d].push_back(s);
  if(d<=2){Mask r=s;for(auto& p:ps)for(auto& q:ps)r=std::min(r,image(s,p,q));reps[d].insert(r);}
 }
 int pair_count=0;std::set<std::string> keys;
 for(int d1=1;d1<=2;d1++)for(auto s:reps[d1]){
  std::vector<std::array<Perm,2>> stab;
  for(auto& p:ps)for(auto& q:ps)if(image(s,p,q)==s)stab.push_back({p,q});
  for(int d2=d1;d1+d2<=5;d2++)for(auto t:masks[d2]){
   if(dim(s&t))continue;
   bool minimal=true;for(auto& pq:stab)if(image(t,pq[0],pq[1])<t){minimal=false;break;}if(!minimal)continue;
   ++pair_count;
   auto p=affine(s),q=affine(t);int d=d1+d2+1;
   std::array<V,16> a{},b{},f{};
   std::set<V> rows;
   V homogen{};homogen[d-1]=-1;rows.insert(homogen);
   for(int i=0;i<16;i++){
    for(int j=0;j<d1;j++)a[i][j]=p.directions[j][i];
    for(int j=0;j<d2;j++)b[i][d1+j]=q.directions[j][i];
    a[i][d-1]=p.base[i];b[i][d-1]=q.base[i];
    V w=a[i],z=b[i];for(auto& v:w)v=-v;for(auto& v:z)v=-v;
    if((s>>i)&1)rows.insert(w);
    if((t>>i)&1)rows.insert(z);
    for(int j=0;j<d;j++)f[i][j]=a[i][j]+b[i][j];
    w=f[i];w[d-1]-=1;rows.insert(w);
   }
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=0;k<4;k++)for(int l=k+1;l<4;l++){
    V r{};for(int h=0;h<d;h++)r[h]=f[4*i+k][h]+f[4*i+l][h]+f[4*j+k][h]+f[4*j+l][h];
    r[d-1]-=3;rows.insert(r);
   }
   rows.erase(V{});
   for(auto x:double_description(std::vector<V>(rows.begin(),rows.end()),d)){
    if(x[d-1]<=0)throw std::runtime_error("unexpected horizon");
    std::array<long long,16> u{},v{};bool full=true;
    for(int i=0;i<16;i++){
     u[i]=dot(a[i],x,d);v[i]=dot(b[i],x,d);
     if(u[i]<0||v[i]<0)throw std::runtime_error("bad ray");
     if((u[i]>0)!=bool((s>>i)&1)||(v[i]>0)!=bool((t>>i)&1))full=false;
    }
    if(full)keys.insert(key(u,v,x[d-1]));
   }
  }
 }
 std::cerr<<pair_count<<" support pairs, "<<keys.size()<<" orbits\n";
 for(auto& s:keys)std::cout<<s<<"\n";
}
