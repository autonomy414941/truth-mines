#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using V=std::array<long long,6>;
using Mat=std::array<V,5>;
using Perm=std::array<int,4>;
using Mask=unsigned;
using Mat4=std::array<int,16>;
std::vector<Perm> ps;
std::vector<Mask> match;

long long solve(Mat a,int n,V& x){
 long long den=1;
 for(int k=0;k<n-1;k++){
  int i=k;
  while(i<n&&!a[i][k])++i;
  if(i==n)return 0;
  if(i!=k)std::swap(a[k],a[i]);
  auto p=a[k][k];
  for(int r=k+1;r<n;r++){
   for(int j=k+1;j<=n;j++){
    auto v=p*a[r][j]-a[r][k]*a[k][j];
    if(v%den)throw std::runtime_error("nonexact augmented elimination");
    a[r][j]=v/den;
   }
   a[r][k]=0;
  }
  den=p;
 }
 auto q=a[n-1][n-1];
 if(!q)return 0;
 for(int j=n-1;j>=0;j--){
  auto v=q*a[j][n];
  for(int k=j+1;k<n;k++)v-=a[j][k]*x[k];
  if(v%a[j][j])throw std::runtime_error("nonexact adjugate numerator");
  x[j]=v/a[j][j];
 }
 if(q<0){q=-q;for(auto& value:x)value=-value;}
 return q;
}

struct Union{
 std::array<int,8> p;
 Union(){std::iota(p.begin(),p.end(),0);}
 int root(int i){while(p[i]!=i)i=p[i];return i;}
 bool join(int i,int j){i=root(i);j=root(j);if(i==j)return false;p[i]=j;return true;}
};
struct Face{Mask mask;Mat4 a{};std::vector<Mat4> b;};
Face face(Mask s){
 Face f{};f.mask=s;
 std::vector<Mat4> p;
 for(auto m:match)if((m&s)==m){
  Mat4 z;for(int i=0;i<16;i++)z[i]=(m>>i)&1;p.push_back(z);
 }
 if(p.empty())throw std::runtime_error("empty support");
 f.a=p.back();
 // Independent affine basis from supported permutations, rather than
 // fundamental alternating cycles of a bipartite spanning forest.
 std::vector<std::array<long long,16>> basis;
 std::vector<int> at;
 for(const auto& r:p){
  Mat4 diff;
  std::array<long long,16> row;
  for(int i=0;i<16;i++)row[i]=diff[i]=r[i]-f.a[i];
  for(int j=0;j<int(basis.size());j++)if(row[at[j]]){
   auto a=row[at[j]],b=basis[j][at[j]];
   long long g=0;
   for(int k=0;k<16;k++){ row[k]=b*row[k]-a*basis[j][k];g=std::gcd(g,row[k]);}
   if(g>1)for(auto& x:row)x/=g;
  }
  int h=0;while(h<16&&!row[h])h++;
  if(h!=16){at.push_back(h);basis.push_back(row);f.b.push_back(diff);}
 }
 return f;
}

int loss(const Mat4& a,Mask s,Mask t,int q){
 int z=q*std::popcount(s);
 for(int i=0;i<4;i++)if((s>>i)&1)for(int j=0;j<4;j++)if((t>>j)&1)z-=a[4*i+j];
 return z;
}
bool feasible(const std::vector<Mat4>& a,int q){
 for(const auto& choices:std::vector<std::vector<Mask>>{{1,2,4,8},{3,5,6,9,10,12}})
  for(Mask u:choices){
   auto search=[&](auto self,int j,Mask v,int z)->bool{
    if(z>=q)return true;
    if(j==int(a.size()))return v!=u;
    for(Mask w:choices)if(!self(self,j+1,w,z+loss(a[j],v,w,q)))return false;
    return true;
   };
   if(!search(search,0,u,0))return false;
  }
 return true;
}

Mat4 reorder(const Mat4& a,const Perm& p,const Perm& q){
 Mat4 z;for(int i=0;i<4;i++)for(int j=0;j<4;j++)z[4*i+j]=a[4*p[i]+q[j]];return z;
}
Mat4 transpose(const Mat4& a){Mat4 z;for(int i=0;i<16;i++)z[i]=a[4*(i%4)+i/4];return z;}
std::vector<int> key(const std::vector<Mat4>& a,int d){
 std::vector<int> best;
 auto ring=a;
 for(int reverse=0;reverse<2;reverse++){
  for(int phase=0;phase<int(a.size());phase++){
   for(const auto& start:ps){
    std::vector<int> val{d};
    auto rec=[&](auto self,int j,const Perm& p)->void{
     if(j+1==int(ring.size())){
      auto z=reorder(ring[j],p,start);
      val.insert(val.end(),z.begin(),z.end());
      if(best.empty()||val<best)best=val;
      val.resize(val.size()-16);return;
     }
     Mat4 m; m.fill(10000);
     std::vector<Perm> choices;
     for(const auto& q:ps){
      auto z=reorder(ring[j],p,q);
      if(z<m){m=z;choices={q};}
      else if(z==m)choices.push_back(q);
     }
     val.insert(val.end(),m.begin(),m.end());
     if(best.empty()||!std::lexicographical_compare(best.begin(),best.begin()+val.size(),val.begin(),val.end()))
      for(const auto& q:choices)self(self,j+1,q);
     val.resize(val.size()-16);
    };
    rec(rec,0,start);
   }
   std::rotate(ring.begin(),ring.begin()+1,ring.end());
  }
  std::reverse(ring.begin(),ring.end());
  for(auto& m:ring)m=transpose(m);
 }
 return best;
}

int main(int argc,char** argv){
 if(argc<2)throw std::runtime_error("need number of seams");
 int n=std::stoi(argv[1]);
 if(n<3||n>5)throw std::runtime_error("unsupported number of seams");
 Perm p{0,1,2,3};do{ps.push_back(p);Mask s=0;for(int i=0;i<4;i++)s|=1u<<(4*i+p[i]);match.push_back(s);}while(std::next_permutation(p.begin(),p.end()));
 if(argc==3){
  int d;
  while(std::cin>>d){
   std::vector<Mat4> a(n);
   for(auto& m:a)for(auto& w:m)if(!(std::cin>>w))throw std::runtime_error("truncated key");
   auto v=key(a,d);
   for(int i=0;i<int(v.size());i++)std::cout<<(i?",":"")<<v[i];
   std::cout<<"\n";
  }
  return 0;
 }
 std::vector<Face> faces;
 for(Mask s=1;s<(1u<<16);s++){
  Mask w=0;for(auto m:match)if((m&s)==m)w|=m;
  if(w!=s)continue;
  auto f=face(s);
  if(f.b.size()>=1&&f.b.size()+n-1<=5)faces.push_back(std::move(f));
 }
 std::set<std::vector<int>> out;
 for(int D=n;D<=5;D++)for(int pair=0;pair<=1;pair++){
  int single=D-pair;if(single>4)continue;
  for(int singles0=0;singles0<=2;singles0++){
   const int singles1=single-singles0;
   if(pair){if(singles1<0||singles1>2)continue;}
   else if(singles0!=std::min(2,single))continue;
   std::vector<Mask> labels;
   for(int i=0;i<singles0;i++)labels.push_back(1<<i);
   for(int i=0;i<singles1;i++)labels.push_back(1<<(2+i));
   if(pair)labels.push_back(3);
   std::vector<const Face*> chosen;
   Mask required=0;
   for(int j=0;j<single;j++){auto i=std::countr_zero(labels[j]);required|=1u<<(5*i);}
   std::vector<const Face*> available;
   for(const auto& f:faces)if((f.mask&required)==required&&int(f.b.size())<=D-n+1)available.push_back(&f);
   int examined=0, full=0;
   auto go=[&](auto self,int sum)->void{
    int m=chosen.size();
    if(m==n){
     if(sum!=D)return;
     examined++;
     Mat W{};
     for(int k=0;k<D;k++){
      W[k][D]=1;
      int j=0;
      for(auto f:chosen){
       W[k][D]-=loss(f->a,labels[k],labels[k],1);
       for(auto& c:f->b)W[k][j++]=loss(c,labels[k],labels[k],0);
      }
     }
     V x{};auto q=solve(W,D,x);if(!q)return;
     std::vector<Mat4> a;int j=0;int g=q;
     for(auto f:chosen){
      Mat4 z;
      for(int k=0;k<16;k++){
       long long w=q*f->a[k];
       for(int h=0;h<int(f->b.size());h++)w+=x[j+h]*f->b[h][k];
       if(w<0||(w>0)!=bool((f->mask>>k)&1))return;
       z[k]=int(w);g=std::gcd(g,z[k]);
      }
      a.push_back(z);j+=f->b.size();
     }
     q/=g;for(auto& m:a)for(auto& v:m)v/=g;
     if(!feasible(a,int(q)))return;
     ++full;out.insert(key(a,int(q)));return;
    }
    for(auto f:available){
     const int d=f->b.size();
     if(sum+d+n-m-1>D||(!m&&(d>(D/n))))continue;
     if(m&&d<int(chosen[0]->b.size()))continue;
     // By cyclic rotation, start at a face of minimum dimension.
     chosen.push_back(f);self(self,sum+d);chosen.pop_back();
    }
   };
   go(go,0);
   (void)examined; (void)full;
  }
 }
 for(auto& v:out){
  for(int i=0;i<int(v.size());i++)std::cout<<(i?",":"")<<v[i];
  std::cout<<"\n";
 }
}
