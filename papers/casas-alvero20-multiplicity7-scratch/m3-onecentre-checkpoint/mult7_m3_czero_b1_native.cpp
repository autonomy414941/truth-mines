#include <flint/fq_nmod.h>
#include <flint/nmod_poly.h>
#include <array>
#include <vector>
#include <map>
#include <set>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <functional>
#include <cassert>
using namespace std;
fq_nmod_ctx_t Kbase;
int p(int x){x%=19;return x<0?x+19:x;}
struct F {
 fq_nmod_t x;
 F(){fq_nmod_init(x,Kbase);}
 explicit F(int n):F(){fq_nmod_set_ui(x,p(n),Kbase);}
 F(const F &y):F(){fq_nmod_set(x,y.x,Kbase);}
 F(F&&y):F(){fq_nmod_swap(x,y.x,Kbase);}
 ~F(){fq_nmod_clear(x,Kbase);}
 F& operator=(const F& a){if(this!=&a)fq_nmod_set(x,a.x,Kbase);return *this;}
 F& operator=(F&& a){if(this!=&a)fq_nmod_swap(x,a.x,Kbase);return *this;}
 bool zero()const{return fq_nmod_is_zero(x,Kbase);}
 bool operator==(const F& b)const{return fq_nmod_equal(x,b.x,Kbase);}
};
F mul(const F&a,const F&b){F r;if(!a.zero()&&!b.zero())fq_nmod_mul(r.x,a.x,b.x,Kbase);return r;}
F inv(const F&a){F r;fq_nmod_inv(r.x,a.x,Kbase);return r;}
F fp(const F&a,int k){F r;fq_nmod_pow_ui(r.x,a.x,k,Kbase);return r;}
void add(F&a,const F&b){if(!b.zero())fq_nmod_add(a.x,a.x,b.x,Kbase);}
void acc(F&a,const F&b,int n){if(p(n)&&!b.zero()){F t;fq_nmod_mul_ui(t.x,b.x,p(n),Kbase);add(a,t);}}
constexpr int MAX=8;int L,bin0[21][21],A0[21];using J=array<F,MAX+1>;
J one(){J t;t[0]=F(1);return t;}
J jm(const J&a,const J&b){
 J c;for(int i=0;i<=L;i++)if(!a[i].zero())for(int j=0;j<=L-i;j++)if(!b[j].zero()){F x=mul(a[i],b[j]);add(c[i+j],x);}return c;
}
void ja(J&a,const J&b,int c=1){if(p(c))for(int i=0;i<=L;i++)acc(a[i],b[i],c);}
struct Mask {int m,G,n;vector<int>ks,C,B;};
bool run(const Mask&W,const vector<int>&v,const vector<F>&root,int end,int&reject){
 int G=W.G,k0=p(13*G);array<int,21>I;I.fill(-2);for(int k=2;k<7;k++)I[k]=-1;
 vector<J> X;vector<int> ix;
 for(int i=0;i<W.n;i++){
  if(!v[i]){I[W.ks[i]]=-1;continue;}
  auto j=find(ix.begin(),ix.end(),v[i]);
  if(j==ix.end()){J t;t[0]=root[v[i]];X.push_back(t);ix.push_back(v[i]);I[W.ks[i]]=ix.size()-1;}
  else I[W.ks[i]]=j-ix.begin();
 }
 int n=X.size(),a=I[7],b=I[8],aux=-1;assert(a>=0&&b>=0);
 for(int j=0;j<n;j++)if(ix[j]==12)aux=j;
 vector<F> d(n),dinv(n);
 for(int i=0;i<n;i++){
  d[i]=F();acc(d[i],mul(X[i][0],X[i][0]),3*G);acc(d[i],F(1),12*G);F z=fp(X[i][0],11);acc(d[i],z,12*k0);if(i==aux||i==b){assert(d[i].zero());}else {assert(!d[i].zero());dinv[i]=inv(d[i]);}
 }
 int gi=1;while(p(gi*16*G)!=1)gi++;
 for(int h=0;h<=end;h++){
  L=h+1;
  array<J,21>B;vector<array<J,21>> Q(n);
  for(int i=0;i<n;i++){
   J y=one();for(int j=1;j<=L;j++)y[j]=X[i][j-1];
   Q[i][0]=one();for(int j=1;j<=18;j++)Q[i][j]=jm(Q[i][j-1],y);
  }
  for(int i=18;i>=2;i--){
   if(I[i]==-2)continue;
   int id=I[i];
   if(id==-1){B[i][0]=F(A0[i]);for(int j=i+1;j<=18;j++)ja(B[i],B[j],-bin0[j][i]);}
   else {ja(B[i],Q[id][20-i],A0[i]);for(int j=i+1;j<=18;j++)if(I[j]!=-2)ja(B[i],jm(B[j],Q[id][j-i]),-bin0[j][i]);}
  }
  F hh(h?0:1);for(int j=2;j<=18;j++)acc(hh,B[j][h],j-1);
  if(!hh.zero()){reject=h;return false;}
  if(h==0||h==end)continue;
  array<J,MAX+2>T;
  for(int i=0;i<=h+3;i++){
   int k=i+7;T[i][0]=F(bin0[20][k]/19);for(int j=k;j<=18;j++)ja(T[i],B[j],bin0[j][k]);
  }
  vector<F> E(n),del(n);
  F H,dd;
  L=h;
  array<J,14> Bp;Bp[0]=one();for(int i=1;i<=13;i++)Bp[i]=jm(Bp[i-1],X[b]);
  for(int j=0;j<n;j++){
   array<J,14> Y;Y[0]=one();for(int i=1;i<=13;i++)Y[i]=jm(Y[i-1],X[j]);

   acc(E[j],Y[12][h],k0);acc(E[j],Y[13][h-1],k0);
   for(int i=1;i<=h+3;i++)for(int l=0;l<=h-i+3;l++){
    F v=mul(T[i][l],Y[i][h-i+3-l]);add(E[j],v);
    if(j==a){F q=mul(T[i][l],Y[i-1][h-i+3-l]);acc(H,q,bin0[7+i][7]-1);}
   }
   if(j==a){acc(H,Y[11][h],-k0);acc(H,Y[12][h-1],-k0);}
   if(j==aux){
    array<J,14> D;for(int i=1;i<=13;i++)for(int q=0;q<i;q++)ja(D[i],jm(Y[q],Bp[i-1-q]),1);
    acc(dd,D[12][h],k0);acc(dd,D[13][h-1],k0);
    for(int i=1;i<=h+3;i++)for(int l=0;l<=h-i+3;l++)add(dd,mul(T[i][l],D[i][h-i+3-l]));
   }
  }
  F db;acc(db,H,-gi);
  F iv6=inv(F(6*G));
  for(int j=0;j<n;j++){
   if(j==b){X[j][h]=db;continue;}
   if(j==aux){F q=dd;acc(q,db,11*G);acc(X[j][h],mul(q,iv6),-1);continue;}
   F q=E[b];acc(q,E[j],-1);F r=X[j][0];acc(r,F(1),-1);acc(q,mul(r,db),-24*G);
   X[j][h]=mul(q,dinv[j]);
  }
 }
 reject=-1;return true;
}
int main(int argc,char**argv){
 ifstream fa(argv[1]),fb(argv[2]);int D;fa>>D;if(D!=4)return 2;
 nmod_poly_t M;nmod_poly_init(M,19);for(int i=0,v;i<=4;i++){fa>>v;nmod_poly_set_coeff_ui(M,i,v);}
 fq_nmod_ctx_init_modulus(Kbase,M,"v");
 vector<F> R;R.emplace_back(0);R.emplace_back(1);
 for(int i=0;i<11;i++){F x;for(int j=0,u;j<4;j++){fa>>u;nmod_poly_set_coeff_ui(x.x,j,u);}if(!(x==R[1]))R.push_back(x);}
 vector<int> phi;for(const F &x:R){F y=fp(x,19);auto it=find(R.begin(),R.end(),y);if(it==R.end())return 3;phi.push_back(it-R.begin());}
 R.push_back(R[1]);assert(R.size()==13);
 int nt;fb>>nt;map<int,Mask> table;
 while(nt--){Mask d;fb>>d.m>>d.G>>d.n;for(auto v:{&d.ks,&d.C,&d.B}){v->resize(d.n);for(int &i:*v)fb>>i;}table[d.m]=d;}
 for(int n=0;n<=20;n++){bin0[n][0]=bin0[n][n]=1;for(int k=1;k<n;k++)bin0[n][k]=bin0[n-1][k-1]+bin0[n-1][k];}
 for(int k=2;k<=18;k++)A0[k]=p(-bin0[20][k]/19);
 set<pair<int,vector<int>>> seen;map<int,int>C;
 int m,g,n,mode;while(cin>>m>>mode>>g>>n){
  vector<int> ks(n),v(n);for(int&i:ks)cin>>i;for(int&i:v)cin>>i;
  if(mode!=1||n!=table.at(m).n)return 4;
  auto u=v,z=v;do {for(int &i:u)i=phi[i];if(u<z)z=u;}while(u!=v);
  if(!seen.insert({m,z}).second)continue;
  function<void(int)> visit=[&](int i){
   if(i==n){
    int ans=0;
    if(run(table.at(m),z,R,7,ans)){
     cout<<m<<" "<<mode<<" "<<g<<" "<<n;for(int i:ks)cout<<" "<<i;for(int i:z)cout<<" "<<i;cout<<"\n";
    }else assert(ans>=2);
    C[ans]++;
    return;
   }
   visit(i+1);
   if(z[i]==1&&ks[i]!=8){z[i]=12;visit(i+1);z[i]=1;}
  };
  visit(0);
 }
 for(auto p:C)cerr<<p.first<<" "<<p.second<<endl;
 R.clear();fq_nmod_ctx_clear(Kbase);nmod_poly_clear(M);
}
