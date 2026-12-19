#include <flint/fq_nmod.h>
#include <flint/nmod_poly.h>
#include <array>
#include <vector>
#include <map>
#include <set>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <functional>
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
constexpr int MAX=13;int L,bin0[21][21],A0[21];using J=array<F,MAX+1>;
J one(){J t;t[0]=F(1);return t;}
J jm(const J&a,const J&b){
 J c;for(int i=0;i<=L;i++)if(!a[i].zero())for(int j=0;j<=L-i;j++)if(!b[j].zero()){F x=mul(a[i],b[j]);add(c[i+j],x);}return c;
}
void ja(J&a,const J&b,int c=1){if(p(c))for(int i=0;i<=L;i++)acc(a[i],b[i],c);}
struct Mask {int m,G,n;vector<int>ks,C,B;};
F* Iptr=nullptr;
bool isdouble(const F&x){return x==F(2)||x==F(3)||x==F(14);}
F sqrt19(const F&x){F z=fp(x,5);if(mul(z,z)==x)return z;F y;acc(y,x,-1);z=mul(fp(y,5),*Iptr);assert(mul(z,z)==x);return z;}
bool run(const Mask&W,const vector<int>&v,const vector<F>&root,int end,int&reject){
 int G=W.G,k0=p(5*G);vector<int>ka(21,-1);for(int i=0;i<W.n;i++)ka[W.ks[i]]=i;
 int ak=ka[7];assert(ak>=0&&v[ak]==1);
 vector<int> c0(21);
 for(int i=18;i>=2;i--)if(i<7||ka[i]>=0){c0[i]=A0[i];for(int j=i+1;j<=18;j++)c0[i]-=bin0[j][i]*c0[j];c0[i]=p(c0[i]);}
 int g4=bin0[20][11]/19;for(int j=11;j<=18;j++)g4+=bin0[j][11]*c0[j];g4=p(g4);
 vector<F> z0(W.n);vector<bool> dbl(W.n),has(W.n);
 for(int i=0;i<W.n;i++)if((has[i]=v[i]>0)){
  F r=root[v[i]];
  if((dbl[i]=isdouble(r))){
   F s(2*(G+g4));acc(s,r,17*G+8*g4);if(s.zero()){reject=-4;return true;}
   F a2;acc(a2,fp(r,10),66*k0);acc(a2,r,3*G);
   F ns;acc(ns,mul(s,inv(a2)),-1);z0[i]=sqrt19(ns);
  }
 }
 vector<int> sign(W.n);bool first=false;int deepest=0;
 function<bool(int,F)> go=[&](int j,F score){
  if(j<W.n){
   if(!dbl[j])return go(j+1,score);
   sign[j]=1;F x=score;acc(x,z0[j],W.C[j]);if(go(j+1,x))return true;
   if(first){sign[j]=-1;F y=score;acc(y,z0[j],-W.C[j]);if(go(j+1,y))return true;}return false;
  }
  if(!score.zero())return false;
  vector<J>X;vector<int> ix;
  vector<pair<int,int>> labels;array<int,21>I;I.fill(-2);for(int k=2;k<7;k++)I[k]=-1;
  for(int i=0;i<W.n;i++){
   if(!has[i]){I[W.ks[i]]=-1;continue;}
   pair<int,int> v0={v[i],sign[i]};auto q=find(labels.begin(),labels.end(),v0);
   if(q==labels.end()){J t;t[0]=root[v[i]];acc(t[1],z0[i],sign[i]);X.push_back(t);labels.push_back(v0);I[W.ks[i]]=labels.size()-1;}
   else I[W.ks[i]]=q-labels.begin();
  }
  int n=X.size(),a=I[7];vector<F> dinv(n);
  for(int j=0;j<n;j++){
   F r=X[j][0],da;
   if(labels[j].second){F a2;acc(a2,fp(r,10),66*k0);acc(a2,r,3*G);acc(da,mul(a2,X[j][1]),2);}
   else{acc(da,fp(r,11),12*k0);acc(da,fp(r,2),3*G);}
   dinv[j]=inv(da);
  }
  F hi=inv(F(12*G));
  for(int h=2;h<=end;h++){
   L=h;
   array<J,21>B;vector<array<J,21>> Q(n);
   for(int i=0;i<n;i++){
    J y=one();for(int j=2;j<=L;j++)y[j]=X[i][j-2];
    Q[i][0]=one();for(int j=1;j<=18;j++)Q[i][j]=jm(Q[i][j-1],y);
   }
   for(int i=18;i>=2;i--){
    if(I[i]==-2)continue;
    int id=I[i];
    if(id==-1){B[i][0]=F(A0[i]);for(int j=i+1;j<=18;j++)ja(B[i],B[j],-bin0[j][i]);}
    else{ja(B[i],Q[id][20-i],A0[i]);for(int j=i+1;j<=18;j++)if(I[j]!=-2)ja(B[i],jm(B[j],Q[id][j-i]),-bin0[j][i]);}
   }
   array<J,MAX+2>T;
   for(int i=3;i<=3+h/2;i++){int k=7+i;T[i][0]=F(bin0[20][k]/19);for(int j=k;j<=18;j++)ja(T[i],B[j],bin0[j][k]);}
   vector<F>E(n);F H;
   for(int j=0;j<n;j++){
    array<J,14> Y;Y[0]=one();for(int i=1;i<=13;i++)Y[i]=jm(Y[i-1],X[j]);
    acc(E[j],Y[12][h],k0);acc(E[j],Y[13][h-2],k0);
    for(int i=3;i<=3+h/2;i++)for(int l=0;l<=h-2*(i-3);l++){
     F v=mul(T[i][l],Y[i][h-2*(i-3)-l]);add(E[j],v);
     if(j==a){F q=mul(T[i][l],Y[i-1][h-2*(i-3)-l]);acc(H,q,bin0[7+i][7]-1);}
    }
    if(j==a){acc(H,Y[11][h],-k0);acc(H,Y[12][h-2],-k0);}
   }
   F da=mul(H,hi);F b;acc(b,E[a],-1);acc(b,da,6*G);
   for(int j=0;j<n;j++){
    F q=E[j];add(q,b);
    if(labels[j].second&&h==2){assert(q.zero());continue;}
    int k=labels[j].second?h-1:h;
    acc(X[j][k],mul(q,dinv[j]),-1);
   }
   F sum;for(int j=2;j<=18;j++)acc(sum,B[j][h],j-1);
   for(int i=0;i<W.n;i++)if(has[i]&&h>=3){int j=I[W.ks[i]];acc(sum,X[j][h-1],0);}
   // B[h] depends only on X through index h-2, so check at the next pass.
   if(!sum.zero()){deepest=max(deepest,h);return false;}
  }
  return true;
 };
 // Fix one common sign by conjugation u -> -u. The first selected repeated mark has plus sign.
 int idx=0;while(idx<W.n&&!dbl[idx])idx++;
 if(idx==W.n){reject=-5;return true;}
 sign[idx]=1;first=true;F score;acc(score,z0[idx],W.C[idx]);
 bool ok=go(idx+1,score);reject=ok?-3:deepest;return ok;
}
int main(int argc,char**argv){
 ifstream fa(argv[1]),fb(argv[2]);int D=6;
 nmod_poly_t M;nmod_poly_init(M,19);for(int i=0,v;i<=6;i++){fa>>v;nmod_poly_set_coeff_ui(M,i,v);}
 fq_nmod_ctx_init_modulus(Kbase,M,"v");
 F a0,a1,q; fq_nmod_gen(q.x,Kbase);F u=mul(q,q);acc(u,F(1),1);F v;acc(v,q,2);int coeff[4];for(int &r:coeff)fa>>r;
 for(int i=3;i>=0;i--){F na=mul(a0,v);add(na,a1);F nb(coeff[i]);acc(nb,mul(a0,u),-1);a0=na;a1=nb;}
 assert(!a0.zero());F alpha;acc(alpha,mul(a1,inv(a0)),-1);F Iunit=q;acc(Iunit,alpha,-1);assert(mul(Iunit,Iunit)==F(18));Iptr=&Iunit;
 vector<F> R;R.emplace_back(0);R.emplace_back(1);
 for(int i=0;i<9;i++){int a,b,c;fa>>a>>b>>c;F x(a);acc(x,alpha,b);acc(x,mul(alpha,alpha),c);if(!(x==R[1]))R.push_back(x);}
 vector<int> phi;for(const F &x:R){F y=fp(x,19);auto it=find(R.begin(),R.end(),y);if(it==R.end())return 3;phi.push_back(it-R.begin());}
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
  int ans=0;
  if(run(table.at(m),z,R,11,ans)){
   cout<<m<<" "<<mode<<" "<<g<<" "<<n;for(int i:ks)cout<<" "<<i;for(int i:z)cout<<" "<<i;cout<<"\n";
  }
  C[ans]++;
 }
 for(auto p:C)cerr<<p.first<<" "<<p.second<<endl;
 R.clear();nmod_poly_clear(M);
}
