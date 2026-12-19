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
 int G=W.G;array<int,21>I;I.fill(-2);for(int k=2;k<7;k++)I[k]=-1;
 vector<J> X;vector<int> ix;
 for(int i=0;i<W.n;i++){
  if(!v[i]){I[W.ks[i]]=-1;continue;}
  auto j=find(ix.begin(),ix.end(),v[i]);
  if(j==ix.end()){J t;t[0]=root[v[i]];X.push_back(t);ix.push_back(v[i]);I[W.ks[i]]=ix.size()-1;}
  else I[W.ks[i]]=j-ix.begin();
 }
 int n=X.size(),a=I[7],b=I[8],c=I[9];F a0=X[a][0],b0=X[b][0],c0=X[c][0];
 F q1,q2,k0(5*G),rb,rc;acc(q1,mul(b0,c0),14*G);acc(q1,mul(b0,b0),12*G);acc(q2,c0,-10*G);acc(k0,q1,7);acc(k0,q2,16);acc(rb,c0,14*G);acc(rb,b0,24*G);acc(rc,b0,14*G);
 vector<F>d(n),dinv(n);
 for(int j=0;j<n;j++){F x=X[j][0];d[j]=q1;acc(d[j],mul(q2,x),2);acc(d[j],mul(x,x),3*G);acc(d[j],mul(k0,fp(x,11)),12);dinv[j]=inv(d[j]);}
 vector<int> id={a};if(b!=a)id.push_back(b);if(c!=a&&c!=b)id.push_back(c);int hdim=id.size();
 vector<int> row={0};if(b!=a)row.push_back(1);if(c!=a&&c!=b)row.push_back(2);
 array<int,3> ix2={0,(int)(find(id.begin(),id.end(),b)-id.begin()),(int)(find(id.begin(),id.end(),c)-id.begin())};
 array<array<F,3>,3> J0;
 J0[0][0]=F(10*G);acc(J0[0][0],q2,16);acc(J0[0][0],k0,-11);acc(J0[0][1],rb,7);acc(J0[0][2],rc,7);acc(J0[0][2],F(1),-160*G);
 for(int j=1;j<=2;j++){
  int h=j==1?b:c;F x=X[h][0],r=x,r2=mul(x,x);acc(r,F(1),-1);acc(r2,F(1),-1);
  acc(J0[j][0],d[a],-1);J0[j][1]=mul(rb,r);J0[j][2]=mul(rc,r);acc(J0[j][2],r2,-10*G);add(J0[j][j],d[h]);
 }
 vector<vector<F>> Jinv(hdim,vector<F>(2*hdim));
 for(int j=0;j<hdim;j++){Jinv[j][hdim+j]=F(1);for(int k=0;k<3;k++)add(Jinv[j][ix2[k]],J0[row[j]][k]);}
 for(int j=0;j<hdim;j++){
  int k=j;while(k<hdim&&Jinv[k][j].zero())k++;assert(k<hdim);swap(Jinv[j],Jinv[k]);
  F u=inv(Jinv[j][j]);for(auto &x:Jinv[j])x=mul(u,x);
  for(int i=0;i<hdim;i++)if(i!=j){F f=Jinv[i][j];for(int q=0;q<2*hdim;q++)acc(Jinv[i][q],mul(f,Jinv[j][q]),-1);}
 }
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
  F H;
  L=h;
  for(int j=0;j<n;j++){
   array<J,14> Y;Y[0]=one();for(int i=1;i<=13;i++)Y[i]=jm(Y[i-1],X[j]);

   add(E[j],mul(Y[12][h],k0));add(E[j],mul(Y[13][h-1],k0));
   for(int i=1;i<=h+3;i++)for(int l=0;l<=h-i+3;l++){
    F v=mul(T[i][l],Y[i][h-i+3-l]);add(E[j],v);
    if(j==a){F q=mul(T[i][l],Y[i-1][h-i+3-l]);acc(H,q,bin0[7+i][7]-1);}
   }
   if(j==a){acc(H,mul(Y[11][h],k0),-1);acc(H,mul(Y[12][h-1],k0),-1);}
  }
  array<F,3> B0;B0[0]=H;B0[1]=E[b];acc(B0[1],E[a],-1);B0[2]=E[c];acc(B0[2],E[a],-1);
  vector<F> p(hdim);for(int j=0;j<hdim;j++)for(int k=0;k<hdim;k++)acc(p[j],mul(Jinv[j][hdim+k],B0[row[k]]),-1);
  F da=p[ix2[0]],db=p[ix2[1]],dc=p[ix2[2]],q1d=mul(rb,db);add(q1d,mul(rc,dc));
  for(int j=0;j<n;j++){
   F x=X[j][0],r=x,r2=mul(x,x);acc(r,F(1),-1);acc(r2,F(1),-1);
   F q=E[a];acc(q,E[j],-1);add(q,mul(d[a],da));acc(q,mul(q1d,r),-1);acc(q,mul(dc,r2),10*G);
   del[j]=mul(q,dinv[j]);
  }
  assert(del[a]==da&&del[b]==db&&del[c]==dc);
  for(int j=0;j<n;j++)X[j][h]=move(del[j]);
 }
 reject=-1;return true;
}
int main(int argc,char**argv){
 ifstream fa(argv[1]),fb(argv[2]);int D,bi,ci;fa>>D>>bi>>ci;
 nmod_poly_t M;nmod_poly_init(M,19);for(int i=0,v;i<=D;i++){fa>>v;nmod_poly_set_coeff_ui(M,i,v);}
 fq_nmod_ctx_init_modulus(Kbase,M,"v");
 vector<F> R;
 for(int i=0;i<13;i++){F x;for(int j=0,u;j<D;j++){fa>>u;nmod_poly_set_coeff_ui(x.x,j,u);}R.push_back(x);}
 int nt;fb>>nt;map<int,Mask> table;
 while(nt--){Mask d;fb>>d.m>>d.G>>d.n;for(auto v:{&d.ks,&d.C,&d.B}){v->resize(d.n);for(int &i:*v)fb>>i;}table[d.m]=d;}
 for(int n=0;n<=20;n++){bin0[n][0]=bin0[n][n]=1;for(int k=1;k<n;k++)bin0[n][k]=bin0[n-1][k-1]+bin0[n-1][k];}
 for(int k=2;k<=18;k++)A0[k]=p(-bin0[20][k]/19);
 set<pair<int,vector<int>>> seen;map<int,int>C;
 int m,n;while(cin>>m>>n){
  vector<int> v(n);for(int &j:v)cin>>j;
  if(!seen.insert({m,v}).second)continue;
  int ans=0;if(run(table.at(m),v,R,6,ans)){cout<<m<<" "<<n;for(int j:v)cout<<" "<<j;cout<<"\n";}C[ans]++;
 }
 for(auto p:C)cerr<<p.first<<" "<<p.second<<endl;
 R.clear();fq_nmod_ctx_clear(Kbase);nmod_poly_clear(M);
}
