#include <flint/fq_nmod.h>
#include <flint/nmod_poly.h>
#include <array>
#include <vector>
#include <map>
#include <fstream>
#include <iostream>
using namespace std;
using V=vector<int>;using V2=array<unsigned char,40>;
using Options=array<array<V2,13>,13>;
using Opt1=array<V2,13>;
int mod(int n){n%=19;return n<0?n+19:n;}
int inv(int a){for(int i=1;i<19;i++)if(mod(i*a)==1)return i;return 0;}
struct Data{int mask,G,n,g2;vector<int>alpha,beta,q1;vector<V>H,Q;};
int main(int argc,char**argv){
 ifstream fin(argv[1]),f(argv[2]);int d;fin>>d;if(d!=20)return 2;nmod_poly_t F;nmod_poly_init(F,19);for(int i=0,v;i<=20;i++){fin>>v;nmod_poly_set_coeff_ui(F,i,v);}
 fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,F,"u");
 auto FQ=[&](){auto x=new fq_nmod_struct;fq_nmod_init(x,C);return x;};
 using S=fq_nmod_struct*;
 auto field=[&](int x){auto y=FQ();fq_nmod_set_ui(y,mod(x),C);return y;};
 vector<S> R={field(0),field(1)};
 for(int i=0;i<12;i++){
  auto v=FQ();for(int j=0,k;j<20;j++){fin>>k;nmod_poly_set_coeff_ui(v,j,k);}
  if(fq_nmod_is_one(v,C)){fq_nmod_clear(v,C);delete v;}else R.push_back(v);
 }
 if(R.size()!=13)return 3;
 map<int,Data>P;int m;
 while(f>>m){
  Data W;W.mask=m;f>>W.G>>W.n;
  for(auto v:{&W.alpha,&W.beta,&W.q1}){v->resize(W.n);for(int &x:*v)f>>x;}
  f>>W.g2;
  for(auto v:{&W.H,&W.Q}){v->assign(W.n,V(W.n));for(auto &r:*v)for(int &x:r)f>>x;}
  P[m]=W;
 }
 auto x=FQ(),y=FQ(),z=FQ(),w=FQ(),u=FQ(),v=FQ();
 vector<S> gamma(13),eta(13),delta(13);for(int i=0;i<13;i++){gamma[i]=FQ();eta[i]=FQ();delta[i]=FQ();}
 vector<vector<S>> prod(13,vector<S>(13));for(int i=0;i<13;i++)for(int j=0;j<13;j++){prod[i][j]=FQ();fq_nmod_mul(prod[i][j],R[i],R[j],C);}
 auto accum=[&](S t,const S a,int k){if(k){fq_nmod_mul_ui(v,a,mod(k),C);fq_nmod_add(t,t,v,C);}};
 long long total=0,keep=0;int last=-1,n;
 vector<Options> pair;vector<Opt1> diag;
 V2 constant{};
 while(cin>>m){
  int mode,G;cin>>mode>>G>>n;V K(n),U(n);for(int &k:K)cin>>k;for(int&i:U)cin>>i;
  if(mode!=1)return 4;
  const auto& W0=P.at(m);
  if(m!=last){
   if(last>=0)cerr<<last<<" "<<total<<" "<<keep<<endl;
   last=m;int g=mod(W0.g2*inv(G)),l=7,Da=9;
   // H7 quotient gives delta_a = 7 L1 + 16 g - l after fixing a=1
   // (derivative -11*l=-1). E at a then fixes beta·delta.
   for(int j=1;j<13;j++){
    auto r=R[j];
    fq_nmod_pow_ui(x,r,11,C);fq_nmod_mul_ui(x,x,mod(12*l),C);accum(x,R[1],1);fq_nmod_inv(delta[j],x,C);
    fq_nmod_set_ui(gamma[j],mod(7*Da+1),C);accum(gamma[j],r,-1);
    fq_nmod_mul(gamma[j],gamma[j],delta[j],C);
    fq_nmod_set_ui(eta[j],mod(Da*(16*g-l)+g+l),C);
    accum(eta[j],prod[j][j],-g);fq_nmod_pow_ui(x,r,13,C);accum(eta[j],x,-l);
    fq_nmod_mul(eta[j],eta[j],delta[j],C);
   }
   pair.assign(n*n,Options{});diag.assign(n,Opt1{});
   constant.fill(0);constant[20]=mod(Da*(16*g-l)+g+l);
   for(int i=0;i<n;i++)for(int j=i;j<n;j++)for(int a=0;a<13;a++)for(int b=0;b<13;b++){
    if(i==j&&a!=b)continue;
    int Li=mod(W0.q1[i]*inv(G)),Lj=mod(W0.q1[j]*inv(G)),Bi=mod(W0.beta[i]*inv(G)),Bj=mod(W0.beta[j]*inv(G));
    fq_nmod_zero(x,C);fq_nmod_zero(y,C);
    fq_nmod_mul(z,gamma[a],R[b],C);
    accum(x,z,W0.alpha[i]*Lj);accum(y,z,Bi*Lj);
    if(i!=j){fq_nmod_mul(z,gamma[b],R[a],C);accum(x,z,W0.alpha[j]*Li);accum(y,z,Bj*Li);}
    else {accum(x,eta[a],W0.alpha[i]);accum(y,eta[a],Bi);accum(y,R[a],(7*Da+1)*Li);}
    accum(x,prod[a][b],W0.H[i][j]);
    accum(y,prod[a][b],W0.Q[i][j]*inv(G));
    V2 &out=i==j?diag[i][a]:pair[i*n+j][a][b];
    for(int q=0;q<20;q++){out[q]=nmod_poly_get_coeff_ui(x,q);out[q+20]=nmod_poly_get_coeff_ui(y,q);}
   }
  }
  const V2* L[64];int z0=0;
  for(int i=0;i<n;i++){L[z0++]=&diag[i][U[i]];for(int j=i+1;j<n;j++)L[z0++]=&pair[i*n+j][U[i]][U[j]];}
  total++;bool ok=true;
  for(int h=0;h<40;h++){int x=constant[h];for(int i=0;i<z0;i++)x+=(*L[i])[h];if(x%19){ok=false;break;}}
  if(ok){keep++;cout<<m<<" 1 "<<G<<" "<<n;for(int x:K)cout<<" "<<x;for(int x:U)cout<<" "<<x;cout<<"\n";}
 }
 cerr<<last<<" "<<total<<" "<<keep<<endl;
}

