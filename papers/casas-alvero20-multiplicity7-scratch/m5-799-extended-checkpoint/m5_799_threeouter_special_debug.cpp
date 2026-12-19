#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mpoly.h>
#include <iostream>
#include <string>
using namespace std;
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <vector>
#include <flint/fq_nmod_mpoly.h>
#include <cassert>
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
F sub(const F&a,const F&b){F c=a;acc(c,b,-1);return c;}
#include <array>
#include <fstream>
vector<array<int,7>> tbl;
void point(int db,const nmod_poly_t mod,int fixed,int i,int j,const F&y,const F&v){
 F b,c,d,e,a(1);
 F* p[]={&b,&c,&d,&e};*p[fixed]=a;*p[i]=y;*p[j]=v;
 F q4;acc(q4,e,-2);F q3;acc(q3,fp(d,2),8);acc(q3,mul(d,e),3);
 F q2;acc(q2,fp(c,3),-5);acc(q2,mul(e,fp(c,2)),-4);acc(q2,mul(c,fp(d,2)),-4);acc(q2,mul(mul(c,d),e),8);
 F q1;acc(q1,fp(b,4),3);acc(q1,mul(e,fp(b,3)),7);F w=fp(d,2);acc(w,mul(d,e),-2);add(q1,mul(w,fp(b,2)));acc(q1,mul(q2,b),10);
 F K(12*16);acc(K,q1,7);acc(K,q2,16);acc(K,q3,5);acc(K,q4,6);
 if(!K.zero()){
 F q0(-16);for(auto &v:{q1,q2,q3,q4,K})acc(q0,v,-1);
 auto Q=[&](const F&x){F t=q0;add(t,mul(q1,x));add(t,mul(q2,fp(x,2)));add(t,mul(q3,fp(x,3)));add(t,mul(q4,fp(x,4)));acc(t,fp(x,5),16);add(t,mul(K,fp(x,12)));return t;};
 auto D=[&](const F&x){F t=q1;acc(t,mul(q2,x),2);acc(t,mul(q3,fp(x,2)),3);acc(t,mul(q4,fp(x,3)),4);acc(t,fp(x,4),80);acc(t,mul(K,fp(x,11)),12);return t;};
 assert(Q(y).zero()&&Q(v).zero());
 if((e.zero()&&q0.zero())||(!e.zero()&&D(e).zero()))cout<<"fundamental exception "<<i<<" "<<db<<endl;
 else{
  F z,o(1);vector<F> us={d};F u;acc(u,d,-1);acc(u,e,2);if(!(u==d)&&(u.zero()||Q(u).zero()))us.push_back(u);
  for(auto &u:us){cout<<"CASE "<<db<<" "<<q0.zero();for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
    for(auto &v:{b,c,d,e,u,K,q0})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(v.x,j);cout<<endl;}
 }
 }
}
void atlas(int db,const nmod_poly_t mod,int fixed,int i,int j,int mode){
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
 F s,z,o(1);fq_nmod_gen(s.x,Kbase);if(db==1)s=F(-long(nmod_poly_get_coeff_ui(mod,0)));
 if(!s.zero()){
 if(mode==1)point(db,mod,fixed,i,j,o,s);
 else if(mode==2)point(db,mod,fixed,i,j,s,o);
 else if(!(s==o)){
  fq_nmod_poly_t A,B,G;for(auto *W:{A,B,G})fq_nmod_poly_init(W,Kbase);
  vector<F> V[2]={vector<F>(16),vector<F>(16)};
  vector<F> pow(16);pow[0]=o;for(int i=1;i<16;i++)pow[i]=mul(pow[i-1],s);
  for(auto t:tbl)if(t[0]==fixed&&t[1]==i&&t[2]==j)acc(V[t[3]][t[4]],pow[t[5]],t[6]);
  for(int k=0;k<16;k++){fq_nmod_poly_set_coeff(A,k,V[0][k].x,Kbase);fq_nmod_poly_set_coeff(B,k,V[1][k].x,Kbase);}
  fq_nmod_poly_gcd(G,A,B,Kbase);
  fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F w;fq_nmod_poly_factor(W,w.x,G,Kbase);
  for(int k=0;k<W->num;k++)if(fq_nmod_poly_degree(W->poly+k,Kbase)==1){
    F v,g;fq_nmod_poly_get_coeff(g.x,W->poly+k,0,Kbase);acc(v,g,-1);
    if(!v.zero()&&!(v==o))point(db,mod,fixed,i,j,s,v);
  }else {
 int n=fq_nmod_poly_degree(W->poly+k,Kbase);cout<<"ZEXT "<<fixed<<" "<<i<<" "<<j<<" "<<db<<" "<<n;
 for(int t=0;t<=db;t++)cout<<" "<<nmod_poly_get_coeff_ui(mod,t);
 for(int t=0;t<=n;t++){F y;fq_nmod_poly_get_coeff(y.x,W->poly+k,t,Kbase);for(int r=0;r<db;r++)cout<<" "<<nmod_poly_get_coeff_ui(y.x,r);}
 cout<<endl;
}
  for(auto *W:{A,B,G})fq_nmod_poly_clear(W,Kbase);fq_nmod_poly_factor_clear(W,Kbase);
 }
 }
 }
 fq_nmod_ctx_clear(Kbase);
}
int main(){ifstream f("m5-799-threeouter-special-polys.in");array<int,7> t;while(f>>t[0]>>t[1]>>t[2]>>t[3]>>t[4]>>t[5]>>t[6])tbl.push_back(t);int g,i,j,m,k;while(cin>>g>>i>>j>>m>>k){nmod_poly_t P;nmod_poly_init(P,19);for(int z=0;z<=k;z++){int y;cin>>y;nmod_poly_set_coeff_ui(P,z,y);}atlas(k,P,g,i,j,m);nmod_poly_clear(P);}}
