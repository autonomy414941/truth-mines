#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <numeric>
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
using namespace std;using V=vector<int>;using P=vector<V>;
void st(fq_nmod_t x,const V&a,const fq_nmod_ctx_t C){fq_nmod_zero(x,C);for(size_t j=0;j<a.size();j++)nmod_poly_set_coeff_ui(x,j,a[j]);}
V get(const fq_nmod_t x,int d){V a(d);for(int j=0;j<d;j++)a[j]=nmod_poly_get_coeff_ui(x,j);return a;}
void embed(fq_nmod_t x,const V&a,const fq_nmod_t b,const fq_nmod_ctx_t C){fq_nmod_t y;fq_nmod_init(y,C);fq_nmod_zero(x,C);for(int j=(int)a.size()-1;j>=0;j--){fq_nmod_mul(x,x,b,C);fq_nmod_set_ui(y,a[j],C);fq_nmod_add(x,x,y,C);}fq_nmod_clear(y,C);}
P getp(const fq_nmod_poly_t x,int d,const fq_nmod_ctx_t C){P a;fq_nmod_t y;fq_nmod_init(y,C);for(int j=0;j<=fq_nmod_poly_degree(x,C);j++){fq_nmod_poly_get_coeff(y,x,j,C);a.push_back(get(y,d));}fq_nmod_clear(y,C);return a;}
bool nz(const V&a){for(int v:a)if(v)return true;return false;}
int main(){int N;cin>>N;for(int ii=0;ii<N;ii++){int id,d,k;cin>>id>>d>>k;
 nmod_poly_t F;nmod_poly_init(F,19);V a(d+1);for(int j=0;j<=d;j++){cin>>a[j];nmod_poly_set_coeff_ui(F,j,a[j]);}
 array<P,4> PP;for(P &p:PP){int n;cin>>n;p.assign(n,V(d));for(V &v:p)for(int &x:v)cin>>x;}
 V e(d),c(d),g(d);for(V *v:{&e,&c,&g})for(int&x:*v)cin>>x;
 fq_nmod_ctx_t B;fq_nmod_ctx_init_modulus(B,F,"u");fq_nmod_poly_t R;fq_nmod_poly_init(R,B);fq_nmod_t x;fq_nmod_init(x,B);
 V one(d,0),zero(d,0);one[0]=1;P zero_factor={zero,one};
 array<vector<P>,4> W;
 for(int j=0;j<4;j++){
  if(j==3&&k){V g0=g;for(int&v:g0)v=(19-v)%19;W[j].push_back({g0,one});continue;}
  const P& p=PP[(j+1)%4];fq_nmod_poly_zero(R,B);
  for(size_t i=0;i<p.size();i++){st(x,p[i],B);fq_nmod_poly_set_coeff(R,i,x,B);}
  fq_nmod_poly_factor_t C;fq_nmod_poly_factor_init(C,B);fq_nmod_poly_factor(C,x,R,B);
  for(int h=0;h<C->num;h++){P p=getp(C->poly+h,d,B);if(p!=zero_factor)W[j].push_back(p);}
  fq_nmod_poly_factor_clear(C,B);
  if(j==3||(j==1&&!nz(PP[0][1]))||(j==2&&!nz(PP[0][3])))W[j].push_back(zero_factor);
 }
 fq_nmod_poly_clear(R,B);fq_nmod_clear(x,B);fq_nmod_ctx_clear(B);
 for(const auto &A:W[0])for(const auto &B:W[1])for(const auto &D:W[2])for(const auto &G:W[3]){
  int L=lcm(lcm(A.size()-1,B.size()-1),lcm(D.size()-1,G.size()-1))*d;
  if(L>50){cout<<"large "<<id<<" "<<L<<endl;continue;}
  fq_nmod_ctx_t C;nmod_poly_t R;nmod_poly_init(R,19);
  if(L==d)nmod_poly_set(R,F);
  else {
   bool success=false;
   for(int i=1;i<=1500;i++){
    nmod_poly_zero(R);nmod_poly_set_coeff_ui(R,L,1);int v=i;
    for(int j=0;j<L&&v;j++){nmod_poly_set_coeff_ui(R,j,v%19);v/=19;}
    if(nmod_poly_is_irreducible(R)){success=true;break;}
   }
   if(!success){cout<<"field-failed "<<id<<" "<<L<<endl;nmod_poly_clear(R);continue;}
  }
  fq_nmod_ctx_init_modulus(C,R,"v");fq_nmod_t u,x,v;for(auto p:{u,x,v})fq_nmod_init(p,C);
  fq_nmod_poly_t S;fq_nmod_poly_init(S,C);
  auto roots=[&](const P&p,int direct){
   fq_nmod_poly_zero(S,C);for(size_t j=0;j<p.size();j++){if(direct)fq_nmod_set_ui(x,p[j][0],C);else embed(x,p[j],u,C);fq_nmod_poly_set_coeff(S,j,x,C);}
   fq_nmod_poly_factor_t T;fq_nmod_poly_factor_init(T,C);fq_nmod_poly_factor(T,x,S,C);vector<V> X;
   for(int j=0;j<T->num;j++){if(fq_nmod_poly_degree(T->poly+j,C)!=1){cerr<<"not split "<<id<<" "<<L<<endl;continue;}fq_nmod_poly_get_coeff(x,T->poly+j,0,C);fq_nmod_neg(x,x,C);X.push_back(get(x,L));}
   fq_nmod_poly_factor_clear(T,C);return X;
  };
  if(L==d)fq_nmod_gen(u,C);
  else {P f;for(int j:a)f.push_back({j});auto U=roots(f,1);if(U.empty())return 2;st(u,U[0],C);}
  auto AA=roots(A,0),BB=roots(B,0),DD=roots(D,0),GG=roots(G,0);
  P qq;for(auto &v:PP[0]){embed(x,v,u,C);qq.push_back(get(x,L));}
  embed(x,e,u,C);V E=get(x,L);embed(x,c,u,C);V C0=get(x,L);V O(L);O[0]=1;
  for(auto &a0:AA)for(auto &b0:BB)for(auto &d0:DD)for(auto &g0:GG){
    cout<<id<<" "<<L;for(int i=0;i<=L;i++)cout<<" "<<nmod_poly_get_coeff_ui(R,i);
    for(const V *v:{&a0,&b0,&C0,&d0,&E,&O,&g0})for(int z:*v)cout<<" "<<z;
    for(auto& v:qq)for(int z:v)cout<<" "<<z;
    cout<<endl;
  }
  fq_nmod_poly_clear(S,C);for(auto p:{u,x,v})fq_nmod_clear(p,C);fq_nmod_ctx_clear(C);nmod_poly_clear(R);
 }
 nmod_poly_clear(F);
 }}

