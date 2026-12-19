#include <flint/nmod_poly.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <iostream>
using namespace std;
void res(fq_nmod_t a,const fq_nmod_poly_t PP,const fq_nmod_poly_t QQ,fq_nmod_ctx_t C){
 fq_nmod_poly_t P,Q,R;for(auto p:{P,Q,R})fq_nmod_poly_init(p,C);
 fq_nmod_poly_set(P,PP,C);fq_nmod_poly_set(Q,QQ,C);fq_nmod_one(a,C);
 fq_nmod_t u;fq_nmod_init(u,C);
 while(true) {
  int m=fq_nmod_poly_degree(P,C),n=fq_nmod_poly_degree(Q,C);
  if(n<0){fq_nmod_zero(a,C);break;}
  if(n==0){fq_nmod_poly_get_coeff(u,Q,0,C);fq_nmod_pow_ui(u,u,m,C);fq_nmod_mul(a,a,u,C);break;}
  if(m<n){if((m*n)%2)fq_nmod_neg(a,a,C);fq_nmod_poly_swap(P,Q,C);continue;}
  fq_nmod_poly_rem(R,P,Q,C);int r=fq_nmod_poly_degree(R,C);
  if(r<0){fq_nmod_zero(a,C);break;}
  fq_nmod_poly_get_coeff(u,Q,n,C);fq_nmod_pow_ui(u,u,m-r,C);fq_nmod_mul(a,a,u,C);if(m*n%2)fq_nmod_neg(a,a,C);
  fq_nmod_poly_swap(P,Q,C);fq_nmod_poly_swap(Q,R,C);
 }
 fq_nmod_clear(u,C);for(auto p:{P,Q,R})fq_nmod_poly_clear(p,C);
}
int main(){
 int d;
 while(cin>>d) {
  nmod_poly_t f; nmod_poly_init(f,19);
  for(int i=0,k;i<=d;i++){cin>>k;nmod_poly_set_coeff_ui(f,i,k);}
  fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,f,"c");
  fq_nmod_t b,c,z,u,v,w,l; for(auto p:{b,c,z,u,v,w,l})fq_nmod_init(p,C);
  for(int i=0,k;i<d;i++){cin>>k;nmod_poly_set_coeff_ui(b,i,k);}
  for(int i=0,k;i<d;i++){cin>>k;nmod_poly_set_coeff_ui(c,i,k);}
  fq_nmod_mul_ui(z,c,8,C); // -11*c
  fq_nmod_mul(u,z,b,C);fq_nmod_mul_ui(u,u,9,C);
  fq_nmod_mul(v,b,b,C);fq_nmod_mul_ui(v,v,2,C);fq_nmod_add(u,u,v,C); // -55=2
  fq_nmod_mul_ui(v,u,10,C);fq_nmod_mul_ui(w,z,12,C);fq_nmod_add(v,v,w,C);fq_nmod_set_ui(w,6,C);fq_nmod_add(v,v,w,C); // -165=6
  fq_nmod_add(w,u,v,C);fq_nmod_add(w,w,z,C);fq_nmod_one(l,C);fq_nmod_add(l,l,w,C);fq_nmod_neg(l,l,C);
  fq_nmod_poly_t Q,R,L,G;for(auto p:{Q,R,L,G})fq_nmod_poly_init(p,C);
  fq_nmod_poly_set_coeff(Q,1,v,C);fq_nmod_poly_set_coeff(Q,2,u,C);fq_nmod_poly_set_coeff(Q,3,z,C);fq_nmod_one(w,C);fq_nmod_poly_set_coeff(Q,4,w,C);fq_nmod_poly_set_coeff(Q,12,l,C);
  fq_nmod_t b2,bc,c2;for(auto p:{b2,bc,c2})fq_nmod_init(p,C);
  fq_nmod_mul(b2,b,b,C);fq_nmod_mul(bc,b,c,C);fq_nmod_mul(c2,c,c,C);
  auto constH = [&](int a,int e,int f){
    fq_nmod_mul_ui(v,b2,(a+19)%19,C);fq_nmod_mul_ui(w,bc,(e+19)%19,C);fq_nmod_add(v,v,w,C);
    fq_nmod_mul_ui(w,c2,(f+19)%19,C);fq_nmod_add(v,v,w,C);
  };
  auto coeff = [&](int j,int a,const fq_nmod_t z){fq_nmod_mul_ui(w,z,(a+19)%19,C);fq_nmod_poly_set_coeff(L,j,w,C);};
  for(int s:{183,727,1127}){
    if(s==183)constH(4,-8,5);if(s==727)constH(-1,2,-2);if(s==1127)constH(7,5,0);
    fq_nmod_poly_set_coeff(L,0,v,C);coeff(1,s==183?-2:s==727?2:-5,c);
    fq_nmod_one(u,C);coeff(2,s==183?1:s==727?-1:-7,u);
    fq_nmod_poly_gcd(G,Q,L,C);cout<<s<<" "<<fq_nmod_poly_degree(G,C)<<" ";
  }
  fq_nmod_poly_t F,B,D;for(auto p:{F,B,D})fq_nmod_poly_init(p,C);
  fq_nmod_poly_one(B,C);fq_nmod_one(u,C);coeff(2,-2,u);coeff(1,4,c);
  for(int i=0;i<=2*fq_nmod_poly_degree(Q,C);i++){
    fq_nmod_zero(u,C);nmod_poly_set_coeff_ui(u,0,i%19);nmod_poly_set_coeff_ui(u,1,i/19);
    constH(5,9,-6);
    fq_nmod_mul(w,c,u,C);fq_nmod_sub(v,v,w,C);fq_nmod_mul(w,u,u,C);fq_nmod_mul_ui(w,w,9,C);fq_nmod_sub(v,v,w,C);
    fq_nmod_poly_set_coeff(L,0,v,C);res(v,Q,L,C);
    fq_nmod_poly_evaluate_fq_nmod(w,F,u,C);fq_nmod_sub(v,v,w,C);
    fq_nmod_poly_evaluate_fq_nmod(w,B,u,C);fq_nmod_inv(w,w,C);fq_nmod_mul(v,v,w,C);
    fq_nmod_poly_scalar_mul_fq_nmod(D,B,v,C);fq_nmod_poly_add(F,F,D,C);
    fq_nmod_poly_one(D,C);fq_nmod_poly_shift_left(D,D,1,C);fq_nmod_neg(u,u,C);fq_nmod_poly_set_coeff(D,0,u,C);
    fq_nmod_poly_mul(B,B,D,C);
  }
  fq_nmod_poly_gcd(G,Q,F,C);cout<<"1591 "<<fq_nmod_poly_degree(G,C)<<" ";for(int i=0;i<=fq_nmod_poly_degree(G,C);i++){fq_nmod_poly_get_coeff(w,G,i,C);for(int j=0;j<d;j++)cout<<nmod_poly_get_coeff_ui(w,j)<<",";cout<<";";} cout<<endl;
  for(auto p:{F,B,D})fq_nmod_poly_clear(p,C);
  for(auto p:{b2,bc,c2})fq_nmod_clear(p,C);
  for(auto p:{Q,R,L,G})fq_nmod_poly_clear(p,C);
  for(auto p:{b,c,z,u,v,w,l})fq_nmod_clear(p,C);fq_nmod_ctx_clear(C);nmod_poly_clear(f);
 }
}
