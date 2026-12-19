#include <cmath>
#include <flint/nmod_poly_factor.h>
#include <vector>
#include <fstream>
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
using ull=unsigned long long;
int main(){
 int M,mb,mc;cin>>M>>mb>>mc;
 vector<vector<vector<int>>> pol;
 for(int i=0;i<M+4;i++){int DC,DB;cin>>DC>>DB;vector<vector<int>> L(DC+1,vector<int>(DB+1));for(auto&r:L)for(int&x:r)cin>>x;pol.push_back(L);}
 int m=int(pol[0].size())-1,n=int(pol[0][0].size())-1;
 int bound=m*mb+mc*n;cerr<<"formal degree bound "<<bound<<endl;
 nmod_poly_t f;nmod_poly_init(f,19);int d=1;while(bound>=pow(19,d))d++;
 if(d<2)d=2;
 bool okay=false;
 for(int k=1;k<19&&!okay;k++){nmod_poly_zero(f);nmod_poly_set_coeff_ui(f,0,k);nmod_poly_set_coeff_ui(f,1,1);nmod_poly_set_coeff_ui(f,d,1);okay=nmod_poly_is_irreducible(f);}
 if(!okay){cerr<<"no extension modulus"<<endl;return 2;}
 fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,f,"h");
 fq_nmod_t x,y,z,w;for(auto p:{x,y,z,w})fq_nmod_init(p,C);
 fq_nmod_poly_t P,A,D,E,U,V,N,Q,F,B,H;for(auto p:{P,A,D,E,U,V,N,Q,F,B,H})fq_nmod_poly_init(p,C);
 auto poly=[&](fq_nmod_poly_t P,const vector<vector<int>> &h){
  fq_nmod_poly_zero(P,C);
  for(int i=0;i<(int)h.size();i++){
   fq_nmod_zero(y,C);
   for(int j=int(h[i].size())-1;j>=0;j--){fq_nmod_mul(y,y,x,C);fq_nmod_set_ui(z,h[i][j],C);fq_nmod_add(y,y,z,C);}
   fq_nmod_poly_set_coeff(P,i,y,C);
  }
 };
 fq_nmod_poly_one(B,C);
 for(int i=0;i<=bound+5;i++){
  fq_nmod_zero(x,C);int j=i;for(int k=0;k<d;k++){nmod_poly_set_coeff_ui(x,k,j%19);j/=19;}
  poly(P,pol[0]);poly(A,pol[1]);poly(D,pol[2]);
  int ma=fq_nmod_poly_degree(P,C);
  if(ma<0)fq_nmod_zero(w,C);
  else{
   poly(N,pol.back());fq_nmod_poly_one(U,C);
   if(ma==m)fq_nmod_poly_rem(N,N,P,C);
   for(int h=M-1;h>=0;h--){
    if(ma==m){fq_nmod_poly_mulmod(U,U,A,P,C);fq_nmod_poly_mulmod(N,N,D,P,C);}
    else{fq_nmod_poly_mul(U,U,A,C);fq_nmod_poly_mul(N,N,D,C);}
    poly(E,pol[h+3]);
    if(ma==m)fq_nmod_poly_mulmod(V,U,E,P,C);else fq_nmod_poly_mul(V,U,E,C);
    fq_nmod_poly_add(N,N,V,C);
   }
   int nb=fq_nmod_poly_degree(N,C);
   if(nb<0)fq_nmod_zero(w,C);
   else if(ma<m&&nb<mc)fq_nmod_zero(w,C);
   else{
    res(w,P,N,C);
    if(ma<m){fq_nmod_poly_get_coeff(z,N,mc,C);fq_nmod_pow_ui(z,z,m-ma,C);fq_nmod_mul(w,w,z,C);if((m-ma)*mc%2)fq_nmod_neg(w,w,C);}
    if(nb<mc){fq_nmod_poly_get_coeff(z,P,m,C);fq_nmod_pow_ui(z,z,mc-nb,C);fq_nmod_mul(w,w,z,C);}
   }
  }
  fq_nmod_poly_evaluate_fq_nmod(y,F,x,C);fq_nmod_sub(w,w,y,C);
  if(i>bound){if(!fq_nmod_is_zero(w,C)){cerr<<"holdout mismatch "<<i<<endl;return 3;}continue;}
  fq_nmod_poly_evaluate_fq_nmod(y,B,x,C);fq_nmod_inv(y,y,C);fq_nmod_mul(w,w,y,C);
  fq_nmod_poly_scalar_mul_fq_nmod(H,B,w,C);fq_nmod_poly_add(F,F,H,C);
  fq_nmod_poly_one(H,C);fq_nmod_poly_shift_left(H,H,1,C);fq_nmod_neg(x,x,C);fq_nmod_poly_set_coeff(H,0,x,C);fq_nmod_poly_mul(B,B,H,C);
  if(i%300==0)cerr<<"interp "<<i<<endl;
 }
 nmod_poly_zero(f);
 for(int i=0;i<=fq_nmod_poly_degree(F,C);i++){
  fq_nmod_poly_get_coeff(y,F,i,C);if(nmod_poly_degree(y)>0){cerr<<"interpolation not descended"<<endl;return 3;}
  nmod_poly_set_coeff_ui(f,i,nmod_poly_get_coeff_ui(y,0));
 }
 cerr<<"actual degree "<<nmod_poly_degree(f)<<endl;
 nmod_poly_factor_t factors;nmod_poly_factor_init(factors);nmod_poly_factor(factors,f);
 for(int i=0;i<factors->num;i++){
  nmod_poly_struct* g=factors->p+i;cout<<nmod_poly_degree(g)<<" "<<factors->exp[i];
  for(int j=0;j<=nmod_poly_degree(g);j++)cout<<" "<<nmod_poly_get_coeff_ui(g,j);
  cout<<endl;
 }
}
