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
int main(){
 int m,n,p,q;cin>>m>>n>>p>>q;int bound=m*q+p*n;
 vector<vector<int>> a(m+1,vector<int>(n+1)),b(p+1,vector<int>(q+1));
 for(auto* L:{&a,&b})for(auto &r:*L)for(int &x:r)cin>>x;
 cerr<<"degree bound "<<bound<<endl;
 nmod_poly_t f;nmod_poly_init(f,19);nmod_poly_set_coeff_ui(f,0,17);nmod_poly_set_coeff_ui(f,3,1);
 if(!nmod_poly_is_irreducible(f))return 2;
 fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,f,"h");
 fq_nmod_t x,y,z,w;for(auto p:{x,y,z,w})fq_nmod_init(p,C);
 fq_nmod_poly_t P,Q,F,B,D;for(auto p:{P,Q,F,B,D})fq_nmod_poly_init(p,C);
 auto poly=[&](fq_nmod_poly_t P,const vector<vector<int>> &h){
  for(int i=0;i<(int)h.size();i++){
   fq_nmod_zero(y,C);
   for(int j=int(h[i].size())-1;j>=0;j--){fq_nmod_mul(y,y,x,C);fq_nmod_set_ui(z,h[i][j],C);fq_nmod_add(y,y,z,C);}
   fq_nmod_poly_set_coeff(P,i,y,C);
  }
 };
 fq_nmod_poly_one(B,C);
 for(int i=0;i<=bound+30;i++){
  fq_nmod_zero(x,C);nmod_poly_set_coeff_ui(x,0,i%19);nmod_poly_set_coeff_ui(x,1,i/19%19);nmod_poly_set_coeff_ui(x,2,i/(19*19)%19);
  poly(P,a);poly(Q,b);
  int la=fq_nmod_poly_degree(P,C),lb=fq_nmod_poly_degree(Q,C);
  res(w,P,Q,C);
  if(la<m||lb<q)cerr<<"drop "<<i<<" "<<la<<" "<<lb<<endl;
  if(la<m&&lb<q)fq_nmod_zero(w,C);
  // A drop in just one degree: the missing leading zero is the point at infinity.
  if(la<m&&lb==q){fq_nmod_poly_get_coeff(z,Q,q,C);fq_nmod_pow_ui(z,z,m-la,C);fq_nmod_mul(w,w,z,C);if((m-la)*q%2)fq_nmod_neg(w,w,C);}
  if(lb<q&&la==m){fq_nmod_poly_get_coeff(z,P,m,C);fq_nmod_pow_ui(z,z,q-lb,C);fq_nmod_mul(w,w,z,C);}
  fq_nmod_poly_evaluate_fq_nmod(y,F,x,C);fq_nmod_sub(w,w,y,C);
  if(i>bound){cerr<<"holdout "<<i<<" "<<fq_nmod_is_zero(w,C)<<endl;continue;}
  fq_nmod_poly_evaluate_fq_nmod(y,B,x,C);fq_nmod_inv(y,y,C);fq_nmod_mul(w,w,y,C);
  fq_nmod_poly_scalar_mul_fq_nmod(D,B,w,C);fq_nmod_poly_add(F,F,D,C);
  fq_nmod_poly_one(D,C);fq_nmod_poly_shift_left(D,D,1,C);fq_nmod_neg(x,x,C);fq_nmod_poly_set_coeff(D,0,x,C);fq_nmod_poly_mul(B,B,D,C);
  if(i%250==0)cerr<<"interp "<<i<<endl;
 }
 nmod_poly_zero(f);
 for(int i=0;i<=fq_nmod_poly_degree(F,C);i++){
  fq_nmod_poly_get_coeff(y,F,i,C);if(nmod_poly_degree(y)>0){cerr<<"interpolation not descended at "<<i<<endl;fq_nmod_print_pretty(y,C);cout<<endl;return 3;}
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
