#include <flint/nmod_poly.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_mpoly.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <iostream>
#include <vector>
using namespace std;
using P=fq_nmod_mpoly_struct*;
int main(){
 int n;cin>>n;
 for(int jj=0;jj<n;jj++){
  int d;cin>>d;nmod_poly_t f;nmod_poly_init(f,19);
  cout<<"e modulus";for(int i=0,k;i<=d;i++){cin>>k;nmod_poly_set_coeff_ui(f,i,k);cout<<" "<<k;}cout<<endl;
  fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,f,"u");
  fq_nmod_mpoly_ctx_t K;fq_nmod_mpoly_ctx_init(K,2,ORD_DEGREVLEX,C);
  auto mk=[&](){auto p=new fq_nmod_mpoly_struct;fq_nmod_mpoly_init(p,K);return p;};
  auto del=[&](P p){fq_nmod_mpoly_clear(p,K);delete p;};
  vector<P> V;fq_nmod_t x,c,u;for(auto p:{x,c,u})fq_nmod_init(p,C);
  for(int i=0;i<12;i++){
   int t;cin>>t;P p=mk();
   for(int j=0;j<t;j++){
    ulong y[2];cin>>y[0]>>y[1];fq_nmod_zero(x,C);
    for(int k=0,v;k<d;k++){cin>>v;nmod_poly_set_coeff_ui(x,k,v);}
    fq_nmod_mpoly_set_coeff_fq_nmod_ui(p,x,y,K);
   }
   V.push_back(p);
  }
  P Z=mk(),H=mk();
  auto strip=[&](P p){
   if(fq_nmod_mpoly_is_zero(p,K))return;
   for(int j=6;j<12;j++)if(fq_nmod_mpoly_total_degree_si(V[j],K)>0){
    while(fq_nmod_mpoly_divides(Z,p,V[j],K))fq_nmod_mpoly_swap(p,Z,K);
   }
  };
  fq_nmod_poly_t R,S;fq_nmod_poly_init(R,C);fq_nmod_poly_init(S,C);
  for(int j=1;j<4;j++){
   if(!fq_nmod_mpoly_resultant(H,V[0],V[j],0,K)){cerr<<"failed resultant "<<j<<endl;return 2;}
   if(j!=1)fq_nmod_mpoly_mul(H,H,V[j+2],K);
   strip(H);fq_nmod_poly_zero(S,C);
   for(int i=0;i<fq_nmod_mpoly_length(H,K);i++){
    ulong R0[2];fq_nmod_mpoly_get_term_exp_ui(R0,H,i,K);if(R0[0])return 3;
    fq_nmod_mpoly_get_term_coeff_fq_nmod(x,H,i,K);fq_nmod_poly_set_coeff(S,R0[1],x,C);
   }
   if(j==1)fq_nmod_poly_set(R,S,C);else fq_nmod_poly_gcd(R,R,S,C);
  }
  cout<<"c-gcd "<<fq_nmod_poly_degree(R,C)<<endl;
  if(fq_nmod_poly_degree(R,C)>0){
   fq_nmod_poly_factor_t factors;fq_nmod_poly_factor_init(factors,C);fq_nmod_poly_factor(factors,u,R,C);
   for(int j=0;j<factors->num;j++){
    auto p=factors->poly+j;cout<<"relative c "<<fq_nmod_poly_degree(p,C)<<" ";
    fq_nmod_poly_print_pretty(p,"c",C);cout<<endl;
   }
   fq_nmod_poly_factor_clear(factors,C);
  }
  fq_nmod_poly_clear(R,C);fq_nmod_poly_clear(S,C);
  for(auto p:{x,c,u})fq_nmod_clear(p,C);
  for(auto p:V)del(p);del(H);del(Z);fq_nmod_mpoly_ctx_clear(K);fq_nmod_ctx_clear(C);nmod_poly_clear(f);
 }
}
