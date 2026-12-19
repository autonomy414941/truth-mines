#include <flint/nmod_poly.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <iostream>
#include <string>
using namespace std;
int main(){
 string label;int deg,B,C,D,m,n;
 while(cin>>label>>deg>>B>>C>>D>>m>>n) {
  nmod_poly_t f;nmod_poly_init(f,19);
  for(int i=0,k;i<=deg;i++){cin>>k;nmod_poly_set_coeff_ui(f,i,k);}
  fq_nmod_ctx_t K;fq_nmod_ctx_init_modulus(K,f,"w");
  fq_nmod_t zero,one,u,v,b,c,d,z,w,l,h,t;for(auto e:{zero,one,u,v,b,c,d,z,w,l,h,t})fq_nmod_init(e,K);
  fq_nmod_one(one,K);fq_nmod_gen(u,K);
  fq_nmod_poly_t F,G,Q,H,Z;for(auto e:{F,G,Q,H,Z})fq_nmod_poly_init(e,K);
  auto load=[&](fq_nmod_poly_t P,int L){
    for(int i=0;i<=L;i++){
     fq_nmod_zero(z,K);
     for(int j=0,k;j<deg;j++){cin>>k;nmod_poly_set_coeff_ui(z,j,k);}
     fq_nmod_poly_set_coeff(P,i,z,K);
    }
  };
  load(F,m);load(G,n);
  bool go=true;
  if(m>=0){
   fq_nmod_poly_gcd(H,F,G,K);int dx=fq_nmod_poly_degree(H,K);
   if(dx!=1){cout<<label<<" gcd "<<dx<<endl;go=false;}
   else {fq_nmod_poly_get_coeff(v,H,0,K);fq_nmod_neg(v,v,K);}
  }
  if(go){
   fq_nmod_struct* a[]={zero,one,u,v};
   if(m>=0&&(fq_nmod_equal(u,v,K)||fq_nmod_is_zero(u,K)||fq_nmod_is_zero(v,K)||fq_nmod_is_one(u,K)||fq_nmod_is_one(v,K))){
    cout<<label<<" colliding"<<endl;go=false;
   }
   fq_nmod_set(b,a[B],K);fq_nmod_set(c,a[C],K);fq_nmod_set(d,a[D],K);
  }
  if(go){
   fq_nmod_t g[5];for(int i=0;i<=4;i++)fq_nmod_init(g[i],K);fq_nmod_one(g[4],K);
   fq_nmod_struct* x[]={one,b,c,d};int J[4][5]={{1,9,45,165,495},{0,1,10,55,220},{0,0,1,11,66},{0,0,0,1,12}};
   for(int i=3;i>=0;i--)for(int j=i+1;j<=4;j++){fq_nmod_pow_ui(z,x[i],j-i,K);fq_nmod_mul(z,z,g[j],K);fq_nmod_mul_ui(z,z,J[i][j]%19,K);fq_nmod_sub(g[i],g[i],z,K);}
   for(int i=0;i<=4;i++){fq_nmod_sub(l,l,g[i],K);fq_nmod_poly_set_coeff(Q,i+1,g[i],K);}
   fq_nmod_poly_set_coeff(Q,12,l,K);
   if(fq_nmod_is_zero(l,K))cout<<label<<" illegal-leading"<<endl;
   else{
    fq_nmod_poly_derivative(H,Q,K);fq_nmod_poly_gcd(Z,Q,H,K);bool repeated=fq_nmod_poly_degree(Z,K)>0;
    fq_nmod_mul_ui(z,d,17,K);fq_nmod_poly_zero(H,K);fq_nmod_poly_set_coeff(H,0,z,K);fq_nmod_set_ui(z,3,K);fq_nmod_poly_set_coeff(H,1,z,K);
    fq_nmod_poly_compose(H,Q,H,K);fq_nmod_poly_gcd(H,Q,H,K);int hg=fq_nmod_poly_degree(H,K);
    fq_nmod_mul_ui(w,d,2,K);fq_nmod_sub(w,w,c,K);fq_nmod_poly_evaluate_fq_nmod(z,Q,w,K);
    bool extra=fq_nmod_is_zero(z,K)&&!fq_nmod_equal(w,c,K);
    auto cubic=[&](){
     // sum the eight monomials from the collapsed 399 H1 weight ten.
     int rows[][4]={{5,3,0,0},{4,2,0,1},{4,1,2,0},{11,1,1,1},{14,0,3,0},{11,0,2,1},{12,0,1,2},{15,0,0,3}};
     fq_nmod_zero(h,K);
     for(auto &rr:rows){fq_nmod_pow_ui(w,b,rr[1],K);fq_nmod_pow_ui(z,c,rr[2],K);fq_nmod_mul(w,w,z,K);fq_nmod_pow_ui(z,d,rr[3],K);fq_nmod_mul(w,w,z,K);fq_nmod_mul_ui(w,w,rr[0],K);fq_nmod_add(h,h,w,K);}
     return fq_nmod_is_zero(h,K);
    };
    bool pass399 = repeated||extra||cubic();
    bool pass1103 = repeated||hg!=1||(fq_nmod_equal(c,d,K)&&fq_nmod_equal(b,c,K));
    cout<<label<<" d="<<deg<<" R="<<repeated<<" extra="<<extra<<" gcd="<<hg<<" p399="<<pass399<<" p1103="<<pass1103; if(pass399||pass1103){for(auto e:{b,c,d}){cout<<" ";for(int j=0;j<deg;j++)cout<<nmod_poly_get_coeff_ui(e,j)<<",";}} cout<<endl;
   }
   for(int i=0;i<=4;i++)fq_nmod_clear(g[i],K);
  }
  for(auto e:{F,G,Q,H,Z})fq_nmod_poly_clear(e,K);
  for(auto e:{zero,one,u,v,b,c,d,z,w,l,h,t})fq_nmod_clear(e,K);fq_nmod_ctx_clear(K);nmod_poly_clear(f);
 }
}
