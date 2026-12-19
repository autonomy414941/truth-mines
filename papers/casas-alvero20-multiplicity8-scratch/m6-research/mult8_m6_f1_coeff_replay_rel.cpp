#include <flint/nmod_mpoly.h>
#include <flint/nmod_poly.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
using P=nmod_mpoly_struct*;
nmod_mpoly_ctx_t K;
P mk(){P p=new nmod_mpoly_struct;nmod_mpoly_init(p,K);return p;}
const char* vv[]={"t","e","c"};
vector<P> rd(const string& path){
 ifstream S(path);vector<P> a;string s;
 while(getline(S,s)){if(s.empty())continue;P p=mk();if(nmod_mpoly_set_str_pretty(p,s.c_str(),vv,K))exit(2);a.push_back(p);}
 return a;
}
struct Shape{int dc,maxe;vector<vector<int>> A;};
Shape dense(P p,int axis,int tindex=-1){
 int dc=max(0L,nmod_mpoly_degree_si(p,axis,K)),de=max(0L,nmod_mpoly_degree_si(p,1,K));
 Shape h={dc,de,vector<vector<int>>(dc+1,vector<int>(de+1))};
 for(int j=0;j<nmod_mpoly_length(p,K);j++){
  ulong e[3];nmod_mpoly_get_term_exp_ui(e,p,j,K);if(tindex>=0&&(int)e[0]!=tindex)continue;
  h.A[e[axis]][e[1]]=nmod_mpoly_get_term_coeff_ui(p,j,K);
 }
 return h;
}
void poly(fq_nmod_poly_t A,const Shape& s,const nmod_poly_t f,fq_nmod_ctx_t C){
 fq_nmod_poly_zero(A,C);nmod_poly_t p,r;nmod_poly_init(p,19);nmod_poly_init(r,19);
 for(int i=0;i<=s.dc;i++){
  nmod_poly_zero(p);for(int j=0;j<=s.maxe;j++)nmod_poly_set_coeff_ui(p,j,s.A[i][j]);
  nmod_poly_rem(r,p,f);fq_nmod_poly_set_coeff(A,i,r,C);
 }
 nmod_poly_clear(p);nmod_poly_clear(r);
}
int main(int argc,char**argv){
 nmod_mpoly_ctx_init(K,3,ORD_DEGREVLEX,19);
 auto Q=rd(argv[1]);auto Y=rd(argv[2]);if(Q.size()!=16||Y.size()!=3)return 2;
 vector<Shape> R;for(auto p:Y)R.push_back(dense(p,2));
 vector<vector<Shape>> B;
 for(int j=0;j<4;j++){ B.emplace_back();int d=nmod_mpoly_degree_si(Q[j],0,K);for(int i=0;i<=d;i++)B.back().push_back(dense(Q[j],2,i));}
 ifstream fi(argv[3]);int deg,m,idx=0;
 while(fi>>deg>>m){
  nmod_poly_t f;nmod_poly_init(f,19);for(int j=0,k;j<=deg;j++){fi>>k;nmod_poly_set_coeff_ui(f,j,k);}
  fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,f,"u");
  fq_nmod_poly_t P,A,S,T,U,V,W;for(auto p:{P,A,S,T,U,V,W})fq_nmod_poly_init(p,C);
  fq_nmod_t c,e,g,z,w;for(auto p:{c,e,g,z,w})fq_nmod_init(p,C);
  fq_nmod_gen(e,C);
  poly(P,R[0],f,C);
  for(int j=1;j<3;j++){poly(A,R[j],f,C);fq_nmod_poly_gcd(P,P,A,C);}
  cout<<"factor e "<<idx++<<" deg "<<deg<<" c-gcd "<<fq_nmod_poly_degree(P,C)<<endl;
  if(fq_nmod_poly_degree(P,C)>0){
   fq_nmod_poly_factor_t fac;fq_nmod_poly_factor_init(fac,C);fq_nmod_poly_factor(fac,z,P,C);
   for(int j=0;j<fac->num;j++){
    auto p=fac->poly+j;
    if(fq_nmod_poly_degree(p,C)!=1){cout<<"relative e modulus ";nmod_poly_print_pretty(f,"e");cout<<" c degree "<<fq_nmod_poly_degree(p,C)<<" ";fq_nmod_poly_print_pretty(p,"c",C);cout<<endl;continue;}
    fq_nmod_poly_get_coeff(c,p,0,C);fq_nmod_neg(c,c,C);
    auto show=[&](fq_nmod_t x){for(int j=0;j<deg;j++)cout<<nmod_poly_get_coeff_ui(x,j)<<",";cout<<" ";};
    auto eval=[&](fq_nmod_poly_t A,const vector<Shape>& h){
     fq_nmod_poly_zero(A,C);
     for(int i=0;i<(int)h.size();i++){
      poly(T,h[i],f,C);fq_nmod_poly_evaluate_fq_nmod(z,T,c,C);fq_nmod_poly_set_coeff(A,i,z,C);
     }
    };
    eval(S,B[0]);if(fq_nmod_poly_degree(S,C)!=11){cout<<"illegal leading\n";continue;}
    fq_nmod_poly_get_coeff(z,S,6,C);if(fq_nmod_is_zero(z,C)){cout<<"zero denominator\n";continue;}
    fq_nmod_inv(z,z,C);fq_nmod_poly_scalar_mul_fq_nmod(S,S,z,C);
    for(int i=1;i<=3;i++){
     eval(A,B[i]);
     auto p=i==1?U:(i==2?V:W);fq_nmod_poly_gcd(p,S,A,C);
    }
    cout<<"profile ";show(e);show(c);
    for(auto p:{S,U,V,W}){for(int i=0;i<=fq_nmod_poly_degree(p,C);i++){fq_nmod_poly_get_coeff(z,p,i,C);for(int k=0;k<deg;k++)cout<<nmod_poly_get_coeff_ui(z,k)<<",";cout<<";";}cout<<" ";}
    cout<<endl;
   }
   fq_nmod_poly_factor_clear(fac,C);
  }
  for(auto p:{c,e,g,z,w})fq_nmod_clear(p,C);for(auto p:{P,A,S,T,U,V,W})fq_nmod_poly_clear(p,C);
  fq_nmod_ctx_clear(C);nmod_poly_clear(f);
 }
}
