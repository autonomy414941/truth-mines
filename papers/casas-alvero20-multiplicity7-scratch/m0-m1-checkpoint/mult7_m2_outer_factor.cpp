#include <flint/nmod_poly.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;
int main(){
 vector<vector<int>> F={{0,1},{18,1},{7,1},{9,9,8,5,-3,1},{-1,-6,-4,8,-1,7,1}};
 for(auto f:F){int d=f.size()-1;nmod_poly_t M;nmod_poly_init(M,19);for(int i=0;i<=d;i++)nmod_poly_set_coeff_ui(M,i,(f[i]+19)%19);
  fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,M,"b");fq_nmod_t b,x,y,z;for(auto p:{b,x,y,z})fq_nmod_init(p,C);
  fq_nmod_gen(b,C);fq_nmod_set_ui(y,6,C);fq_nmod_mul(x,y,b,C);fq_nmod_set_ui(y,16,C);fq_nmod_sub(x,y,x,C);
  fq_nmod_set_ui(y,10,C);fq_nmod_mul(y,y,b,C);
  fq_nmod_set_ui(z,72%19,C);fq_nmod_mul(z,z,b,C);fq_nmod_set_ui(b,2,C);fq_nmod_add(z,z,b,C);
  fq_nmod_poly_t P;fq_nmod_poly_init(P,C);fq_nmod_poly_set_coeff(P,0,z,C);fq_nmod_poly_set_coeff(P,1,y,C);fq_nmod_set_ui(b,1,C);fq_nmod_poly_set_coeff(P,2,b,C);fq_nmod_poly_set_coeff(P,12,x,C);
  fq_nmod_poly_factor_t R;fq_nmod_poly_factor_init(R,C);fq_nmod_poly_factor(R,b,P,C);long l=1;
  cout<<"b modulus ";for(int v:f)cout<<v<<" ";cout<<" factors ";
  for(int i=0;i<R->num;i++){long q=fq_nmod_poly_degree(R->poly+i,C);cout<<q<<":"<<R->exp[i]<<" ";l=lcm(l,q);}
  cout<<"absolute split degree "<<l*d<<endl;
  fq_nmod_poly_factor_clear(R,C);fq_nmod_poly_clear(P,C);for(auto p:{b,x,y,z})fq_nmod_clear(p,C);fq_nmod_ctx_clear(C);nmod_poly_clear(M);
 }
}

