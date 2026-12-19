#include <flint/nmod_poly.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <iostream>
#include <string>
using namespace std;
#include "mult8_m5_quintic_e0_analyze.hpp"
int main(){string L;int d;while(cin>>L>>d){
 nmod_poly_t f;nmod_poly_init(f,19);
 for(int i=0,k;i<=d;i++){cin>>k;nmod_poly_set_coeff_ui(f,i,k);}
 fq_nmod_ctx_t K;fq_nmod_ctx_init_modulus(K,f,"u");
 fq_nmod_t b,c,z;for(auto e:{b,c,z}){fq_nmod_init(e,K);for(int i=0,k;i<d;i++){cin>>k;nmod_poly_set_coeff_ui(e,i,k);}}
 analyze(L,d,b,c,z,K);
 for(auto e:{b,c,z})fq_nmod_clear(e,K);
 fq_nmod_ctx_clear(K);nmod_poly_clear(f);
}}
