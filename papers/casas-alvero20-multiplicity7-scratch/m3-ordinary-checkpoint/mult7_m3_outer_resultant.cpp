#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mpoly.h>
#include <iostream>
using namespace std;
int main(){
 nmod_mpoly_ctx_t C;nmod_mpoly_ctx_init(C,2,ORD_LEX,19);nmod_mpoly_t a,b,r;nmod_mpoly_init(a,C);nmod_mpoly_init(b,C);nmod_mpoly_init(r,C);
 const char*v[]={"b","c"};
 char pb[]="(7*(14*b*c+12*b^2)+16*(-10*c)+5)*b^12+b^3-10*c*b^2+(14*b*c+12*b^2)*b-8*(14*b*c+12*b^2)+170*c-6";
 char pc[]="(7*(14*b*c+12*b^2)+16*(-10*c)+5)*c^12+c^3-10*c*c^2+(14*b*c+12*b^2)*c-8*(14*b*c+12*b^2)+170*c-6";
 if(nmod_mpoly_set_str_pretty(a,pb,v,C)||nmod_mpoly_set_str_pretty(b,pc,v,C))return 2;
 if(!nmod_mpoly_resultant(r,a,b,1,C))return 3;
 nmod_poly_t P;nmod_poly_init(P,19);
 for(int i=0;i<nmod_mpoly_length(r,C);i++){ulong x[2];nmod_mpoly_get_term_exp_ui(x,r,i,C);if(x[1])return 4;nmod_poly_set_coeff_ui(P,x[0],nmod_mpoly_get_term_coeff_ui(r,i,C));}
 cout<<"degree "<<nmod_poly_degree(P)<<endl;
 nmod_poly_factor_t F;nmod_poly_factor_init(F);nmod_poly_factor(F,P);
 for(int i=0;i<F->num;i++){auto q=F->p+i;int d=nmod_poly_degree(q);cout<<d<<" "<<F->exp[i];for(int j=0;j<=d;j++)cout<<" "<<nmod_poly_get_coeff_ui(q,j);cout<<endl;}
 nmod_poly_factor_clear(F);nmod_poly_clear(P);nmod_mpoly_clear(a,C);nmod_mpoly_clear(b,C);nmod_mpoly_clear(r,C);nmod_mpoly_ctx_clear(C);
}
