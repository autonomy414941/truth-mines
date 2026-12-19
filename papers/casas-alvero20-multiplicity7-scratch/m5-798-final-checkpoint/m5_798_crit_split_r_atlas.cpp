#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mpoly.h>
#include <iostream>
#include <string>
using namespace std;
int main(){
 nmod_mpoly_ctx_t ctx;nmod_mpoly_ctx_init(ctx,3,ORD_LEX,19);
 nmod_mpoly_t B,F,G,R,W,D,E;for(auto *x:{B,F,G,R,W,D,E})nmod_mpoly_init(x,ctx);
 const char *v[]={"b","c","d"};
 string q2="(-5*c^3-4*c^2-4*c*d^2+8*c*d)",q3="(8*d^2+3*d)";
 string q1="(3*b^4+7*b^3+(d^2-2*d)*b^2+10*"+q2+"*b)";
 string p1="(-5+"+q3+"+"+q2+")",pD="(-23+3*"+q3+"+2*"+q2+")";
 auto C=[&](string x){return "("+x+"-1-8*("+x+"^12-1))";};
 auto T=[&](string x){return "(-3*"+x+"^5-2*"+x+"^4+"+q3+"*"+x+"^3+"+q2+"*"+x+"^2-"+p1+"-8*"+pD+"*("+x+"^12-1))";};
 if(nmod_mpoly_set_str_pretty(B,(C("d")+"*"+q1+"+"+T("d")).c_str(),v,ctx))return 2;
 if(nmod_mpoly_set_str_pretty(F,("b*("+C("d")+"*"+T("b")+"-"+C("b")+"*"+T("d")+")").c_str(),v,ctx))return 2;
 if(nmod_mpoly_set_str_pretty(G,("c*("+C("d")+"*"+T("c")+"-"+C("c")+"*"+T("d")+")").c_str(),v,ctx))return 2;
 if(!nmod_mpoly_resultant(R,B,F,0,ctx))return 3;
 cout<<"first "<<nmod_mpoly_degree_si(R,1,ctx)<<" "<<nmod_mpoly_degree_si(R,2,ctx)<<endl;
 if(!nmod_mpoly_resultant(W,R,G,1,ctx))return 4;
 nmod_poly_t P;nmod_poly_init(P,19);if(!nmod_mpoly_get_nmod_poly(P,W,2,ctx))return 5;
 cout<<"degree "<<nmod_poly_degree(P)<<endl;
 nmod_poly_factor_t L;nmod_poly_factor_init(L);nmod_poly_factor(L,P);
 for(int i=0;i<L->num;i++){auto *Q=L->p+i;int d=nmod_poly_degree(Q);cout<<"factor "<<d<<" "<<L->exp[i];for(int j=0;j<=d;j++)cout<<" "<<nmod_poly_get_coeff_ui(Q,j);cout<<endl;}
 cout<<"FIRST_TERMS "<<nmod_mpoly_length(R,ctx)<<endl;
 for(int i=0;i<nmod_mpoly_length(R,ctx);i++){ulong e[3];nmod_mpoly_get_term_exp_ui(e,R,i,ctx);cout<<e[1]<<" "<<e[2]<<" "<<nmod_mpoly_get_term_coeff_ui(R,i,ctx)<<endl;}
 cout<<"SECOND_TERMS "<<nmod_mpoly_length(G,ctx)<<endl;
 for(int i=0;i<nmod_mpoly_length(G,ctx);i++){ulong e[3];nmod_mpoly_get_term_exp_ui(e,G,i,ctx);cout<<e[1]<<" "<<e[2]<<" "<<nmod_mpoly_get_term_coeff_ui(G,i,ctx)<<endl;}
}
