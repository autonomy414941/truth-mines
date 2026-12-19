#include <flint/nmod_poly.h>
#include <flint/nmod_mpoly.h>
#include <flint/nmod_poly_factor.h>
#include <iostream>
#include <string>
using namespace std;
void run(int mode){
 nmod_mpoly_ctx_t ctx;nmod_mpoly_ctx_init(ctx,3,ORD_LEX,19);
 nmod_mpoly_t A,B,G,R,U; for(auto *p:{A,B,G,R,U})nmod_mpoly_init(p,ctx);
 const char *v[]={"b","c","t"};
 string c="c",d="t",e="t";if(mode==1)d="1";if(mode==2)e="1";
 string q2="(6*c^3+c^2*"+e+"+c*"+d+"^2+17*c*"+d+"*"+e+")";
 string q3="(17*"+d+"^2+4*"+d+"*"+e+")",q4="(10*"+e+")";
 string q1="(4*b^4+3*b^3*"+e+"+(14*"+d+"^2+10*"+d+"*"+e+")*b^2+10*"+q2+"*b)";
 string K="(16*"+q2+"+5*"+q3+"+6*"+q4+"+180)";
 auto delta=[](string x,int n){string y="(1";for(int i=1;i<n;i++)y+="+"+x+"^"+to_string(i);return y+")";};
 auto q=[&](string x){return "(7*"+delta(x,12)+"+1)";};
 auto s=[&](string x){return "("+K+"*"+delta(x,12)+"+15*"+delta(x,5)+"+"+q4+"*"+delta(x,4)+"+"+q3+"*"+delta(x,3)+"+"+q2+"*"+delta(x,2)+")";};
 if(nmod_mpoly_set_str_pretty(A,(q("t")+"*"+q1+"+"+s("t")).c_str(),v,ctx))throw 2;
 if(nmod_mpoly_set_str_pretty(B,("(b-1)*("+q("t")+"*"+s("b")+"-"+q("b")+"*"+s("t")+")").c_str(),v,ctx))throw 2;
 if(nmod_mpoly_set_str_pretty(G,("(c-1)*("+q("t")+"*"+s("c")+"-"+q("c")+"*"+s("t")+")").c_str(),v,ctx))throw 2;
 if(!nmod_mpoly_resultant(R,A,B,0,ctx))throw 3;
 cout<<"mode "<<mode<<" first "<<nmod_mpoly_degree_si(R,1,ctx)<<" "<<nmod_mpoly_degree_si(R,2,ctx)<<endl;
 if(!nmod_mpoly_resultant(U,R,G,1,ctx))throw 4;
 nmod_poly_t P;nmod_poly_init(P,19);if(!nmod_mpoly_get_nmod_poly(P,U,2,ctx))throw 5;
 cout<<"mode "<<mode<<" degree "<<nmod_poly_degree(P)<<endl;
 nmod_poly_factor_t L;nmod_poly_factor_init(L);nmod_poly_factor(L,P);
 for(int i=0;i<L->num;i++){auto *f=L->p+i;int k=nmod_poly_degree(f);cout<<"factor "<<k<<" "<<L->exp[i];for(int j=0;j<=k;j++)cout<<" "<<nmod_poly_get_coeff_ui(f,j);cout<<endl;}
 for(auto *f:{R,G}){cout<<"terms "<<nmod_mpoly_length(f,ctx)<<endl;for(int i=0;i<nmod_mpoly_length(f,ctx);i++){ulong g[3];nmod_mpoly_get_term_exp_ui(g,f,i,ctx);cout<<g[1]<<" "<<g[2]<<" "<<nmod_mpoly_get_term_coeff_ui(f,i,ctx)<<endl;}}
 nmod_poly_factor_clear(L);nmod_poly_clear(P);for(auto *p:{A,B,G,R,U})nmod_mpoly_clear(p,ctx);nmod_mpoly_ctx_clear(ctx);
}
int main(){for(int i=0;i<3;i++)run(i);}
