#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mpoly.h>
#include <iostream>
#include <string>
using namespace std;
int main(){
 nmod_mpoly_ctx_t ctx;nmod_mpoly_ctx_init(ctx,3,ORD_LEX,19);
 nmod_mpoly_t C,D,E,R,S,U,G,A,B;for(auto *p:{C,D,E,R,S,U,G,A,B})nmod_mpoly_init(p,ctx);
 const char *v[]={"c","d","e"};
 string q2="(-5*c^3-4*c^2*e-4*c*d^2+8*c*d*e)",q3="(8*d^2+3*d*e)",q4="(-2*e)";
 string K="(16*"+q2+"+5*"+q3+"+6*"+q4+"+12*16)";
 auto delta=[](string x,int n){string y="(1";for(int j=1;j<n;j++)y+="+"+x+"^"+to_string(j);return y+")";};
 auto Q=[&](string x){return K+"*"+delta(x,12)+"+16*"+delta(x,5)+"+"+q4+"*"+delta(x,4)+"+"+q3+"*"+delta(x,3)+"+"+q2+"*"+delta(x,2);};
 int i=0;for(auto *p:{C,D,E}){string s=Q(v[i++]);if(nmod_mpoly_set_str_pretty(p,s.c_str(),v,ctx))return 2;}
 if(!nmod_mpoly_resultant(R,C,D,2,ctx)||!nmod_mpoly_resultant(S,C,E,2,ctx))return 3;
 cout<<"first "<<nmod_mpoly_degree_si(R,0,ctx)<<","<<nmod_mpoly_degree_si(R,1,ctx)<<" second "<<nmod_mpoly_degree_si(S,0,ctx)<<","<<nmod_mpoly_degree_si(S,1,ctx)<<endl;
 if(!nmod_mpoly_gcd(G,R,S,ctx))return 4;
 cout<<"shared "<<nmod_mpoly_degree_si(G,0,ctx)<<","<<nmod_mpoly_degree_si(G,1,ctx)<<endl;
 if(!nmod_mpoly_divides(A,R,G,ctx)||!nmod_mpoly_divides(B,S,G,ctx))return 5;
 if(!nmod_mpoly_resultant(U,A,B,1,ctx))return 6;
 nmod_poly_t P;nmod_poly_init(P,19);if(!nmod_mpoly_get_nmod_poly(P,U,0,ctx))return 7;
 cout<<"regular projection "<<nmod_poly_degree(P)<<endl;nmod_poly_factor_t L;nmod_poly_factor_init(L);nmod_poly_factor(L,P);
 for(int i=0;i<L->num;i++){auto *T=L->p+i;int k=nmod_poly_degree(T);cout<<"factor "<<k<<" "<<L->exp[i];for(int j=0;j<=k;j++)cout<<" "<<nmod_poly_get_coeff_ui(T,j);cout<<endl;}
 for(auto *p:{C,D,E,A,B,G}){
  cout<<"terms "<<nmod_mpoly_length(p,ctx)<<endl;
  for(int j=0;j<nmod_mpoly_length(p,ctx);j++){ulong e[3];nmod_mpoly_get_term_exp_ui(e,p,j,ctx);cout<<e[0]<<" "<<e[1]<<" "<<e[2]<<" "<<nmod_mpoly_get_term_coeff_ui(p,j,ctx)<<endl;}
 }
}
