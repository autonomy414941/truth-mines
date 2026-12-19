#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mpoly.h>
#include <iostream>
#include <string>
using namespace std;
int main(){
 nmod_mpoly_ctx_t ctx;nmod_mpoly_ctx_init(ctx,3,ORD_LEX,19);
 nmod_mpoly_t B,C,D,R,S,U,G,b; for(auto *p:{B,C,D,R,S,U,G,b})nmod_mpoly_init(p,ctx);
 const char *v[]={"b","c","d"};
 string q3="(-11*d)",q2="(15*c*d+2*c^2)",q1="(-9*"+q2+"*b+d*b^2+6*b^3)";
 string L="(7*"+q1+"+16*"+q2+"+5*"+q3+"+6)",q0="(-8*"+q1+"-17*"+q2+"-6*"+q3+"-7)";
 auto Q=[&](string x){return L+"*"+x+"^12+"+x+"^4+"+q3+"*"+x+"^3+"+q2+"*"+x+"^2+"+q1+"*"+x+"+"+q0;};
 int i=0;for(auto *p:{B,C,D}){string s=Q(v[i++]);if(nmod_mpoly_set_str_pretty(p,s.c_str(),v,ctx))return 2;}
 if(!nmod_mpoly_resultant(R,B,C,2,ctx)||!nmod_mpoly_resultant(S,B,D,2,ctx))return 3;
 cout<<"first two resultants "<<nmod_mpoly_degree_si(R,0,ctx)<<","<<nmod_mpoly_degree_si(R,1,ctx)<<"  "<<nmod_mpoly_degree_si(S,0,ctx)<<","<<nmod_mpoly_degree_si(S,1,ctx)<<endl;
 if(!nmod_mpoly_gcd(G,R,S,ctx))return 4;
 cout<<"common factors degree "<<nmod_mpoly_degree_si(G,0,ctx)<<","<<nmod_mpoly_degree_si(G,1,ctx)<<endl;
 nmod_mpoly_print_pretty(G,v,ctx);cout<<endl;
 if(!nmod_mpoly_divides(B,R,G,ctx)||!nmod_mpoly_divides(C,S,G,ctx))return 5;
 if(!nmod_mpoly_resultant(U,B,C,1,ctx)){cout<<"regular resultant refused"<<endl;return 6;}
 nmod_poly_t P;nmod_poly_init(P,19);
 if(!nmod_mpoly_get_nmod_poly(P,U,0,ctx))return 7;
 cout<<"regular resultant degree "<<nmod_poly_degree(P)<<endl;
 nmod_poly_factor_t T;nmod_poly_factor_init(T);nmod_poly_factor(T,P);
 for(int i=0;i<T->num;i++)cout<<nmod_poly_degree(T->p+i)<<":"<<T->exp[i]<<" ";
 cout<<endl;
}
