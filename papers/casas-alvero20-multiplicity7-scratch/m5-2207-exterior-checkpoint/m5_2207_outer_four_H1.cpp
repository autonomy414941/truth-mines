#include <flint/nmod_poly.h>
#include <flint/nmod_mpoly.h>
#include <flint/nmod_poly_factor.h>
#include <iostream>
#include <string>
using namespace std;
int main(){
 nmod_mpoly_ctx_t C;nmod_mpoly_ctx_init(C,3,ORD_LEX,19);
 const char *v[]={"x","d","e"};
 nmod_mpoly_t A,B,H,M,N,X,G,D,R,S,W,T,Y,U,V;
 for(auto *p:{A,B,H,M,N,X,G,D,R,S,W,T,Y,U,V})nmod_mpoly_init(p,C);
 auto F=[&](nmod_mpoly_t p,string s){if(nmod_mpoly_set_str_pretty(p,s.c_str(),v,C))throw 2;};
 auto delta=[](string x,int n){string y="(1";for(int i=1;i<n;i++)y+="+"+x+"^"+to_string(i);return y+")";};
 auto aa=[&](string x){return "(7*"+delta(x,12)+"+1)";};
 auto bb=[&](string x){return "(16*"+delta(x,12)+"+"+delta(x,2)+")";};
 string q3="(17*d^2+4*d*e)",q4="(10*e)";
 auto cc=[&](string x){return "((5*"+q3+"+6*"+q4+"+180)*"+delta(x,12)+"+"+q3+"*"+delta(x,3)+"+"+q4+"*"+delta(x,4)+"+15*"+delta(x,5)+")";};
 F(D,aa("d")+"*"+bb("e")+"-"+aa("e")+"*"+bb("d"));
 F(M,bb("d")+"*"+cc("e")+"-"+bb("e")+"*"+cc("d"));
 F(N,aa("e")+"*"+cc("d")+"-"+aa("d")+"*"+cc("e"));
 F(A,aa("x"));F(B,bb("x"));F(H,cc("x"));
 nmod_mpoly_mul(R,A,M,C);nmod_mpoly_mul(S,B,N,C);nmod_mpoly_add(G,R,S,C);
 nmod_mpoly_mul(R,H,D,C);nmod_mpoly_add(G,G,R,C);
 F(X,"x-1");nmod_mpoly_mul(G,G,X,C);
 F(U,"4*x^4+3*e*x^3+(14*d^2+10*d*e)*x^2");
 F(T,"10*x");nmod_mpoly_mul(U,U,D,C);nmod_mpoly_mul(T,T,N,C);nmod_mpoly_add(U,U,T,C);nmod_mpoly_sub(U,U,M,C);
 F(V,"6*x^3+e*x^2+(d^2+17*d*e)*x");nmod_mpoly_mul(V,V,D,C);nmod_mpoly_sub(V,V,N,C);

 // G is D times the root polynomial, including x=1.
 F(X,"x-e");
 if(!nmod_mpoly_divides(U,G,X,C))return 11;
 F(X,"x");nmod_mpoly_mul(U,U,X,C);
 F(T,"7*e+13*x");
 nmod_mpoly_struct* subst[]={T,nullptr,nullptr};
 nmod_mpoly_t vv,dd,ee,HH;
 for(auto *p:{vv,dd,ee,HH})nmod_mpoly_init(p,C);
 F(dd,"d");F(ee,"e");subst[1]=dd;subst[2]=ee;
 if(!nmod_mpoly_compose_nmod_mpoly(vv,G,subst,C,C))return 12;
 nmod_mpoly_mul(vv,vv,T,C);
 cout<<"H1 input degrees "<<nmod_mpoly_degree_si(U,0,C)<<" "<<nmod_mpoly_degree_si(vv,0,C)<<endl;
 if(!nmod_mpoly_resultant(HH,U,vv,0,C))return 13;
 cout<<"H1 resultant degrees "<<nmod_mpoly_degree_si(HH,1,C)<<" "<<nmod_mpoly_degree_si(HH,2,C)<<endl;
 for(;;){if(!nmod_mpoly_gcd(H,HH,D,C))return 14;if(nmod_mpoly_is_ui(H,C))break;if(!nmod_mpoly_divides(Y,HH,H,C))return 15;nmod_mpoly_swap(HH,Y,C);}
 cout<<"H1 saturation "<<nmod_mpoly_length(HH,C)<<" "<<nmod_mpoly_degree_si(HH,1,C)<<" "<<nmod_mpoly_degree_si(HH,2,C)<<endl;
 cout<<"terms "<<nmod_mpoly_length(HH,C)<<endl;
 for(int i=0;i<nmod_mpoly_length(HH,C);i++){ulong g[3];nmod_mpoly_get_term_exp_ui(g,HH,i,C);cout<<g[1]<<" "<<g[2]<<" "<<nmod_mpoly_get_term_coeff_ui(HH,i,C)<<endl;}
}
