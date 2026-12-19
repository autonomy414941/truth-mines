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
 if(!nmod_mpoly_resultant(A,U,G,0,C)||!nmod_mpoly_resultant(B,V,G,0,C))return 3;
 cout<<"resultants "<<nmod_mpoly_degree_si(A,1,C)<<" "<<nmod_mpoly_degree_si(A,2,C)<<" "<<nmod_mpoly_degree_si(B,1,C)<<" "<<nmod_mpoly_degree_si(B,2,C)<<endl;
 auto strip=[&](nmod_mpoly_t f){int i=0;for(;;){if(!nmod_mpoly_gcd(H,f,D,C))throw 4;if(nmod_mpoly_is_ui(H,C))return i;if(!nmod_mpoly_divides(Y,f,H,C))throw 5;nmod_mpoly_swap(f,Y,C);i++;}};
 int a=strip(A),b=strip(B);cout<<"saturation "<<a<<" "<<b<<" degrees "<<nmod_mpoly_degree_si(A,1,C)<<" "<<nmod_mpoly_degree_si(A,2,C)<<" "<<nmod_mpoly_degree_si(B,1,C)<<" "<<nmod_mpoly_degree_si(B,2,C)<<endl;
 if(!nmod_mpoly_gcd(H,A,B,C))return 6;
 cout<<"shared "<<nmod_mpoly_degree_si(H,1,C)<<" "<<nmod_mpoly_degree_si(H,2,C)<<endl;
 if(!nmod_mpoly_is_ui(H,C)){nmod_mpoly_print_pretty(H,v,C);cout<<endl;return 7;}
 for(auto *f:{A,B,D}){cout<<"terms "<<nmod_mpoly_length(f,C)<<endl;for(int i=0;i<nmod_mpoly_length(f,C);i++){ulong g[3];nmod_mpoly_get_term_exp_ui(g,f,i,C);cout<<g[1]<<" "<<g[2]<<" "<<nmod_mpoly_get_term_coeff_ui(f,i,C)<<endl;}}
}
