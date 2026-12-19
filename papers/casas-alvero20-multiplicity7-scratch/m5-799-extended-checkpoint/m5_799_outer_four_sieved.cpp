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
 string q3="(8*d^2+3*d*e)",q4="(-2*e)";
 auto cc=[&](string x){return "((5*"+q3+"+6*"+q4+"+192)*"+delta(x,12)+"+"+q3+"*"+delta(x,3)+"+"+q4+"*"+delta(x,4)+"+16*"+delta(x,5)+")";};
 F(D,aa("d")+"*"+bb("e")+"-"+aa("e")+"*"+bb("d"));
 F(M,bb("d")+"*"+cc("e")+"-"+bb("e")+"*"+cc("d"));
 F(N,aa("e")+"*"+cc("d")+"-"+aa("d")+"*"+cc("e"));
 F(A,aa("x"));F(B,bb("x"));F(H,cc("x"));
 nmod_mpoly_mul(R,A,M,C);nmod_mpoly_mul(S,B,N,C);nmod_mpoly_add(G,R,S,C);
 nmod_mpoly_mul(R,H,D,C);nmod_mpoly_add(G,G,R,C);
 F(X,"x-1");nmod_mpoly_mul(G,G,X,C);
 F(U,"3*x^4+7*e*x^3+(d^2-2*d*e)*x^2");
 F(T,"10*x");nmod_mpoly_mul(U,U,D,C);nmod_mpoly_mul(T,T,N,C);nmod_mpoly_add(U,U,T,C);nmod_mpoly_sub(U,U,M,C);
 F(V,"-5*x^3-4*e*x^2+(8*d*e-4*d^2)*x");nmod_mpoly_mul(V,V,D,C);nmod_mpoly_sub(V,V,N,C);
 if(!nmod_mpoly_resultant(A,U,G,0,C)||!nmod_mpoly_resultant(B,V,G,0,C))return 3;
 cout<<"resultants "<<nmod_mpoly_degree_si(A,1,C)<<" "<<nmod_mpoly_degree_si(A,2,C)<<" "<<nmod_mpoly_degree_si(B,1,C)<<" "<<nmod_mpoly_degree_si(B,2,C)<<endl;
 auto strip=[&](nmod_mpoly_t f){int i=0;for(;;){if(!nmod_mpoly_gcd(H,f,D,C))throw 4;if(nmod_mpoly_is_ui(H,C))return i;if(!nmod_mpoly_divides(Y,f,H,C))throw 5;nmod_mpoly_swap(f,Y,C);i++;}};
 int a=strip(A),b=strip(B);cout<<"saturation "<<a<<" "<<b<<" degrees "<<nmod_mpoly_degree_si(A,1,C)<<" "<<nmod_mpoly_degree_si(A,2,C)<<" "<<nmod_mpoly_degree_si(B,1,C)<<" "<<nmod_mpoly_degree_si(B,2,C)<<endl;
 if(!nmod_mpoly_gcd(H,A,B,C))return 6;
 cout<<"shared "<<nmod_mpoly_degree_si(H,1,C)<<" "<<nmod_mpoly_degree_si(H,2,C)<<endl;
 if(!nmod_mpoly_is_ui(H,C)){nmod_mpoly_print_pretty(H,v,C);cout<<endl;return 7;}
 nmod_mpoly_t J,L0,P0,P1,Z,Kt,gd;
 for(auto *f:{J,L0,P0,P1,Z,Kt,gd})nmod_mpoly_init(f,C);
 F(Kt,"5*"+q3+"+6*"+q4+"+192");nmod_mpoly_mul(Kt,Kt,D,C);
 F(X,"7");nmod_mpoly_mul(H,M,X,C);nmod_mpoly_add(Kt,Kt,H,C);
 F(X,"16");nmod_mpoly_mul(H,N,X,C);nmod_mpoly_add(Kt,Kt,H,C);
 auto addmul=[&](nmod_mpoly_t p,const nmod_mpoly_t k,string s){F(X,s);nmod_mpoly_mul(H,X,k,C);nmod_mpoly_add(p,p,H,C);};
 for(int i=0;i<4;i++){
  nmod_mpoly_zero(J,C);
  if(i==0){
   nmod_mpoly_set(J,N,C);addmul(J,D,"5*d^3+8*d^2*e+7*d*e^2+4*e^3");
  }else if(i==1){
   string u="(2*e-d)";
   addmul(J,Kt,u+"^12-1");addmul(J,D,"16*("+u+"^5-1)+"+q4+"*("+u+"^4-1)+"+q3+"*("+u+"^3-1)");
   addmul(J,M,u+"-1");addmul(J,N,u+"^2-1");F(X,u);nmod_mpoly_mul(J,J,X,C);
  }else{
   string u=i==2?"d":"e";
   addmul(J,Kt,"12*"+u+"^11");
   addmul(J,D,"80*"+u+"^4+4*"+q4+"*"+u+"^3+3*"+q3+"*"+u+"^2");
   nmod_mpoly_add(J,J,M,C);addmul(J,N,"2*"+u);
  }
  int stripped=strip(J);cout<<"case "<<i<<" degree "<<nmod_mpoly_degree_si(J,1,C)<<" "<<nmod_mpoly_degree_si(J,2,C)<<" stripped "<<stripped<<endl;
  if(!nmod_mpoly_resultant(P0,A,J,2,C)||!nmod_mpoly_resultant(P1,B,J,2,C)){cout<<"unavailable "<<i<<endl;continue;}
  nmod_poly_t a,b,g;nmod_poly_init(a,19);nmod_poly_init(b,19);nmod_poly_init(g,19);
  if(!nmod_mpoly_get_nmod_poly(a,P0,1,C)||!nmod_mpoly_get_nmod_poly(b,P1,1,C)){cout<<"extract fail "<<i<<endl;continue;}
  nmod_poly_gcd(g,a,b);cout<<"projection "<<i<<" "<<nmod_poly_degree(a)<<" "<<nmod_poly_degree(b)<<" "<<nmod_poly_degree(g)<<endl;
  nmod_poly_factor_t T;nmod_poly_factor_init(T);nmod_poly_factor(T,g);
  for(int j=0;j<T->num;j++){auto *q=T->p+j;int n=nmod_poly_degree(q);cout<<"factor "<<i<<" "<<n<<" "<<T->exp[j];for(int k=0;k<=n;k++)cout<<" "<<nmod_poly_get_coeff_ui(q,k);cout<<endl;}
  cout<<"constraint "<<i<<" "<<nmod_mpoly_length(J,C)<<endl;
  for(int j=0;j<nmod_mpoly_length(J,C);j++){ulong t[3];nmod_mpoly_get_term_exp_ui(t,J,j,C);cout<<t[1]<<" "<<t[2]<<" "<<nmod_mpoly_get_term_coeff_ui(J,j,C)<<endl;}
  nmod_poly_factor_clear(T);nmod_poly_clear(a);nmod_poly_clear(b);nmod_poly_clear(g);
 }
 for(auto *f:{A,B,D}){
  cout<<"terms "<<nmod_mpoly_length(f,C)<<endl;
  for(int i=0;i<nmod_mpoly_length(f,C);i++){ulong g[3];nmod_mpoly_get_term_exp_ui(g,f,i,C);cout<<g[1]<<" "<<g[2]<<" "<<nmod_mpoly_get_term_coeff_ui(f,i,C)<<endl;}
 }
}
