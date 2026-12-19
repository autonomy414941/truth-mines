#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mpoly.h>
#include <iostream>
#include <string>
using namespace std;
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <vector>
#include <cassert>
fq_nmod_ctx_t Kbase;
int p(int x){x%=19;return x<0?x+19:x;}
struct F {
 fq_nmod_t x;
 F(){fq_nmod_init(x,Kbase);}
 explicit F(int n):F(){fq_nmod_set_ui(x,p(n),Kbase);}
 F(const F &y):F(){fq_nmod_set(x,y.x,Kbase);}
 F(F&&y):F(){fq_nmod_swap(x,y.x,Kbase);}
 ~F(){fq_nmod_clear(x,Kbase);}
 F& operator=(const F& a){if(this!=&a)fq_nmod_set(x,a.x,Kbase);return *this;}
 F& operator=(F&& a){if(this!=&a)fq_nmod_swap(x,a.x,Kbase);return *this;}
 bool zero()const{return fq_nmod_is_zero(x,Kbase);}
 bool operator==(const F& b)const{return fq_nmod_equal(x,b.x,Kbase);}
};
F mul(const F&a,const F&b){F r;if(!a.zero()&&!b.zero())fq_nmod_mul(r.x,a.x,b.x,Kbase);return r;}
F inv(const F&a){F r;fq_nmod_inv(r.x,a.x,Kbase);return r;}
F fp(const F&a,int k){F r;fq_nmod_pow_ui(r.x,a.x,k,Kbase);return r;}
void add(F&a,const F&b){if(!b.zero())fq_nmod_add(a.x,a.x,b.x,Kbase);}
void acc(F&a,const F&b,int n){if(p(n)&&!b.zero()){F t;fq_nmod_mul_ui(t.x,b.x,p(n),Kbase);add(a,t);}}
void specialize(fq_nmod_poly_t P,const nmod_mpoly_t A,const nmod_mpoly_ctx_t M,const F&b){
 long m=nmod_mpoly_degree_si(A,0,M);
 vector<F> v(m+1);v[0]=F(1);for(int j=1;j<=m;j++)v[j]=mul(v[j-1],b);
 vector<F> w(nmod_mpoly_degree_si(A,1,M)+1);
 for(long i=0;i<nmod_mpoly_length(A,M);i++){
  ulong e[3];nmod_mpoly_get_term_exp_ui(e,A,i,M);assert(e[2]==0);acc(w[e[1]],v[e[0]],nmod_mpoly_get_term_coeff_ui(A,i,M));
 }
 for(int j=0;j<(int)w.size();j++)fq_nmod_poly_set_coeff(P,j,w[j].x,Kbase);
}
void atlas(const nmod_mpoly_t Qb,const nmod_mpoly_t Qc,const nmod_mpoly_ctx_t M,const nmod_poly_t mod){
 fq_nmod_ctx_init_modulus(Kbase,mod,"v");
 {
  F b,o(1),z;fq_nmod_gen(b.x,Kbase);int db=nmod_poly_degree(mod);
  if(!(b==o)&&!b.zero()){
   fq_nmod_poly_t A,B,G;fq_nmod_poly_init(A,Kbase);fq_nmod_poly_init(B,Kbase);fq_nmod_poly_init(G,Kbase);
   specialize(A,Qb,M,b);specialize(B,Qc,M,b);
   fq_nmod_poly_gcd(G,A,B,Kbase);
   if(fq_nmod_poly_degree(G,Kbase)>=1){
    fq_nmod_poly_factor_t U;fq_nmod_poly_factor_init(U,Kbase);F v;fq_nmod_poly_factor(U,v.x,G,Kbase);
    for(int j=0;j<U->num;j++){
     int dc=fq_nmod_poly_degree(U->poly+j,Kbase);
     if(dc!=1){cout<<"extension "<<db<<" "<<dc<<endl;continue;}
     F c0,c;fq_nmod_poly_get_coeff(c0.x,U->poly+j,0,Kbase);acc(c,c0,-1);
     if(c.zero())continue;
     auto coeff=[&](F a){ vector<F> Q(13);F q1,q2,q3;acc(q3,a,-11);acc(q2,mul(c,a),15);acc(q2,mul(c,c),2);acc(q1,mul(q2,b),-9);acc(q1,mul(mul(b,b),a),1);acc(q1,fp(b,3),6);
      Q[12]=F(6);acc(Q[12],q1,7);acc(Q[12],q2,16);acc(Q[12],q3,5);
      Q[0]=F(-7);acc(Q[0],q1,-8);acc(Q[0],q2,-17);acc(Q[0],q3,-6);Q[1]=q1;Q[2]=q2;Q[3]=q3;Q[4]=o;return Q;};
     auto eval=[&](const vector<F>&q,const F&x){F y;for(int i=12;i>=0;i--){y=mul(y,x);add(y,q[i]);}return y;};
     F v0=eval(coeff(z),b),v1=eval(coeff(o),b);acc(v1,v0,-1);
     if(v1.zero()){
      if(!v0.zero())continue;
      v0=eval(coeff(z),c);v1=eval(coeff(o),c);acc(v1,v0,-1);
      if(v1.zero()){if(v0.zero())cout<<"denominator "<<db<<endl;continue;}
     }
     F d;acc(d,mul(v0,inv(v1)),-1);if(d.zero())continue;
     auto Q=coeff(d);
     if(!eval(Q,b).zero()||!eval(Q,c).zero()||!eval(Q,d).zero()||Q[12].zero())continue;
     fq_nmod_poly_zero(A,Kbase);for(int i=0;i<=12;i++)fq_nmod_poly_set_coeff(A,i,Q[i].x,Kbase);
     fq_nmod_poly_derivative(B,A,Kbase);fq_nmod_poly_gcd(G,A,B,Kbase);
     int rep=fq_nmod_poly_degree(G,Kbase);
     fq_nmod_poly_shift_left(A,A,1,Kbase);
     cout<<"actual "<<db<<" repeated "<<rep<<" aliases "<<(b==o)<<(c==o)<<(d==o)<<(b==c)<<(b==d)<<(c==d)<<" two-weight";
     bool grouped2255=false;
     for(int k=0;k<3;k++){
      int a[]={16,15,13},q[]={4,5,7};F c0;acc(c0,d,a[k]);F c1(q[k]);
      fq_nmod_poly_zero(B,Kbase);fq_nmod_poly_set_coeff(B,0,c0.x,Kbase);fq_nmod_poly_set_coeff(B,1,c1.x,Kbase);
      fq_nmod_poly_compose(G,A,B,Kbase);fq_nmod_poly_gcd(G,A,G,Kbase);
      auto n=fq_nmod_poly_degree(G,Kbase);
      bool only=false;if(n==1){F e;fq_nmod_poly_get_coeff(e.x,G,0,Kbase);add(e,d);only=e.zero();}
      cout<<" "<<n<<":"<<only;if(k==1)grouped2255=only;
      if(k==2&&n>0){
       fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F vv;fq_nmod_poly_factor(W,vv.x,G,Kbase);
       for(int i=0;i<W->num;i++){
        int h=fq_nmod_poly_degree(W->poly+i,Kbase);
        if(h!=1||rep||Q[0].zero()){cout<<"\nSPECIAL "<<db<<" "<<h<<" "<<rep<<" "<<Q[0].zero()<<endl;continue;}
        F rr,ss;fq_nmod_poly_get_coeff(rr.x,W->poly+i,0,Kbase);F high;acc(high,rr,-1);
        acc(ss,d,13);acc(ss,high,7);
        cout<<"\nPAIR "<<db;
        for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
        for(auto &y:{b,c,d,high,ss})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(y.x,j);
        cout<<endl;
       }
       fq_nmod_poly_factor_clear(W,Kbase);
      }
     }
     cout<<endl;
     if(grouped2255&&rep==0){
      F H3;acc(H3,fp(b,3),-2);acc(H3,mul(fp(b,2),d),6);acc(H3,mul(b,fp(c,2)),6);acc(H3,mul(mul(b,c),d),7);
      acc(H3,fp(c,3),8);acc(H3,mul(fp(c,2),d),8);acc(H3,mul(c,fp(d,2)),-2);acc(H3,fp(d,3),7);
      F alt;acc(alt,d,2);acc(alt,c,-1);
      bool altok=!(alt==c)&&(alt.zero()||eval(Q,alt).zero());
      cout<<"2255 "<<!H3.zero()<<" "<<altok<<endl;
      if(H3.zero()||altok){
       cout<<"DATA "<<db;
       for(int i=0;i<=db;i++)cout<<" "<<nmod_poly_get_coeff_ui(mod,i);
       for(auto &y: {b,c,d})for(int i=0;i<db;i++)cout<<" "<<nmod_poly_get_coeff_ui(y.x,i);
       cout<<endl;
      }
     }
    }
    fq_nmod_poly_factor_clear(U,Kbase);
   }
   fq_nmod_poly_clear(A,Kbase);fq_nmod_poly_clear(B,Kbase);fq_nmod_poly_clear(G,Kbase);
  }
 }
 fq_nmod_ctx_clear(Kbase);
}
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
 for(int i=0;i<T->num;i++){cout<<"factor "<<i<<" degree "<<nmod_poly_degree(T->p+i)<<" exp "<<T->exp[i]<<endl;atlas(B,C,ctx,T->p+i);}
 cout<<endl;
}
