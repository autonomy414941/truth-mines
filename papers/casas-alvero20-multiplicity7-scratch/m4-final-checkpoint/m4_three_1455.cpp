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
#include <flint/fq_nmod_mpoly.h>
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
     if(v1.zero()){if(v0.zero())cout<<"denominator "<<db<<endl;continue;}
     F d;acc(d,mul(v0,inv(v1)),-1);if(d.zero())continue;
     auto Q=coeff(d);
     if(!eval(Q,b).zero()||!eval(Q,c).zero()||!eval(Q,d).zero()||Q[12].zero())continue;
     fq_nmod_poly_zero(A,Kbase);for(int i=0;i<=12;i++)fq_nmod_poly_set_coeff(A,i,Q[i].x,Kbase);
     fq_nmod_poly_derivative(B,A,Kbase);fq_nmod_poly_gcd(G,A,B,Kbase);
     int rep=fq_nmod_poly_degree(G,Kbase);
     fq_nmod_poly_shift_left(A,A,1,Kbase);
     cout<<"actual "<<db<<" repeated "<<rep<<" aliases "<<(b==o)<<(c==o)<<(d==o)<<(b==c)<<(b==d)<<(c==d)<<" two-weight";
     int weight_degree[3];bool grouped[3];
     for(int k=0;k<3;k++){
      int a[]={16,15,13},q[]={4,5,7};F c0;acc(c0,d,a[k]);F c1(q[k]);
      fq_nmod_poly_zero(B,Kbase);fq_nmod_poly_set_coeff(B,0,c0.x,Kbase);fq_nmod_poly_set_coeff(B,1,c1.x,Kbase);
      fq_nmod_poly_compose(G,A,B,Kbase);fq_nmod_poly_gcd(G,A,G,Kbase);
      auto n=fq_nmod_poly_degree(G,Kbase);
      bool only=false;if(n==1){F e;fq_nmod_poly_get_coeff(e.x,G,0,Kbase);add(e,d);only=e.zero();}
      cout<<" "<<n<<":"<<only;weight_degree[k]=n;grouped[k]=only;
     }
     cout<<endl;
     auto emit=[&](int mask,const F&u,const F&v){
      cout<<"GROUP "<<mask<<" "<<db;
      for(int i=0;i<=db;i++)cout<<" "<<nmod_poly_get_coeff_ui(mod,i);
      for(auto &x:{b,c,d,u,v})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(x.x,j);
      cout<<endl;
     };
     auto linear=[&](const fq_nmod_poly_t A,int mask){
      vector<F> v;if(fq_nmod_poly_degree(A,Kbase)<1)return v;
      fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F u;fq_nmod_poly_factor(W,u.x,A,Kbase);
      for(int i=0;i<W->num;i++){int d0=fq_nmod_poly_degree(W->poly+i,Kbase);if(d0==1){F t,q;fq_nmod_poly_get_coeff(t.x,W->poly+i,0,Kbase);acc(q,t,-1);v.push_back(q);}else cout<<"H2 extension "<<mask<<" "<<db<<" "<<d0<<endl;}
      fq_nmod_poly_factor_clear(W,Kbase);return v;
     };
     F ct=c,dt=d;
     for(int k=0;k<2;k++)if(grouped[k]&&rep==0){
      F w;acc(w,dt,-1);add(w,ct);
      fq_nmod_poly_zero(B,Kbase);F y=mul(dt,dt);
      if(!k){acc(y,mul(w,w),4);fq_nmod_poly_set_coeff(B,0,y.x,Kbase);y=F();acc(y,dt,-2);fq_nmod_poly_set_coeff(B,1,y.x,Kbase);fq_nmod_poly_set_coeff(B,2,o.x,Kbase);}
      else {y=F();acc(y,mul(ct,ct),7);acc(y,mul(ct,dt),5);fq_nmod_poly_set_coeff(B,0,y.x,Kbase);y=F();acc(y,dt,-5);fq_nmod_poly_set_coeff(B,1,y.x,Kbase);y=F(-7);fq_nmod_poly_set_coeff(B,2,y.x,Kbase);}
      fq_nmod_poly_gcd(G,A,B,Kbase);cout<<"H2 "<<k<<" "<<fq_nmod_poly_degree(G,Kbase)<<endl;
      if(!Q[0].zero())for(const auto&u:linear(G,k?2255:367))emit(k?2255:367,u,z);
     }
     fq_nmod_mpoly_ctx_t ctx;fq_nmod_mpoly_ctx_init(ctx,2,ORD_LEX,Kbase);
     fq_nmod_mpoly_t P,S,T,L,Cc,Res;for(auto *q:{P,S,T,L,Cc,Res})fq_nmod_mpoly_init(q,ctx);
     ulong ex[2]={0,0};
     for(int i=0;i<=13;i++){F t;fq_nmod_poly_get_coeff(t.x,A,i,Kbase);ex[1]=i;fq_nmod_mpoly_set_coeff_fq_nmod_ui(P,t.x,ex,ctx);}
     if(rep==0&&grouped[2]){
      fq_nmod_mpoly_zero(S,ctx);ex[0]=0;ex[1]=2;F y(-2);fq_nmod_mpoly_set_coeff_fq_nmod_ui(S,y.x,ex,ctx);
      ex[1]=1;y=F();acc(y,dt,4);fq_nmod_mpoly_set_coeff_fq_nmod_ui(S,y.x,ex,ctx);
      ex[1]=0;ex[0]=2;y=F(-9);fq_nmod_mpoly_set_coeff_fq_nmod_ui(S,y.x,ex,ctx);
      ex[0]=1;y=F();acc(y,dt,-1);fq_nmod_mpoly_set_coeff_fq_nmod_ui(S,y.x,ex,ctx);
      ex[0]=0;y=F();acc(y,mul(ct,ct),5);acc(y,mul(ct,dt),9);acc(y,mul(dt,dt),-6);fq_nmod_mpoly_set_coeff_fq_nmod_ui(S,y.x,ex,ctx);
      if(fq_nmod_mpoly_resultant(Res,P,S,1,ctx)&&fq_nmod_mpoly_get_fq_nmod_poly(B,Res,0,ctx)){fq_nmod_poly_gcd(G,A,B,Kbase);cout<<"H2 2 "<<fq_nmod_poly_degree(G,Kbase)<<endl;
       if(!Q[0].zero())for(const auto&u:linear(G,3183)){
        fq_nmod_poly_zero(B,Kbase);F q(-2);fq_nmod_poly_set_coeff(B,2,q.x,Kbase);q=F();acc(q,dt,4);fq_nmod_poly_set_coeff(B,1,q.x,Kbase);
        q=F();acc(q,mul(ct,ct),5);acc(q,mul(ct,dt),9);acc(q,mul(dt,dt),-6);acc(q,mul(dt,u),-1);acc(q,mul(u,u),-9);fq_nmod_poly_set_coeff(B,0,q.x,Kbase);
        fq_nmod_poly_gcd(G,A,B,Kbase);for(const auto&v:linear(G,3183))emit(3183,u,v);
       }
      }
      else cout<<"H2 2 unavailable"<<endl;
     }
     ex[0]=1;ex[1]=0;F k3(3);fq_nmod_mpoly_set_coeff_fq_nmod_ui(L,k3.x,ex,ctx);
     ex[0]=0;ex[1]=1;F k2(2);fq_nmod_mpoly_set_coeff_fq_nmod_ui(L,k2.x,ex,ctx);
     ex[1]=0;F y;acc(y,dt,-4);fq_nmod_mpoly_set_coeff_fq_nmod_ui(L,y.x,ex,ctx);
     for(int i=13;i>=0;i--){
      fq_nmod_mpoly_mul(T,S,L,ctx);
      F v;fq_nmod_poly_get_coeff(v.x,A,i,Kbase);
      if(i==13)fq_nmod_mpoly_zero(T,ctx);
      fq_nmod_mpoly_add_fq_nmod(S,T,v.x,ctx);
     }
     if(fq_nmod_mpoly_resultant(Res,P,S,1,ctx)&&fq_nmod_mpoly_get_fq_nmod_poly(B,Res,0,ctx)){
      fq_nmod_poly_gcd(G,A,B,Kbase);
      auto xr=linear(G,1455);for(const auto &r:xr){
 fq_nmod_poly_zero(B,Kbase);F v;acc(v,r,3);acc(v,dt,-4);fq_nmod_poly_set_coeff(B,0,v.x,Kbase);fq_nmod_poly_set_coeff(B,1,k2.x,Kbase);
 fq_nmod_poly_t U;fq_nmod_poly_init(U,Kbase);fq_nmod_poly_compose(U,A,B,Kbase);fq_nmod_poly_gcd(U,A,U,Kbase);
 for(const auto &s:linear(U,1455)){
  F t;acc(t,r,3);acc(t,s,2);acc(t,dt,-4);
  cout<<"TRIPLE "<<db<<" "<<rep<<" "<<Q[0].zero();
  for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
  for(auto &y:{b,c,d,r,t,s})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(y.x,j);
  cout<<endl;
 }
 fq_nmod_poly_clear(U,Kbase);
}
if(fq_nmod_poly_degree(G,Kbase)==1){
       F y;fq_nmod_poly_get_coeff(y.x,G,0,Kbase);F r;acc(r,y,-1);
       if(r==dt){
        fq_nmod_poly_zero(B,Kbase);y=F();acc(y,dt,-1);fq_nmod_poly_set_coeff(B,0,y.x,Kbase);fq_nmod_poly_set_coeff(B,1,k2.x,Kbase);
        fq_nmod_poly_compose(G,A,B,Kbase);fq_nmod_poly_gcd(G,A,G,Kbase);
        cout<<"1455-group "<<fq_nmod_poly_degree(G,Kbase)<<endl;
        if(fq_nmod_poly_degree(G,Kbase)==1&&!Q[0].zero()&&rep==0){
         fq_nmod_poly_zero(B,Kbase);F q(-1);fq_nmod_poly_set_coeff(B,2,q.x,Kbase);q=F();acc(q,dt,2);fq_nmod_poly_set_coeff(B,1,q.x,Kbase);
         q=F();acc(q,mul(ct,ct),-1);acc(q,mul(ct,dt),2);acc(q,mul(dt,dt),-2);fq_nmod_poly_set_coeff(B,0,q.x,Kbase);
         fq_nmod_poly_gcd(G,A,B,Kbase);cout<<"1455-H2 "<<fq_nmod_poly_degree(G,Kbase)<<endl;
         for(const auto&u:linear(G,1455))emit(1455,u,z);
        }

       }
       else cout<<"1455-other"<<endl;
      }else cout<<"1455-degree "<<fq_nmod_poly_degree(G,Kbase)<<endl;
     }else cout<<"1455-unavailable"<<endl;
     for(auto *q:{P,S,T,L,Cc,Res})fq_nmod_mpoly_clear(q,ctx);
     fq_nmod_mpoly_ctx_clear(ctx);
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
