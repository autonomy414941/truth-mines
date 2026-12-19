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
int main(){
 string typ;int db,no=0;
 while(cin>>typ>>db){
  nmod_poly_t mod;nmod_poly_init(mod,19);
  for(int j=0,k;j<=db;j++){cin>>k;nmod_poly_set_coeff_ui(mod,j,k);}
  fq_nmod_ctx_init_modulus(Kbase,mod,"a");
  {
   F b,c,d,o(1),z;
   for(F*q:{&b,&c,&d})for(int j=0,k;j<db;j++){cin>>k;nmod_poly_set_coeff_ui(q->x,j,k);}
   fq_nmod_poly_t A,B,G;fq_nmod_poly_init(A,Kbase);fq_nmod_poly_init(B,Kbase);fq_nmod_poly_init(G,Kbase);
   cout<<"chart "<<no++<<" "<<typ<<endl;
     auto coeff=[&](F a){ vector<F> Q(13);F q1,q2,q3;acc(q3,a,-11);acc(q2,mul(c,a),15);acc(q2,mul(c,c),2);acc(q1,mul(q2,b),-9);acc(q1,mul(mul(b,b),a),1);acc(q1,fp(b,3),6);
      Q[12]=F(6);acc(Q[12],q1,7);acc(Q[12],q2,16);acc(Q[12],q3,5);
      Q[0]=F(-7);acc(Q[0],q1,-8);acc(Q[0],q2,-17);acc(Q[0],q3,-6);Q[1]=q1;Q[2]=q2;Q[3]=q3;Q[4]=o;return Q;};
     auto eval=[&](const vector<F>&q,const F&x){F y;for(int i=12;i>=0;i--){y=mul(y,x);add(y,q[i]);}return y;};
     auto Q=coeff(d);
     if(Q[12].zero()){cout<<"discard zero top"<<endl;continue;}
     if((!b.zero()&&!eval(Q,b).zero())||(!c.zero()&&!eval(Q,c).zero())||(!d.zero()&&!eval(Q,d).zero()))return 6;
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
      if(k==0&&n>0){
       fq_nmod_poly_factor_t W;fq_nmod_poly_factor_init(W,Kbase);F vv;fq_nmod_poly_factor(W,vv.x,G,Kbase);
       for(int i=0;i<W->num;i++){
        int h=fq_nmod_poly_degree(W->poly+i,Kbase);
        if(h!=1||rep||Q[0].zero()){cout<<"\nSPECIAL "<<db<<" "<<h<<" "<<rep<<" "<<Q[0].zero()<<endl;continue;}
        F rr,ss;fq_nmod_poly_get_coeff(rr.x,W->poly+i,0,Kbase);F high;acc(high,rr,-1);
        acc(ss,d,16);acc(ss,high,4);
        cout<<"\nPAIR "<<db;
        for(int j=0;j<=db;j++)cout<<" "<<nmod_poly_get_coeff_ui(mod,j);
        for(auto &y:{b,c,d,high,ss})for(int j=0;j<db;j++)cout<<" "<<nmod_poly_get_coeff_ui(y.x,j);
        cout<<endl;
       }
       fq_nmod_poly_factor_clear(W,Kbase);
      }
     }
     cout<<endl;
   fq_nmod_poly_clear(A,Kbase);fq_nmod_poly_clear(B,Kbase);fq_nmod_poly_clear(G,Kbase);
  }
  fq_nmod_ctx_clear(Kbase);nmod_poly_clear(mod);
 }
}
