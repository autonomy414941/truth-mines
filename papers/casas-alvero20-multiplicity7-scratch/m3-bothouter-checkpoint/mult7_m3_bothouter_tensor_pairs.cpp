#include <flint/fmpz.h>
#include <flint/fq_nmod.h>
#include <flint/nmod_poly.h>
#include <array>
#include <vector>
#include <map>
#include <set>
#include <fstream>
#include <iostream>
#include <algorithm>
using namespace std;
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
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <numeric>
int main(){
 int typ,d,no=-1;
 while(cin>>typ>>d){
  ++no;
  nmod_poly_t P;nmod_poly_init(P,19);for(int i=0,k;i<=d;i++){cin>>k;nmod_poly_set_coeff_ui(P,i,k);}
  fq_nmod_ctx_init_modulus(Kbase,P,"a");
  {
   F z,o(1),b,c;fq_nmod_gen(z.x,Kbase);
   if(typ)b=o;else b=z;
   for(int j=0,k;j<d;j++){cin>>k;nmod_poly_set_coeff_ui(c.x,j,k);}
   F q1,q2,q0(-6),lam(5);
   acc(q1,mul(b,c),14);acc(q1,mul(b,b),12);acc(q2,c,-10);
   acc(q0,q1,-8);acc(q0,q2,-17);acc(lam,q1,7);acc(lam,q2,16);
   fq_nmod_poly_t A;fq_nmod_poly_init(A,Kbase);
   fq_nmod_poly_set_coeff(A,0,q0.x,Kbase);fq_nmod_poly_set_coeff(A,1,q1.x,Kbase);
   fq_nmod_poly_set_coeff(A,2,q2.x,Kbase);fq_nmod_poly_set_coeff(A,3,o.x,Kbase);fq_nmod_poly_set_coeff(A,12,lam.x,Kbase);
   fq_nmod_poly_factor_t B;fq_nmod_poly_factor_init(B,Kbase);F unit;
   fq_nmod_poly_factor(B,unit.x,A,Kbase);
   auto der=[&](F t){F v=q1;acc(v,mul(lam,fp(t,11)),12);acc(v,mul(t,q2),2);acc(v,fp(t,2),3);return v;};
   auto Q=[&](F t){F v=q0;add(v,mul(lam,fp(t,12)));add(v,fp(t,3));add(v,mul(q2,fp(t,2)));add(v,mul(q1,t));return v;};
   if(!(Q(o).zero()&&Q(b).zero()&&Q(c).zero()))return 5;
   if(no==4||no==6||no==7||no==10){
    int bidx=1,cidx=1;vector<int> kind;vector<fq_nmod_poly_struct> P(13);
    for(int i=0;i<13;i++)fq_nmod_poly_init(&P[i],Kbase);
    kind.push_back(-1);kind.push_back(-1);fq_nmod_poly_set_coeff(&P[1],0,o.x,Kbase);
    if(!(b==o)){bidx=kind.size();fq_nmod_poly_set_coeff(&P[bidx],0,b.x,Kbase);kind.push_back(-1);}
    if(c==b)cidx=bidx;else if(!(c==o)){cidx=kind.size();fq_nmod_poly_set_coeff(&P[cidx],0,c.x,Kbase);kind.push_back(-1);}
    vector<int> deg,fac;for(int i=0;i<B->num;i++)if(fq_nmod_poly_degree(B->poly+i,Kbase)>1){fac.push_back(i);deg.push_back(fq_nmod_poly_degree(B->poly+i,Kbase));}
    if(deg.size()!=2||gcd(deg[0],deg[1])!=1)return 3;
    fmpz_t q;fmpz_init(q);fmpz_set_ui(q,19);fmpz_pow_ui(q,q,d);
    for(int i=0;i<B->num;i++){
     int l=fq_nmod_poly_degree(B->poly+i,Kbase);
     if(l==1){F x,y;fq_nmod_poly_get_coeff(x.x,B->poly+i,0,Kbase);acc(y,x,-1);if(y==o||y==b||y==c)continue;
      fq_nmod_poly_set_coeff(&P[kind.size()],0,y.x,Kbase);kind.push_back(-1);continue;}
     int k=(i==fac[0]?0:1),ii=kind.size();fq_nmod_poly_set_coeff(&P[ii],1,o.x,Kbase);kind.push_back(k);
     for(int j=1;j<l;j++){fq_nmod_poly_powmod_fmpz_binexp(&P[ii+j],&P[ii+j-1],q,B->poly+i,Kbase);kind.push_back(k);}
    }
    if(kind.size()!=13)return 4;
    cout<<"TABLE "<<no<<" "<<d*deg[0]*deg[1]<<" "<<bidx<<" "<<cidx<<endl;
    auto emit=[&](const F&v){for(int i=0;i<d;i++)cout<<" "<<nmod_poly_get_coeff_ui(v.x,i);};
    for(int i=0;i<13;i++){
     cout<<"ROOT "<<i;
     for(int a=0;a<deg[0];a++)for(int b=0;b<deg[1];b++){
      F x;if(kind[i]==0&&b==0)fq_nmod_poly_get_coeff(x.x,&P[i],a,Kbase);
      if(kind[i]==1&&a==0)fq_nmod_poly_get_coeff(x.x,&P[i],b,Kbase);
      if(kind[i]<0&&a==0&&b==0)fq_nmod_poly_get_coeff(x.x,&P[i],0,Kbase);emit(x);
     }
     cout<<endl;
    }
    fq_nmod_poly_t prod,tmp;fq_nmod_poly_init(prod,Kbase);fq_nmod_poly_init(tmp,Kbase);
    for(int i=0;i<13;i++)for(int j=i;j<13;j++){
     cout<<i<<" "<<j;int k=max(kind[i],kind[j]);
     bool cross=(kind[i]>=0&&kind[j]>=0&&kind[i]!=kind[j]);
     if(!cross){fq_nmod_poly_mul(tmp,&P[i],&P[j],Kbase);
      if(k>=0)fq_nmod_poly_rem(prod,tmp,B->poly+fac[k],Kbase);else fq_nmod_poly_set(prod,tmp,Kbase);}
     for(int a=0;a<deg[0];a++)for(int b=0;b<deg[1];b++){
      F x;if(cross){F r,s;fq_nmod_poly_get_coeff(r.x,&P[kind[i]==0?i:j],a,Kbase);fq_nmod_poly_get_coeff(s.x,&P[kind[i]==1?i:j],b,Kbase);x=mul(r,s);}
      else{
       if(k==0&&b==0)fq_nmod_poly_get_coeff(x.x,prod,a,Kbase);
       if(k==1&&a==0)fq_nmod_poly_get_coeff(x.x,prod,b,Kbase);
       if(k<0&&a==0&&b==0)fq_nmod_poly_get_coeff(x.x,prod,0,Kbase);
      }
      emit(x);
     }
     cout<<endl;
    }
    for(int i=0;i<13;i++)fq_nmod_poly_clear(&P[i],Kbase);
    fq_nmod_poly_clear(prod,Kbase);fq_nmod_poly_clear(tmp,Kbase);fmpz_clear(q);
   }
   fq_nmod_poly_factor_clear(B,Kbase);fq_nmod_poly_clear(A,Kbase);
  }
  fq_nmod_ctx_clear(Kbase);nmod_poly_clear(P);
 }
}
