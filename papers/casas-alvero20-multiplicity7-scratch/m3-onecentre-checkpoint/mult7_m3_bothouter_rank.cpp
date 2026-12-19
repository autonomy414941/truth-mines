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
#include <flint/fq_nmod_mat.h>
int main(){
 int typ,d;
 while(cin>>typ>>d){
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
   F E1=der(o),Eb=der(b),Ec=der(c),ba=b,ca=c,b2=fp(b,2),c2=fp(c,2);acc(ba,o,-1);acc(ca,o,-1);acc(b2,o,-1);acc(c2,o,-1);
   F B1,C1;acc(B1,c,14);acc(B1,b,24);acc(C1,b,14);
   vector<vector<F>> J(3,vector<F>(3));
   J[0][0]=F(10);acc(J[0][0],q2,16);acc(J[0][0],lam,-11);acc(J[0][1],B1,7);acc(J[0][2],C1,7);acc(J[0][2],o,-160);
   acc(J[1][0],E1,-1);J[1][1]=Eb;add(J[1][1],mul(B1,ba));J[1][2]=mul(C1,ba);acc(J[1][2],b2,-10);
   acc(J[2][0],E1,-1);J[2][1]=mul(B1,ca);J[2][2]=Ec;add(J[2][2],mul(C1,ca));acc(J[2][2],c2,-10);
   int gp[]={0,0,0};int n=1;if(!(b==o))gp[1]=n++;if(c==b)gp[2]=gp[1];else if(!(c==o))gp[2]=n++;
   fq_nmod_mat_t Mat;fq_nmod_mat_init(Mat,3,n,Kbase);
   for(int i=0;i<3;i++)for(int j=0;j<3;j++)fq_nmod_add(fq_nmod_mat_entry(Mat,i,gp[j]),fq_nmod_mat_entry(Mat,i,gp[j]),J[i][j].x,Kbase);
   int rank=fq_nmod_mat_rank(Mat,Kbase);fq_nmod_mat_clear(Mat,Kbase);cout<<"rank "<<rank<<"/"<<n<<" ";
   long long L=1;cout<<typ<<" "<<d<<" alias="<<(b==o)<<(c==o)<<(c==b)<<" lambda="<<!lam.zero()<<" anchor-simple="<<!der(o).zero()<<!der(b).zero()<<!der(c).zero()<<" factors";
   for(int i=0;i<B->num;i++){int k=fq_nmod_poly_degree(B->poly+i,Kbase);cout<<" "<<k<<":"<<B->exp[i];L=lcm(L,(long long)k);}
   cout<<" splitting="<<L*d<<endl;
   fq_nmod_poly_factor_clear(B,Kbase);fq_nmod_poly_clear(A,Kbase);
  }
  fq_nmod_ctx_clear(Kbase);nmod_poly_clear(P);
 }
}
