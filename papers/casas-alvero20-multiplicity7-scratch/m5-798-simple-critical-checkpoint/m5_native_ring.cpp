#include <flint/nmod_poly.h>
#include <vector>
struct R{
 int e,d;unsigned long mod;
 nmod_poly_t f,k,tmp,prod;
 nmod_poly_struct *A,*B,*C;
 R(int ee,int dd,unsigned long m,const int *F,const int *K):e(ee),d(dd),mod(m) {
  nmod_poly_init(f,m);nmod_poly_init(k,m);nmod_poly_init(tmp,m);nmod_poly_init(prod,m);
  for(int i=0;i<=d;i++)nmod_poly_set_coeff_ui(f,i,F[i]);
  for(int i=0;i<d;i++)nmod_poly_set_coeff_ui(k,i,19*K[i]);
  A=new nmod_poly_struct[e];B=new nmod_poly_struct[e];C=new nmod_poly_struct[e];
  for(int i=0;i<e;i++){nmod_poly_init(A+i,m);nmod_poly_init(B+i,m);nmod_poly_init(C+i,m);}
 }
 void mul(const int *a,const int *b,int *c){
  for(int i=0;i<e;i++){
   nmod_poly_zero(A+i);nmod_poly_zero(B+i);nmod_poly_zero(C+i);
   for(int j=0;j<d;j++){if(a[i*d+j])nmod_poly_set_coeff_ui(A+i,j,a[i*d+j]);if(b[i*d+j])nmod_poly_set_coeff_ui(B+i,j,b[i*d+j]);}
  }
  for(int i=0;i<e;i++)for(int j=0;j<e;j++)if(A[i].length&&B[j].length){
   nmod_poly_mulmod(prod,A+i,B+j,f);
   if(i+j>=e)nmod_poly_mulmod(prod,prod,k,f);
   nmod_poly_add(C+(i+j)%e,C+(i+j)%e,prod);
  }
  for(int i=0;i<e;i++)for(int j=0;j<d;j++)c[i*d+j]=nmod_poly_get_coeff_ui(C+i,j);
 }
};
extern "C" void *m5_ring_new(int e,int d,int m,const int* F,const int* K){return new R(e,d,m,F,K);}
extern "C" void m5_ring_mul(void *r,const int*a,const int*b,int*c){static_cast<R*>(r)->mul(a,b,c);}
