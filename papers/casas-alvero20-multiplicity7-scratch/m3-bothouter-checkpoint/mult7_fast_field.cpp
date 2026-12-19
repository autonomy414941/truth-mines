#include <flint/nmod_poly.h>
struct R {
 int d;nmod_poly_t p,a,b,c;
 R(int d_,const int*f):d(d_){nmod_poly_init(p,19);nmod_poly_init(a,19);nmod_poly_init(b,19);nmod_poly_init(c,19);for(int i=0;i<=d;i++)nmod_poly_set_coeff_ui(p,i,f[i]);}
 void set(nmod_poly_t x,const int*r){nmod_poly_zero(x);for(int j=0;j<d;j++)if(r[j])nmod_poly_set_coeff_ui(x,j,r[j]);}
 void get(int*out){for(int j=0;j<d;j++)out[j]=nmod_poly_get_coeff_ui(c,j);}
};
extern "C" R* ca_field_new(int d,const int*f){return new R(d,f);}
extern "C" void ca_field_mul(R*r,const int*x,const int*y,int*z){r->set(r->a,x);r->set(r->b,y);nmod_poly_mulmod(r->c,r->a,r->b,r->p);r->get(z);}
extern "C" int ca_field_inv(R*r,const int*x,int*z){r->set(r->a,x);if(!nmod_poly_invmod(r->c,r->a,r->p))return 0;r->get(z);return 1;}
