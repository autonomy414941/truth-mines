#include <stddef.h>
/* D[g+ng*j] = sum_b co[b][g]*Bas[b][g+ng*j] */
void comb(long ng,long nm,long nb,const double*const*co,const double*const*bas,double*D){
  for(long j=0;j<nm;j++){ double*restrict d=D+ng*j; for(long g=0;g<ng;g++) d[g]=0.;
    for(long b=0;b<nb;b++){ const double*restrict c=co[b]; const double*restrict p=bas[b]+ng*j; for(long g=0;g<ng;g++) d[g]+=c[g]*p[g]; } } }
/* copy block-lower-band blocks T[k][d] (nm x nm, C order, row=lower index) into LAPACK lower band storage ab (bw+1) x N Fortran */
void toband(long ns,long nm,long nd,const double*T,double*ab,long ldab){
  for(long k=0;k<ns;k++) for(long d=0;d<nd&&k+d<ns;d++){ const double*b=T+(k*nd+d)*nm*nm;
    for(long i=0;i<nm;i++) for(long j=0;j<nm;j++){ long l=d*nm+i-j; if(l>=0) ab[l+ldab*(k*nm+j)]=b[i*nm+j]; } } }
