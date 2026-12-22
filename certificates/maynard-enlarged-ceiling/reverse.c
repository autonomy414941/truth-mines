/* Audit the middle range by reversing the block elimination. */
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <setjmp.h>

typedef int64_t i64;
typedef __int128 wide;
enum { SHIFT=40, DIM=4 };
#define S (INT64_C(1)<<SHIFT)
#define LIMIT (INT64_C(1)<<57)
/* Degree-two enclosure on [-1,1]^4. The basis uses the local coordinate
 * first and stores upper triangular quadratic terms by columns. */
typedef struct { i64 c, g[4], h[10], err; } poly;
static jmp_buf retry;
static inline i64 pos(i64 a) {return a<0 ? -a : a;}
static inline i64 fit(wide x) {
    if(x < -LIMIT || x > LIMIT) longjmp(retry,1);
    return (i64)x;
}
static inline i64 upfrac(wide x, i64 d) {
    if(x<0 || d<=0) longjmp(retry,1);
    return fit((x+d-1)/d);
}
static inline i64 nearest(wide x) {
    return fit((x+S/2)>>SHIFT);
}
static inline i64 quadsize(poly x) {
    i64 z=0;
    for(int i=0;i<10;++i) z+=pos(x.h[i]);
    return z;
}
static inline i64 slope(poly x) {
    return pos(x.g[0])+pos(x.g[1])+pos(x.g[2])+pos(x.g[3]);
}
static inline i64 absbound(poly x) {
    return pos(x.c)+slope(x)+quadsize(x)+x.err;
}
static inline i64 lower(poly x) {
    return x.c-slope(x)-quadsize(x)-x.err;
}
static inline poly valid(poly x) {
    if(x.err<0 || absbound(x)>LIMIT)longjmp(retry,1);
    return x;
}
static inline poly constant(i64 n, i64 d) {
    if(d<=0)longjmp(retry,1);
    wide m=(wide)S*n;
    poly r={.c=fit(m/d),.err=(m%d!=0)};
    return r;
}
static inline poly variable(i64 center, i64 width, int index) {
    poly r={.c=center};r.g[index]=width;return valid(r);
}
static inline poly plus(poly x,poly y) {
    x.c+=y.c; x.err+=y.err;
    for(int i=0;i<4;i++) x.g[i]+=y.g[i];
    for(int i=0;i<10;i++) x.h[i]+=y.h[i];
    return valid(x);
}
static inline poly minus(poly x,poly y) {
    x.c-=y.c;x.err+=y.err;
    for(int i=0;i<4;i++) x.g[i]-=y.g[i];
    for(int i=0;i<10;i++) x.h[i]-=y.h[i];
    return valid(x);
}
static inline poly scale(poly x, int k) {
    if(k<0 || (k && absbound(x)>LIMIT/k))longjmp(retry,1);
    x.c*=k; x.err*=k;
    for(int i=0;i<4;i++) x.g[i]*=k;
    for(int i=0;i<10;i++)x.h[i]*=k;
    return x;
}
static inline poly times(poly x, poly y) {
    poly r;
    r.c=nearest((wide)x.c*y.c);
    for(int i=0;i<4;i++)r.g[i]=nearest((wide)x.c*y.g[i]+(wide)y.c*x.g[i]);
    int k=0;
    for(int j=0;j<4;j++)for(int i=0;i<=j;i++,k++){
        wide cross=(wide)x.g[i]*y.g[j];
        if(i!=j)cross+=(wide)x.g[j]*y.g[i];
        r.h[k]=nearest(cross+(wide)x.c*y.h[k]+(wide)y.c*x.h[k]);
    }
    i64 a=quadsize(x), b=quadsize(y);
    wide tail=(wide)a*(b+slope(y))+(wide)b*slope(x)
             +(wide)x.err*absbound(y)+(wide)y.err*absbound(x);
    /* Each of 15 retained terms costs at most half a grid unit. */
    r.err=fit((tail+S-1)>>SHIFT)+8;
    return valid(r);
}
/* Formal division through degree two followed by a full residual check. */
static poly recip(poly x){
    const i64 bottom=lower(x);
    if(bottom<=0)longjmp(retry,1);
    poly y={.c=fit((wide)S*S/x.c)};
    for(int i=0;i<4;i++) y.g[i]=fit(-(wide)y.c*x.g[i]/x.c);
    int k=0;
    for(int j=0;j<4;j++)for(int i=0;i<=j;i++,k++){
        wide s=(wide)y.c*x.h[k]+(wide)x.g[i]*y.g[j];
        if(i!=j)s+=(wide)x.g[j]*y.g[i];
        y.h[k]=fit(-s/x.c);
    }
    y=valid(y);
    poly residual=minus(constant(1,1),times(x,y));
    y.err=upfrac((wide)S*absbound(residual),bottom);
    return valid(y);
}
/* Average over the first variable. Its first two moments are 0 and 1/3. */
static inline poly mean(poly x){
    x.c+=x.h[0]/3;
    x.g[0]=x.h[0]=x.h[1]=x.h[3]=x.h[6]=0;
    ++x.err;
    return valid(x);
}
static const poly one={.c=S}, zero={.c=0}, local={.g={S,0,0,0}};
static const poly mid={.c=S/2};
static i64 rows[4][5][3];
typedef struct {poly R,d,s,mat[2][5][3];} config;
/* The third parameter mixes the two extreme feasible share bounds. */
static void init(config* a,poly R,poly d,poly mix){
    a->R=R; a->d=d;
    poly t=scale(minus(one,R),50);
    poly lo=times(t,recip(plus(t,one)));
    poly hi=times(scale(t,47),recip(plus(t,constant(47,1))));
    a->s=plus(lo,times(mix,minus(hi,lo)));
    poly adj=minus(scale(d,10),constant(9,10));
    for(int i=0;i<2;i++)for(int j=0;j<5;j++)for(int k=0;k<3;k++){
        a->mat[i][j][k]=plus(constant(rows[i][j][k],100000000),
                           times(adj,constant(rows[i+2][j][k],100000000)));
    }
}
static poly value(const poly mat[5][3],poly u,poly v){
    poly z[5];
    poly v2=minus(scale(times(v,v),2),one);
    for(int j=0;j<=4;j++){
        z[j]=plus(mat[j][0],plus(times(v,mat[j][1]),times(v2,mat[j][2])));
    }
    /* Convert the Chebyshev expansion to powers of u. */
    poly p=scale(z[4],8);
    p=plus(times(p,u),scale(z[3],4));
    p=plus(times(p,u),minus(scale(z[2],2),scale(z[4],8)));
    p=plus(times(p,u),minus(z[1],scale(z[3],3)));
    return plus(times(p,u),plus(minus(z[0],z[2]),z[4]));
}
static uint64_t work=0;
static poly block(const config* a,poly left,poly length){
    ++work;
    poly x=plus(left,times(length,times(mid,plus(local,one))));
    poly slack=minus(a->R,x);
    poly f=times(scale(x,50),recip(plus(one,scale(x,50))));
    poly s=plus(a->s,f);
    poly L=scale(slack,20), three=constant(3,1);
    poly u=times(minus(L,three),recip(plus(L,three)));
    poly v=minus(times(constant(49,600),s),one);
    poly m=constant(1,48);
    poly fixed=plus(scale(x,4),times(m,plus(scale(slack,3),a->d)));
    poly diff=times(minus(x,times(m,minus(one,slack))),value(a->mat[0],u,v));
    poly corr=times(times(m,minus(f,times(m,s))),value(a->mat[1],u,v));
    poly weight=times(constant(9999,10000),plus(fixed,plus(diff,corr)));
    return mean(times(length,recip(weight)));
}
static poly gridpoint(int i,int n){
    /* Endpoints i(6i+n)/(7n^2). */
    return constant((i64)i*(6*i+n),7*(i64)n*n);
}
static poly width(int i,int n){
    return constant(12*i+6+n,7*(i64)n*n);
}
typedef struct { i64 c[3], w[3]; int mode; } cube;
static i64 assess(const cube* box,int n,int m){
    if(setjmp(retry))return -S;
    poly xi=variable(box->c[0],box->w[0],1);
    poly yi=variable(box->c[1],box->w[1],2);
    poly zi=variable(box->c[2],box->w[2],3);
    poly d=box->mode? (box->mode==1?constant(3,125):constant(21,100)):
             plus(constant(3,125),times(constant(93,500),yi));
    /* R=d+(1-d)xi on the clipped domain, R=d xi on each square. */
    poly span=box->mode?zero:times(xi,minus(one,d));
    poly R=box->mode?times(xi,d):plus(span,d);
    config par;
    init(&par,R,d,zi);
    /* Start at the central gap and undo all paired blocks. */
    poly L=one,H=one;
    for(int i=m-1;i>=0;--i){
        poly p=times(times(mid,span),gridpoint(i,m));
        poly delta=times(times(mid,span),width(i,m));
        poly b=block(&par,minus(minus(R,p),delta),delta);
        poly a=block(&par,plus(d,p),delta);
        L=plus(L,times(b,H));
        H=minus(H,times(a,L));
        if(lower(H)<=0)return -S;
    }
    poly mass=zero, edge=box->mode?R:d;
    for(int i=0;i<n;i++){
        mass=plus(mass,block(&par,times(edge,gridpoint(i,n)),times(edge,width(i,n))));
    }
    return lower(minus(H,times(L,mass)));
}

static uint64_t tries=0,ok=0;
static void visit(cube b,int depth){
    if(depth>66){fprintf(stderr,"subdivision limit\n");exit(1);}
    /* These integer estimates choose a mesh. All acceptance decisions
     * use the exact polynomial enclosures returned by assess. */
    const i64 t=b.c[0],d=b.mode==1?3*S/125:(b.mode==2?21*S/100:3*S/125+93*b.c[1]/500);
    const i64 R=(i64)((wide)t*(b.mode?d:S-d)/S)+(b.mode?0:d);
    const i64 f=b.mode?1000:1000*d/R;
    i64 scores[3]={(i64)((wide)b.w[0]*(b.mode?d:S-d)*1000/S/(6*S/10000+26*R/1000)),
                   186*b.w[1]/(12*S/10000+11*R/1000),
                   1000*b.w[2]/(6*S/1000+46*R/1000)};
    int k=0;
    for(int i=1;i<3;i++)if(scores[i]>scores[k])k=i;
    if(scores[k]<=2850){
        int n=42+(int)(64*f/1000),m=b.mode?0:40+(int)(122*(1000-f)/1000);
        if(scores[k]<1000){n*=2;m*=2;}
        if(scores[k]<460){n*=2;m*=2;}
        if(scores[k]<170){n*=2;m*=2;}
        ++tries;
        if(assess(&b,n,m)>0){++ok;return;}
        if(scores[k]<33){fprintf(stderr,"reverse inequality unresolved\n");exit(1);}
    }
    if(b.w[k]<2 || b.w[k]%2!=0){fprintf(stderr,"split limit\n");exit(1);}
    b.w[k]/=2;
    b.c[k]+=b.w[k];
    visit(b,depth+1);
    b.c[k]-=2*b.w[k];
    visit(b,depth+1);
}
int main(int argc,char** argv){
    if(argc!=2){fprintf(stderr,"one coefficient file required\n");return 2;}
    FILE* f=fopen(argv[1],"r");
    if(!f)return 2;
    for(int i=0;i<4;i++)for(int j=0;j<5;j++)for(int k=0;k<3;k++){
        i64 *p=&rows[i][j][k];
        if(fscanf(f,"%12" SCNd64,p)!=1 || *p< -500000000 || *p>500000000)return 2;
    }
    char trailing;
    if(fscanf(f," %c",&trailing)==1 || ferror(f))return 2;
    fclose(f);
    for(int mode=2;mode>=0;--mode){
        cube b={{S/2,S/2,S/2},{S/2,mode?0:S/2,S/2},mode};
        const uint64_t prior=ok;
        visit(b,0);
        if(prior==ok)return 1;
    }
    printf("reverse cover verified, %" PRIu64 " leaves, %" PRIu64 " boxes, %" PRIu64 " panels\n",
           ok,tries,work);
    return 0;
}
