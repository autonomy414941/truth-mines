// Online list colouring (paintability) of a graph with m <= 32 vertices and token function t.
// Input on stdin: m e, then e edges, then m token counts.  Prints "paintable" or "not paintable".
// With a file name argument, a Lister win is written there as a certificate (see README.md).
// Build: gcc -O2 -o paint_game paint_game.c
// Game: Lister marks a nonempty set M of uncoloured vertices; Painter colours an independent I in M;
// vertices of M \ I lose a token; Painter loses when an uncoloured vertex has no token left.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int m, B = 2; static uint32_t adj[32];
typedef struct { uint64_t key; uint32_t mv; uint8_t used, val; } ent;
static ent *tab; static size_t cap = 1u << 24, cnt = 0, calls = 0;
static uint64_t mix(uint64_t x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}
static void grow(void){ size_t oc=cap; ent *ot=tab; cap*=2; tab=calloc(cap,sizeof(ent)); cnt=0;
  for(size_t i=0;i<oc;i++) if(ot[i].used){ size_t h=mix(ot[i].key)&(cap-1); while(tab[h].used) h=(h+1)&(cap-1); tab[h]=ot[i]; cnt++; } free(ot); }
static uint32_t lastmv;
static int get(uint64_t k, int *v){ size_t h=mix(k)&(cap-1); while(tab[h].used){ if(tab[h].key==k){*v=tab[h].val; lastmv=tab[h].mv; return 1;} h=(h+1)&(cap-1);} return 0; }
static void put(uint64_t k, int v, uint32_t mv){ if(2*cnt>=cap) grow(); size_t h=mix(k)&(cap-1); while(tab[h].used) h=(h+1)&(cap-1); tab[h].key=k; tab[h].used=1; tab[h].val=v; tab[h].mv=mv; cnt++; }
static uint64_t keyof(uint32_t U, const uint8_t *t){ uint64_t k=0; for(int v=0;v<m;v++) if(U>>v&1) k|=(uint64_t)t[v]<<(B*v); return k; }
static int win(uint32_t U, uint8_t *t);
// try every maximal independent I in G[M] containing F; avail = vertices of M still undecided
static int respond(uint32_t U, uint8_t *t, uint32_t M, uint32_t I, uint32_t avail){
  if(!avail){
    // maximality: every vertex of M \ I has a neighbour in I
    uint32_t rest = M & ~I;
    for(uint32_t r=rest; r; r&=r-1){ int v=__builtin_ctz(r); if(!(adj[v]&I)) return 0; }
    uint8_t t2[32]; memcpy(t2,t,32);
    for(uint32_t r=rest; r; r&=r-1){ int v=__builtin_ctz(r); if(t2[v]==1) return 0; t2[v]--; }
    return win(U & ~I, t2);
  }
  int v=__builtin_ctz(avail); uint32_t a2=avail&~(1u<<v);
  if(respond(U,t,M,I|(1u<<v),a2&~adj[v])) return 1;      // colour v
  if(t[v]>1 && respond(U,t,M,I,a2)) return 1;            // do not colour v (needs a spare token)
  return 0;
}
static int win(uint32_t U, uint8_t *t){
  calls++;
  // greedy reduction: a vertex with more tokens than uncoloured neighbours can always be coloured last
  for(int ch=1; ch;){ ch=0; for(uint32_t r=U;r;r&=r-1){ int v=__builtin_ctz(r); if(t[v]>__builtin_popcount(adj[v]&U)){ U&=~(1u<<v); ch=1; } } }
  if(!U) return 1;
  // components
  uint32_t seen=0, comp[32]; int nc=0;
  for(uint32_t r=U;r;r&=r-1){ int v=__builtin_ctz(r); if(seen>>v&1) continue; uint32_t c=1u<<v, fr=c;
    while(fr){ int x=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=adj[x]&U&~c; c|=nb; fr|=nb; } seen|=c; comp[nc++]=c; }
  if(nc>1){ for(int i=0;i<nc;i++) if(!win(comp[i],t)) return 0; return 1; }
  uint64_t k=keyof(U,t); int v;
  if(get(k,&v)) return v;
  int res=1; uint32_t mv=0;
  for(uint32_t M=U; M; M=(M-1)&U){
    if(!respond(U,t,M,0,M)){ res=0; mv=M; break; }
  }
  put(k,res,mv);
  return res;
}
// Certificate of a Lister win: lines "R U W t..." (restrict to the induced substate W) and "M U X t..." (mark X).
static FILE *cf; static ent *seen_t; static size_t seen_cap = 1u<<22, seen_cnt = 0;
// keyof is injective on game states: every uncoloured vertex holds 1..2^B-1 tokens and B*m <= 64
static int seen(uint32_t U, const uint8_t *t){ uint64_t k=keyof(U,t); size_t h=mix(k)&(seen_cap-1);
  while(seen_t[h].used){ if(seen_t[h].key==k) return 1; h=(h+1)&(seen_cap-1);} if(2*++seen_cnt>=seen_cap){ fprintf(stderr,"certificate too large\n"); exit(2); } seen_t[h].used=1; seen_t[h].key=k; return 0; }
static void wline(char c, uint32_t U, uint32_t X, const uint8_t *t){ fprintf(cf,"%c %u %u",c,U,X); for(int v=0;v<m;v++) fprintf(cf," %d",(U>>v&1)?t[v]:0); fprintf(cf,"\n"); }
static void emit(uint32_t U, uint8_t *t);
static void emit_children(uint32_t U, uint8_t *t, uint32_t M, uint32_t I, uint32_t avail){
  if(!avail){
    uint32_t rest=M&~I;
    for(uint32_t r=rest;r;r&=r-1){ int v=__builtin_ctz(r); if(!(adj[v]&I)) return; if(t[v]==1) return; }
    uint8_t t2[32]; memcpy(t2,t,32); for(uint32_t r=rest;r;r&=r-1) t2[__builtin_ctz(r)]--;
    if(win(U&~I,t2)) { fprintf(stderr,"certificate: refutation failed\n"); exit(2); }
    emit(U&~I,t2); return;
  }
  int v=__builtin_ctz(avail); uint32_t a2=avail&~(1u<<v);
  emit_children(U,t,M,I|(1u<<v),a2&~adj[v]);
  emit_children(U,t,M,I,a2);
}
static void emit(uint32_t U, uint8_t *t){
  if(seen(U,t)) return;
  uint32_t W=U;
  for(int ch=1; ch;){ ch=0; for(uint32_t r=W;r;r&=r-1){ int v=__builtin_ctz(r); if(t[v]>__builtin_popcount(adj[v]&W)){ W&=~(1u<<v); ch=1; } } }
  if(W!=U){ wline('R',U,W,t); emit(W,t); return; }
  uint32_t sn=0;
  for(uint32_t r=U;r;r&=r-1){ int v=__builtin_ctz(r); if(sn>>v&1) continue; uint32_t c=1u<<v, fr=c;
    while(fr){ int x=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=adj[x]&U&~c; c|=nb; fr|=nb; } sn|=c;
    if(c!=U && !win(c,t)){ wline('R',U,c,t); emit(c,t); return; } }
  int val; if(!get(keyof(U,t),&val) || val){ fprintf(stderr,"certificate: state not refuted\n"); exit(2); }
  uint32_t M=lastmv; wline('M',U,M,t);
  emit_children(U,t,M,0,M);
}
int main(int argc, char **argv){
  int e; if(scanf("%d %d",&m,&e)!=2 || m<1 || m>32 || e<0){ fprintf(stderr,"bad header\n"); return 1; }
  for(int i=0;i<e;i++){ int a,b; if(scanf("%d %d",&a,&b)!=2 || a<0 || b<0 || a>=m || b>=m || a==b){ fprintf(stderr,"bad edge\n"); return 1; } adj[a]|=1u<<b; adj[b]|=1u<<a; }
  uint8_t t[32]={0}; int tmax=0;
  for(int v=0;v<m;v++){ int x; if(scanf("%d",&x)!=1 || x<1 || x>15){ fprintf(stderr,"tokens must lie in 1..15\n"); return 1; } t[v]=x; if(x>tmax) tmax=x; }
  B = tmax<=3 ? 2 : tmax<=7 ? 3 : 4;
  if(B*m>64){ fprintf(stderr,"state does not fit in 64 bits\n"); return 1; }
  tab=calloc(cap,sizeof(ent));
  uint32_t U = (m==32)?0xffffffffu:((1u<<m)-1);
  int r = win(U,t);
  printf("%s states=%zu calls=%zu\n", r?"paintable":"not paintable", cnt, calls);
  if(!r && argc>1){ cf=fopen(argv[1],"w"); if(!cf){ fprintf(stderr,"cannot write %s\n",argv[1]); return 1; } seen_t=calloc(seen_cap,sizeof(ent)); emit(U,t); fclose(cf); }
  return 0;
}
