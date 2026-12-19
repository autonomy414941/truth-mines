#ifndef G_RATIO
#define G_RATIO 6
#endif
void analyze(const string& label,int deg,fq_nmod_t e,fq_nmod_t c,fq_nmod_t z,fq_nmod_ctx_t K){
 fq_nmod_t l,w,u;for(auto p:{l,w,u})fq_nmod_init(p,K);
 fq_nmod_t g[7];for(int i=0;i<=6;i++)fq_nmod_init(g[i],K);
 fq_nmod_one(g[6],K);fq_nmod_set_ui(g[5],5,K);fq_nmod_set(g[3],z,K);
 fq_nmod_mul(g[4],e,e,K);fq_nmod_mul_ui(g[4],g[4],4,K);fq_nmod_mul_ui(w,e,11,K);fq_nmod_add(g[4],g[4],w,K);
 int C[]={0,0,0,11,66,286,1001};
 for(int j=3;j<=6;j++){fq_nmod_pow_ui(w,c,j-2,K);fq_nmod_mul(w,w,g[j],K);fq_nmod_mul_ui(w,w,C[j]%19,K);fq_nmod_sub(g[2],g[2],w,K);}
 for(int j=2;j<=6;j++)fq_nmod_sub(l,l,g[j],K);
 if(fq_nmod_is_zero(l,K))cout<<label<<" illegal-leading"<<endl;
 else{
  fq_nmod_poly_t Q,H,B,D;for(auto a:{Q,H,B,D})fq_nmod_poly_init(a,K);
  int J[]={0,0,10,55,220,715,2002};
  for(int i=2;i<=6;i++){fq_nmod_poly_set_coeff(Q,i,g[i],K);fq_nmod_mul_ui(w,g[i],J[i]%19,K);fq_nmod_poly_set_coeff(H,i-1,w,K);}
  fq_nmod_poly_set_coeff(Q,11,l,K);
  fq_nmod_mul_ui(w,z,13,K);fq_nmod_poly_set_coeff(D,0,w,K);
  fq_nmod_mul_ui(w,g[4],4,K);fq_nmod_poly_set_coeff(D,1,w,K);
  fq_nmod_set_ui(w,16,K);fq_nmod_poly_set_coeff(D,2,w,K);fq_nmod_one(w,K);fq_nmod_poly_set_coeff(D,3,w,K);
  fq_nmod_poly_gcd(D,Q,D,K);fq_nmod_poly_gcd(B,Q,H,K);
  while(fq_nmod_poly_degree(B,K)>0){fq_nmod_poly_get_coeff(w,B,0,K);if(!fq_nmod_is_zero(w,K))break;fq_nmod_poly_shift_right(B,B,1,K);}
  fq_nmod_mul_ui(w,l,11,K);for(int i=2;i<=6;i++){fq_nmod_mul_ui(u,g[i],i,K);fq_nmod_add(w,w,u,K);}
  bool repeating=fq_nmod_is_zero(w,K);
  bool blzero=fq_nmod_is_zero(g[2],K)&&(!fq_nmod_is_zero(c,K)||fq_nmod_is_zero(g[3],K));
  int bb=fq_nmod_poly_degree(B,K),dd=fq_nmod_poly_degree(D,K);
  cout<<label<<" d="<<deg<<" B="<<bb<<" D="<<dd<<" rep="<<repeating<<" bzero="<<blzero;
  if((bb>0||blzero)&&(dd>0||fq_nmod_is_zero(z,K))&&!repeating){
   for(auto p:{e,c,z}){cout<<" ";for(int j=0;j<deg;j++)cout<<nmod_poly_get_coeff_ui(p,j)<<",";}
   for(auto p:{B,D}){cout<<" ";for(int j=0;j<=fq_nmod_poly_degree(p,K);j++){fq_nmod_poly_get_coeff(w,p,j,K);for(int i=0;i<deg;i++)cout<<nmod_poly_get_coeff_ui(w,i)<<",";cout<<";";}}
   cout<<" PASS";
  }
  cout<<endl;
  for(auto p:{Q,H,B,D})fq_nmod_poly_clear(p,K);
 }
 for(int j=0;j<=6;j++)fq_nmod_clear(g[j],K);
 for(auto p:{l,w,u})fq_nmod_clear(p,K);
}
