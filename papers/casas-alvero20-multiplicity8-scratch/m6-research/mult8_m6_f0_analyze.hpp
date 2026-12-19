#ifndef G_RATIO
#define G_RATIO 6
#endif
void analyze(const string& label,int deg,fq_nmod_t b,fq_nmod_t c,fq_nmod_t z,fq_nmod_ctx_t K){
 fq_nmod_t l,w,u;for(auto e:{l,w,u})fq_nmod_init(e,K);
 fq_nmod_t g[7];for(int i=0;i<=6;i++)fq_nmod_init(g[i],K);
 fq_nmod_one(g[6],K);fq_nmod_set_ui(g[4],4,K);fq_nmod_set(g[3],z,K);
 fq_nmod_struct* T[]={b,b,c};int J[3][7]={{},{0,1,10,55,220,715,2002},{0,0,1,11,66,286,1001}};
 for(int i=2;i>=1;i--)for(int j=i+1;j<=6;j++){
  fq_nmod_pow_ui(w,T[i],j-i,K);fq_nmod_mul(w,w,g[j],K);fq_nmod_mul_ui(w,w,J[i][j]%19,K);fq_nmod_sub(g[i],g[i],w,K);
 }
 int r=1;for(int j=1;j<=11;j++){r=r*G_RATIO%19;if(j<=6){fq_nmod_mul_ui(w,g[j],(20-r)%19,K);fq_nmod_add(l,l,w,K);fq_nmod_sub(g[0],g[0],g[j],K);}}
 int inv=1;while((r+18)*inv%19!=1)inv++;
 fq_nmod_mul_ui(l,l,inv,K);fq_nmod_sub(g[0],g[0],l,K);
 if(fq_nmod_is_zero(l,K))cout<<label<<" illegal-leading"<<endl;
 else if(fq_nmod_is_zero(g[0],K))cout<<label<<" Z0"<<endl;
 else{
  fq_nmod_poly_t Q,H,A,D;for(auto e:{Q,H,A,D})fq_nmod_poly_init(e,K);
  int C[]={1,9,45,165,495,1287,3003};
  for(int i=0;i<=6;i++){fq_nmod_poly_set_coeff(Q,i,g[i],K);fq_nmod_mul_ui(w,g[i],C[i]%19,K);fq_nmod_poly_set_coeff(H,i,w,K);}
  fq_nmod_poly_set_coeff(Q,11,l,K);
  fq_nmod_mul_ui(w,z,13,K);fq_nmod_poly_set_coeff(D,0,w,K);fq_nmod_set_ui(w,16,K);fq_nmod_poly_set_coeff(D,1,w,K);fq_nmod_one(w,K);fq_nmod_poly_set_coeff(D,3,w,K);
  fq_nmod_poly_gcd(D,Q,D,K);fq_nmod_poly_gcd(A,Q,H,K);
  int a=fq_nmod_poly_degree(A,K),d=fq_nmod_poly_degree(D,K);
  cout<<label<<" d="<<deg<<" A="<<a<<" D="<<d;
  if(a>0&&(d>0||fq_nmod_is_zero(z,K))){
   for(auto e:{b,c,z}){cout<<" ";for(int j=0;j<deg;j++)cout<<nmod_poly_get_coeff_ui(e,j)<<",";}
   for(auto e:{A,D}){cout<<" ";for(int i=0;i<=fq_nmod_poly_degree(e,K);i++){fq_nmod_poly_get_coeff(w,e,i,K);for(int j=0;j<deg;j++)cout<<nmod_poly_get_coeff_ui(w,j)<<",";cout<<";";}}
   cout<<" PASS";
  }
  cout<<endl;
  for(auto e:{Q,H,A,D})fq_nmod_poly_clear(e,K);
 }
 for(int j=0;j<=6;j++)fq_nmod_clear(g[j],K);
 for(auto e:{l,w,u})fq_nmod_clear(e,K);
}
