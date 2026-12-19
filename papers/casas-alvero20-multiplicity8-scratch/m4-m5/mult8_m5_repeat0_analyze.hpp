void analyze(const string& label,int deg,fq_nmod_t b,fq_nmod_t c,fq_nmod_t z,fq_nmod_ctx_t K){
 fq_nmod_t l,w;fq_nmod_init(l,K);fq_nmod_init(w,K);
 fq_nmod_t g[6];for(int i=0;i<=5;i++)fq_nmod_init(g[i],K);
 fq_nmod_one(g[5],K);fq_nmod_set(g[3],z,K);
 fq_nmod_struct* T[]={b,b,c};int J[3][6]={{},{0,1,10,55,220,715},{0,0,1,11,66,286}};
 for(int i=2;i>=1;i--)for(int j=i+1;j<=5;j++){
  fq_nmod_pow_ui(w,T[i],j-i,K);fq_nmod_mul(w,w,g[j],K);fq_nmod_mul_ui(w,w,J[i][j]%19,K);fq_nmod_sub(g[i],g[i],w,K);
 }
 for(int j=1;j<=5;j++)fq_nmod_sub(l,l,g[j],K);
 if(fq_nmod_is_zero(l,K))cout<<label<<" illegal-leading"<<endl;
 else{
  fq_nmod_poly_t Q,D;fq_nmod_poly_init(Q,K);fq_nmod_poly_init(D,K);
  for(int i=1;i<=5;i++)fq_nmod_poly_set_coeff(Q,i,g[i],K);
  fq_nmod_poly_set_coeff(Q,11,l,K);
  fq_nmod_mul_ui(w,z,10,K);fq_nmod_poly_set_coeff(D,0,w,K);fq_nmod_one(w,K);fq_nmod_poly_set_coeff(D,2,w,K);
  if(!fq_nmod_is_zero(z,K))fq_nmod_poly_gcd(D,Q,D,K);
  else{fq_nmod_poly_zero(D,K);fq_nmod_poly_set_coeff(D,1,w,K);} // sole possible d=0 from d^2=0.
  int dd=fq_nmod_poly_degree(D,K);
  cout<<label<<" d="<<deg<<" D="<<dd;
  if(dd>0){
   for(auto e:{b,c,z}){cout<<" ";for(int j=0;j<deg;j++)cout<<nmod_poly_get_coeff_ui(e,j)<<",";}
   cout<<" ";for(int i=0;i<=dd;i++){fq_nmod_poly_get_coeff(w,D,i,K);for(int j=0;j<deg;j++)cout<<nmod_poly_get_coeff_ui(w,j)<<",";cout<<";";}
   cout<<" PASS";
  }
  cout<<endl;
  fq_nmod_poly_clear(Q,K);fq_nmod_poly_clear(D,K);
 }
 for(int j=0;j<=5;j++)fq_nmod_clear(g[j],K);
 fq_nmod_clear(l,K);fq_nmod_clear(w,K);
}
