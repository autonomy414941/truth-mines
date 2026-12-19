void analyze(const string& label,int deg,fq_nmod_t b,fq_nmod_t c,fq_nmod_t z,fq_nmod_ctx_t K){
 fq_nmod_t d,l,w,h,x;for(auto e:{d,l,w,h,x})fq_nmod_init(e,K);
 fq_nmod_t g[6];for(int i=0;i<=5;i++)fq_nmod_init(g[i],K);
 fq_nmod_one(g[5],K);fq_nmod_set_ui(g[4],6,K);fq_nmod_set(g[3],z,K);
 fq_nmod_struct* T[]={b,b,c};int J[3][6]={{},{0,1,10,55,220,715},{0,0,1,11,66,286}};
 for(int i=2;i>=1;i--)for(int j=i+1;j<=5;j++){
  fq_nmod_pow_ui(w,T[i],j-i,K);fq_nmod_mul(w,w,g[j],K);fq_nmod_mul_ui(w,w,J[i][j]%19,K);fq_nmod_sub(g[i],g[i],w,K);
 }
 for(int j=1;j<=5;j++){fq_nmod_mul_ui(w,g[j],(19-7*j%19)%19,K);fq_nmod_add(l,l,w,K);fq_nmod_sub(g[0],g[0],g[j],K);}
 fq_nmod_sub(g[0],g[0],l,K);
 if(fq_nmod_is_zero(l,K))cout<<label<<" illegal-leading"<<endl;
 else{
  fq_nmod_poly_t Q,H,A,D;for(auto e:{Q,H,A,D})fq_nmod_poly_init(e,K);
  int dd[]={1,9,45,165,495,1287};
  for(int i=0;i<=5;i++){fq_nmod_poly_set_coeff(Q,i,g[i],K);fq_nmod_mul_ui(w,g[i],dd[i]%19,K);fq_nmod_poly_set_coeff(H,i,w,K);}
  fq_nmod_poly_set_coeff(Q,11,l,K);
  fq_nmod_mul_ui(w,z,10,K);fq_nmod_poly_set_coeff(D,0,w,K);fq_nmod_set_ui(w,17,K);fq_nmod_poly_set_coeff(D,1,w,K);fq_nmod_one(w,K);fq_nmod_poly_set_coeff(D,2,w,K);
  fq_nmod_poly_gcd(D,Q,D,K);fq_nmod_poly_gcd(A,Q,H,K);
  bool zero=fq_nmod_is_zero(g[0],K)&&fq_nmod_is_zero(g[1],K);
  // Drop t=0 as a candidate for the noncentral H8 witness unless the double-zero test passes.
  while(fq_nmod_poly_degree(A,K)>0){
   fq_nmod_poly_get_coeff(w,A,0,K);if(!fq_nmod_is_zero(w,K))break;fq_nmod_poly_shift_right(A,A,1,K);
  }
  int da=fq_nmod_poly_degree(A,K),ddg=fq_nmod_poly_degree(D,K);
  cout<<label<<" d="<<deg<<" D="<<ddg<<" Azero="<<zero<<" A="<<da;
  if((ddg>0||fq_nmod_is_zero(z,K))&&(da>0||zero)){
   for(auto e:{b,c,z}){cout<<" ";for(int j=0;j<deg;j++)cout<<nmod_poly_get_coeff_ui(e,j)<<",";}
   for(auto e:{D,A}){cout<<" ";for(int i=0;i<=fq_nmod_poly_degree(e,K);i++){fq_nmod_poly_get_coeff(w,e,i,K);for(int j=0;j<deg;j++)cout<<nmod_poly_get_coeff_ui(w,j)<<",";cout<<";";}}
   cout<<" PASS";
  }
  cout<<endl;
  for(auto e:{Q,H,A,D})fq_nmod_poly_clear(e,K);
 }
 for(int j=0;j<=5;j++)fq_nmod_clear(g[j],K);
 for(auto e:{d,l,w,h,x})fq_nmod_clear(e,K);
}
