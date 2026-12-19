#include <flint/nmod_poly.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_poly.h>
#include <flint/fq_nmod_poly_factor.h>
#include <fstream>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
using namespace std;
int main(){
 using Term=array<int,3>; vector<Term>A,B,D,H;string s;
 auto read=[&](istream& f,vector<Term>& V){int n;f>>s>>n;assert(s=="terms");for(int i=0;i<n;i++){Term t;f>>t[0]>>t[1]>>t[2];V.push_back(t);}};
 ifstream r("m5-2207-outer-four-resultants.log"),h("m5-2207-outer-four-H1.log"),p("m5-2207-outer-four-factor.log");
 for(int i=0;i<3;i++){getline(r,s);getline(h,s);}read(r,A);read(r,B);read(r,D);read(h,H);
 vector<vector<int>> mods;
 while(getline(p,s))if(s.starts_with("FACTOR ")){
  size_t i=7;int n=stoi(s.substr(i));i=s.find(' ',i)+1;vector<int> f(n+1);
  for(int j=0;j<=n;j++){f[j]=stoi(s.substr(i,min(size_t(3),s.size()-i)));i=s.find(' ',i)+1;}mods.push_back(move(f));
 }
 sort(mods.begin(),mods.end(),[](auto& a,auto& b){return a.size()<b.size();});
 for(auto& f:mods){
  int n=f.size()-1;cout<<"FIELD "<<n<<endl;
  nmod_poly_t m;nmod_poly_init(m,19);for(int j=0;j<=n;j++)nmod_poly_set_coeff_ui(m,j,f[j]);
  fq_nmod_ctx_t C;fq_nmod_ctx_init_modulus(C,m,"v");
  fq_nmod_poly_t p1,p2,p3,g,g2;for(auto x:{p1,p2,p3,g,g2})fq_nmod_poly_init(x,C);
  auto make=[&](fq_nmod_poly_t p,vector<Term>& V){
   int N=0;for(auto t:V)N=max(N,t[1]);vector<vector<pair<int,int>>> coeff(N+1);for(auto t:V)coeff[t[1]].push_back({t[0],t[2]});
   for(int i=0;i<=N;i++){fq_nmod_t c;fq_nmod_init(c,C);for(auto [j,v]:coeff[i])nmod_poly_set_coeff_ui(c,j,v);fq_nmod_reduce(c,C);fq_nmod_poly_set_coeff(p,i,c,C);fq_nmod_clear(c,C);}
  };
  make(p1,A);make(p2,B);make(p3,H);
  fq_nmod_poly_gcd(g,p1,p2,C);
  if(fq_nmod_poly_degree(g,C)>0){
   fq_nmod_poly_gcd(g,g,p3,C);make(g2,D);
   while(fq_nmod_poly_degree(g,C)>0){
    fq_nmod_poly_gcd(p1,g,g2,C);if(fq_nmod_poly_degree(p1,C)<=0)break;
    fq_nmod_poly_div(g,g,p1,C);
   }
  }
  cout<<"SURVIVE "<<n<<" "<<fq_nmod_poly_degree(g,C)<<endl;
  if(fq_nmod_poly_degree(g,C)>0){
   fq_nmod_poly_factor_t L;fq_nmod_poly_factor_init(L,C);fq_nmod_t c;fq_nmod_init(c,C);fq_nmod_poly_factor(L,c,g,C);
   for(int k=0;k<L->num;k++){
    int d=fq_nmod_poly_degree(L->poly+k,C);
    cout<<"CFIELD "<<n<<" "<<d;for(int j:f)cout<<" "<<j;
    for(int j=0;j<=d;j++){fq_nmod_poly_get_coeff(c,L->poly+k,j,C);for(int k=0;k<n;k++)cout<<" "<<nmod_poly_get_coeff_ui(c,k);}
    cout<<endl;
   }
   fq_nmod_clear(c,C);fq_nmod_poly_factor_clear(L,C);
  }
  for(auto x:{p1,p2,p3,g,g2})fq_nmod_poly_clear(x,C);fq_nmod_ctx_clear(C);nmod_poly_clear(m);
 }
}
