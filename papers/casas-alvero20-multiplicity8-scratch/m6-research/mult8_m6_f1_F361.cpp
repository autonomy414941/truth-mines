#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=uint16_t;constexpr int F=361;
I A[F][F],M[F][F],N[F],inv[F],pw[F][12];
int mod(int n){return (n%19+19)%19;}
inline I add(I a,I b){return A[a][b];}
inline I sub(I a,I b){return A[a][N[b]];}
inline I mul(I a,I b){return M[a][b];}
I con(int a){return mod(a);}
void init(){
 for(int x=0;x<F;x++){N[x]=mod(-x%19)+19*mod(-(x/19));for(int y=0;y<F;y++){
  A[x][y]=mod(x%19+y%19)+19*mod(x/19+y/19);
  M[x][y]=mod(x%19*(y%19)-x/19*(y/19))+19*mod(x/19*(y%19)+x%19*(y/19));
 }}
 for(int x=1;x<F;x++)for(int y=1;y<F;y++)if(M[x][y]==1)inv[x]=y;
 for(int x=0;x<F;x++){pw[x][0]=1;for(int i=1;i<12;i++)pw[x][i]=mul(pw[x][i-1],x);}
}
using Poly=vector<I>;
void trim(Poly&p){while(!p.empty()&&!p.back())p.pop_back();}
Poly gc(Poly A,Poly B){
 trim(A);trim(B);
 while(!B.empty()){
  I w=inv[B.back()];
  while(A.size()>=B.size()){
   int k=A.size()-B.size();I x=mul(w,A.back());
   for(int j=0;j<(int)B.size();j++)A[k+j]=sub(A[k+j],mul(x,B[j]));
   trim(A);
  }
  swap(A,B);
 }
 if(!A.empty()){I w=inv[A.back()];for(I&x:A)x=mul(w,x);}
 return A;
}
struct Row{I a,b,c;}; // lambda,z,constant
int main(int argc,char**argv){
 init();int mode=argc>1?stoi(argv[1]):6, lim=argc>2?stoi(argv[2]):361;
 int H8[]={1,9,7,13,1,14,1}; // last binomial 3003 mod19 =1
 long long tested=0,rankone=0,shapes=0,possible=0;
 for(int e=0;e<lim;e++){
  I g=add(1,mul(mode,sub(e,1)));
  if(mode&&e==1)continue;
  I q4=add(mul(11,e),mul(4,pw[e][2]));
  for(int c=0;c<lim;c++){
   I q20=N[add(add(mul(mul(9,q4),pw[c][2]),mul(con(286*5),pw[c][3])),mul(con(1001),pw[c][4]))];
   I q21=N[mul(11,c)];
   for(int b=0;b<lim;b++){
    ++tested;
    I q10=N[add(add(mul(mul(10,q20),b),mul(mul(con(220),q4),pw[b][3])),add(mul(con(715*5),pw[b][4]),mul(con(2002),pw[b][5])))];
    I q11=N[add(mul(mul(10,q21),b),mul(17,pw[b][2]))];
    array<Row,5> eq;int n=0;
    auto root=[&](I t){
     if(!t||t==1)return;
     I z=sub(pw[t][3],1),l=sub(pw[t][11],1);
     I B=add(z,add(mul(q11,sub(t,1)),mul(q21,sub(pw[t][2],1))));
     I C=add(add(mul(q10,sub(t,1)),mul(q20,sub(pw[t][2],1))),add(mul(q4,sub(pw[t][4],1)),add(mul(5,sub(pw[t][5],1)),sub(pw[t][6],1))));
     eq[n++]={l,B,C};
    };
    if(!mode){
     eq[n++]={11,add(3,add(q11,mul(2,q21))),add(add(q10,mul(2,q20)),add(mul(4,q4),12))};
    }else root(g);
    root(e);root(c);root(b);
    bool okay=true;int k=0;
    for(int j=0;j<2;j++){
     int a=k;while(a<n&&!(j?eq[a].b:eq[a].a))a++;
     if(a==n)continue;
     swap(eq[a],eq[k]);I w=inv[j?eq[k].b:eq[k].a];
     auto &pivot=eq[k];pivot={mul(w,pivot.a),mul(w,pivot.b),mul(w,pivot.c)};
     for(int i=0;i<n;i++)if(i!=k){
      I x=j?eq[i].b:eq[i].a;auto&r=eq[i];
      r={sub(r.a,mul(x,pivot.a)),sub(r.b,mul(x,pivot.b)),sub(r.c,mul(x,pivot.c))};
     }k++;
    }
    for(int i=k;i<n;i++)if(eq[i].c!=0)okay=false;
    if(!okay)continue;
    if(k<2){rankone++;continue;}
    I lam=N[eq[0].c],z=N[eq[1].c];if(!lam)continue;
    I q1=add(q10,mul(q11,z)),q2=add(q20,mul(q21,z));
    I q0=N[add(add(add(q1,q2),z),add(add(q4,6),lam))];
    I der=add(add(mul(11,lam),add(q1,mul(2,q2))),add(add(mul(3,z),mul(4,q4)),12));
    if(mode&&!der)continue;
    ++shapes;
    Poly Q={q0,q1,q2,z,q4,5,1,0,0,0,0,lam};
    Poly H;for(int i=0;i<=6;i++)H.push_back(mul(H8[i],Q[i]));
    Poly V=gc(Q,H);
    bool azero=!q0&&!q1;
    while(V.size()>1&&!V[0])V.erase(V.begin());
    if(!azero&&V.size()<=1)continue;
    Poly D=gc(Q,{mul(13,z),mul(4,q4),16,1});
    if(z&&D.size()<=1)continue;
    ++possible;
    cout<<"pass "<<e<<" "<<b<<" "<<c<<" "<<z<<" "<<lam<<" "<<azero<<" A";
    for(I x:V)cout<<" "<<x;cout<<" D";for(I x:D)cout<<" "<<x;cout<<endl;
   }
  }
  if(e%60==59)cerr<<"after-e "<<e<<" tested "<<tested<<" shapes "<<shapes<<" rank-degenerate "<<rankone<<" possible "<<possible<<endl;
 }
 cerr<<"total tested "<<tested<<" shapes "<<shapes<<" rank-degenerate "<<rankone<<" possible "<<possible<<endl;
}
