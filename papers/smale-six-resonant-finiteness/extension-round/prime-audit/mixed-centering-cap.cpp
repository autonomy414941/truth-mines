// Research-only exact enumeration of necessary leading-depth conditions.
// Under the audited depth-graph reductions, an actual mixed leading graph
// must occur in this search. A survivor need not come from a solution.
// Arguments: fixed subset size 2 or 3; optional free valuations.
#include <array>
#include <vector>
#include <map>
#include <tuple>
#include <algorithm>
#include <iostream>
#include <cstdlib>
#include <functional>
#include <climits>
using namespace std;
const int N=7, E=21, NEG=-1000000, PRI=500000;
using Mat=array<int,E>;
using Pair=array<int,2>;
using Wall=array<int,3>;
int tix[N][N]; Pair ep[E]; int m[7]={0,0,0,0,1,12,144};
int pop(int x){return __builtin_popcount((unsigned)x);}
struct Node{bool low;vector<int> incident;};
struct Item{int lo,hi,bod;};
struct Shape{vector<Node> v;vector<Item> e;vector<int> leaf;int fixedmask;};
struct St{Mat low,high;};
struct Candidate{
  St s; array<Mat,2> exact; Wall wall; int R; int F;
  vector<Pair> dep; vector<int> bod;
};
bool add(Mat &M,int x,int y,int v) {
  if(x==y) return true;
  int e=tix[x][y];
  M[e]=max(M[e],v);
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    if(i==x||i==y||j==x||j==y) continue;
    int v1=min({M[tix[i][x]],v,M[tix[y][j]]});
    int v2=min({M[tix[i][y]],v,M[tix[x][j]]});
    M[tix[i][j]]=max({M[tix[i][j]],v1,v2});
  }
  for(int i=0;i<N;i++)if(i!=x&&i!=y){
    M[tix[i][x]]=max(M[tix[i][x]],min(v,M[tix[i][y]]));
    M[tix[i][y]]=max(M[tix[i][y]],min(v,M[tix[i][x]]));
  }
  return true;
}
bool legal(const St &s,const array<Mat,2>& X) {
  for(int e=0;e<E;e++){
    if(s.low[e]>X[0][e]||s.high[e]>X[1][e])return false;
    if(ep[e][0] && s.low[e]!=NEG && s.high[e]!=NEG){
      int cap=4*(m[ep[e][0]]+m[ep[e][1]]);
      int a=s.low[e] - (s.low[e]&1), b=s.high[e] - (s.high[e]&1);
      if(a+b>cap || (a+b==cap && (((s.low[e]|s.high[e]) &1)!=0)))return false;
    }
  }
  return true;
}
Shape shape(const vector<int> &arms,bool low,int F) {
  Shape x; x.fixedmask=F; x.v.push_back({low,{}});
  for(int len:arms){
    int prev=0;
    for(int i=0;i<len;i++){
      int n=x.v.size(); x.v.push_back({!x.v[prev].low,{}});
      int e=x.e.size();x.v[prev].incident.push_back(e);x.v[n].incident.push_back(e);
      x.e.push_back(x.v[n].low?Item{n,prev,0}:Item{prev,n,0});prev=n;
    }
    if(!x.v[prev].low) abort();
    int a=x.leaf.size();x.leaf.push_back(prev);
    x.v[prev].incident.push_back(-1-a);
  }
  return x;
}

bool unique_barycenter_min(const Mat &A,const Mat &X) {
  for(int i=1;i<=6;i++) if (X[tix[0][i]]!=INT_MAX) {
    int v=X[tix[0][i]]+2*m[i];
    bool unique=true;
    for(int j=1;j<=6;j++)if(j!=i)
      if(A[tix[0][j]]==NEG || A[tix[0][j]]+2*m[j]<=v)unique=false;
    if(unique)return true;
  }
  return false;
}
int compare_orientation(const Candidate& H, const Candidate& V, const St& s, bool swapped) {
  const Candidate& W=swapped?V:H;
  if(W.bod.size()!=2) return 9;
  auto e0=ep[W.bod[0]], e1=ep[W.bod[1]];
  const Mat& X=swapped?s.high:s.low;
  const Mat& Y=swapped?s.low:s.high;
  for(int i=0;i<2;i++){
    auto &e=i==0?e0:e1;
    int d=2*W.dep[i][0];
    bool zero0=X[tix[0][e[0]]]>d, zero1=X[tix[0][e[1]]]>d;
    if(zero0&&zero1) abort();
    if(!zero0&&!zero1) return 0; // triangle rather than parallel at a low depth
    if(zero1)swap(e[0],e[1]); // orient from zero to nonzero
  }
  auto gt=[&](int i,int j,int d){return i==j || Y[tix[i][j]]>d;};
  int d=PRI+2*W.dep[0][1];
  if(W.dep[0][1]!=W.dep[1][1])abort();
  bool same=gt(e0[0],e1[0],d)&&gt(e0[1],e1[1],d);
  bool flip=gt(e0[0],e1[1],d)&&gt(e0[1],e1[0],d);
  if(same==flip)abort();
  return same?1:-1;
}
void emit_trees(const Shape &x,const vector<int> &rb,vector<Candidate> &output) {
  vector<int> cod,freeF;
  for(int z=1;z<=3;z++)if((x.fixedmask>>(z-1))&1)freeF.push_back(z);
  int R=0;for(int r:rb)R|=1<<(r-1);
  for(int i:rb)for(int j:rb)if(i<j)cod.push_back(tix[i][j]);
  if(x.e.size()>cod.size())return;
  do{
    int em=0;for(unsigned e=0;e<x.e.size();e++)em|=1<<(ep[cod[e]][0]-1)|1<<(ep[cod[e]][1]-1);
    if(em!=R)continue;
    bool canonical=true;
    // Interchanging abstract arms of equal lengths is *not* quotiented,
    // because auxiliary labels are distinguished. Quotient only reordering
    // of unused edges in the permutation.
    for(unsigned j=x.e.size()+1;j<cod.size();j++)if(cod[j-1]>cod[j])canonical=false;
    if(!canonical)continue;
    vector<int> values(x.v.size(),INT_MAX);values[x.leaf[0]]=0;
    auto dfs=[&](auto&& rec,int i)->void{
      for(int q:x.v[i].incident)if(q>=0){
        auto e=x.e[q];int j=(e.lo==i?e.hi:e.lo);
        if(values[j]!=INT_MAX)continue;
        auto f=ep[cod[q]];values[j]=2*(m[f[0]]+m[f[1]])-values[i];rec(rec,j);
      }
    };dfs(dfs,x.leaf[0]);
    for(unsigned i=0;i<x.v.size();i++)for(unsigned j=0;j<i;j++)
      if(x.v[i].low==x.v[j].low && values[i]==values[j])canonical=false;
    if(!canonical)continue;
    St base; base.low.fill(NEG); base.high.fill(NEG);
    array<Mat,2> X;X[0].fill(INT_MAX);X[1].fill(INT_MAX);
    Wall wall={INT_MAX,INT_MAX,INT_MAX};
    for(unsigned i=0;i<x.leaf.size();i++) {
      int l=freeF[i],val=values[x.leaf[i]],e=tix[0][l];
      add(base.low,0,l,2*val);X[0][e]=2*val;wall[l-1]=val;
    }
    for(unsigned i=0;i<x.e.size();i++){
      auto e=x.e[i];int a=values[e.lo], b=values[e.hi];
      int q=cod[i];auto f=ep[q];
      add(base.low,f[0],f[1],2*a);add(base.high,f[0],f[1],2*b);
      X[0][q]=2*a;X[1][q]=2*b;
    }
    if(!legal(base,X))continue;
    vector<Pair> dp;for(auto e:x.e)dp.push_back({values[e.lo],values[e.hi]});
    vector<int> bod(cod.begin(),cod.begin()+x.e.size());
    auto match=[&](auto&& rec,unsigned vertex,St s)->void{
      if(vertex==x.v.size()){
        output.push_back({s,X,wall,R,x.fixedmask,dp,bod});return;
      }
      auto site=x.v[vertex];auto L=2*values[vertex]+1;
      int n=site.incident.size();
      if(n<2||n>3)abort();
      vector<Pair> ed;for(int e:site.incident)
        ed.push_back(e<0?Pair{0,freeF[-1-e]}:ep[cod[e]]);
      for(int bits=0;bits<(1<<(n-1));bits++){
        auto ed1=ed;
        for(int i=1;i<n;i++)if(bits>>(i-1)&1)swap(ed1[i][0],ed1[i][1]);
        for(int type=0;type<(n==3?3:1);type++){
          St s1=s;Mat &T=site.low?s1.low:s1.high;
          if(type==0){
            for(int i=1;i<n;i++)for(int b=0;b<2;b++)add(T,ed1[0][b],ed1[i][b],L);
          }else{
            for(int i=0;i<3;i++)add(T,ed1[i][1],ed1[(i+type)%3][0],L);
          }
          if(legal(s1,X))rec(rec,vertex+1,s1);
        }
      }
    };match(match,0,base);
  }while(next_permutation(cod.begin(),cod.end()));
}
int main(int argc,char **argv){
  int e=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){ep[e]={i,j};tix[i][j]=tix[j][i]=e++;}
  int k=argc>1?atoi(argv[1]):3;
  if(argc==5) for(int a=0;a<3;a++)m[a+4]=atoi(argv[a+2]);
  vector<Candidate> ts;
  for(int F=1;F<8;F++)if(pop(F)==k)
    for(int R=1;R<64;R++)if(pop(R)==3||pop(R)==4){
      vector<int> rb;for(int i=1;i<=6;i++)if((R>>(i-1))&1)rb.push_back(i);
      if(k==2){
        for(int i=2;i<=6;i+=2)emit_trees(shape({0,i},true,F),rb,ts);
      }else{
        for(int w=0;w<2;w++)
        for(int i=w;i<=6;i+=2)for(int j=w;j<=6;j+=2)for(int h=w;h<=6;h+=2)
          if(i+j+h>=2&&i+j+h<=6)emit_trees(shape({i,j,h},!w,F),rb,ts);
      }
    }
  cout<<"single-tree candidates="<<ts.size()<<endl;
  map<Wall,vector<int>> M;
  for(unsigned i=0;i<ts.size();i++)M[ts[i].wall].push_back(i);
  long cross=0,good=0,forced=0;map<Pair,int> bins;
  vector<tuple<int,int,int,int,int>> examples; map<array<int,3>,int> orientations;
  for(unsigned i=0;i<ts.size();i++){
    auto H=ts[i];Wall w=H.wall;for(int &l:w)if(l!=INT_MAX)l=-l;
    if(!M.count(w))continue;
    for(int j:M[w]){
      if(j<(int)i)continue;
      auto V=ts[j];
      if(pop(H.R&V.R)>1)continue;
      if(k==2 && all_of(w.begin(),w.end(),[](int v){return v==0||v==INT_MAX;}))continue;
      if(k==3 && w==Wall{0,0,0})continue;
      cross++;
      // Primary layer: high values are offset by a sentinel between low and high.
      // Think of the offset as 3*gamma, exceeding every finite depth difference.
      St s; s.low.fill(NEG);s.high.fill(NEG);
      Mat Z,X;Z.fill(INT_MAX);X.fill(INT_MAX);
      for(int q=0;q<E;q++){
        auto Hlow=H.s.low[q],Hhigh=H.s.high[q],Vlow=V.s.low[q],Vhigh=V.s.high[q];
        auto f=ep[q];
        add(s.low,f[0],f[1],Hlow);
        add(s.high,f[0],f[1],Vlow);
        if(Vhigh!=NEG)add(s.low,f[0],f[1],PRI+Vhigh);
        if(Hhigh!=NEG)add(s.high,f[0],f[1],PRI+Hhigh);
        Z[q]=H.exact[0][q];
        X[q]=V.exact[0][q];
        if(V.exact[1][q]!=INT_MAX)Z[q]=min(Z[q],PRI+V.exact[1][q]);
        if(H.exact[1][q]!=INT_MAX)X[q]=min(X[q],PRI+H.exact[1][q]);
      }
      bool ok=true;
      for(int q=0;q<E;q++){
        if(s.low[q]>Z[q]||s.high[q]>X[q]){ok=false;break;}
        if(ep[q][0]&&s.low[q]!=NEG&&s.high[q]!=NEG){
          int cap=PRI+4*(m[ep[q][0]]+m[ep[q][1]]);
          int a=s.low[q]-(s.low[q]&1),b=s.high[q]-(s.high[q]&1);
          if(a+b>cap || (a+b==cap && ((s.low[q]|s.high[q])&1))){ok=false;break;}
        }
      }
      if(ok && (unique_barycenter_min(s.low,Z)||unique_barycenter_min(s.high,X)))ok=false;
      if(ok){good++;
        int L=0;
        for(int b=1;b<=6;b++)if(!((H.R|V.R)&(1<<(b-1)))){if(L)abort();L=b;}
        if(!L)abort();
        auto ct=[&](const Mat &A,const Mat &E){
          int value=INT_MAX;
          for(int b=1;b<=6;b++)if(b!=L&&E[tix[0][b]]!=INT_MAX){
            int u=E[tix[0][b]]+2*m[b];bool good=true;
            for(int c=1;c<=6;c++)if(c!=b&&c!=L)
               if(A[tix[0][c]]==NEG||A[tix[0][c]]+2*m[c]<=u)good=false;
            if(good){if(value!=INT_MAX)abort(); value=u;}
          }
          if(value==INT_MAX)abort();
          return value;
        };
        int sum=ct(s.low,Z)+ct(s.high,X);
        if(sum>=2*m[L])abort();
        forced++;bins[{(int)H.bod.size(),(int)V.bod.size()}]++;

        int sh=compare_orientation(H,V,s,false),sv=compare_orientation(H,V,s,true);
        int hh=H.dep[0][0]==-V.dep[0][0]?1:-1;
        orientations[{sh,sv,hh}]++;
        if(examples.size()<100)examples.push_back({i,j,sh,sv,hh});
      }
    }
  }
  cout<<"centering auxiliary cap rejects="<<forced<<endl;
  cout<<"matching pairs="<<cross<<", survivors="<<good<<endl;
  for(auto [b,n]:bins)cout<<"edges "<<b[0]<<","<<b[1]<<": "<<n<<endl;
  auto print=[](const Candidate& c){
    cout<<"  F/R "<<c.F<<"/"<<c.R<<" aux";for(int i:c.wall)if(i!=INT_MAX)cout<<" "<<i;
    cout<<"  edges";for(unsigned i=0;i<c.bod.size();i++)
      cout<<" "<<ep[c.bod[i]][0]<<ep[c.bod[i]][1]<<"@"<<c.dep[i][0]<<","<<c.dep[i][1];
    cout<<endl;
  };
  for(auto [key,num]:orientations)cout<<"orientations "<<key[0]<<","<<key[1]<<" count "<<num<<endl;
  for(auto [i,j,h,v,hh]:examples){cout<<"s="<<h<<","<<v<<endl;print(ts[i]);print(ts[j]);}
}
