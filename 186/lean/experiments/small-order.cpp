#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
inline int pop(int x){return __builtin_popcount((unsigned)x);}
inline int first(int s){return __builtin_ctz((unsigned)s);}
inline int neighbors(const array<int,7>& A,int s){
  int z=0;for(;s;s&=s-1)z|=A[first(s)];return z;
}
inline int ecc(const array<int,7>& A,int s,int full){
  int d=0;while(s!=full){int t=s|neighbors(A,s);if(t==s)return -1;s=t;++d;}return d;
}
// Explicit scan of each candidate induced bipartite subgraph. Test by per-vertex colors.
inline bool bipColors(const array<int,7>& A,int s){
  int seen=0,color=0;
  for(int rem=s;rem;rem&=rem-1){
    int root=rem&-rem; if(seen&root)continue;
    int layer=root;seen|=root;
    while(layer){
      int u=first(layer);layer&=layer-1;
      bool cu=(color>>u)&1;
      int adj=A[u]&s;
      if(cu?(adj&seen&color):(adj&seen&~color))return false;
      int add=adj&~seen;
      seen|=add;layer|=add;if(!cu)color|=add;
    }
  }
  return true;
}
int main(){
for(int n=2;n<=7;++n){
  const int full=(1<<n)-1;
  vector<pair<int,int>> es;
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)es.emplace_back(i,j);
  vector<int> masks;
  for(int m=1;m<=full;++m)masks.push_back(m);
  sort(masks.begin(),masks.end(),[](int a,int b){return pop(a)<pop(b);});
  long long total=0,fail=0,equal=0;
  int minSlack=100;
  for(uint32_t mask=0;mask<(1u<<es.size());++mask){
    if(pop((int)mask)<n-1)continue;
    array<int,7>A{},SQ{};
    for(uint32_t t=mask;t;t&=t-1){auto [u,v]=es[first(t)];A[u]|=1<<v;A[v]|=1<<u;}
    if(ecc(A,1,full)<0)continue;
    ++total;
    int radius=n,center=0;
    for(int i=0;i<n;++i)SQ[i]=(A[i]|neighbors(A,A[i]))&~(1<<i);
    for(int i=0;i<n;++i){
      int d=ecc(SQ,1<<i,full);
      if(d<radius){radius=d;center=1<<i;}else if(d==radius)center|=1<<i;
    }
    int minDom=n,maxBip=0;
    for(int s:masks){
      if((s|neighbors(A,s))!=full)continue;
      int t=s&-s;
      while(true){int z=t|(neighbors(A,t)&s);if(t==z)break;t=z;}
      if(t==s){minDom=pop(s);break;}
    }
    for(auto i=masks.rbegin();i!=masks.rend();++i){
      if(bipColors(A,*i)){maxBip=pop(*i);break;}
    }
    int rhs=pop(neighbors(A,center))+2*ecc(A,center,full);
    // K2 is the sole n=2 connected graph; its spanning tree has two leaves.
    int L=n==2?2:n-minDom;
    int slack=L+maxBip-rhs;
    minSlack=min(minSlack,slack);fail+=slack<0;equal+=slack==0;
  }
  cout<<n<<" "<<total<<" "<<fail<<" "<<equal<<" "<<minSlack<<"\n";
}
}
