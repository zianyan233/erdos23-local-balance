#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
int main() {
  constexpr int n = 8, N = 3*n;
  const std::array<std::array<int, 3>,3> step{{{0,1,4},{0,4,5},{2,3,7}}};
  const std::array<std::pair<int,int>,3> pair{{{0,1},{1,2},{0,2}}};
  std::array<std::uint32_t,N> neigh{};
  for(int s=0;s<3;++s) for(int i=0;i<n;++i) for(int d:step[s]) {
    auto [a,b]=pair[s]; int v=a*n+i,u=b*n+(i+d)%n;
    neigh[u]|=1U<<v;neigh[v]|=1U<<u;
  }
  int edges=0;
  for(int v=0;v<N;++v) {
    edges+=std::popcount(neigh[v]);
    for(int u=0;u<N;++u) if(neigh[v]>>u&1) assert(!(neigh[v]&neigh[u]));
    for(int s=0;s<3;++s) if(s!=v/n)
      assert(std::popcount(neigh[v] & (255U<<(s*n)))==3);
  }
  edges/=2;
  int cut=0,maxcut=0;
  std::uint32_t mask=0;
  for(std::uint32_t i=1;i<(1U<<(N-1));++i) {
    int u=std::countr_zero(i);
    int oldcross=std::popcount(neigh[u] & ((mask>>u&1) ? ~mask : mask));
    cut+=std::popcount(neigh[u])-2*oldcross;
    mask^=1U<<u;
    if(cut>maxcut)maxcut=cut;
  }
  std::cout << N << " vertices; " << edges << " edges; "
      << maxcut << " exact MaxCut; " << edges-maxcut << " deletions\n";
}
