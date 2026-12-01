#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;using Mask=__uint128_t; using Block=vector<int>;
vector<Block> blocks;array<int,7> X;int p;vector<Mask> adj;
void choose(int n,int pos,Block &v){if(!n){blocks.push_back(v);return;}for(int i=pos;i<=7-n;i++){v.push_back(i);choose(n-1,i+1,v);v.pop_back();}}
int firstbit(Mask q){return (uint64_t)q?__builtin_ctzll((uint64_t)q):64+__builtin_ctzll((uint64_t)(q>>64));}
int pop(Mask q){return __builtin_popcountll((uint64_t)q)+__builtin_popcountll((uint64_t)(q>>64));}
void walk(Mask mask,int depth){if(depth<7){while(pop(mask)>=7-depth){int i=firstbit(mask);mask&=mask-1;X[depth]=i;walk(mask&adj[i],depth+1);}return;}
 if(X[0]>p-X[6])return;vector<int> marks;int n5=0;for(int m=0;m<56;m++){long e[6]{1};int j=0;for(int ix:blocks[m]){for(int k=++j;k>0;k--)e[k]=(e[k]+X[ix]*e[k-1])%p;}long w=e[1]-e[5];if((w*w-4*(1+e[2]+e[4]))%p==0){marks.push_back(m+560);n5+=(m>=35);}}
 if(n5>=2&&marks.size()>=5){cout<<p;for(auto x:X)cout<<' '<<x;for(auto m:marks)cout<<' '<<m;cout<<'\n';}}
int main(int argc,char**argv){Block v;choose(4,0,v);choose(5,0,v);for(p=3;p<=stoi(argv[1]);p+=2){bool prime=true;for(int k=3;k*k<=p;k+=2)if(p%k==0)prime=false;if(!prime)continue;vector<bool> sq(p);for(int i=1;i<p;i++)sq[i*i%p]=true;adj.assign(p,0);for(int i=1;i<p;i++)for(int j=i+1;j<p;j++)if(sq[(1+i*j)%p])adj[i]|=Mask(1)<<j;walk((Mask(1)<<p)-2,0);}}
