#include <array>
#include <vector>
#include <numeric>
#include <iostream>
#include <algorithm>
using namespace std;
using Block=vector<int>;
vector<Block> blocks;
void choose(int n,int pos,Block &v){if(!n){blocks.push_back(v);return;}for(int i=pos;i<=7-n;i++){v.push_back(i);choose(n-1,i+1,v);v.pop_back();}}
int main(int argc,char** argv){
 Block v;choose(4,0,v);choose(5,0,v);
 for(int p=3;p<=stoi(argv[1]);p+=2){bool prime=true;for(int k=3;k*k<=p;k+=2)if(p%k==0)prime=false;if(!prime)continue;
 vector<int> sq(p),inv(p);for(int j=1;j<p;j++)sq[j*j%p]=1;inv[1]=1;for(int j=2;j<p;j++)inv[j]=p-(p/j)*inv[p%j]%p;
 for(int t=1;t<=p/2;t++){if(!sq[(1+t*t)%p])continue;vector<pair<int,int>> orbits;
 for(int a=1;a<p;a++){int q=(1+t*a)%p;if(!sq[q])continue;int b=((t-a+p)*inv[q])%p;if(b<=a||a==t||b==t||!sq[(1+a*b)%p])continue;orbits.emplace_back(a,b);}
 int n=orbits.size();vector<vector<bool>> edge(n,vector<bool>(n));for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){auto [a,b]=orbits[i];auto [c,d]=orbits[j];edge[i][j]=sq[(1+a*c)%p]&&sq[(1+a*d)%p];}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(edge[i][j])for(int k=j+1;k<n;k++)if(edge[i][k]&&edge[j][k]){
 array<int,7>x{t,orbits[i].first,orbits[i].second,orbits[j].first,orbits[j].second,orbits[k].first,orbits[k].second};vector<int> marks;
 for(int m=0;m<56;m++){long e[6]{1,0,0,0,0,0};int size=0;for(int ix:blocks[m]){for(int l=++size;l>0;l--)e[l]=(e[l]+x[ix]*e[l-1])%p;}long h=e[1]-e[5];if((h*h-4*(1+e[2]+e[4]))%p==0)marks.push_back(m+560);}
 if(marks.size()>=3){cout<<p;for(int f:x)cout<<' '<<f;for(int m:marks)cout<<' '<<m;cout<<'\n';}
 }}}}
