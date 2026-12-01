#include <algorithm>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;
int main(int argc,char**argv){int H=stoi(argv[1]),p,n;vector<pair<int,vector<int>>> rules;while(cin>>p>>n){vector<int> s;for(int i=0,x;i<n;i++){cin>>x;s.push_back(x);}rules.emplace_back(p,s);}
sort(rules.begin(),rules.end(),[](auto &a,auto &b){return a.second.size()*b.first<b.second.size()*a.first;});long long count=0;for(int b=1;b<=H;b++){vector<char> ok(2*H+1,1);
for(auto&[prime,rr]:rules){if(b%prime==0)continue;vector<char> residue(prime);for(int v:rr)residue[(v*(b%prime))%prime]=1;for(int i=0;i<prime;i++)if(!residue[(prime+i-H%prime)%prime])for(int j=i;j<=2*H;j+=prime)ok[j]=0;}
for(int i=0;i<=2*H;i++)if(ok[i]&&gcd(i-H,b)==1){cout<<i-H<<' '<<b<<'\n';++count;}}cerr<<"H="<<H<<" candidates surviving "<<count<<'\n';}
