// Lift affine mirror coordinates at a fixed integral axis. A stored centre has v(F)>=k>2v(det dF).
#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <set>
#include <numeric>
using namespace std; using Z=long long; using T=array<Z,3>; using Block=vector<int>;
vector<Block> blocks;void choose(int n,int s,Block &v){if(!n){blocks.push_back(v);return;}for(int i=s;i<=7-n;i++){v.push_back(i);choose(n-1,i+1,v);v.pop_back();}}
Z p,t,M;T ids; int nodes,limit; Z mod(Z a){a%=M;return a<0?a+M:a;} Z mult(Z a,Z b){return mod(a*b);}
Z inv(Z a){Z r=M,s=0,u=a,v=1;while(u){Z q=r/u,z=r-q*u,w=s-q*v;r=u;s=v;u=z;v=w;}return r==1?mod(s):-1;}
int val(Z z,int k){if(!z)return k;int n=0;while(z%p==0){z/=p;n++;}return n;}
bool maybe_square(Z z,int k){if(!z)return true;int n=val(z,k);if(n%2)return false;for(int i=0;i<n;i++)z/=p;if(p==2)return z%(1<<min(3,k-n))==1;for(int i=1;i<p;i++)if(i*i%p==z%p)return true;return false;}
using Seven=array<Z,7>;
Z equation(const Seven& x,const Block& b,T* grad,const T& der){
 array<Z,6> e{1};int n=0;for(int i:b){for(int k=++n;k>0;k--)e[k]=mod(e[k]+x[i]*e[k-1]);}Z a=mod(e[1]-e[5]);
 if(grad){grad->fill(0);for(int i:b)if(i){Z q[5]{1};for(int k=1;k<=4;k++)q[k]=mod(e[k]-x[i]*q[k-1]);Z dp=mod(2*a*(1-(n==5?q[4]:0))-4*(q[1]+q[3]));int j=(i-1)/2;(*grad)[j]=mod((*grad)[j]+dp*(i%2?1:der[j]));}}
 return mod(a*a-4*(1+e[2]+e[4]));}
bool search(T x,int k,Z m){if(++nodes>limit)return false;M=m;Seven v{mod(t)};T der;for(int i=0;i<3;i++){Z u=inv(mod(1+t*x[i]));if(u<0)return false;v[1+2*i]=x[i];v[2+2*i]=mult(t-x[i],u);der[i]=mult(-1-t*t,mult(u,u));}
 T J[3];for(int i=0;i<3;i++)if(equation(v,blocks[ids[i]-560],nullptr,der))return false;
 int guard=0;for(int i=0;i<7;i++){guard=max(guard,val(v[i],k));for(int j=0;j<i;j++){Z q=mod(1+v[i]*v[j]);if(!maybe_square(q,k))return false;guard=max(guard,max(val(q,k),val(mod(v[i]-v[j]),k)));}}
 for(int i=0;i<3;i++)equation(v,blocks[ids[i]-560],&J[i],der);Z d=0;for(int i=0;i<3;i++)d=mod(d+mult(J[0][i],mod(J[1][(i+1)%3]*J[2][(i+2)%3]-J[1][(i+2)%3]*J[2][(i+1)%3])));int w=val(d,k);
 if(k>2*w && k-w>guard){cout<<ids[0]<<' '<<ids[1]<<' '<<ids[2]<<' '<<p<<' '<<t<<' '<<k<<' '<<w<<' '<<guard;for(auto a:x)cout<<' '<<a;cout<<endl;return true;}
 if(k==12 || nodes>=limit || m*p>50000000)return false;
 for(int a=0;a<p;a++)for(int b=0;b<p;b++)for(int c=0;c<p;c++)if(search({x[0]+a*m,x[1]+b*m,x[2]+c*m},k+1,m*p))return true;return false;}
int main(){Block b;choose(4,0,b);choose(5,0,b);while(cin>>ids[0]>>ids[1]>>ids[2]>>p>>limit){bool done=false;for(int scale=1;scale<=18&&!done;scale++){t=p*scale;if(p==2)t*=2;if(!maybe_square(1+t*t,8))continue;nodes=0;for(int i=0;i<p&&!done;i++)for(int j=0;j<p&&!done;j++)for(int l=0;l<p&&!done;l++)done=search({i,j,l},1,p);}}}
