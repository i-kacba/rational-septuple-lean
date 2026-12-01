// Fibres above two p-adic units with nonsquare product. All other entries are integral.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Block = std::vector<int>;
struct Row { std::string id; std::array<Block,5> marks; std::array<int,3> labels,steps; };
int p;
std::vector<int> root, inv;
int mod(int v) { return (v%p+p)%p; }
bool bonded(int a,int b) { return root[mod(1+a*b)]>=0; }

std::array<int,3> quadratic(const std::array<int,7>& x,const Block& mark,int omit) {
    int s[5]={1,0,0,0,0};
    for (int j:mark) if (j!=omit) for(int k=4;k>0;--k) s[k]=mod(s[k]+x[j]*s[k-1]);
    return {mod((1-s[4])*(1-s[4])),mod(-2*((1+s[4])*s[1]+2*s[3])),mod(s[1]*s[1]-4*(1+s[2]+s[4]))};
}

bool extend(const Row& r,std::array<int,7>& x,int level) {
    if(level==3) {
        for(const auto& block:r.marks) {
            int j=block.back(); auto q=quadratic(x,block,j);
            if(mod((q[0]*x[j]+q[1])*x[j]+q[2])) return false;
        }
        return true;
    }
    int j=r.labels[level]; auto q=quadratic(x,r.marks[r.steps[level]],j);
    auto try_value=[&](int v){
        for(int z:x) if(z>=0 && !bonded(z,v)) return false;
        x[j]=v; bool ok=extend(r,x,level+1); x[j]=-1; return ok;
    };
    int a=q[0],b=q[1],c=q[2];
    if(!a) {
        if(b) return try_value(mod(-c*inv[b]));
        if(c) return false;
        for(int t=0;t<p;t++) if(try_value(t)) return true;
        return false;
    }
    int s=root[mod(b*b-4*a*c)];
    if(s<0) return false;
    return try_value(mod((-b+s)*inv[mod(2*a)])) || (s && try_value(mod((-b-s)*inv[mod(2*a)])));
}

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    p=std::atoi(argv[1]);
    root.assign(p,-1);inv.assign(p,0);
    for(int t=0;t<p;t++) { root[t*t%p]=t; for(int u=1;u<p;u++) if(t*u%p==1) inv[t]=u; }
    for(;;) {
        Row row;
        if (!(std::cin >> row.id)) break;
        for(auto& b:row.marks) { std::string s;std::cin>>s;for(char c:s)b.push_back(c-'0'); }
        for(int i=0;i<3;i++) std::cin>>row.labels[i]>>row.steps[i];
        for(int a=1;a<p;a++) for(int b=1;b<p;b++) {
            if(root[a*b%p]>=0 || !bonded(a,b)) continue;
            Block pool; for(int t=0;t<p;t++) if(bonded(a,t)&&bonded(b,t)) pool.push_back(t);
            bool ok=false; std::array<int,7> x={a,b,-1,-1,-1,-1,-1};
            for(int c:pool) { x[2]=c; for(int e:pool) if(bonded(c,e)) {
                x[4]=e; if(extend(row,x,0)) {ok=true;break;}
            } if(ok) break; }
            if(!ok) std::cout<<row.id<<' '<<p<<' '<<a<<' '<<b<<'\n';
        }
    }
}
