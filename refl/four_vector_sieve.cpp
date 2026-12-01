// Exact projective fraction sieve. Each period is repeated for contiguous vector loads.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <cstring>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = uint64_t;
using Lanes = Word __attribute__((vector_size(32)));
bool empty_lanes(Lanes v) { return !(v[0]|v[1]|v[2]|v[3]); }
constexpr int chunk = 256;
struct Mask {
    int m=1, period=1, stride=0;
    double density=1;
    std::vector<Word> words;
    std::vector<unsigned char> nonempty;
    const Word* row(int q) const { return &words[(q%m)*stride]; }
};
int residue(int x,int m) { x%=m;return x<0 ? x+m : x; }
Mask prime_mask(int p,int m,const std::string& finite,const std::string& inverse,int H) {
    if(int(finite.size())!=m || int(inverse.size())!=m)throw std::runtime_error("invalid masks");
    Mask mask;
    mask.m=m;mask.period=m/std::gcd(m,64);mask.stride=mask.period+chunk;
    mask.words.resize(size_t(m)*mask.stride);
    std::vector<int> inv(m);
    for(int a=1;a<m;++a)if(a%p) {
        for(int b=1;b<m;++b)if(a*b%m==1){inv[a]=b;break;}
        if(!inv[a])throw std::runtime_error("invalid prime power");
    }
    long long accepted=0;
    for(int q=0;q<m;++q) {
        std::vector<int> yes(m);
        for(int a=0;a<m;++a) {
            yes[a]=q%p ? finite[a*inv[q]%m]=='1' :
                          a%p && inverse[q*inv[a]%m]=='1';
            accepted+=yes[a];
        }
        Word* row=&mask.words[q*mask.stride];
        int a=residue(-H,m);
        for(int b=0;b<mask.period;++b) {
            Word bits=0;
            for(int i=0;i<64;++i) {
                bits|=Word(yes[a])<<i;
                if(++a==m)a=0;
            }
            row[b]=bits;
        }
        for(int b=mask.period;b<mask.stride;++b)row[b]=row[b-mask.period];
    }
    mask.density=double(accepted)/(m*m);
    return mask;
}
Mask combine(const Mask& a,const Mask& b) {
    Mask c;
    c.m=a.m*b.m;c.period=a.period*b.period;c.stride=c.period+chunk;
    c.words.resize(size_t(c.m)*c.stride);
    c.density=a.density*b.density;
    for(int q=0;q<c.m;++q) {
        const Word* x=a.row(q);const Word* y=b.row(q);
        Word* out=&c.words[q*c.stride];
        for(int j=0;j<c.period;++j)out[j]=x[j%a.period]&y[j%b.period];
        for(int j=c.period;j<c.stride;++j)out[j]=out[j-c.period];
    }
    return c;
}
int main(int argc,char** argv) {
    if(argc!=4)return 2;
    int H=std::stoi(argv[1]),Q=std::stoi(argv[2]);
    std::ifstream input(argv[3]);
    if(!input || H<1 || Q<1 || H>10000000)return 2;
    std::vector<Mask> pending,groups;
    std::vector<int> no_simple_pole;
    for(std::string line;std::getline(input,line);) {
        std::istringstream row(line);int p,m;std::string code,finite,inverse;
        if(!(row>>p>>code))return 2;
        if(code.size()==size_t(p+1) && code.find_first_not_of("01")==std::string::npos) {
            m=p;finite=code.substr(0,p);inverse=std::string(m,'0');inverse[0]=code[p];
            int simple;
            if(row>>simple){if(simple==0)no_simple_pole.push_back(p);else if(simple!=1)return 2;}
        } else {
            m=std::stoi(code);
            if(!(row>>finite>>inverse))return 2;
        }
        if(finite.find_first_not_of("01")!=std::string::npos || inverse.find_first_not_of("01")!=std::string::npos)return 2;
        pending.push_back(prime_mask(p,m,finite,inverse,H));
    }
    while(!pending.empty()) {
        auto best=std::min_element(pending.begin(),pending.end(),[](auto& a,auto& b){return a.density<b.density;});
        Mask g=std::move(*best);pending.erase(best);
        for(;;) {
            auto other=pending.end();
            for(auto it=pending.begin();it!=pending.end();++it) {
                if(g.m*it->m>1450)continue;
                if(other==pending.end() || it->density<other->density)other=it;
            }
            if(other==pending.end())break;
            g=combine(g,*other);pending.erase(other);
        }
        groups.push_back(std::move(g));
    }
    std::sort(groups.begin(),groups.end(),[](auto& a,auto& b){return a.density<b.density;});
    if(groups.size()<9)return 2;
    for(auto& g:groups) {
        g.nonempty.resize(g.m);
        for(int q=0;q<g.m;++q) {
            const Word* x=g.row(q);
            g.nonempty[q]=std::any_of(x,x+g.period,[](Word w){return w!=0;});
        }
    }
    const int blocks=(2*H)/64+1;
    unsigned tail=(2*H)%64;
    std::vector<const Word*> base(groups.size()),start(groups.size());
    std::vector<std::vector<int>> phases;
    for(int off=0;off<blocks;off+=chunk) {
        auto& row=phases.emplace_back();
        for(const auto& g:groups)row.push_back(off%g.period);
    }
    for(int q=1;q<=Q;++q) {
        if(std::any_of(no_simple_pole.begin(),no_simple_pole.end(),[&](int p){return q%p==0 && (q/p)%p!=0;}))continue;
        bool empty=false;
        for(size_t j=0;j<groups.size();++j) {
            base[j]=groups[j].row(q);
            // Whole forbidden denominator classes are common at ramified fibres.
            if(!groups[j].nonempty[q%groups[j].m]){empty=true;break;}
        }
        if(empty)continue;
        for(int off=0;off<blocks;off+=chunk) {
            int length=std::min(chunk,blocks-off);
            const auto& phase=phases[off/chunk];
            for(size_t j=0;j<groups.size();++j)start[j]=base[j]+phase[j];
            for(int i=0;i<length;i+=4) {
                auto load=[&](int j){Lanes v; std::memcpy(&v,start[j]+i,sizeof(v)); return v;};
                auto v=load(0)&load(1)&load(2)&load(3)&load(4)&load(5);
                if(empty_lanes(v))continue;
                v=v&load(6)&load(7)&load(8);
                if(empty_lanes(v))continue;
                size_t j=9;
                while(j+2<groups.size()) {
                    v=v&load(j)&load(j+1)&load(j+2);
                    j+=3;
                    if(empty_lanes(v))break;
                }
                if(empty_lanes(v))continue;
                for(;j<groups.size();++j)v=v&load(j);
                alignas(32) Word bits[4];
                std::memcpy(bits,&v,sizeof(v));
                for(int l=0;l<4 && i+l<length;++l) {
                    int b=off+i+l;Word w=bits[l];
                    if(b==blocks-1)w&=(~Word(0)>>(63-tail));
                    while(w) {
                        int n=64*b+std::countr_zero(w)-H;
                        if(std::gcd(n,q)==1)std::cout<<n<<' '<<q<<'\n';
                        w&=w-1;
                    }
                }
            }
        }
    }
    return std::cout?0:1;
}
