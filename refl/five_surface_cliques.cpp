// Enumerate all unordered four-cliques of bounded-height nonzero rationals.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

struct Ratio { int n,d; };

bool square(long long a) {
    if (a<=0) return false;
    switch (a&15) { case 0: case 1: case 4: case 9: break; default: return false; }
    long long t=std::sqrt(static_cast<double>(a));
    return t*t==a || (t+1)*(t+1)==a || (t-1)*(t-1)==a;
}

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    int h=std::atoi(argv[1]);
    if(h<1 || h>2000) return 2;
    std::vector<Ratio> v;
    for(int d=1;d<=h;d++) for(int n=-h;n<=h;n++)
        if(n && std::gcd(n,d)==1) v.push_back({n,d});
    std::vector<std::vector<int>> nb(v.size());
    for(size_t j=0;j<v.size();j++) for(size_t i=0;i<j;i++) {
        long long de=v[i].d*v[j].d;
        if(square((v[i].n*v[j].n+de)*de)) nb[i].push_back(j);
    }
    for(size_t i=0;i<v.size();i++) for(int j:nb[i]) {
        std::vector<int> both;
        std::set_intersection(nb[i].begin(),nb[i].end(),nb[j].begin(),nb[j].end(),std::back_inserter(both));
        for(int k:both) for(int l:nb[k]) if(std::binary_search(both.begin(),both.end(),l)) {
            for(int z:{int(i),j,k,l}) std::printf("%d/%d ",v[z].n,v[z].d);
            std::putchar('\n');
        }
    }
}
