// Sieve the genus-five necessary condition for a regular signed sextuple.
// Every reduced unit-circle sine with positive denominator <= N is a leg
// of one primitive Pythagorean triangle with hypotenuse <= N.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using U = std::uint64_t;
struct Sine { U klass; unsigned num, den; };

bool square(U u) {
    U r = std::sqrt(static_cast<long double>(u));
    return r*r==u || (r+1)*(r+1)==u;
}

int main(int argc,char** argv) {
    const unsigned limit=argc==2 ? std::stoul(argv[1]) : 1000000;
    if (!limit || limit>100000000) return 1;
    std::vector<unsigned> kernel(limit+1,1);
    {
        std::vector<bool> composite(limit+1);
        for (unsigned p=2; p<=limit; ++p) {
            if (composite[p]) continue;
            for (U k=2*U(p); k<=limit; k+=p) composite[k]=true;
            for (U power=p; power<=limit; power*=p) {
                for (U k=power; k<=limit; k+=power) {
                    if (kernel[k]%p==0) kernel[k]/=p; else kernel[k]*=p;
                }
            }
        }
    }
    std::vector<Sine> data;
    for (unsigned m=2; m*m+1<=limit; ++m) {
        for (unsigned n=1+(m%2); n<m && m*m+n*n<=limit; n+=2) {
            if (std::gcd(m,n)!=1) continue;
            unsigned h=m*m+n*n;
            for (auto leg : {m*m-n*n,2*m*n})
                data.push_back({U(kernel[h])*kernel[leg],leg,h});
        }
    }
    std::sort(data.begin(),data.end(),[](const Sine& a,const Sine& b){return a.klass<b.klass;});
    U checks=0,hits=0;
    for (auto d : data) {
        U wanted=d.klass%2==0 ? d.klass/2 : 2*d.klass;
        auto it=std::lower_bound(data.begin(),data.end(),wanted,[](const Sine& r,U c){return r.klass<c;});
        for (; it!=data.end() && it->klass==wanted; ++it) {
            U top=U(d.num)*it->den, used=U(it->num)*d.den;
            if (2*used>=top) continue;
            ++checks;
            U v=top-used,w=U(d.den)*it->den,g=std::gcd(v,w);
            v/=g; w/=g;
            if (w>limit || U(kernel[v])*kernel[w]!=wanted || !square(w*w-v*v)) continue;
            ++hits;
            std::cout << it->num << '/' << it->den << ' ' << v << '/' << w << ' '
                      << d.num << '/' << d.den << '\n';
        }
    }
    std::cerr << "sines=" << data.size() << " candidate_pairs=" << checks << " triples=" << hits << '\n';
}
