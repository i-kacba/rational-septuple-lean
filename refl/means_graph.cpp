// Enumerate primitive four-sets with square quadratic means of every pair.
// Each odd pair arises by scaling a primitive Pythagorean triangle.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
int main(int argc,char** argv){
    const int H=std::atoi(argv[1]);
    std::vector<std::vector<int>> adj((H+1)/2);
    long long pairs=0, triangles=0, primitive_triangles=0, quads=0;
    for(long long m=2;m*m<=2LL*H;m++)for(long long n=1;n<m;n++){
        if((m-n)%2==0||std::gcd(m,n)!=1) continue;
        const int a=std::abs(m*m-n*n-2*m*n), b=m*m-n*n+2*m*n;
        if(a==0||b>H) continue;
        for(int k=1;k<=H/b;k+=2){adj[(a*k-1)/2].push_back(b*k);pairs++;}
    }
    for(auto& ns:adj) std::sort(ns.begin(),ns.end());
    std::vector<int> common;
    for(int a=1;a<=H;a+=2){
        const auto& A=adj[(a-1)/2];
        for(auto bp=A.begin();bp!=A.end();++bp){
            const int b=*bp; const auto& B=adj[(b-1)/2]; common.clear();
            std::set_intersection(bp+1,A.end(),B.begin(),B.end(),std::back_inserter(common));
            triangles+=common.size();
            for(auto cp=common.begin();cp!=common.end();++cp){
                const int c=*cp; const auto k=std::gcd(std::gcd(a,b),c);
                if(k==1){primitive_triangles++; if(argc>2) std::cout << "T " << a << ' ' << b << ' ' << c << '\n';}
                const auto& C=adj[(c-1)/2];
                for(auto dp=cp+1;dp!=common.end();++dp){
                    const int d=*dp;
                    if(std::gcd(k,d)==1&&std::binary_search(C.begin(),C.end(),d)){
                        std::cout<<a<<' '<<b<<' '<<c<<' '<<d<<'\n'; quads++;
                    }
                }
            }
        }
    }
    std::cerr<<"H "<<H<<" pairs "<<pairs<<" triangles "<<triangles<<" primitive triangles "<<primitive_triangles<<" primitive quads "<<quads<<'\n';
}
