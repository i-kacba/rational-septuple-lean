#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u128; typedef unsigned long long u64;
static bool issq(u128 x){ if(!x) return true; long double s=sqrtl((long double)x); u128 r=(u128)s; while(r*r>x) r--; while((r+1)*(r+1)<=x) r++; return r*r==x; }
int main(int c,char**v){ int H=atoi(v[1]); vector<pair<u64,u64>> L; long a=0,b=1,cc=1,d=H; while(!(cc==1&&d==1)){L.push_back({(u64)cc,(u64)d}); long k=(H+b)/d; long e=k*cc-a,f=k*d-b; a=cc;b=d;cc=e;d=f;}
 long n=0; for(size_t i=0;i<L.size();i++){ u128 p=L[i].first,q=L[i].second,A=p*p+q*q; for(size_t j=i+1;j<L.size();j++){ u128 r=L[j].first,s=L[j].second,B=r*r+s*s; u128 base=2*A*B; u128 X=p*p*r*r+q*q*s*s; if(!issq(base*X)) continue; u128 Y=p*p*s*s+q*q*r*r; if(issq(base*Y)){ printf("%llu %llu %llu %llu\n",(u64)p,(u64)q,(u64)r,(u64)s); n++;}}} fprintf(stderr,"brute edges %ld\n",n);}
