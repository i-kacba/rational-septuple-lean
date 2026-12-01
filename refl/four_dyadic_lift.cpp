// Newton lifting on x_i=2^{w_i}u_i with odd u_i. Exact rational replay verifies the output.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std; using U=uint64_t;using I7=array<int,7>;using V7=array<U,7>;using E6=array<int,6>;using Lin=array<array<U,8>,6>;
int val(U a){return countr_zero(a);}
U inv(U a){U t=a;for(int n=0;n<6;n++)t*=2-a*t;return t;}
struct Term{int id,v;U odd;};struct Row{char head;E6 orig,tree;};
vector<I7> mono;vector<vector<Term>> poly;vector<Row> rows;vector<I7> perms[2];
struct Chart{
 I7 w;vector<int> costs,shift;vector<U> monval;
 Chart(const I7& ww):w(ww),costs(mono.size()),shift(poly.size()),monval(mono.size()){
  for(size_t j=0;j<mono.size();j++)for(int i=0;i<7;i++)costs[j]+=w[i]*mono[j][i];
  for(size_t k=0;k<poly.size();k++){shift[k]=10000;for(auto a:poly[k])shift[k]=min(shift[k],a.v+costs[a.id]);}
 }
 void point(const V7& u){for(size_t j=0;j<mono.size();j++){U z=1;for(int i=0;i<7;i++)for(int k=0;k<mono[j][i];k++)z*=u[i];monval[j]=z;}}
 U eval(int k,array<U,8>* grad=nullptr){U z=0;for(auto a:poly[k]){int e=costs[a.id]+a.v-shift[k];if(e>=64)continue;U y=(monval[a.id]*a.odd)<<e;z+=y;if(grad)for(int j=0;j<7;j++)(*grad)[j]+=y*mono[a.id][j];}return z;}
};
bool solve(Lin A,V7& sol,int& worst){
 I7 order{0,1,2,3,4,5,6};worst=0;
 for(int i=0;i<6;i++){int v=64,k=-1,j=-1;for(int l=i;l<6;l++)for(int h=i;h<7;h++)if(val(A[l][h])<v){v=val(A[l][h]);k=l;j=h;}
  if(v>=36)return false;worst=v;swap(A[i],A[k]);for(auto& r:A)swap(r[i],r[j]);swap(order[i],order[j]);U unit=inv(A[i][i]>>v);
  for(int l=i+1;l<6;l++){U q=(A[l][i]>>v)*unit;for(int h=i;h<8;h++)A[l][h]-=q*A[i][h];}
 }
 V7 dx{};for(int i=5;i>=0;i--){U t=A[i][7];for(int j=i+1;j<7;j++)t-=A[i][j]*dx[j];int v=val(A[i][i]);if(val(t)<=v)return false;dx[i]=(t>>v)*inv(A[i][i]>>v);}
 for(int i=0;i<7;i++)sol[order[i]]=dx[i];return true;
}
bool ordinary(const V7& u,const I7& w,int reliable){for(int i=0;i<7;i++)for(int j=0;j<i;j++){
 if(w[i]==w[j]&&val(u[i]-u[j])>=reliable)return false;int s=w[i]+w[j];U t=u[i]*u[j];
 if(s<0){if(s%2)return false;U q=t+(-s<64?U(1)<<-s:0);if((q&7)!=1)return false;}
 else if(s<=2){U q=1+(t<<s);int e=val(q);if(e+3>reliable||e%2||((q>>e)&7)!=1)return false;}
 }return true;}
bool lift(Chart& c,const E6& eq,V7 u,int idx,int primeThreshold){
 for(int step=0;step<14;step++){c.point(u);Lin a{};int n=64;for(int i=0;i<6;i++){U f=c.eval(eq[i],&a[i]);a[i][7]=-f;n=min(n,val(f));}
  V7 du{};int worst=0;if(!solve(a,du,worst))return false;
  if(n>=primeThreshold&&n>2*worst&&ordinary(u,c.w,n-worst)){cout<<idx<<' '<<n<<' '<<worst;for(auto x:c.w)cout<<' '<<x;for(auto x:u)cout<<' '<<x;cout<<endl;return true;}
  for(int j=0;j<7;j++)u[j]+=u[j]*du[j];
 }return false;
}
int main(int argc,char** argv){int lo=stoi(argv[1]),hi=stoi(argv[2]),threshold=stoi(argv[3]),maxtries=stoi(argv[4]);ifstream cfg("four_dyadic_model.dat");int np,nr;cfg>>np>>nr;map<I7,int> ids;
 for(int k=0;k<np;k++){int n;cfg>>n;vector<Term> p;while(n--){int z;I7 e;cfg>>z;for(auto& x:e)cfg>>x;if(!ids.count(e)){int t=mono.size();ids[e]=t;mono.push_back(e);}int v=val(U(z));p.push_back({ids[e],v,U(z/(1<<v))});}poly.push_back(p);}
 for(int i=0;i<nr;i++){Row r;cfg>>r.head;for(auto& t:r.orig)cfg>>t;for(auto& t:r.tree)cfg>>t;rows.push_back(r);}
 for(auto& ps:perms){int n;cfg>>n;while(n--){I7 p;for(auto& j:p)cfg>>j;ps.push_back(p);}}
 vector<int> tries(nr),done(nr);if(argc>5){ifstream todo(argv[5]);int i;fill(done.begin(),done.end(),-1);while(todo>>i)done.at(i)=0;}ifstream src(argc>6?argv[6]:"four_dyadic_centres.dat");char h;I7 ws;V7 us;int index=0,attempt=0;
 while(src>>h){for(int j=0;j<7;j++)src>>ws[j]>>us[j];int ordinal=index++;if(ordinal<lo)continue;if(ordinal>=hi)break;
  for(auto p:perms[h=='D']){I7 w;V7 u;for(int j=0;j<7;j++){w[p[j]]=ws[j];u[p[j]]=us[j];}Chart c(w);c.point(u);vector<int> vals(np,-1);
   for(int i=0;i<nr;i++){auto& r=rows[i];if(done[i]||r.head!=h||tries[i]>=maxtries)continue;bool go=true;for(int j:r.tree){if(vals[j]<0)vals[j]=val(c.eval(j));if(vals[j]<threshold){go=false;break;}}
    if(go){attempt++;tries[i]++;done[i]=lift(c,r.tree,u,i,40);c.point(u);}
   }
  }
 }cerr<<"centres "<<lo<<' '<<min(index,hi)<<" attempts "<<attempt<<" found "<<count(done.begin(),done.end(),1)<<endl;
}
