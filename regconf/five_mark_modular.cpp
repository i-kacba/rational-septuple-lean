// Count labelled, guarded points in the three canonical seed charts.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>

using namespace std;

struct Equation {
    char kind;
    vector<int> labels;
};

struct Node {
    vector<pair<int,int>> children;
    vector<int> rows;
};

struct Triple {
    int h, s, q;
};

struct Roots {
    array<int,2> x{};
    int size = 0;
};

class Counter {
    int p;
    vector<int> square_root, inverse, products;
    vector<vector<int>> pieza_products;
    array<array<int,7>,7> edge{};
    array<array<int,22>,3> root{};
    vector<Node> nodes;
    vector<Equation> equations;
    vector<int> seen;
    vector<bool> holds;
    vector<uint64_t> counts;
    array<int,7> x{};
    int stamp = 0;

    int mod(int a) const { int r=a%p; return r<0 ? r+p : r; }
    int mul(int a,int b) const { return products[a*p+b]; }
    int bond(int a,int b) const { int r=mul(a,b)+1; return r==p ? 0 : r; }

    Triple triple(int a,int b,int c) const {
        int h=mul(mul(a,b),c);
        return {h,mod(2*h+a+b+c),mul(mul(bond(a,b),bond(a,c)),bond(b,c))};
    }

    Roots quadratic(int a,int b,int c) const {
        if (!a) {
            if (b) return {{mul(mod(-c),inverse[b]),0},1};
            return {{}, c ? 0 : -1}; // -1 denotes a free fibre.
        }
        int d=square_root[mod(mul(b,b)-4*mul(a,c))];
        if (d<0) return {};
        int den=inverse[mod(2*a)];
        return {{mul(mod(-b+d),den),mul(mod(-b-d),den)}, d ? 2 : 1};
    }

    Roots fifths(Triple t,int d) const {
        int u=mod(mul(t.h,d)-1), v=mod(t.s-d);
        return quadratic(mul(u,u),mod(2*mul(u,v)-4*mul(t.q,d)),mod(mul(v,v)-4*t.q));
    }

    bool regular_five(Triple t,int d,int e) const {
        int y=mod(mul(t.h,mul(d,e))+t.s-d-e);
        return mod(mul(y,y)-4*mul(t.q,bond(d,e)))==0;
    }

    bool piezas(int a,int b) const {
        int d=mod(mul(a,b)-1);
        return mod(mul(d,d)-4*mul(mod(a+1),mod(b+1)))==0;
    }

    bool check(int i) {
        if (seen[i]==stamp) return holds[i];
        seen[i]=stamp;
        const auto& eq=equations[i];
        const auto& labels=eq.labels;
        int a=x[labels[0]], b=x[labels[1]], c=x[labels[2]], d=x[labels[3]];
        if (eq.kind=='P') return holds[i]=piezas(mul(a,b),mul(c,d));
        if (eq.kind=='5') return holds[i]=regular_five(triple(a,b,c),d,x[labels[4]]);
        int y=mod(a+b-c-d);
        return holds[i]=mod(mul(y,y)-4*mul(bond(a,b),bond(c,d)))==0;
    }

    void match(int node) {
        for (int i:nodes[node].rows) counts[i]+=2; // The other simultaneous sign has the same marks.
        for (auto [eq,next]:nodes[node].children) if (check(eq)) match(next);
    }

    int attach(int index,int value,int first,int zero) {
        if (!value) return -1;
        for (int j=first;j<index;++j) {
            if (value==x[j]) return -1;
            if (!bond(value,x[j])) {
                if (zero) return -1;
                zero=edge[index][j];
            }
        }
        x[index]=value;
        return zero;
    }

    int core_guard() {
        int zero=0;
        for (int i=1;i<7;++i) {
            zero=attach(i,x[i],1,zero);
            if (zero<0) return -1;
        }
        return zero;
    }

    void spares(int family) {
        int core_zero=core_guard();
        if (core_zero<0) return;
        for (int w=1;w<p;++w) {
            int zero=core_zero;
            for (int j=1;j<7;++j) {
                if (w==x[j]) { zero=-1; break; }
                if (!bond(w,x[j])) {
                    if (zero) { zero=-1; break; }
                    zero=edge[0][j];
                }
            }
            if (zero>=0 && root[family][zero]>=0) {
                x[0]=w;
                ++stamp;
                match(root[family][zero]);
            }
        }
    }

    void pieza_cores() {
        for (int a=1;a<=(p-1)/2;++a) for (int b=1;b<p;++b) {
            if (a==b) continue;
            x[3]=a; x[4]=b;
            for (int value:pieza_products[mul(a,b)]) for (int c=1;c<p;++c) {
                int d=mul(value,inverse[c]);
                if (c==d || c==a || c==b || d==a || d==b) continue;
                x[5]=c; x[6]=d;
                Roots roots=fifths(triple(a,b,c),d);
                if (roots.size>=0) {
                    if (roots.size!=2) continue;
                    x[1]=roots.x[0]; x[2]=roots.x[1]; spares(0);
                    swap(x[1],x[2]); spares(0);
                } else {
                    for (int i=1;i<p;++i) for (int j=1;j<p;++j) {
                        if (i==j) continue;
                        x[1]=i; x[2]=j; spares(0);
                    }
                }
            }
        }
    }

    void dkms_cores() {
        for (int a=1;a<=(p-1)/2;++a) for (int b=1;b<p;++b) {
            if (a==b) continue;
            for (int c=1;c<p;++c) {
                if (c==a || c==b) continue;
                x[4]=a; x[5]=b; x[6]=c;
                Triple t=triple(a,b,c);
                for (int d=1;d<p;++d) {
                    if (d==a || d==b || d==c) continue;
                    x[1]=d;
                    Roots roots=fifths(t,d);
                    if (roots.size>=0) {
                        if (roots.size!=2 || !regular_five(t,roots.x[0],roots.x[1])) continue;
                        x[2]=roots.x[0]; x[3]=roots.x[1]; spares(1);
                        swap(x[2],x[3]); spares(1);
                    } else {
                        for (int e=1;e<p;++e) for (int f=1;f<p;++f) {
                            if (e==f || !regular_five(t,e,f)) continue;
                            x[2]=e; x[3]=f; spares(1);
                        }
                    }
                }
            }
        }
    }

    void mirror_pairs(int i,int zero) {
        if (i==7) {
            if (root[2][zero]>=0) { ++stamp; match(root[2][zero]); }
            return;
        }
        for (int a=1;a<p;++a) {
            int den=bond(x[0],a);
            if (!den) continue; // If the numerator also vanishes, a equals the anchor.
            int first=attach(i,a,0,zero);
            if (first<0) continue;
            int b=mul(mod(x[0]-a),inverse[den]);
            int second=attach(i+1,b,0,first);
            if (second>=0) mirror_pairs(i+2,second);
        }
    }

    int new_node() { nodes.emplace_back(); return nodes.size()-1; }

public:
    explicit Counter(int prime):p(prime),square_root(p,-1),inverse(p),products(p*p),pieza_products(p) {
        for (int a=0;a<p;++a) for (int b=0;b<p;++b) products[a*p+b]=a*b%p;
        for (int a=0;a<p;++a) square_root[mul(a,a)]=a;
        for (int a=1;a<p;++a) for (int b=1;b<p;++b) if (mul(a,b)==1) inverse[a]=b;
        for (int a=1;a<p;++a) for (int b=1;b<p;++b) if (piezas(a,b)) pieza_products[a].push_back(b);
        int e=0;
        for (int i=0;i<7;++i) for (int j=i+1;j<7;++j) edge[i][j]=edge[j][i]=++e;
        for (auto& family:root) family.fill(-1);
    }

    void read() {
        int neq,nrows;
        cin >> neq >> nrows;
        equations.resize(neq); seen.resize(neq); holds.resize(neq); counts.resize(nrows);
        for (auto& e:equations) {
            cin >> e.kind;
            e.labels.resize(e.kind=='5' ? 5 : 4);
            for (int& v:e.labels) cin >> v;
        }
        for (int row=0;row<nrows;++row) {
            int family,zero,n;
            cin >> family >> zero >> n;
            if (root[family][zero]<0) root[family][zero]=new_node();
            int node=root[family][zero];
            for (int i=0;i<n;++i) {
                int eq; cin >> eq;
                int next=-1;
                for (auto [k,id]:nodes[node].children) if (k==eq) { next=id; break; }
                if (next<0) { next=new_node(); nodes[node].children.emplace_back(eq,next); }
                node=next;
            }
            nodes[node].rows.push_back(row);
        }
    }

    void run() {
        pieza_cores();
        dkms_cores();
        for (int a=1;a<=(p-1)/2;++a) { x[0]=a; mirror_pairs(1,0); }
        for (auto count:counts) cout << count << '\n';
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    Counter counter(atoi(argv[1]));
    counter.read();
    counter.run();
}
