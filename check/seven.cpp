// Verify the forest identity for the two types of marked pairs in K7.
// Standard C++17. All 3^19 coefficients are checked for each type.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

using namespace std;
constexpr int N = 7, M = 19;
constexpr int block = 1594323, blocks = 729; // 3^13, 3^6
struct Edge { int a,b; };
struct Term { int lo, sign; };
using List = vector<Term>;
using Poly = map<int,List>; // prefix of the base-three exponent code
struct Product { int offset, sign; const List *a,*b; };

struct Partition {
    int part[N] = {0,1,2,3,4,5,6};
    bool join(Edge e) {
        int i = part[e.a], j = part[e.b];
        if (i==j) return false;
        for (int& k:part) if (k==i) k=j;
        return true;
    }
};

int code(int mask) {
    int r=0;
    for (int i=M-1;i>=0;--i) r=3*r+((mask>>i)&1);
    return r;
}
void append(Poly& p, int mask, int sign=1) {
    int c=code(mask);
    p[c/block].push_back({c%block,sign});
}

struct Test {
    Edge e,f;
    vector<Edge> edges;
    Poly none, first, second, both;
    map<int,Poly> squares;
    // Extract the oriented simple path in the forest A+f.
    bool path(int mask, int now, int from, vector<int>& vertices,
              vector<int>& labels) {
        if (now==e.b) return true;
        for (int i=0;i<=M;++i) if (mask & (1<<i)) {
            Edge g=edges[i];
            int next = now==g.a ? g.b : now==g.b ? g.a : -1;
            if (next<0 || next==from) continue;
            vertices.push_back(next);
            labels.push_back(i);
            if (path(mask,next,now,vertices,labels)) return true;
            vertices.pop_back();
            labels.pop_back();
        }
        return false;
    }

    // The f edge, with label M, belongs to every selected path subset.
    void eligible(int a) {
        vector<int> v{e.a}, p;
        if (!path(a|(1<<M),e.a,-1,v,p))
            throw logic_error("expected a path");
        int h=0;
        for (int g:p) h |= 1<<g;
        if (!(h&(1<<M))) throw logic_error("path must use f");
        h ^= 1<<M;
        for (int s=h;;s=(s-1)&h) {
            int selected=s|(1<<M), sign=1;
            vector<int> minima;
            for (int i=0;i<int(p.size());) {
                if (!(selected&(1<<p[i]))) { ++i; continue; }
                int first=i;
                while(i<int(p.size()) && (selected&(1<<p[i]))) ++i;
                if (v[first]>v[i]) sign=-sign;
                int low=*min_element(v.begin()+first,v.begin()+i+1);
                for (int j:minima) if (j>low) sign=-sign;
                minima.push_back(low);
            }
            append(squares[s],a^s,sign);
            if (!s) break;
        }
    }

    void run(bool adjacent) {
        e={0,1};
        f=adjacent ? Edge{0,2} : Edge{2,3};
        for(int i=0;i<N;++i) for(int j=i+1;j<N;++j)
            if (!(i==e.a && j==e.b) && !(i==f.a && j==f.b))
                edges.push_back({i,j});
        if (edges.size()!=M) throw logic_error("edge count");
        edges.push_back(f);
        for(int a=0;a<(1<<M);++a) {
            Partition d;
            bool ok=true;
            for (int i=0;i<M;++i) if (a&(1<<i))
                if (!d.join(edges[i])) {ok=false;break;}
            if (!ok) continue;
            append(none,a);
            Partition de=d,df=d;
            bool x=de.join(e), y=df.join(f);
            if (x) append(first,a);
            if (y) append(second,a);
            if (x&&y) {
                if (de.join(f)) append(both,a);
                else eligible(a);
            }
        }
        // For each monomial of each product, no ternary digit exceeds two.
        // Thus adding codes separately on 6 high and 13 low digits suffices.
        vector<vector<Product>> batches(blocks);
        auto schedule=[&](const Poly& a,const Poly& b,int shift,int sign) {
            int s=code(shift);
            for (const auto& x:a) for (const auto& y:b)
                batches.at(x.first+y.first+s/block).push_back(
                    {s%block,sign,&x.second,&y.second});
        };
        schedule(first,second,0,1);
        schedule(none,both,0,-1);
        for(const auto& t:squares) schedule(t.second,t.second,t.first,-1);
        vector<int64_t> coeff(block);
        uint64_t count=0;
        for(const auto& batch:batches) {
            fill(coeff.begin(),coeff.end(),0);
            for(const auto& z:batch) {
                count+=z.a->size()*z.b->size();
                for(Term x:*z.a) for(Term y:*z.b)
                    coeff.at(x.lo+y.lo+z.offset)+=z.sign*x.sign*y.sign;
            }
            for(int64_t c:coeff) if(c!=0) throw logic_error("nonzero coefficient");
        }
        cout << (adjacent?"adjacent":"disjoint") << ": " << squares.size()
             << " squares, " << count << " signed terms, "
             << int64_t(blocks)*block << " coefficients checked\n";
    }
};
int main() {
    Test{}.run(true);
    Test{}.run(false);
}
