// Search for the first run with 2 phi(n) <= n.  All pruning is exact.
// clang++ -std=c++20 -O3 search.cpp -I/opt/homebrew/include -L/opt/homebrew/lib -lgmpxx -lgmp -o search
// ./search UPPER_EVEN_CENTER [THREADS [NUM DEN]]     Strict cutoff NUM/DEN for tests.
#include <gmpxx.h>
#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <memory>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using U=__uint128_t;
using L=uint64_t;
string out(U x){return x<10 ? string(1,char('0'+x)) : out(x/10)+char('0'+x%10);}
U parse(string s){U x=0;for(char c:s){assert(c>='0'&&c<='9'&&x<=(~U(0)-9)/10);x=x*10+c-'0';}return x;}
U X,Y; // even centers up to X inclusive, odd neighbors up to Y.
unsigned A=1,D=2;
vector<unsigned> p;
struct Term{U f,q;};
vector<vector<Term>> tabs;
vector<vector<U>> fullprod;
mpz_class YY;
struct Tree{
    int skip=-1, take=-1;
    unsigned inv=0;
    U M=0;
};
vector<Tree> t;
L last_union=0;
size_t deepest=0;
// Product of distinct selected primes is r. Product of their predecessors is f.
// Any continuation needs a product <= Y^2. Smallest available primes minimize
// both product and totient ratio at every fixed number of extra factors.
int tree(size_t i, U f, U r){
    mpz_class q(out(r)), h(out(f));
    h*=D*D;mpz_class v=q*(A*A);
    for(size_t j=i;h>=v;++j){
        if(j==p.size())throw runtime_error("Increase primes in tree");
        unsigned z=p[j];q*=z;
        if(q>YY)return -1;
        h*=z-1;v*=z;
    }
    int id=(int)t.size(); assert(id>=0);
    deepest=max(deepest,i);
    t.emplace_back();
    U M=t[id].M=2*r;
    // For small artificial cuts only, a qualified union can occur before
    // M > X. This special case is resolved exhaustively as a control.
    // At easy control thresholds, handle a very long chain of skipped
    // primes by testing every remaining representative directly.
    if(M>X || D*D*f<A*A*r || (X<=10000000 && i>=512)){++last_union; return id;}
    assert(i<p.size());
    unsigned z=p[i];
    int no=tree(i+1,f,r);
    int yes=tree(i+1,f*(z-1),r*z);
    t[id].skip=no;t[id].take=yes;
    unsigned m=M%z,inv=1;
    assert(m);
    while((m*inv)%z!=1)++inv;
    t[id].inv=inv;
    assert(no>=0 || yes>=0);
    return id;
}
// If cutoff is not yet attained, try the longest affordable consecutive
// prefix. Y <= 10^26+1 and A,D <= 100, so products fit in U.
inline bool could(size_t i,U f,U q){
    if(q>Y)return false;
    if(D*f<A*q)return true;
    if(i>=tabs.size())throw runtime_error("Increase primes in could");
    auto& ts=tabs[i];size_t l=0,r=ts.size();
    while(l+1<r){size_t mid=(l+r)/2; if(q<=ts[mid].q)l=mid;else r=mid;}
    // q field is max admissible q, f field is product(p-1)
    // See tables fullprod below.
    return D*f*ts[l].f < A*q*fullprod[i][l];
}
struct Stats{L nodes=0,leaves=0,tests=0,kept=0,unfinished=0; U first=~U(0);};
mutex lockout;
// At a leaf we evaluate a particular integer. No prime omitted before i
// can occur in a canonical branch. If one does, we reject this duplicate.
int side(U n,size_t i,U f,U q){
    if(n%q)throw runtime_error("bad congruence");
    while(D*f>=A*q){
        if(i>=tabs.size()){
            // A fallback for small controls where a single prime above the
            // table may decide a strict inequality, e.g. n=3p at 2/3.
            if(n>10000000)return -1;
            U x=n,phi=n;
            for(U w=3;w*w<=x;w+=2)if(x%w==0){
                phi-=phi/w;
                while(x%w==0)x/=w;
            }
            if(x>1)phi-=phi/x;
            return D*phi<A*n;
        }
        unsigned z=p[i];
        if((n/q)<z)return 0;
        if(!could(i,f,q))return 0;
        if(n%z==0){f*=z-1;q*=z;}
        ++i;
    }
    return 1;
}
void leaf(Stats& s,size_t i,U m,U a,U b,U c,U d){
    ++s.tests;
    int l=side(m-1,i,a,b);
    if(!l)return;
    int r=side(m+1,i,c,d);
    if(!r)return;
    for(size_t j=0;j<i;++j)if(((m-1)%p[j]==0 && b%p[j]!=0)||((m+1)%p[j]==0&&d%p[j]!=0))return;
    lock_guard<mutex> g(lockout);
    if(l<0||r<0){++s.unfinished;cout<<"unresolved "<<out(m)<<endl;return;}
    ++s.kept;s.first=min(s.first,m);cout<<"center "<<out(m)<<endl;
}
struct State{int id; size_t i;U m,a,b,c,d;};
vector<State> tasks;
void walk(Stats& s, State z, int split=-1){
    auto [id,i,m,a,b,c,d]=z;
    if(id<0||m>X|| !could(i,a,b)|| !could(i,c,d))return;
    auto& T=t[id];
    if(split==0){tasks.push_back(z);return;}
    ++s.nodes;
    U M=T.M;
    if(T.inv==0){
        ++s.leaves;
        if(M<=X && X>10000000)throw runtime_error("qualified union too early, use smaller limit");
        for(U u=m?m:M;u<=X;u+=M)leaf(s,i,u,a,b,c,d);
        return;
    }
    unsigned w=p[i];
    if(T.skip>=0)walk(s,{T.skip,i+1,m,a,b,c,d},split-1);
    if(T.take>=0){
        unsigned j=m%w;
        U left=m+M*(((w+1-j)*T.inv)%w),right=m+M*(((w-1-j)*T.inv)%w);
        walk(s,{T.take,i+1,left,a*(w-1),b*w,c,d},split-1);
        walk(s,{T.take,i+1,right,a,b,c*(w-1),d*w},split-1);
    }
}
int main(int argc,char**argv){
    auto start=chrono::steady_clock::now();
    assert(argc==2||argc==3||argc==5);
    X=parse(argv[1]);Y=X+1;
    assert(X>=2&&X<=parse("100000000000000000000000000"));
    YY=mpz_class(out(Y));YY*=YY;
    int threads=argc>=3 ? stoi(argv[2]):1;
    if(argc==5){A=stoi(argv[3]);D=stoi(argv[4]);}
    assert(A>0&&A<D&&D<=100&&threads>0&&threads<=64);
    for(unsigned z=3;z<20000;z+=2){
        bool prime=true;
        for(auto w:p){if(w*w>z)break;if(z%w==0){prime=false;break;}}
        if(prime)p.push_back(z);
    }
    for(size_t i=0;i<p.size();++i){
        U f=1,q=1;
        vector<Term> ts={{1,Y}};vector<U> qs={1};
        for(size_t j=i;j<p.size();++j){
            unsigned z=p[j]; if(q*z>Y)break;
            f*=z-1;q*=z;ts.push_back({f,Y/q});qs.push_back(q);
        }
        // Beyond the list, extra primes can matter. Use only full tables.
        if(i+ts.size()-1==p.size())break;
        tabs.push_back(ts);fullprod.push_back(qs);
    }
    int root=tree(0,1,1);
    cout<<"X "<<out(X)<<" strict threshold "<<A<<"/"<<D<<" tree "<<t.size()
        <<" leaves "<<last_union<<" max depth "<<deepest<<endl;
    Stats total;
    walk(total,{root,0,0,1,1,1,1},8);
    vector<Stats> st(tasks.size()); vector<thread> pool;
    atomic<size_t> next=0;
    for(int j=0;j<threads;++j)pool.emplace_back([&]{
        for(;;){size_t k=next++; if(k>=tasks.size())return;walk(st[k],tasks[k]);}
    });
    for(auto& th:pool)th.join();
    for(auto s:st){total.nodes+=s.nodes;total.leaves+=s.leaves;total.tests+=s.tests;total.kept+=s.kept;total.unfinished+=s.unfinished;total.first=min(total.first,s.first);}
    cout<<"tasks "<<tasks.size()<<" nodes "<<total.nodes<<" leaves "<<total.leaves<<" tests "<<total.tests
        <<" hits "<<total.kept<<" unresolved "<<total.unfinished<<" first "<<(total.kept?out(total.first):"none")<<endl;
    cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" threads "<<threads<<endl;
    return total.unfinished?1:0;
}
