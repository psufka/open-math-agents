// Independent arithmetic verification, using GMP integers in place of packed C++ words.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=unsigned long;
using Z=mpz_class;
U W(int p) { return (U(p)*p*p*p-1)/240; }
bool isprime(int n) { if(n<2)return false;for(int d=2;d<=n/d;++d)if(n%d==0)return false;return true; }
std::vector<U> weights(U lim) {
    std::vector<U> out;
    for(int n=7;W(n)<=lim;++n)if(isprime(n))out.push_back(W(n));
    return out;
}
void add(Z& old,const Z& source,U shift,U top,Z& work) {
    if(shift>top || source==0)return;
    // Strip unused input bits before shifting to keep transient allocations small.
    mpz_fdiv_r_2exp(work.get_mpz_t(),source.get_mpz_t(),top-shift+1);
    mpz_mul_2exp(work.get_mpz_t(),work.get_mpz_t(),shift);
    mpz_ior(old.get_mpz_t(),old.get_mpz_t(),work.get_mpz_t());
}
void check_leaves(const char*path) {
    struct Leaf {int n,k;U a,b;};
    std::ifstream in(path);if(!in)throw std::runtime_error("leaves file");
    int nmax=0,kmax=0;std::vector<Leaf> ls;Leaf l;
    while(in>>l.n>>l.k>>l.a>>l.b){ls.push_back(l);nmax=std::max(nmax,l.n);kmax=std::max(kmax,l.k);}
    std::vector<U> pp=weights(220000000);if(nmax>int(pp.size())||ls.empty())throw std::runtime_error("leaf bounds");
    // Deliver exactly the maximum bit needed by any downstream leaf at each node.
    // -1 means that the coordinate is unused.
    std::vector<std::vector<long>> cap(nmax+1,std::vector<long>(kmax+1,-1));
    for(auto a:ls)cap[a.n][a.k]=std::max(cap[a.n][a.k],(long)a.b);
    for(int n=nmax;n>0;--n)for(int k=0;k<=kmax;++k){
        long v=cap[n][k];if(v<0)continue;
        cap[n-1][k]=std::max(cap[n-1][k],v);
        if(k>0)cap[n-1][k-1]=std::max(cap[n-1][k-1],v-(long)pp[n-1]);
    }
    std::vector<Z> dp(kmax+1);dp[0]=1;Z tmp;
    for(int n=1;n<=nmax;++n){
        for(int k=std::min(kmax,n);k>=0;--k){
            long lim=cap[n][k];if(lim<0){dp[k]=0;continue;}
            mpz_fdiv_r_2exp(dp[k].get_mpz_t(),dp[k].get_mpz_t(),lim+1);
            if(k)add(dp[k],dp[k-1],pp[n-1],lim,tmp);
        }
        for(auto a:ls)if(a.n==n && mpz_scan0(dp[a.k].get_mpz_t(),a.a)<=a.b)
            throw std::runtime_error("invalid quoted seed interval");
    }
    std::cout<<"Verified "<<ls.size()<<" exact bitset leaves through prefix "<<nmax<<std::endl;
}
Z low(int k,U from,U to,Z& tmp) {
    // Different representation from the primary checker: every cardinality
    // includes all its relevant small and large primes in the same GMP bitset.
    const auto ww=weights(to);std::vector<Z> dp(k+1);dp[0]=1;
    for(U w:ww)for(int j=k;j>0;--j)add(dp[j],dp[j-1],w,to*j/k,tmp);
    Z ans;
    mpz_fdiv_q_2exp(ans.get_mpz_t(),dp[k].get_mpz_t(),from);
    return ans;
}
Z high(int K,U from,U to,Z& tmp) {
    const auto ww=weights(to);U b=std::accumulate(ww.begin(),ww.begin()+K,U(0));
    const U D=to-b,pivot=ww[K-1];std::vector<U> out,in;
    for(std::size_t i=K;i<ww.size() && ww[i]-pivot<=D;++i)out.push_back(ww[i]-pivot);
    for(int i=K-1;i>=0;--i)in.push_back(pivot-ww[i]);
    // In contrast to the primary verifier, first build ADDED subsets, then choose
    // matching REMOVALS. Thus all intermediate DP states use the other side.
    std::vector<U> A(1,0),R(1,0);int max=0;
    while(max<(int)out.size() && max<(int)in.size() && A[max]+R[max]+out[max]+in[max]<=D){
        A.push_back(A.back()+out[max]);R.push_back(R.back()+in[max]);++max;
    }
    std::vector<Z> dp(max+1);dp[0]=1;
    for(std::size_t i=0;i<out.size();++i)for(int j=std::min(max,int(i+1));j>0;--j)
        add(dp[j],dp[j-1],out[i]-out[j-1],D-A[j]-R[j],tmp);
    for(U w:in)for(int j=0;j<max;++j)
        add(dp[j],dp[j+1],w+out[j],D-A[j]-R[j],tmp);
    Z ans;
    mpz_fdiv_q_2exp(ans.get_mpz_t(),dp[0].get_mpz_t(),from-b);
    return ans;
}
int main(int argc,char**argv){
    if(argc!=4){std::cerr<<"usage: audit <leaves> <windows> all|leaves|5|6|7|8\n";return 2;}
    const std::string which=argv[3];
    if(which=="all"||which=="leaves")check_leaves(argv[1]);
    std::ifstream w(argv[2]);if(!w)throw std::runtime_error("windows file");int k;U q0,q1;
    while(w>>k>>q0>>q1){
        if(which!="all" && which!=std::to_string(k))continue;
        const U width=q1-q0+1;Z scratch;
        Z hi=high(k+65,q0,q1,scratch);U high_misses=width-mpz_popcount(hi.get_mpz_t());
        std::cout<<"k="<<k<<" high_misses "<<high_misses<<std::endl;
        if(k==6 && high_misses<=100){
            for(U i=mpz_scan0(hi.get_mpz_t(),0);i<width;i=mpz_scan0(hi.get_mpz_t(),i+1))
                std::cout<<"k6_exception "<<q0+i<<'\n';
        }
        Z lo; long low_misses=-1;
        if(high_misses){
            lo=low(k,q0,q1,scratch);
            low_misses=long(width-mpz_popcount(lo.get_mpz_t()));
        }
        mpz_ior(hi.get_mpz_t(),hi.get_mpz_t(),lo.get_mpz_t());
        U z=mpz_scan0(hi.get_mpz_t(),0);
        std::cout<<"k="<<k<<" low_misses "<<low_misses<<" union_first_zero "<<z<<" expected_width "<<width<<std::endl;
        if(z!=width)throw std::runtime_error("incomplete union");
    }
}
