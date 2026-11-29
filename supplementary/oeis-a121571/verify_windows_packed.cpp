#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
constexpr U boundary = 340250525752ULL;
constexpr U broad[] = {366836683191ULL,398251055272ULL,432758204393ULL,467910329514ULL};
U weight(int p) { return U(p)*p*p*p/240; }
bool prime(int p) {
    if(p<2)return false;
    for(int d=2;d*d<=p;++d)if(p%d==0)return false;
    return true;
}
std::vector<U> weights(U upper) {
    std::vector<U> ws;
    for(int p=7;weight(p)<=upper;++p)if(prime(p))ws.push_back(weight(p));
    return ws;
}
struct Bits {
    U cap=0;
    std::vector<U> words;
    std::size_t used=0;
    Bits(U top=0):cap(top),words(top/64+1){}
    void set(U x) {
        if(x>cap)return;
        words[x/64]|=U(1)<<(x%64);
        used=std::max(used,std::size_t(x/64+1));
    }
    bool get(U x) const {return x<=cap && ((words[x/64]>>(x%64))&1);}
    void trim() {if(cap%64<63)words.back()&=(U(1)<<(cap%64+1))-1;}

    // Writes dest[x+d] for every set source bit x with 0 <= x+d <= dest.cap.
    void add_shift(const Bits& src,I d) {
        if(!src.used)return;
        const I word=d>=0?d/64:-((-d+63)/64);
        const int bit=int(d-64*word);
        const I end=std::min<I>(words.size(),word+I(src.used)+(bit!=0));
        const I start=std::max<I>(0,word);
        if(end<=start)return;
        const U* f=src.words.data();
        const std::size_t n=src.used;
        U* out=words.data();
        if(!bit) {
            for(I i=start;i<end;++i)out[i]|=f[i-word];
        } else {
            I i=start;
            if(i==word){out[i]|=f[0]<<bit;++i;}
            I interior=std::min<I>(end,word+I(n));
            for(;i<interior;++i)out[i]|=(f[i-word]<<bit)|(f[i-word-1]>>(64-bit));
            if(i<end)out[i]|=f[n-1]>>(64-bit);
        }
        used=std::max(used,std::size_t(end));
        trim();
    }
    U count_missing() const {
        U ones=0;
        for(auto w:words)ones+=__builtin_popcountll(w);
        return cap+1-ones;
    }
};
struct Spec {
    int k,K;
    U qlo,qhi;
    Spec(int k):k(k),K(k+65),qlo((boundary-(U(k)+706))/240+1),
        qhi((broad[k-5]-(U(k)+706))/240-1){}
};
void high_check(const Spec& S,Bits& covered) {
    const auto ws=weights(S.qhi);
    U baseline=std::accumulate(ws.begin(),ws.begin()+S.K,U(0));
    U delta=S.qhi-baseline;
    U pivot=ws[S.K-1];
    std::vector<U> rm,add;
    for(int i=S.K-1;i>=0;--i)rm.push_back(pivot-ws[i]);
    for(std::size_t i=S.K;i<ws.size() && ws[i]-pivot<=delta;++i)add.push_back(ws[i]-pivot);
    std::vector<U> minRm(1), minAdd(1);
    int J=0;
    while(J<int(rm.size()) && J<int(add.size()) && minRm[J]+rm[J]+minAdd[J]+add[J]<=delta){
        minRm.push_back(minRm[J]+rm[J]);minAdd.push_back(minAdd[J]+add[J]);++J;
    }
    std::vector<Bits> row;
    for(int j=0;j<=J;++j) row.emplace_back(delta-minRm[j]-minAdd[j]);
    row[0].set(0);
    for(int i=0;i<(int)rm.size();++i) {
        for(int j=std::min(J,i+1);j>0;--j) {
            // For removals, row[j] is normalized by the j least removal costs.
            row[j].add_shift(row[j-1],I(rm[i])-I(rm[j-1]));
        }
    }
    for(U a:add){
        // j denotes how many missing choices below the pivot still need replacements.
        for(int j=0;j<J;++j)row[j].add_shift(row[j+1],I(a+rm[j]));
    }
    covered.add_shift(row[0],I(baseline)-I(S.qlo));
    U bytes=0;for(const auto& b:row)bytes+=b.words.size()*8;
    std::cout<<"K="<<S.K<<" swaps="<<J<<" high bytes="<<bytes
        <<" high misses="<<covered.count_missing()<<" / "<<covered.cap+1<<std::endl;
}
void low_check(const Spec&S,Bits&covered) {
    const auto ws=weights(S.qhi);
    std::vector<std::vector<U>> sparse(4);
    sparse[0].push_back(0);
    // With increasing weights, j chosen weights occur in a completed k-sum
    // only if their sum is at most floor(j*qhi/k).
    std::vector<Bits> row;
    for(int j=0;j<S.k;++j)row.emplace_back(j<4?0:S.qhi*j/S.k);
    for(U w:ws) {
        covered.add_shift(row[S.k-1],I(w)-I(S.qlo));
        for(int j=S.k-1;j>=5;--j)row[j].add_shift(row[j-1],I(w));
        for(U s:sparse[3])row[4].set(s+w);
        for(int j=3;j>=1;--j) {
            const U cap=S.qhi*j/S.k;
            for(U s:sparse[j-1])if(s+w<=cap)sparse[j].push_back(s+w);
        }
    }
    U bytes=covered.words.size()*8;for(auto& b:row)bytes+=b.words.size()*8;
    for(auto& v:sparse)bytes+=v.capacity()*8;
    std::cout<<"k="<<S.k<<" low bytes="<<bytes<<" remaining="<<covered.count_missing()<<std::endl;
}
int main(int argc,char**argv){
    for(int arg=1;arg<argc;++arg) {
        int k=std::atoi(argv[arg]);if(k<5||k>8)return 2;
        Spec s(k);
        if((broad[k-5]-U(k)-706)%240)throw std::logic_error("residue");
        Bits all(s.qhi-s.qlo);
        std::cout<<"q="<<s.qlo<<".."<<s.qhi<<std::endl;
        high_check(s,all);
        if(all.count_missing())low_check(s,all);
        if(all.count_missing()){
            int left=16;
            for(U i=0;i<=all.cap && left;i++)if(!all.get(i)) {
                std::cout<<"missing quotient "<<s.qlo+i<<", higher translated number "
                    <<240*(s.qlo+i)+706+k<<std::endl;--left;
            }
            return 1;
        }
    }
    return 0;
}
