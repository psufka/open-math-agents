// Exact distinct-prime fourth-power subset sums, independent of any interval certificate.
// Keep just a narrow band of cardinalities in RAM. At the top of a band, save
// the first activations of quotient bits after each prime for replay in the next band.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include <zlib.h>
namespace fs=std::filesystem;
using U=std::uint64_t;
using H=std::uint16_t;
using I=std::uint32_t;
constexpr unsigned N=128;
constexpr unsigned blockBits=N*64;
constexpr I endPrime=UINT32_MAX;
constexpr H literal=0xfffe;
constexpr H full=0xffff;
constexpr H complementFlag=0x8000;
constexpr std::array<unsigned,8> small={0,16,81,97,625,641,706,722};
struct Gz {
    gzFile f=nullptr;
    explicit Gz(const fs::path& name,const char* mode):f(gzopen(name.c_str(),mode)) {
        if(!f) throw std::runtime_error("cannot open "+name.string());
        gzbuffer(f,1<<18);
    }
    ~Gz(){if(f)gzclose(f);}
    void close(){if(gzclose(f)!=Z_OK)throw std::runtime_error("closing compressed file");f=nullptr;}
    template<class T> void put(const T& a){write(&a,sizeof(a));}
    template<class T> T get(){T a;read(&a,sizeof(a));return a;}
    void write(const void* a,unsigned n){if(gzwrite(f,a,n)!=int(n))throw std::runtime_error("writing compressed file");}
    void read(void* a,unsigned n){if(gzread(f,a,n)!=int(n))throw std::runtime_error("truncated compressed file");}
};
struct State {
    size_t nb;
    std::vector<unsigned char> flag; // zero, mixed, full
    std::unique_ptr<U,decltype(&free)> data{nullptr,free};
    U* words;
    unsigned low,high=0;  // half-open block bounds around all nonzero bits
    explicit State(size_t blocks):nb(blocks),flag(nb),data(static_cast<U*>(calloc(nb*N+2,sizeof(U))),free),words(data.get()?data.get()+1:nullptr),low(blocks){if(!words)throw std::bad_alloc();}
    void touched(unsigned b){low=std::min(low,b);high=std::max(high,b+1);}
    void fill(unsigned b){std::fill_n(words+size_t(b)*N,N,UINT64_MAX);flag[b]=2;touched(b);}
    static void putSparse(Gz& out,const std::array<U,N>& mask,unsigned count){
        std::array<H,N*4> positions;
        unsigned n=0;
        for(unsigned j=0;j<N;++j){U w=mask[j];while(w){positions[n++]=H(64*j+std::countr_zero(w));w&=w-1;}}
        if(n!=count)throw std::logic_error("sparse population");
        out.write(positions.data(),count*sizeof(H));
    }
    static void change(Gz& out,unsigned b,const std::array<U,N>& delta,U* nw){
        out.put(I(b));
        unsigned count=0,remaining=0;
        for(unsigned j=0;j<N;++j){count+=std::popcount(delta[j]);remaining+=std::popcount(~nw[j]);}
        const unsigned sparseLimit=N*4-1;
        if(remaining<count&&remaining<=sparseLimit){
            std::array<U,N> missing;for(unsigned j=0;j<N;++j)missing[j]=~nw[j];
            out.put(H(complementFlag|remaining));putSparse(out,missing,remaining);
        } else if(count<=sparseLimit){
            out.put(H(count));putSparse(out,delta,count);
        } else {out.put(literal);out.write(delta.data(),sizeof(delta));}
    }
    void add(const State& src,U shift,Gz* log){
        if(src.low>=src.high||shift>=U(nb)*blockBits)return;
        const unsigned db=shift/blockBits,within=shift%blockBits;
        const unsigned first=db+src.low,lim=std::min<unsigned>(nb,db+src.high+(within!=0));
        const size_t wordShift=shift/64;const unsigned off=shift%64;
        std::array<U,N> delta;
        for(unsigned b=first;b<lim;++b){
            if(flag[b]==2)continue;
            const unsigned q=b-db;
            const unsigned a=q<src.nb?src.flag[q]:0;
            const unsigned prev=within&&q?src.flag[q-1]:0;
            if(!a&&!prev)continue;
            if(a==2&&(!within||prev==2)){
                fill(b);if(log){log->put(I(b));log->put(full);}continue;
            }
            U any=0,all=UINT64_MAX;
            U* target=words+size_t(b)*N;
            // Except in the very first shifted block, every source word index is
            // nonnegative. A zero sentinel at -1 and after the allocation handles carries.
            const size_t base=size_t(b)*N;
            const unsigned begin=wordShift>base?unsigned(wordShift-base):0;
            if(begin)all=0;
            for(unsigned j=0;j<begin;++j)delta[j]=0;
            const U* in=src.words+static_cast<std::ptrdiff_t>(base+begin)-static_cast<std::ptrdiff_t>(wordShift);
            for(unsigned j=begin;j<N;++j,++in){
                U x=off?(*in<<off)|(in[-1]>>(64-off)):*in;
                U before=target[j],add=x&~before;delta[j]=add;target[j]=before|x;
                any|=add;all&=target[j];
            }
            if(!any)continue;
            flag[b]=(all==UINT64_MAX?2:1);touched(b);
            if(log){if(flag[b]==2){log->put(I(b));log->put(full);}else change(*log,b,delta,target);}
        }
    }
    void loadPrime(Gz& input){
        std::array<H,N*4> ix;std::array<U,N> bits;
        for(;;){I b=input.get<I>();if(b==endPrime)break;if(b>=nb)throw std::runtime_error("bad block number");
            H kind=input.get<H>();if(kind==full){fill(b);continue;}
            U* out=words+size_t(b)*N;
            if(kind==literal){input.read(bits.data(),sizeof(bits));for(unsigned j=0;j<N;++j)out[j]|=bits[j];}
            else {
                unsigned n=kind&~complementFlag;if(n>=ix.size())throw std::runtime_error("bad count");
                input.read(ix.data(),n*sizeof(H));
                if(kind&complementFlag){std::fill_n(out,N,UINT64_MAX);for(unsigned j=0;j<n;++j)out[ix[j]/64]&=~(U(1)<<(ix[j]%64));}
                else {for(unsigned j=0;j<n;++j)out[ix[j]/64]|=U(1)<<(ix[j]%64);}
            }
            flag[b]=1;touched(b);
        }
    }
    void save(const fs::path& dir,unsigned k) const{
        Gz out(dir/("row"+std::to_string(k)+".gz"),"wb1");
        out.write(flag.data(),nb);
        for(unsigned b=low;b<high;++b)if(flag[b]==1)out.write(words+size_t(b)*N,N*sizeof(U));
        out.close();
    }
};
bool prime(unsigned p){if(p<2)return false;for(unsigned d=2;d<=p/d;++d)if(p%d==0)return false;return true;}
U fourth(unsigned p){return U(p)*p*p*p;}
std::vector<U> weights(U bound){std::vector<U>w;for(unsigned p=7;fourth(p)<=bound;++p)if(prime(p)){if(fourth(p)%240!=1)throw std::logic_error("residue");w.push_back(fourth(p)/240);}return w;}
unsigned kmax(U bound,const std::vector<U>& w){unsigned k=0;U base=0;for(U t:w){if((base+t)*240+k+1>bound)break;base+=t;++k;}return k;}
fs::path deltaName(const fs::path& path,unsigned k){return path/("deltas"+std::to_string(k)+".gz");}
void band(U bound,const fs::path& dir,unsigned bandWidth,unsigned start,unsigned stop){
    const auto w=weights(bound);const unsigned maxK=kmax(bound,w);
    const size_t blocks=bound/240/blockBits+1;
    std::cerr<<"weights="<<w.size()<<" maximum_cardinality="<<maxK<<" bitmaps_bytes_each="<<blocks*N*8<<std::endl;
    for(unsigned bottom=start;bottom<=std::min(stop,maxK);){
        unsigned top=std::min({bottom+bandWidth-1,stop,maxK});
        State source(blocks);std::vector<std::unique_ptr<State>> dst;
        for(unsigned k=bottom;k<=top;++k)dst.push_back(std::make_unique<State>(blocks));
        std::unique_ptr<Gz> from;
        if(bottom==1){source.words[0]=1;source.flag[0]=1;source.touched(0);source.save(dir,0);}
        else from=std::make_unique<Gz>(deltaName(dir,bottom-1),"rb");
        std::unique_ptr<Gz> to;if(top<maxK)to=std::make_unique<Gz>(deltaName(dir,top),"wb1");
        for(U v:w){
            for(unsigned j=top-bottom+1;j-->0;)dst[j]->add(j?*dst[j-1]:source,v,j==top-bottom?to.get():nullptr);
            if(to)to->put(endPrime);
            if(from)source.loadPrime(*from);
        }
        if(to)to->close();if(from)from->close();
        for(unsigned j=0;j<dst.size();++j)dst[j]->save(dir,bottom+j);
        std::cerr<<"rows="<<bottom<<".."<<top<<" delta_bytes="<<(to?fs::file_size(deltaName(dir,top)):0)<<std::endl;
        // A completed next band makes the preceding boundary stream unnecessary.
        if(bottom>1&&std::getenv("H3_KEEP_DELTAS")==nullptr)fs::remove(deltaName(dir,bottom-1));
        bottom=top+1;
    }
}
// Stream all relevant fixed-cardinality rows for one residue; the shift from the
// three exceptional primes is at most three quotient units.
struct Stream {Gz in;std::vector<unsigned char> flags;unsigned offset;U prior=0;
    Stream(fs::path path,size_t nb,unsigned d):in(path,"rb"),flags(nb),offset(d){in.read(flags.data(),nb);}
    void next(unsigned b,std::array<U,N>& out){
        std::array<U,N> page;unsigned tag=flags[b];
        if(tag==0)page.fill(0);else if(tag==2)page.fill(UINT64_MAX);else if(tag==1)in.read(page.data(),sizeof(page));else throw std::logic_error("invalid tag");
        if(!offset){for(unsigned j=0;j<N;++j)out[j]|=page[j];}
        else {for(unsigned j=0;j<N;++j){U w=page[j];out[j]|=(w<<offset)|(prior>>(64-offset));prior=w;}}
    }
};
void count(U bound,const fs::path& dir){
    const auto w=weights(bound);const unsigned maxK=kmax(bound,w);const size_t blocks=bound/240/blockBits+1;
    std::ofstream out(dir/"residues.tsv");out<<"residue\tmissing\trepresented\tlast_missing\n";
    U total=0,greatest=0;
    for(unsigned r=0;r<240&&r<=bound;++r){
        const U limit=(bound-r)/240;std::vector<std::unique_ptr<Stream>> rows;
        for(unsigned s:small)for(unsigned k=0;k<=maxK;++k)if((s+k)%240==r)rows.push_back(std::make_unique<Stream>(dir/("row"+std::to_string(k)+".gz"),blocks,(s+k)/240));
        U missing=0,last=0;
        for(unsigned b=0;U(b)*blockBits<=limit;++b){
            std::array<U,N> page{};for(auto& x:rows)x->next(b,page);
            for(unsigned j=0;j<N;++j){U q=U(b)*blockBits+64*j;if(q>limit)break;
                U miss=~page[j];if(limit-q<63)miss&=(U(1)<<(limit-q+1))-1;
                missing+=std::popcount(miss);if(miss)last=240*(q+63-std::countl_zero(miss))+r;
            }
        }
        out<<r<<'\t'<<missing<<'\t'<<limit+1-missing<<'\t'<<last<<'\n';total+=missing;greatest=std::max(greatest,last);
    }
    std::cout<<"bound="<<bound<<" positive_nonrepresentable="<<total<<" greatest_nonrepresentable="<<greatest<<std::endl;
}
int main(int argc,char**argv){try{
    if(argc<4){std::cerr<<"count_fourths {band|count|all} B directory [band_width [start_cardinality [stop_cardinality]]]\n";return 2;}
    std::string op=argv[1];U B=std::stoull(argv[2]);fs::path d=argv[3];fs::create_directories(d);
    if(op=="band"||op=="all")band(B,d,argc>4?std::stoul(argv[4]):2,argc>5?std::stoul(argv[5]):1,argc>6?std::stoul(argv[6]):1000);
    if(op=="count"||op=="all")count(B,d);
    return 0;
}catch(std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
