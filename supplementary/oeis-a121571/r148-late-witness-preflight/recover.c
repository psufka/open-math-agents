// Targeted witness extraction. Stores no high sum bitmap or Cartesian product.
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { low_n=51, high_n=81, rank_n=8, block=12, max_points=3000 };
typedef struct { uint32_t q, residual; uint64_t added, removed; unsigned rank; } Point;
static Point points[max_points];
static uint32_t down[low_n], up[high_n], low_min[rank_n+1];
static uint64_t up_prefix[high_n+1];
static size_t row_words[rank_n+1], row_offsets[rank_n+1], bank_words;
static unsigned npoints, rank, high_used;
static uint32_t base, lower, upper, cap;
static uint64_t *bank;
static uint64_t candidate_count[rank_n+1];
static unsigned hits[rank_n+1];

static bool bit(const uint64_t *const state, unsigned row, uint32_t q) {
    if (q < low_min[row])
        return false;
    size_t k = q-low_min[row];
    return k/64 < row_words[row] && ((state[row_offsets[row]+k/64] >> (k%64)) & 1);
}

static void advance(uint64_t *const state, unsigned i) {
    unsigned max_col=rank<i+1 ? rank : i+1;
    for (unsigned col=max_col; col; --col) {
        uint64_t *dst=state+row_offsets[col];
        const uint64_t *src=state+row_offsets[col-1];
        uint32_t shift=down[i]-down[col-1];
        size_t gap=shift/64;
        unsigned rest=shift%64;
        if (gap>=row_words[col])
            continue;
        size_t stop=row_words[col]-gap;
        if (stop>row_words[col-1])
            stop=row_words[col-1];
        for (size_t k=0;k<stop;++k) {
            uint64_t v=src[k];
            dst[k+gap]|=v<<rest;
            if (rest && k+gap+1<row_words[col])
                dst[k+gap+1]|=v>>(64-rest);
        }
    }
}

static void walk(unsigned i,unsigned remain,uint32_t cost,uint64_t mask) {
    if (remain==0) {
        ++candidate_count[rank];
        for (unsigned j=0;j<npoints;++j) {
            Point *p=&points[j];
            if (p->rank || p->q<base+cost+low_min[rank])
                continue;
            uint32_t need=p->q-base-cost;
            if (bit(bank,rank,need)) {
                ++hits[rank];
                p->rank=rank;
                p->added=mask;
                p->residual=need;
            }
        }
        return;
    }
    if (i+remain>high_used || up_prefix[i+remain]-up_prefix[i]>cap-low_min[rank]-cost)
        return;
    walk(i+1,remain-1,cost+up[i],mask|(UINT64_C(1)<<i));
    walk(i+1,remain,cost,mask);
}

// Backtrack all newly hit points together. One prefix of each small checkpoint
// block is reconstructed at a time. No per-point bank copies.
static size_t certify_rank(void) {
    if (low_min[rank]+up_prefix[rank]>cap)
        return 0;
    const uint32_t low_cap=cap-(uint32_t)up_prefix[rank];
    bank_words=0;
    for (unsigned i=0;i<=rank;++i) {
        row_offsets[i]=bank_words;
        row_words[i]=i ? (low_cap-low_min[i])/64+1 : 1;
        bank_words+=row_words[i];
    }
    const size_t bytes=bank_words*sizeof(*bank);
    assert(bytes<=46000000);
    const size_t blocks=(low_n+block-1)/block;
    // Checkpoints are prefixes 0, 12, 24, 36, 48. Bank is the sole scratch copy.
    assert((blocks+1)*bytes<=276000000);
    bank=calloc(bank_words,sizeof(*bank));
    uint64_t *snap=malloc(blocks*bytes);
    assert(bank && snap);
    bank[0]=1;
    for (unsigned i=0;i<low_n;++i) {
        if (i%block==0)
            memcpy(snap+(i/block)*bank_words,bank,bytes);
        advance(bank,i);
    }
    walk(0,rank,0,0);
    unsigned remain[max_points];
    uint32_t need[max_points];
    for (unsigned j=0;j<npoints;++j) {
        remain[j]=points[j].rank==rank ? rank : 0;
        need[j]=points[j].residual;
    }
    for (unsigned n=low_n;n>0;--n) {
        const unsigned i=n-1;
        const unsigned start=i/block*block;
        memcpy(bank,snap+(start/block)*bank_words,bytes);
        for (unsigned k=start;k<i;++k)
            advance(bank,k);
        for (unsigned j=0;j<npoints;++j) {
            unsigned r=remain[j];
            if (!r || bit(bank,r,need[j]))
                continue;
            assert(down[i]<=need[j] && bit(bank,r-1,need[j]-down[i]));
            points[j].removed|=UINT64_C(1)<<i;
            need[j]-=down[i];
            --remain[j];
        }
    }
    for (unsigned j=0;j<npoints;++j)
        if (points[j].rank==rank) {
            assert(remain[j]==0 && need[j]==0);
            uint64_t v=base;
            unsigned taken=0,given=0;
            for (unsigned i=0;i<low_n;++i)
                if ((points[j].removed >> i) & 1) {
                    v+=down[i];++taken;
                }
            for (unsigned i=0;i<high_used;++i)
                if ((points[j].added >> i) & 1) {
                    v+=up[i];++given;
                }
            assert(v==points[j].q && taken==rank && given==rank);
        }
    free(snap);
    free(bank);
    bank=NULL;
    return (blocks+1)*bytes;
}

int main(void) {
    assert(scanf("%u %u %u %u",&base,&lower,&upper,&npoints)==4);
    assert(npoints<=max_points && lower>=base && upper>lower);
    cap=upper-base-1;
    for (unsigned i=0;i<low_n;++i) {
        assert(scanf("%u",&down[i])==1 && (!i || down[i-1]<down[i]));
        if (i<rank_n)
            low_min[i+1]=low_min[i]+down[i];
    }
    for (unsigned i=0;i<high_n;++i) {
        assert(scanf("%u",&up[i])==1 && (!i || up[i-1]<up[i]));
        up_prefix[i+1]=up_prefix[i]+up[i];
        if (up[i]<=cap)
            high_used=i+1;
    }
    assert(high_used>=rank_n && high_used<=64);
    assert((uint64_t)low_min[rank_n]+down[rank_n]+up_prefix[rank_n+1]>cap);
    for (unsigned j=0;j<npoints;++j) {
        uint32_t q;
        assert(scanf("%u",&q)==1 && lower<=q && q<upper && (!j || points[j-1].q<q));
        points[j].q=q;
    }
    size_t max_bytes=0;
    for (rank=1;rank<=rank_n;++rank) {
        const size_t allocated=certify_rank();
        if (allocated>max_bytes)
            max_bytes=allocated;
    }
    fprintf(stderr,"max_checkpoint_bank_bytes=%zu\n",max_bytes);
    for (rank=1;rank<=rank_n;++rank)
        fprintf(stderr,"rank=%u upper_subsets=%llu newly_hit=%u\n",rank,
            (unsigned long long)candidate_count[rank],hits[rank]);
    for (unsigned j=0;j<npoints;++j) {
        const Point *p=&points[j];
        printf("%u %u %llu %llu\n",p->q,p->rank,
            (unsigned long long)p->removed,(unsigned long long)p->added);
    }
}
