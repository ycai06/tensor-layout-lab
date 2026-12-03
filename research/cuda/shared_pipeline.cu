#include <cuda_runtime.h>

// Each thread loads one aligned vector, then consumes its transposed neighbor.
template<int Words>
__device__ __forceinline__ void async_words(unsigned *dest,const unsigned *src,int valid) {
    unsigned shared_address=__cvta_generic_to_shared(dest);
    asm volatile("cp.async.ca.shared.global [%0], [%1], %2, %3;"
                 :: "r"(shared_address), "l"(src), "n"(4*Words), "r"(4*valid) : "memory");
    asm volatile("cp.async.commit_group;" ::: "memory");
}
__device__ __forceinline__ void wait_recent(int keep) {
    if (keep==2) asm volatile("cp.async.wait_group 2;" ::: "memory");
    else if (keep==1) asm volatile("cp.async.wait_group 1;" ::: "memory");
    else asm volatile("cp.async.wait_group 0;" ::: "memory");
}
template<int H,int W,int V,int S>
__device__ __forceinline__ void issue(unsigned *shared,const unsigned *src,int tile,int logical) {
    int tid=threadIdx.x;
    int r=tid/W,c=tid%W;
    int start=(tile*H*W+tid)*V;
    int valid=min(V,max(0,logical-start));
    int slot=(tile%S)*H*(W+1)*V;
    int swizzled=c^(r&3);
    async_words<V>(shared+slot+(r*(W+1)+swizzled)*V,src+(valid?start:0),valid);
}
template<int H,int W,int V,int S,bool Deferred>
__device__ __forceinline__ void pipeline(const unsigned *src,unsigned *dst,int tiles,int logical) {
    __shared__ __align__(16) unsigned shared[S*H*(W+1)*V];
    int stride=tiles*H*W*V;
    src+=blockIdx.x*stride;
    dst+=blockIdx.x*stride;
    for (int t=0;t<min(tiles,S);++t) issue<H,W,V,S>(shared,src,t,logical);
    for (int k=0;k<tiles;++k) {
        int issued=min(tiles,S+k-int(Deferred && k>0));
        wait_recent(issued-k-1);
        __syncthreads();
        if (Deferred && k>0 && k-1+S<tiles) issue<H,W,V,S>(shared,src,k-1+S,logical);
        int tid=threadIdx.x;
        int row=tid%H,col=tid/H;
        int index=(k%S)*H*(W+1)*V+(row*(W+1)+(col^(row&3)))*V;
        #pragma unroll
        for (int l=0;l<V;++l) dst[(k*H*W+tid)*V+l]=shared[index+l];
        if (!Deferred && k+S<tiles) {
            __syncthreads();
            issue<H,W,V,S>(shared,src,k+S,logical);
        }
    }
    wait_recent(0);
}
#define ENTRY(name,h,w,v,s,deferred) \
extern "C" __global__ void name(const unsigned *src,unsigned *dst,int tiles,int logical) { \
    pipeline<h,w,v,s,deferred>(src,dst,tiles,logical); \
}
ENTRY(split_scalar,8,8,1,2,false)
ENTRY(deferred_scalar,8,8,1,2,true)
ENTRY(split_vector,8,16,4,3,false)
ENTRY(deferred_vector,8,16,4,3,true)
