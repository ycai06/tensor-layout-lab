// Execute a verified direct-shuffle transcript on one physical warp per CTA.
// Inputs are unrelated opaque words for each batch. No value ID is made
// available to the device kernel to reconstruct the expected answer.
#include <cuda_runtime.h>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word=std::uint32_t;

__global__ void shuffle_words(const Word *src,Word *dst,const int *offers,
                              const int *reads,const int *select,int regs,int out,int rounds) {
    int lane=threadIdx.x;
    int batch=blockIdx.x;
    Word original[32],arrived[32];
    for(int i=0;i<regs;++i) original[i]=src[(batch*32+lane)*regs+i];
    for(int t=0;t<rounds;++t) {
        int reg=offers[t*32+lane], peer=reads[t*32+lane];
        Word offered=reg<0?0:(reg<regs?original[reg]:arrived[reg-regs]);
        arrived[t]=__shfl_sync(0xffffffff,offered,peer);
    }
    for(int i=0;i<out;++i) {
        int choice=select[lane*out+i];
        dst[(batch*32+lane)*out+i]=choice<0?0:(choice<regs?original[choice]:arrived[choice-regs]);
    }
}

void checked(cudaError_t rc) {
    if(rc!=cudaSuccess) {std::cerr<<cudaGetErrorString(rc)<<"\n";std::exit(2);}
}
template<class T>
T* upload(const std::vector<T>& values) {
    T* dest=nullptr;
    if(!values.empty()) {
        checked(cudaMalloc(&dest,values.size()*sizeof(T)));
        checked(cudaMemcpy(dest,values.data(),values.size()*sizeof(T),cudaMemcpyHostToDevice));
    }
    return dest;
}
template<class T>
void read(std::vector<T>& data) {
    for(auto &v:data) if(!(std::cin>>v)) std::exit(2);
}

int main() {
    cudaDeviceProp gpu; checked(cudaGetDeviceProperties(&gpu,0));
    std::cerr<<gpu.name<<"\n";
    int batches,regs,out,rounds;
    while(std::cin>>batches>>regs>>out>>rounds) {
        if(batches<1 || batches>256 || regs<1 || regs>32 || out<1 || out>32 || rounds<0 || rounds>32) return 2;
        std::vector<int> offers(32*rounds),reads(32*rounds),select(32*out);
        std::vector<Word> src(batches*32*regs),result(batches*32*out);
        read(offers); read(reads); read(select); read(src);
        for(int t=0;t<rounds;++t) for(int lane=0;lane<32;++lane) {
            int v=offers[t*32+lane];
            if(v < -1 || v>=regs+t) return 2;
        }
        for(int v:reads) if(v<0 || v>=32) return 2;
        for(int v:select) if(v < -1 || v>=regs+rounds) return 2;
        auto *o=upload(offers),*r=upload(reads),*s=upload(select);
        auto *x=upload(src),*y=upload(result);
        shuffle_words<<<batches,32>>>(x,y,o,r,s,regs,out,rounds);
        checked(cudaGetLastError());
        checked(cudaMemcpy(result.data(),y,result.size()*sizeof(Word),cudaMemcpyDeviceToHost));
        if(o) checked(cudaFree(o));
        if(r) checked(cudaFree(r));
        checked(cudaFree(s)); checked(cudaFree(x)); checked(cudaFree(y));
        for(Word v:result) std::cout<<v<<" ";
        std::cout<<"\n";
    }
    return std::cin.eof()?0:2;
}
