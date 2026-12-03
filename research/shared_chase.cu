// One warp per block. Hold the shared-load loop fixed across swizzles.
#include <cute/swizzle.hpp>
#include <cuda_runtime.h>
#include <cstdlib>
#include <iostream>
#include <vector>

__device__ int word(int mode,int row,int col) {
    int index=32*row+col;
    switch(mode) {
        case 1: return cute::Swizzle<2,0,5>{}(index);
        case 2: return cute::Swizzle<4,0,5>{}(index);
        case 3: return cute::Swizzle<5,0,5>{}(index);
        case 4: return cute::Swizzle<5,0,-5>{}(index);
        default: return index;
    }
}

__global__ void chase(int mode,int visits,unsigned long long *cycles,int *errors) {
    __shared__ unsigned next[1024];
    int lane=threadIdx.x;
    for (int i=lane;i<1024;i+=32) {
        int row=i/32,col=i%32;
        next[word(mode,row,col)]=static_cast<unsigned>(
            __cvta_generic_to_shared(next+word(mode,row,(col+1)%32)));
    }
    __syncthreads();
    int row=mode==5?0:lane;
    int col=blockIdx.x%32;
    unsigned address=static_cast<unsigned>(__cvta_generic_to_shared(next+word(mode,row,col)));
    unsigned expected=static_cast<unsigned>(__cvta_generic_to_shared(next+word(mode,row,(col+visits)%32)));
    __syncwarp();
    unsigned long long before=clock64();
#pragma unroll 1
    for (int j=0;j<visits;++j) {
        asm volatile("ld.shared.u32 %0, [%1];" : "=r"(address) : "r"(address) : "memory");
    }
    // Consume all final addresses before taking the timestamp.
    unsigned mismatches=__ballot_sync(0xffffffff,address!=expected);
    unsigned long long after=clock64();
    if (lane==0) {
        cycles[blockIdx.x]=after-before;
        errors[blockIdx.x]=__popc(mismatches);
    }
}

void checked(cudaError_t code) {
    if(code!=cudaSuccess) {std::cerr<<cudaGetErrorString(code)<<"\n";std::exit(2);}
}

int main() {
    constexpr int blocks=32;
    cudaDeviceProp p; checked(cudaGetDeviceProperties(&p,0));
    std::cerr<<p.name<<"\n";
    unsigned long long *device_cycles;
    int *device_errors;
    checked(cudaMalloc(&device_cycles,blocks*sizeof(unsigned long long)));
    checked(cudaMalloc(&device_errors,blocks*sizeof(int)));
    std::vector<unsigned long long> cycles(blocks);
    std::vector<int> errors(blocks);
    int mode,visits;
    while(std::cin>>mode>>visits) {
        if(mode<0 || mode>5 || visits<0 || visits>10000) return 2;
        chase<<<blocks,32>>>(mode,visits,device_cycles,device_errors);
        checked(cudaGetLastError());
        checked(cudaMemcpy(cycles.data(),device_cycles,blocks*sizeof(unsigned long long),cudaMemcpyDeviceToHost));
        checked(cudaMemcpy(errors.data(),device_errors,blocks*sizeof(int),cudaMemcpyDeviceToHost));
        for(int i=0;i<blocks;++i) {
            if(errors[i]) return 3;
            std::cout<<cycles[i]<<" ";
        }
        std::cout<<"\n";
    }
    checked(cudaFree(device_cycles)); checked(cudaFree(device_errors));
    return std::cin.eof()?0:2;
}
