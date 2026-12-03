#include <cute/swizzle.hpp>
#include <cuda_runtime.h>
#include <cstdlib>
#include <iostream>
#include <vector>

template<int B,int M,int S>
__global__ void apply_swizzle(int *out,int n) {
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    if (i<n) out[i]=cute::Swizzle<B,M,S>{}(i);
}

void checked(cudaError_t e) {
    if(e!=cudaSuccess) {std::cerr<<cudaGetErrorString(e)<<"\n"; std::exit(2);}
}

template<int B,int M,int S>
void emit(int n) {
    int *dev;
    checked(cudaMalloc(&dev,n*sizeof(int)));
    apply_swizzle<B,M,S><<<(n+127)/128,128>>>(dev,n);
    checked(cudaGetLastError());
    std::vector<int> values(n);
    checked(cudaMemcpy(values.data(),dev,n*sizeof(int),cudaMemcpyDeviceToHost));
    checked(cudaFree(dev));
    std::cout<<B<<" "<<M<<" "<<S<<" "<<n;
    for(int val:values) std::cout<<" "<<val;
    std::cout<<"\n";
}

int main() {
    cudaDeviceProp prop; checked(cudaGetDeviceProperties(&prop,0));
    std::cerr<<prop.name<<"\n";
    emit<5,0,5>(2048); emit<5,0,-5>(2048);
    emit<2,1,4>(512); emit<2,1,-4>(512);
    emit<3,2,3>(1024); emit<1,4,-2>(512);
    emit<0,2,0>(256);
}
