// One block handles a contiguous FP32 row. Aligned float4 copies own the
// interior. The two scalar loops own disjoint prefixes and suffixes.
#include <cuda_runtime.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

__global__ void copy_rows(const float *src,float *dst,int rows,int width,int offset,
                          int *hits,unsigned char *kind,int *bad) {
    int row=blockIdx.x;
    if (row>=rows) return;
    int start=offset+row*width;
    int head=min(width,(-start)&3);
    int groups=(width-head)/4;
    for (int col=threadIdx.x; col<head; col+=blockDim.x) {
        int i=start+col;
        dst[i]=src[i]; kind[i]=1; atomicAdd(hits+i,1);
    }
    for (int g=threadIdx.x; g<groups; g+=blockDim.x) {
        int i=start+head+4*g;
        if ((reinterpret_cast<std::uintptr_t>(src+i)%16) ||
            (reinterpret_cast<std::uintptr_t>(dst+i)%16) || i+4>start+width) {
            atomicAdd(bad,1); continue;
        }
        *reinterpret_cast<float4*>(dst+i)=*reinterpret_cast<const float4*>(src+i);
        for (int lane=0; lane<4; ++lane) {
            kind[i+lane]=2; atomicAdd(hits+i+lane,1);
        }
    }
    for (int col=head+4*groups+threadIdx.x; col<width; col+=blockDim.x) {
        int i=start+col;
        dst[i]=src[i]; kind[i]=3; atomicAdd(hits+i,1);
    }
}

void checked(cudaError_t err) {
    if (err!=cudaSuccess) { std::cerr << cudaGetErrorString(err) << "\n"; std::exit(2); }
}
template<class T>
T* upload(const std::vector<T>& data) {
    T *ptr;
    checked(cudaMalloc(&ptr,data.size()*sizeof(T)));
    checked(cudaMemcpy(ptr,data.data(),data.size()*sizeof(T),cudaMemcpyHostToDevice));
    return ptr;
}
template<class T>
void download(T* ptr,std::vector<T>& data) {
    checked(cudaMemcpy(data.data(),ptr,data.size()*sizeof(T),cudaMemcpyDeviceToHost));
    checked(cudaFree(ptr));
}

int main() {
    cudaDeviceProp gpu;
    checked(cudaGetDeviceProperties(&gpu,0));
    std::cerr << gpu.name << "\n";
    int rows,width,s;
    while(std::cin >> rows >> width >> s) {
        if (rows<1 || rows>64 || width<1 || width>8192 || s<0 || s>3) return 2;
        int stop=s+rows*width;
        int capacity=stop+4;
        std::vector<float> src(capacity),dst(capacity,-1);
        for (int i=0;i<capacity;i++) src[i]=float(i);
        std::vector<int> hits(capacity,0), bad(1,0);
        std::vector<unsigned char> kind(capacity,0);
        auto *x=upload(src), *y=upload(dst);
        auto *counts=upload(hits), *errors=upload(bad);
        auto *tags=upload(kind);
        copy_rows<<<rows,128>>>(x,y,rows,width,s,counts,tags,errors);
        checked(cudaGetLastError());
        download(y,dst); download(counts,hits); download(tags,kind); download(errors,bad);
        checked(cudaFree(x));
        if (bad[0]) return 3;
        for (int i=0; i<capacity; ++i) {
            bool live=(s<=i && i<stop);
            if (hits[i]!=int(live) || dst[i]!=(live?src[i]:-1) ||
                (live?(kind[i]<1 || kind[i]>3):(kind[i]!=0))) return 3;
            if (live) std::cout << int(kind[i]);
        }
        std::cout << "\n";
    }
    return std::cin.eof()?0:2;
}
