// Appended to temporary instrumented translation units by kernel_trace.py.
#include <cstdlib>
#include <iostream>
#include <vector>

void checked(cudaError_t rc) {
    if (rc != cudaSuccess) {
        std::cerr << cudaGetErrorString(rc) << "\n";
        std::exit(2);
    }
}

template<class T>
T* buffer(int count, int fill) {
    T *ptr;
    checked(cudaMalloc(&ptr,count*sizeof(T)));
    checked(cudaMemset(ptr,fill,count*sizeof(T)));
    return ptr;
}

int main() {
    cudaDeviceProp gpu;
    checked(cudaGetDeviceProperties(&gpu,0));
    std::cerr << gpu.name << "\n";
    int mode, rows, width;
    while (std::cin >> mode >> rows >> width) {
        if ((mode!=0 && mode!=1) || rows<1 || rows>1000 || width<1 || width>8192) return 2;
        int size=rows*width;
        int nthreads= mode==0 ? ((size+255)/256)*256 : ((rows+3)/4)*128;
        int nchunks= mode==0 ? 1 : (width+31)/32;
        int slots=nthreads*nchunks;
        int *observed=buffer<int>(slots,0xff), *counts=buffer<int>(nthreads,0);
        int zero=0, geometry[2]={0,0};
        checked(cudaMemcpyToSymbol(layout_trace::offsets,&observed,sizeof(observed)));
        checked(cudaMemcpyToSymbol(layout_trace::counts,&counts,sizeof(counts)));
        checked(cudaMemcpyToSymbol(layout_trace::chunks,&nchunks,sizeof(nchunks)));
        checked(cudaMemcpyToSymbol(layout_trace::max_threads,&nthreads,sizeof(nthreads)));
        checked(cudaMemcpyToSymbol(layout_trace::geometry,geometry,sizeof(geometry)));
        checked(cudaMemcpyToSymbol(layout_trace::excess,&zero,sizeof(zero)));
        float *x=buffer<float>(size,0), *out=buffer<float>(size,0);
        if (mode==0) {
            checked(static_cast<cudaError_t>(launch_gelu(x,out,size,nullptr)));
        } else {
            float *w=buffer<float>(width,0), *dy=buffer<float>(size,0), *dw=buffer<float>(size,0);
            checked(static_cast<cudaError_t>(launch_norm_grad(x,w,dy,out,dw,rows,width,1e-5f,nullptr)));
            checked(cudaDeviceSynchronize());
            checked(cudaFree(w)); checked(cudaFree(dy)); checked(cudaFree(dw));
        }
        std::vector<int> table(slots), calls(nthreads);
        checked(cudaMemcpy(table.data(),observed,slots*sizeof(int),cudaMemcpyDeviceToHost));
        checked(cudaMemcpy(calls.data(),counts,nthreads*sizeof(int),cudaMemcpyDeviceToHost));
        checked(cudaMemcpyFromSymbol(geometry,layout_trace::geometry,sizeof(geometry)));
        int excess;
        checked(cudaMemcpyFromSymbol(&excess,layout_trace::excess,sizeof(excess)));
        std::cout << geometry[0] << " " << geometry[1] << " " << excess << "\n";
        for (int count:calls) std::cout << count << " ";
        std::cout << "\n";
        for (int addr:table) std::cout << addr << " ";
        std::cout << "\n";
        checked(cudaFree(x)); checked(cudaFree(out));
        checked(cudaFree(observed)); checked(cudaFree(counts));
    }
    return std::cin.eof() ? 0 : 2;
}
