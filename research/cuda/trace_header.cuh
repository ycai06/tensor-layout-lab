#include <cuda_runtime.h>

namespace layout_trace {
__device__ int *offsets;
__device__ int *counts;
__device__ int max_threads;
__device__ int chunks;
__device__ int geometry[2];
__device__ int excess;

__device__ __forceinline__ int record(int address) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid == 0) {
        geometry[0] = gridDim.x;
        geometry[1] = blockDim.x;
    }
    if (tid >= max_threads) {
        atomicAdd(&excess,1);
    } else {
        int ordinal = counts[tid]++;
        if (ordinal < chunks) offsets[tid*chunks+ordinal] = address;
        else atomicAdd(&excess,1);
    }
    return address;
}
}
