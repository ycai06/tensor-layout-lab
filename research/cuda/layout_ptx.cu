// All kernels use an independent source and destination allocation.
#include <cuda_runtime.h>
using U = unsigned;
using Wide = unsigned long long;

extern "C" __global__ void transpose_causal(const U *src, U *dst, U rows, U cols, U pitch) {
    const U c = blockIdx.x * blockDim.x + threadIdx.x;
    const U r = blockIdx.y * blockDim.y + threadIdx.y;
    if (r < rows && c < cols && int(c) <= int(r) + int(cols) - int(rows)) {
        dst[Wide(c) * rows + r] = src[Wide(r) * pitch + c];
    }
}

extern "C" __global__ void xor_gather(const U *src, U *dst, U rows, U cols, U pitch) {
    const U c = blockIdx.x * blockDim.x + threadIdx.x;
    const U r = blockIdx.y * blockDim.y + threadIdx.y;
    if (r < rows && c < cols) {
        dst[Wide(r) * cols + c] = src[Wide(r) * pitch + (c ^ (r & 7))];
    }
}

extern "C" __global__ void column_halo(const U *src, U *dst, U rows, U cols, U pitch) {
    const U c = blockIdx.x * blockDim.x + threadIdx.x;
    const U r = blockIdx.y * blockDim.y + threadIdx.y;
    if (r < rows && c < cols + 2) {
        U value = 0xA5A5A5A5u;
        if (c >= 1 && c <= cols) value = src[Wide(r) * pitch + (c - 1)];
        dst[Wide(r) * (cols + 2) + c] = value;
    }
}

extern "C" __global__ void copy_quads(const uint4 *src, uint4 *dst, U rows, U cols, U pitch) {
    const U g = blockIdx.x * blockDim.x + threadIdx.x;
    const U r = blockIdx.y * blockDim.y + threadIdx.y;
    if (r < rows && g < cols / 4) {
        dst[Wide(r) * (cols / 4) + g] = src[Wide(r) * (pitch / 4) + g];
    }
}
