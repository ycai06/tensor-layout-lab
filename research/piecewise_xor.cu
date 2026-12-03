extern "C" __global__ void direct_xor(const unsigned *src, unsigned *dst,
                                     int rows, int cols, int period) {
    int x = blockIdx.y * blockDim.y + threadIdx.y;
    int y = blockIdx.x * blockDim.x + threadIdx.x;
    if (x < rows && y < cols) {
        int col = y ^ (x & (period - 1));
        dst[x * cols + y] = src[x * cols + col];
    }
}

extern "C" __global__ void affine_dispatch(const unsigned *src, unsigned *dst,
                                           int rows, int cols, int period,
                                           const unsigned *assignment, const int *coefficients) {
    int x = blockIdx.y * blockDim.y + threadIdx.y;
    int y = blockIdx.x * blockDim.x + threadIdx.x;
    if (x < rows && y < cols) {
        int residue = (x % period) * period + (y % period);
        const int *formula = coefficients + 3 * assignment[residue];
        int address = formula[0] + formula[1] * x + formula[2] * y;
        dst[x * cols + y] = src[address];
    }
}
