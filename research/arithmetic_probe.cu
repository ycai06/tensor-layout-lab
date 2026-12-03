// Evaluate defined integer expressions directly on the device. The host
// checks each case before launch, including the signed quotient corner case.
#include <cuda_runtime.h>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <type_traits>
#include <vector>

using Word = std::uint64_t;

struct Case {
    int type, op;
    Word a, b;
    int fault;  // 0 valid, 1 signed overflow, 2 zero divisor, 3 quotient
};

template <typename T>
__host__ __device__ T decode(Word bits) {
    using U = std::make_unsigned_t<T>;
    U x = static_cast<U>(bits);
    if constexpr (std::is_signed_v<T>) {
        constexpr U max_unsigned = ~U{0};
        if (x > (max_unsigned >> 1)) {
            return T(-1) - static_cast<T>(max_unsigned - x);
        }
    }
    return static_cast<T>(x);
}

template <typename T>
int classify(const Case &c) {
    T a = decode<T>(c.a), b = decode<T>(c.b);
    if (c.op == 3 || c.op == 4) {
        if (b == 0) return 2;
        if constexpr (std::is_signed_v<T>) {
            if (a == std::numeric_limits<T>::min() && b == -1) return 3;
        }
    } else if constexpr (std::is_signed_v<T>) {
        T unused;
        if (c.op == 0) return __builtin_add_overflow(a,b,&unused);
        if (c.op == 1) return __builtin_sub_overflow(a,b,&unused);
        if (c.op == 2) return __builtin_mul_overflow(a,b,&unused);
    }
    return 0;
}

template <typename T>
__device__ Word calculate(const Case &c) {
    T a = decode<T>(c.a), b = decode<T>(c.b), result;
    switch (c.op) {
        case 0: result = a + b; break;
        case 1: result = a - b; break;
        case 2: result = a * b; break;
        case 3: result = a / b; break;
        default: result = a % b; break;
    }
    return static_cast<std::make_unsigned_t<T>>(result);
}

__global__ void probe(const Case *cases, Word *output, int count) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= count) return;
    auto c = cases[i];
    if (c.fault) { output[i] = 0; return; }
    switch (c.type) {
        case 0: output[i] = calculate<std::int32_t>(c); break;
        case 1: output[i] = calculate<std::uint32_t>(c); break;
        case 2: output[i] = calculate<std::int64_t>(c); break;
        default: output[i] = calculate<std::uint64_t>(c); break;
    }
}

void check(cudaError_t error) {
    if (error != cudaSuccess) {
        std::cerr << cudaGetErrorString(error) << "\n";
        std::exit(2);
    }
}

int main() {
    std::vector<Case> cases;
    Case c{};
    while (std::cin >> c.type >> c.op >> c.a >> c.b) {
        if (c.type < 0 || c.type > 3 || c.op < 0 || c.op > 4) return 2;
        switch (c.type) {
            case 0: c.fault = classify<std::int32_t>(c); break;
            case 1: c.fault = classify<std::uint32_t>(c); break;
            case 2: c.fault = classify<std::int64_t>(c); break;
            default: c.fault = classify<std::uint64_t>(c); break;
        }
        cases.push_back(c);
    }
    if (!std::cin.eof() || cases.empty() || cases.size() > 10000000) return 2;
    cudaDeviceProp properties;
    check(cudaGetDeviceProperties(&properties,0));
    std::cerr << properties.name << "\n";
    Case *device_cases;
    Word *device_output;
    std::vector<Word> values(cases.size());
    check(cudaMalloc(&device_cases,cases.size()*sizeof(Case)));
    check(cudaMalloc(&device_output,values.size()*sizeof(Word)));
    check(cudaMemcpy(device_cases,cases.data(),cases.size()*sizeof(Case),cudaMemcpyHostToDevice));
    int count = static_cast<int>(cases.size());
    probe<<<(count+255)/256,256>>>(device_cases,device_output,count);
    check(cudaGetLastError());
    check(cudaMemcpy(values.data(),device_output,values.size()*sizeof(Word),cudaMemcpyDeviceToHost));
    check(cudaFree(device_output));
    check(cudaFree(device_cases));
    for (std::size_t i=0; i<cases.size(); ++i)
        std::cout << cases[i].fault << " " << values[i] << "\n";
}
