#include <cuda_runtime.h>
#include <flashinfer/page.cuh>
#include <cstdint>

// Call the pinned upstream kernel using the same descriptor constructor as
// the library binding. Python owns the allocations and the current stream.
extern "C" int run_append(
    int heads, int page_size, int dim, int batch, int nnz, int hnd,
    float* k_cache, float* v_cache, const int64_t* strides,
    int* indices, int* indptr, int* last_page_len,
    float* key, float* value, int* request, int* position,
    size_t kn, size_t kh, size_t vn, size_t vh, cudaStream_t stream) {
  const auto layout = hnd ? flashinfer::QKVLayout::kHND : flashinfer::QKVLayout::kNHD;
  flashinfer::paged_kv_t<float, int> cache(
      heads, page_size, dim, batch, layout, k_cache, v_cache, strides,
      indices, indptr, last_page_len);
  return static_cast<int>(flashinfer::AppendPagedKVCache(
      cache, key, value, request, position, nnz, kn, kh, vn, vh, stream));
}
