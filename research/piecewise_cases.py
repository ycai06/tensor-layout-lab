"""Concrete and symbolic address families with independent residue dispatch choices."""
def swizzle(height, bits, width=None, periods=None):
    p = 1 << bits
    s = {"check": "piecewise_affine", "periods": periods or [p, p],
         "layout": {"shape": [height, width or 2*p],
                    "ops": [{"op": "swizzle", "axis": 1, "source": 0, "bits": bits}]}}
    if isinstance(height, str):
        s["parameters"] = {height: [1, None]}
    return s


def cases():
    result = {}
    for name, h, bits in (("one-bit", "N", 1), ("two-bit", "N", 2), ("three-bit", "N", 3),
                          ("three-rows", 3, 2), ("four-rows", 4, 2), ("five-rows", 5, 2)):
        result[name] = swizzle(h, bits)
    result["too-coarse"] = swizzle("N", 2, periods=[2, 2])
    mask = {"op": "mask", "predicate": ["<", ["idx", 0], 3]}
    result["three-way-obstruction"] = {"check": "piecewise_affine", "periods": [3],
        "layout": {"shape": [2, 2], "strides": [2, 0], "ops": [{"op": "merge", "axis": 0}, mask]}}
    result["empty"] = {"check": "piecewise_affine", "periods": [2],
                       "layout": {"shape": [4], "ops": [{"op": "mask", "predicate": False}]}}
    result["zero-features"] = {"check": "piecewise_affine", "periods": [2], "features": [],
                               "layout": {"shape": [4], "strides": [0]}}
    return result
