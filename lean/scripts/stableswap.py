"""Provide integer StableSwap certificates for both directions of Pool."""

def first_true(low, high, test):
    if test(low) or not test(high):
        raise ValueError("no feasible quote")
    while high - low > 1:
        mid = (low + high) // 2
        if test(mid):
            high = mid
        else:
            low = mid
    return high


def quote(amplification, scale_in, scale_out, reserve_in, reserve_out, amount):
    """Return the depth and output to submit with an exact-input trade."""
    if min(amplification, scale_in, scale_out, reserve_in, reserve_out, amount) < 1:
        raise ValueError("positive inputs required")
    n = 4 * amplification
    x, y = reserve_in * scale_in, reserve_out * scale_out
    if n >= 2**128 or max(x + amount * scale_in, y) >= 2**127:
        raise ValueError("exceeds pool capacity")

    def polynomial(u, v, d):
        return d**3 + 4 * u * v * (n - 1) * d - 4 * u * v * n * (u + v)

    depth = first_true(0, x + y, lambda d: polynomial(x, y, d) >= 0)
    paid = x + amount * scale_in * 9996 // 10000
    left = first_true(0, reserve_out, lambda v: polynomial(paid, v * scale_out, depth) <= 0)
    if left == reserve_out:
        raise ValueError("zero output")
    return depth, reserve_out - left
