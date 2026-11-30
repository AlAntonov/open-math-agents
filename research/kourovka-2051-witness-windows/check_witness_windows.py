"""Reproduce the two finite prime-kernel searches for Kourovka 20.51."""

import json
from bisect import bisect_left
from math import isqrt


def prime_segment(low, high):
    """List every prime in the inclusive interval, by segmented sieving."""
    limit = isqrt(high)
    small = bytearray([1]) * (limit + 1)
    small[:2] = b"\0\0"
    flags = bytearray([1]) * (high - low + 1)
    for p in range(2, limit + 1):
        if small[p]:
            if p * p <= limit:
                small[p * p :: p] = bytes((limit - p * p) // p + 1)
            start = max(p * p, ((low + p - 1) // p) * p)
            if start <= high:
                flags[start - low :: p] = bytes((high - start) // p + 1)
    return [low + i for i, flag in enumerate(flags) if flag and low + i >= 2]


def is_prime(n):
    """Deterministic Miller-Rabin in the unsigned 64-bit range."""
    if not 2 <= n < 2**64:
        raise ValueError(f"Outside certified range: {n}")
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    odd = n - 1
    twos = 0
    while odd % 2 == 0:
        twos += 1
        odd //= 2
    for base in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if base % n == 0:
            continue
        x = pow(base, odd, n)
        if x in (1, n - 1):
            continue
        for _ in range(twos - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def check(low, high, check_left):
    # A margin supplies predecessor primes below the first target. Stop with
    # an error if it ever fails to contain the nearest upper-half witness.
    primes = prime_segment(max(2, low - 100_000), high)
    start = bisect_left(primes, low)
    small = prime_segment(3, 100_000) if check_left else []
    right_record = left_record = None
    for index in range(start, len(primes)):
        t = primes[index]
        for j in range(index - 1, -1, -1):
            p = primes[j]
            if 2 * p <= t:
                raise ValueError(f"No upper-half witness for {t}")
            q = 1 + p * (t - p)
            if is_prime(q):
                if right_record is None or t - p > right_record[0]:
                    right_record = [t - p, t, p, q]
                break
        else:
            raise ValueError(f"Extend the predecessor sieve for {t}")
        if check_left:
            for p in small:
                if p >= t:
                    raise ValueError(f"No left witness for {t}")
                q = 1 + p * (t - p)
                if is_prime(q):
                    if left_record is None or p > left_record[0]:
                        left_record = [p, t, q]
                    break
            else:
                raise ValueError(f"Extend the small-prime table for {t}")
    return {"interval": [low, high], "prime_targets": len(primes) - start,
            "max_nearest_gap_t_p_q": right_record, "max_least_p_t_q": left_record}


def trial_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def verify_example():
    t = 30_368_011
    a, b = 135, 109
    assert t == 675 * (a*a + a*b + b*b) + 600*a + 300*b + 136
    assert trial_prime(t) and t + 1 == 4 * 7_592_003 and trial_prime(7_592_003)
    assert 1 + 3 * (t - 3) == 25 * 241 * 15_121
    assert trial_prime(241) and trial_prime(15_121)
    assert all(not trial_prime(t - d) for d in range(1, 98)) and trial_prime(t - 98)
    assert next(p for p in prime_segment(3, 181) if trial_prime(1 + p*(t-p))) == 181


if __name__ == "__main__":
    verify_example()
    for bounds in [(5, 5_000_000, False), (10**12, 10**12 + 10**6, True)]:
        result = check(*bounds)
        _, t, p, q = result["max_nearest_gap_t_p_q"]
        assert q == 1 + p*(t-p) and all(trial_prime(n) for n in (t, p, q))
        if result["max_least_p_t_q"]:
            p, t, q = result["max_least_p_t_q"]
            assert q == 1 + p*(t-p) and all(trial_prime(n) for n in (t, p, q))
        print(json.dumps(result), flush=True)
