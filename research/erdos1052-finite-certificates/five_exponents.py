"""Exact necessary tests for the fifth odd-exponent component in Erdos 1052."""

from fractions import Fraction as F
from math import isqrt, prod


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p) // p + 1)
    return [n for n in range(2, limit + 1) if sieve[n]]


def factor(n, primes):
    result = {}
    for p in primes:
        if p*p > n:
            break
        if n % p:
            continue
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        result[p] = e
    if n > 1:
        result[n] = 1
    return result


def gain(p):
    return F(p*(p+1), p*p+1)


def abundance_bound(simple):
    # The classical inequality pi > 333/106 makes the bound rational.
    return F(2049, 2048) * 12 / F(333, 106)**2 * prod(map(gain, simple))


def check_uniform_bounds(primes):
    for case in [(5,7,11,13,17), (3,7,11,13,19), (3,5,13,19,31),
                 (3,5,7,31,37), (3,5,7,19,103), (3,5,7,19)]:
        assert abundance_bound(case) < 2
    # All numerator factors together contain only one 5. Only one prime
    # from 17,23,37,43,47,53 can be an extra component with exponent 2.
    # Allow the greatest benefit (17) and discount the rest to exponent 4.
    discount = lambda p: (1+F(1,p**4)) / (1+F(1,p*p))
    bound = F(4097,4096) * 12 / F(333,106)**2
    bound *= prod(gain(p) for p in (3,5,7,13))
    assert bound * (1+F(1,512)) * prod(discount(p) for p in (11,23,37,43,47,53)) < 2
    # Sum of the relaxed contributions of extra primes 1 mod 4. Among
    # primes 2 or 3 mod 5 only 17 is allowed the full square contribution.
    cutoff = 1201
    small = [p for p in primes if 17 <= p <= cutoff and p % 4 == 1]
    mass = sum(F(1, p**(4 if p != 17 and p % 5 in (2,3) else 2)) for p in small)
    assert mass + F(1,4*cutoff) < F(1,159)
    tail = F(1,159) + F(1,4*999) + F(1,3*18**3)
    assert F(128,65) * F(4097,4096)**2 * F(122,121) / (1-tail) < 2


def check_a12_bounds():
    def contributions(*components):
        return prod(1 + F(1, n) for n in components)

    core = F(128,65) * F(4097,4096)
    assert core * F(4097,4096) * contributions(121,19**2,17**2,61**2,241**2) < 2
    large = core * (1 + F(1,241**3))
    assert large * contributions(121,19**2,23**2,17**4,61**2) < 2
    assert large * contributions(121,23**2,17**2,29**2,61**2) < 2

    for x, fixed in [(73, ()), (241, (121,))]:
        target = 2 / (core * contributions(x, *fixed))
        assert contributions(17**2) > target
        if x == 241:
            assert contributions(17**4,61**2,29**2,37**2) < target
        else:
            assert contributions(17**4,37**4,241**2,41**2,53**2) < target
            assert contributions(17**4,37**2,241**2,41**2,61**2) < target
            assert contributions(29**2,37**2) > target
            assert contributions(17**4,37**4,241**2,29**2,421**2) < target


def survives(x, r, e, primes):
    factors = factor(x+1, primes)
    # The core already supplies the full 3 and 7 in 2N.
    if 3 in factors or 7 in factors:
        return False
    forced = {q: v for q, v in factors.items() if q % 4 == 3}
    if any(v % 2 for v in forced.values()):
        return False
    if x >= 4096 and not any(19 <= q <= 997 and v == 2 for q, v in forced.items()):
        return False
    # Every q in forced has its *exact* exponent fixed by x+1.
    supplied = (x+1) * prod(q**v+1 for q,v in forced.items())
    if supplied % 25 == 0 or supplied % 169 == 0 or supplied % (r**(e+1)) == 0:
        return False
    mandatory = F(128,65) * (1+F(1,x)) * prod(1+F(1,q**v) for q,v in forced.items())
    if mandatory >= 2:
        return False
    return mandatory * F(4097,4096) * F(159,158) > 2


if __name__ == "__main__":
    limit = 100_000_000
    primes = primes_through(isqrt(limit+1)+1)
    check_uniform_bounds(primes)
    check_a12_bounds()
    # Above 512 both x = 1 mod 24 and x = -1 mod 121 are necessary.
    small = range(73, 512, 24)
    large = range(241 + 2904, limit+1, 2904)
    possible = []
    for interval in (small, large):
        for x in interval:
            if x >= 512 and (x+1) % 1331 == 0:
                continue
            decomposition = factor(x, primes)
            if len(decomposition) != 1:
                continue
            (r,e), = decomposition.items()
            if e % 2 == 1 and r % 24 == 1 and survives(x, r, e, primes):
                possible.append((x,r,e))
    print("Remaining fifth components through", limit)
    print(possible)
    assert [x for x,_,_ in possible if x < 4096] == [73,241]
