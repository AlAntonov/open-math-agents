"""Exact mod-25 and abundance sieve for t(N)=5 in Erdős 1052.

Run with Python 3, alongside five_exponents.py. Every retained x is only
a candidate. See fifth-component-mod25.md for the mathematical assumptions.
"""

from fractions import Fraction as F
from math import isqrt, prod

from five_exponents import factor, primes_through, survives


LIMIT = 100_000_000
CUTOFF = 2_001
SCALE = 10**15
PRIMES = primes_through(max(CUTOFF, isqrt(LIMIT + 1) + 1))


def previous_candidates():
    values = []
    for group in (range(73, 512, 24), range(241 + 2904, LIMIT + 1, 2904)):
        for x in group:
            if x >= 512 and (x + 1) % 1331 == 0:
                continue
            powers = factor(x, PRIMES)
            if len(powers) != 1:
                continue
            (r, e), = powers.items()
            if e % 2 and r % 24 == 1 and survives(x, r, e, PRIMES):
                values.append(x)
    return values


def square_class(x, a, fixed):
    """Return (consistent, optional mod-25 class of an extra square)."""
    h = (x + 1) // 2
    d = 2**a + 1
    exceptions = [y for y in fixed if y % 5 == 4]
    if (d * h) % 5 == 0:
        if exceptions or (d * h) % 25 == 0:
            return False, None
        return (d * h // 5 - 13 * x) % 5 == 0, None
    # Here 4 | a. Exactly one square y supplies the 5; all others are 1 mod 5.
    residue = 5 * ((-13 * x * pow(h, -1, 5)) % 5) - 1
    if exceptions:
        return len(exceptions) == 1 and exceptions[0] % 25 == residue, None
    return True, residue


def upper_mass(residue, omit_squares=(), skip_bases=()):
    # Give every exceptional prime the fourth-power bound and restore at
    # most one square. Ceil both its baseline and its increment separately.
    def ceil_scaled(num, den):
        return (SCALE * num + den - 1) // den

    mass = bonus = 0
    for p in PRIMES:
        if not 17 <= p <= CUTOFF or p % 4 != 1 or p in skip_bases:
            continue
        if p in omit_squares or p * p % 5 == 4:
            mass += ceil_scaled(1, p**4)
            if p not in omit_squares and p * p % 25 == residue:
                bonus = max(bonus, ceil_scaled(p*p - 1, p**4))
        else:
            mass += ceil_scaled(1, p*p)
    return F(mass + bonus, SCALE) + F(1, 4 * CUTOFF)


def surviving_classes(x, masses):
    fixed = [q**v for q, v in factor(x + 1, PRIMES).items() if q % 4 == 3]
    base = F(128, 65) * (1 + F(1, x)) * prod(1 + F(1, y) for y in fixed)
    result = []
    for a in range(14, 34, 2):  # least a >= 14 in each even class mod 20
        ok, residue = square_class(x, a, fixed)
        if ok and base * (1 + F(1, 2**a)) / (1 - masses[residue]) >= 2:
            result.append(a % 20)
    return sorted(result)


if __name__ == "__main__":
    candidates = previous_candidates()
    print("Stage 1:", len(candidates), candidates)
    for omit in (None, 17):
        masses = {r: upper_mass(r, () if omit is None else (omit,)) for r in (None, 4, 9, 14, 19)}
        assert all(0 < m < 1 for m in masses.values())
        remaining = {x: classes for x in candidates if (classes := surviving_classes(x, masses))}
        print("Omitted square:", omit, "survivors (x: a mod 20):", remaining)
    for x in (3_232_393, 87_099_913):
        base = F(128, 65) * (1 + F(1, x)) * F(122, 121) * F(362, 361) * F(290, 289)
        assert base * (1 + F(1, 29**2)) > 2
        mass = upper_mass(None, omit_squares=(29, 41), skip_bases=(17,))
        assert base * (1 + F(1, 2**16)) / (1 - mass) < 2
        print(x, "forces exact squares 17^2 and 41^2, and v_29 >= 4")
