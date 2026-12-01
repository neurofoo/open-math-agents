"""Replay the fixed-exponent searches for Erdős problem 1052.

Run with Python 3.10+ and GNU factor:
    python3 UnitaryPerfectFixedExponent.py
Use --help to select one calculation. The algorithm and case split are in
UnitaryPerfectFixedExponent.md. Integer and factorization checks fail closed.
"""
from argparse import ArgumentParser
from dataclasses import dataclass, field
from functools import lru_cache
from math import gcd, isqrt, prod
from time import monotonic

from UnitaryPerfectPowerBox import Factors, KNOWN, require


FERMAT = 65537
SMALL = 1_000_000
ANONYMOUS_FLOOR = 15_000_001
# Odd divisors of 65537^(2^k)+1. The checker recomputes their multiplicities.
SOURCE_BASES = (
    (3, 11, 331),
    (5, 8681, 49477),
    (17, 542584411746660593),
    (257, 311537, 70569649, 73870129, 407692659264049),
    (4365089, 58689313, 38899171806337, 731762088686190817, 7941317009635833532183463618657),
    (1409,),
    (641, 2689, 21377, 6700417),
    (14379237889,),
)


def least_prime_factors(limit):
    least = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least[p] == p:
            for n in range(p*p, limit + 1, p):
                if least[n] == n:
                    least[n] = p
    return least


LEAST = least_prime_factors(SMALL)
PRIMES = [p for p in range(2, SMALL + 1) if LEAST[p] == p]
TRIAL = [p for p in PRIMES if p <= 211]
CERTIFIER = Factors()
TO_CERTIFY = {FERMAT}


def twos(n):
    return (n & -n).bit_length() - 1


def strip(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e, n


@lru_cache(maxsize=100_000)
def exact_factors(n):
    if n <= SMALL:
        result = []
        while n > 1:
            p = LEAST[n]
            e, n = strip(n, p)
            result.append((p, e))
        return tuple(result)
    CERTIFIER.fill([n])
    result = CERTIFIER.factors[n]
    TO_CERTIFY.update(result)
    return tuple(sorted(result.items()))


@lru_cache(maxsize=100_000)
def passes_prime_tests(n):
    """A negative answer proves compositeness for n >= 2."""
    if n <= SMALL:
        return n >= 2 and LEAST[n] == n
    if n % 2 == 0:
        return False
    s = twos(n-1)
    for base in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if base % n == 0:
            continue
        value = pow(base, (n-1) >> s, n)
        if value in (1, n-1):
            continue
        for _ in range(s-1):
            value = value*value % n
            if value == n-1:
                break
        else:
            return False
    return True


@lru_cache(maxsize=40_000)
def integer_root(n, k):
    if k == 1:
        return n
    if k == 2:
        return isqrt(n)
    if k >= n.bit_length():
        return 1
    x = 1 << ((n.bit_length()+k-1)//k)
    while True:
        nxt = ((k-1)*x + n//x**(k-1))//k
        if nxt >= x:
            return x
        x = nxt


@lru_cache(maxsize=80_000)
def primitive(n):
    """Write n = base^e with base not a proper power."""
    require(1 < n and n.bit_length() <= SMALL, "root-index sieve exhausted")
    for k in PRIMES:
        if k >= n.bit_length():
            break
        x = integer_root(n, k)
        if x**k == n:
            base, e = primitive(x)
            return base, e*k
    return n, 1


@lru_cache(maxsize=100_000)
def possible_prime_power(n):
    if n <= SMALL:
        if n < 2:
            return None
        p = LEAST[n]
        e, rest = strip(n, p)
        return (p, e) if rest == 1 else None
    for p in TRIAL:
        if n % p == 0:
            e, rest = strip(n, p)
            return (p, e) if rest == 1 else None
    if n < 2**64 and passes_prime_tests(n):
        TO_CERTIFY.add(n)
        return n, 1
    p, e = primitive(n)
    # Here a genuine prime power must have prime base p. A false positive
    # only retains an extra branch; final solutions receive an exact check.
    return (p, e) if passes_prime_tests(p) else None


def at_least(p, e, lower):
    q = p**e
    while q < lower:
        q *= p
    return q


def eligible(q, budget, u, used_product):
    return (twos(q+1) <= budget
            and gcd((q+1)//gcd(q+1, u), used_product) == 1)


def lower_power(p, e, lower, budget, u, used_product):
    q = at_least(p, e, lower)
    # Even the unchecked next power is a lower bound after ten exclusions.
    for _ in range(10):
        if eligible(q, budget, u, used_product):
            break
        q *= p
    return q


def one_free_choices(lo, hi, required, used, u):
    """If this free slot exists its successor has exactly one factor of 2."""
    low, high = (lo+2)//2, (hi+1)//2
    divisors = [(p, None) for p in required]
    odd = u >> twos(u)
    for p in used:
        e, odd = strip(odd, p)
        if e:
            divisors.append((p, e))
    require(odd == 1, "unaccounted numerator prime")

    def generate(i, n):
        if i == len(divisors):
            if n >= low:
                yield 2*n-1
            return
        p, limit = divisors[i]
        e = 0
        while n <= high and (limit is None or e <= limit):
            yield from generate(i+1, n)
            n *= p
            e += 1

    yield from generate(0, 1)


@dataclass
class Case:
    a: int
    name: str
    minimum_exponent: int = 0
    required: dict = field(default_factory=dict)
    anonymous_source: int = 1
    anonymous_count: int = 0


def congruence_case(k):
    exponent = 1 << k
    source = (FERMAT**exponent + 1)//2
    required = {}
    for p in SOURCE_BASES[k]:
        e, source = strip(source, p)
        require(e > 0, f"invalid divisor for class {k}")
        required[p] = e
    TO_CERTIFY.update(required)
    count = 0
    if k < 5:
        require(source == 1, f"incomplete source for class {k}")
    else:
        # Each odd prime divisor r of the source has ord_r(65537)=2^(k+1).
        # Checking all integers in that residue class also checks every prime.
        step = 2*exponent
        require(all(source % r for r in range(1+step, ANONYMOUS_FLOOR, step)),
                f"a source divisor is below the claimed floor for class {k}")
        p, _ = primitive(source)
        require(not passes_prime_tests(p), "two distinct source primes required")
        count = 2
    return Case(16, f"v2(v65537)={k}", exponent, required, source, count)


def obligations(v, prior, used, case, b):
    """Find mandatory bases. Any unfactored excess remains a product constraint."""
    known = {}
    for p in prior | case.required.keys():
        if p in used:
            continue
        e, v = strip(v, p)
        e = max(e, case.required.get(p, 0))
        if e:
            known[p] = e
    if len(known) > b:
        return None
    if v > SMALL:
        for p in TRIAL:
            if p*p > v:
                break
            if v % p == 0:
                known[p], v = strip(v, p)
    slots = b-len(known)
    if slots < 0 or (v > 1 and slots == 0):
        return None
    if v > 1:
        if slots == 1:
            pair = possible_prime_power(v)
            if pair is None:
                return None
            known[pair[0]] = pair[1]
            v = 1
        elif v < 2**63:
            if v > SMALL and passes_prime_tests(v):
                TO_CERTIFY.add(v)
                known[v] = 1
            else:
                known.update(exact_factors(v))
            v = 1
    if len(known) > b:
        return None
    return known, v


def position_bounds(u, b, bound, steps):
    """Upper bounds on successive positions of the sorted remaining components."""
    yield bound
    for chosen in range(1, steps+1):
        u *= bound
        bound = (b-chosen)*u-1
        yield bound


class Search:
    def __init__(self, case):
        self.case = case
        self.nodes = self.pivots = 0
        self.solutions = set()

    def record(self, parts):
        powers = [2**self.case.a, *parts]
        n = prod(powers)
        require(prod(q+1 for q in powers) == 2*n, "incorrect divisor sum")
        bases = []
        for q in powers:
            fs = exact_factors(q)
            require(len(fs) == 1, "solution component is not a prime power")
            bases.append(fs[0][0])
        require(len(set(bases)) == len(bases), "repeated solution base")
        self.solutions.add(n)

    def walk(self, u, v, after, used, used_product, parts, prior, floors):
        self.nodes += 1
        if u == v:
            self.record(parts)
            return
        b = twos(u)
        if u < v or not b or gcd(v, used_product) != 1:
            return
        constraints = obligations(v, prior, used, self.case, b)
        if constraints is None:
            return
        known, unresolved = constraints
        slots = b-len(known)
        missing = max(0, self.case.anonymous_count - sum(
            self.case.anonymous_source % p == 0 for p in used | known.keys()))
        if missing > slots:
            return
        delta = u-v
        lo = max(after+2, (v+delta-1)//delta) | 1
        hi = b*u//delta-1
        hi -= int(hi % 2 == 0)
        if hi < lo:
            return

        def possible(x):
            num = den = 1
            for p, e in known.items():
                q = lower_power(p, e, max(x, floors.get(p, 0)), slots+1, u, used_product)
                num *= q+1
                den *= q
            for i in range(slots):
                q = x+2*i
                if i >= slots-missing:
                    q = max(q, ANONYMOUS_FLOOR)
                if unresolved > 1 and i == slots-1:
                    q = max(q, integer_root(unresolved, slots))
                num *= q+1
                den *= q
            return v*num >= u*den

        if not possible(lo):
            return
        left, right = lo, hi
        while left < right:
            mid = left+2*((right-left+2)//4)
            if possible(mid):
                left = mid
            else:
                right = mid-2
        hi = left
        largest_required = max((max(p**e, floors.get(p, 0)) for p, e in known.items()),
                               default=0)
        if largest_required > hi and not any(
                h >= largest_required for h in position_bounds(u, b, hi, b-1)):
            return
        if b == 1:
            q, r = divmod(v, delta)
            if r or not lo <= q <= hi:
                return
            pair = possible_prime_power(q)
            if pair:
                p, e = pair
                if (p not in used and known.keys() <= {p} and e >= known.get(p, 0)
                        and q >= floors.get(p, 0)):
                    self.record((*parts, q))
            return

        threshold = 25_000 if slots == 2 else 3_000_000 if slots == 3 else 30_000_000
        pivot = bool(known) and slots >= 2 and hi-lo > threshold
        bound = hi
        if pivot:
            self.pivots += 1
            bound = max(position_bounds(u, b, hi, slots))
            require(bound.bit_length() < 3500, "forced-component interval too wide")

        def choices():
            for p, e in known.items():
                lower = max(lo, floors.get(p, 0))
                q = at_least(p, e, lower)
                while q <= bound:
                    if eligible(q, slots+1, u, used_product):
                        yield q, p
                    q *= p
            if pivot or not slots:
                return
            low = max(lo, ANONYMOUS_FLOOR) if missing == slots else lo
            if low > hi:
                return
            if slots == 1:
                candidates = one_free_choices(low, hi, known, used, u)
            else:
                require(hi-low <= 35_000_000, "free-component interval too wide")
                candidates = range(low, hi+1, 2)
            for q in candidates:
                if eligible(q, slots, u, used_product):
                    pair = possible_prime_power(q)
                    if pair and pair[0] not in used and pair[0] not in known:
                        yield q, pair[0]

        for q, p in choices():
            a, d = u*q, v*(q+1)
            g = gcd(a, d)
            a, d = a//g, d//g
            if a < d or (a != d and a % 2 == 1) or gcd(d, used_product*p) != 1:
                continue
            other = known.keys() - {p}
            limits = {r: value for r, value in floors.items() if r != p}
            if pivot:
                for r in other:
                    limits[r] = max(q+2, limits.get(r, 0))
            self.walk(a, d, lo-2 if pivot else q, used | {p}, used_product*p,
                      (*parts, q), other, limits)

    def run(self):
        floors = {FERMAT: FERMAT**self.case.minimum_exponent} if self.case.minimum_exponent else {}
        self.walk(2**(self.case.a+1), 2**self.case.a+1, 1, set(), 1, (), set(), floors)
        return self.solutions


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("checks", nargs="*", help="controls, 16, 23, tail, or k0 through k7")
    args = parser.parse_args()
    requested = args.checks or ["controls", "16", "23"]
    cases = []
    for name in requested:
        if name == "controls":
            cases.extend(Case(a, f"control a={a}") for a in [*range(1, 16), 17, 19, 21])
            fifth = next(fs for fs in KNOWN.values() if fs[2] == 18)
            cases.append(Case(18, "known bases a=18", required={p: 1 for p in fifth if p != 2}))
        elif name == "16":
            cases.extend(congruence_case(k) for k in range(8))
            cases.append(Case(16, "v65537>=256", 256))
        elif name == "23":
            cases.append(Case(23, "a=23"))
        elif name == "tail":
            cases.append(Case(16, "v65537>=256", 256))
        elif len(name) == 2 and name[0] == "k" and name[1] in "01234567":
            cases.append(congruence_case(int(name[1])))
        else:
            parser.error(f"unknown check {name!r}")
    start = monotonic()
    for case in cases:
        search = Search(case)
        result = search.run()
        expected = {n for n, fs in KNOWN.items() if fs[2] == case.a}
        require(result == expected, f"unexpected solutions in {case.name}: {sorted(result)}")
        print(f"{case.name:18} {search.nodes:>9,} states  {search.pivots:>5,} pivots  {sorted(result)}", flush=True)
    large = CERTIFIER.certify(TO_CERTIFY)
    print(f"Certified {large:,} primes above 100,000, including dependencies.")
    print(f"All requested checks passed in {monotonic()-start:.1f} s.")


if __name__ == "__main__":
    main()
