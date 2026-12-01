"""Check the bounded unitary-perfect-number classification for Erdős problem 1052.

Write N = 2**a times the product of its full odd prime powers p**e. Assume
1 <= a <= 128. Whenever e >= 2, assume p <= 100000 and either e <= 4 or
p**e < 2**64. There is no restriction on the number or size of simple odd
prime components. The only solutions in this family are the five in KNOWN.

Run: python3 UnitaryPerfectPowerBox.py
This needs Python 3.10+, GNU factor on PATH, and the adjacent certificate.
Every factor is certified and every search exclusion uses integer arithmetic.
"""
import argparse
from collections import Counter, defaultdict
import json
import lzma
from math import gcd, isqrt, prod
from pathlib import Path
import shutil
import subprocess

MAX_A = 128
MAX_BASE = 100_000
LIMIT = 2**64
CERTIFICATE = Path(__file__).with_name("UnitaryPerfectPowerBox.cert.xz")
KNOWN = {
    6: {2: 1, 3: 1},
    60: {2: 2, 3: 1, 5: 1},
    90: {2: 1, 3: 2, 5: 1},
    87360: {2: 6, 3: 1, 5: 1, 7: 1, 13: 1},
    146361946186458562560000: {
        2: 18, 3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1,
        37: 1, 79: 1, 109: 1, 157: 1, 313: 1,
    },
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return {p for p, prime in enumerate(flags) if prime}


class Factors:
    """The factor tool supplies candidate divisors. Independently prove each one prime."""
    def __init__(self):
        self.small = sieve(MAX_BASE)
        self.factors = {}
        self.tool = shutil.which("gfactor") or shutil.which("factor")
        require(self.tool, "GNU factor is required")

    def fill(self, values):
        needed = sorted(set(values) - self.factors.keys())
        if not needed:
            return
        output = subprocess.run([self.tool], input="".join(f"{n}\n" for n in needed),
                                text=True, capture_output=True, check=True).stdout
        for line in output.splitlines():
            left, right = line.split(":")
            n = int(left)
            factors = list(map(int, right.split()))
            require(n >= 2 and all(p >= 2 for p in factors) and prod(factors) == n,
                    f"incorrect factorization of {n}")
            self.factors[n] = dict(Counter(factors))
        require(all(n in self.factors for n in needed), "incomplete factor output")

    def certify(self, primes):
        # For every prime divisor l of p, the tests at q force the full
        # q-part of p-1 to divide l-1, by the order of the witness modulo l.
        # All q are certified earlier, so p-1 divides l-1 and l=p.
        todo, large = set(primes), set()
        while todo:
            small = {p for p in todo if p <= MAX_BASE}
            require(small <= self.small, "composite factor in the sieve range")
            layer = todo - small - large
            if not layer:
                break
            self.fill(p-1 for p in layer)
            large.update(layer)
            todo = {q for p in layer for q in self.factors[p-1]}
        for p in sorted(large):
            for q in self.factors[p-1]:
                witness = any(pow(b, p-1, p) == 1 and gcd(pow(b, (p-1)//q, p)-1, p) == 1
                              for b in range(2, min(p, 4097)))
                require(witness, f"no Lucas witness found for {p} at {q}")
        return len(large)


def candidates(factors):
    # A missing simple prime divides a selected component plus one. If that
    # component is simple and odd, its prime is strictly larger than the
    # divisor. The largest missing simple prime therefore cannot exist.
    powers = {(2, a): 2**a for a in range(1, MAX_A + 1)}
    for p in sorted(factors.small - {2}):
        e, value = 2, p*p
        while e <= 4 or value < LIMIT:
            powers[p, e] = value
            e += 1
            value *= p
    factors.fill(v+1 for v in powers.values())
    seen = set()
    todo = {q for v in powers.values() for q in factors.factors[v+1] if q != 2}
    while todo:
        seen.update(todo)
        for p in todo:
            powers[p, 1] = p
        factors.fill(p+1 for p in todo)
        todo = {q for p in todo for q in factors.factors[p+1] if q != 2} - seen
    return {(p, e): factors.factors[v+1] for (p, e), v in powers.items()}


def prune(options):
    # In a solution each base supplies at most its largest available
    # valuation. No selected component can demand more than the combined
    # supply or supply more than the maximum demand in any single row.
    while True:
        incoming = defaultdict(dict)
        max_exp = defaultdict(int)
        for (p, e), factors in options.items():
            max_exp[p] = max(max_exp[p], e)
            for q, v in factors.items():
                row = incoming[q]
                row[p] = max(row.get(p, 0), v)
        supply = {q: sum(row.values()) for q, row in incoming.items()}
        kept = {(p, e): fs for (p, e), fs in options.items()
                if e + (p == 2) <= supply.get(p, 0)
                and all(v <= max_exp.get(q, 0) + (q == 2) for q, v in fs.items())}
        if len(kept) == len(options):
            return dict(sorted(kept.items()))
        options = kept


def exponents(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Model:
    """Exact valuation equalities for the product of (component+1) = 2*N."""
    def __init__(self, options):
        self.options = list(options)
        self.primes = sorted({p for p,e in options} | {q for fs in options.values() for q in fs})
        self.index = {p: i for i, p in enumerate(self.primes)}
        self.two = self.index[2]
        self.domains = [int(p != 2) for p in self.primes]
        self.rows = [{} for p in self.primes]
        self.by_exponent = [{} for p in self.primes]
        self.affected = [{i} for i in range(len(self.primes))]
        suppliers = [defaultdict(lambda: defaultdict(int)) for p in self.primes]
        column = {}
        for k, ((p, e), fs) in enumerate(options.items()):
            i = self.index[p]
            column[p, e] = k
            self.rows[i][k] = -e
            self.by_exponent[i][e] = k
            self.domains[i] |= 1 << e
            for q, v in fs.items():
                j = self.index[q]
                self.rows[j][k] = v
                suppliers[j][i][v] |= 1 << e
                self.affected[i].add(j)
        self.suppliers = [
            [(i, tuple(buckets.items()), ~sum(buckets.values())) for i, buckets in row.items()]
            for row in suppliers
        ]
        self.known_columns = []
        for n, items in KNOWN.items():
            parts = [p**e for p, e in items.items()]
            require(prod(parts) == n and prod(v+1 for v in parts) == 2*n,
                    f"invalid known example {n}")
            self.known_columns.append([column[item] for item in items.items()])

    def reduce_row(self, row, domains, pending):
        fixed = 0
        active = []
        for i, buckets, zero in self.suppliers[row]:
            d = domains[i]
            if not d & ~zero:
                continue
            values = [(v, d & bits) for v, bits in buckets if d & bits]
            if d & zero:
                values.append((0, d & zero))
            if len(values) == 1:
                fixed += values[0][0]
            else:
                active.append((i, values))
        extra = int(row == self.two)
        target = (domains[row] << extra) >> fixed
        if not target:
            return False
        cap = (1 << target.bit_length()) - 1
        # Bit k of a prefix records that its suppliers can contribute k.
        prefix = [1]
        for _, values in active:
            reachable = 0
            for v, _ in values:
                reachable |= prefix[-1] << v
            prefix.append(reachable & cap)
        if not prefix[-1] & target:
            return False
        allowed = domains[row] & ((prefix[-1] << fixed) >> extra)
        if allowed != domains[row]:
            domains[row] = allowed
            pending.update(self.affected[row])
        # Work backwards to retain only values participating in a full sum.
        backward = target
        for pos in range(len(active)-1, -1, -1):
            i, values = active[pos]
            supported = previous = 0
            for v, bits in values:
                before = backward >> v
                if prefix[pos] & before:
                    supported |= bits
                    previous |= before
            if domains[i] != supported:
                domains[i] = supported
                pending.update(self.affected[i])
            backward = previous
        return True

    def propagate(self, domains, changed):
        pending = set(changed)
        while pending:
            if not self.reduce_row(pending.pop(), domains, pending):
                return False
        return True

    def contradicts(self, domains, prices, blocks):
        # A price times a valuation equality is exact. A new solution can
        # select at most m-1 of the m components of a known example: any
        # additional component would strictly increase its divisor-sum ratio.
        coeff = [0] * len(self.options)
        lower = 0
        for row, w in prices:
            require(type(row) is int and 0 <= row < len(self.rows) and type(w) is int,
                    "invalid valuation multiplier")
            for k, weight in self.rows[row].items():
                coeff[k] += w * weight
            if row == self.two:
                lower += w
        require(len(blocks) == len(self.known_columns), "missing example multipliers")
        for w, group in zip(blocks, self.known_columns):
            require(type(w) is int, "nonintegral example multiplier")
            lower += min(w, 0) * (len(group)-1)
            for k in group:
                coeff[k] += w
        # At most one exponent can be selected in each prime's domain.
        # This upper bound treats distinct primes independently, so a strict
        # gap proves that no assignment in this branch is possible.
        upper = 0
        for d, keys in zip(domains, self.by_exponent):
            upper += max(coeff[keys[e]] if e else 0 for e in exponents(d))
        return upper < lower


def build_model():
    factors = Factors()
    initial = candidates(factors)
    primes = {p for p,e in initial} | {q for fs in initial.values() for q in fs}
    large = factors.certify(primes)
    pruned = prune(initial)
    print(f"{len(initial):,} component options, {len(pruned):,} after valuation bounds. "
          f"Certified {large:,} primes above {MAX_BASE:,}.", flush=True)
    return Model(pruned)


def verify_node(model, domains, changed, node, counts):
    viable = model.propagate(domains, changed)
    if not viable:
        require(node == [0], "expected a valuation contradiction")
        counts[0] += 1
        return
    kind = node[0]
    if kind == 1:
        require(len(node) == 3 and model.contradicts(domains, node[1], node[2]),
                "integer bounds did not exclude this leaf")
        counts[1] += 1
        return
    require(kind == 2 and len(node) == 5, "missing proof of a live branch")
    _, i, mask, left, right = node
    require(type(i) is int and 0 <= i < len(domains) and type(mask) is int and mask > 0
            and mask != domains[i] and mask & domains[i] == mask, "invalid domain split")
    counts[2] += 1
    for choice, subproof in ((mask,left), (domains[i] ^ mask,right)):
        child = domains.copy()
        child[i] = choice
        verify_node(model, child, model.affected[i], subproof, counts)


def verify(model, records):
    root = model.domains.copy()
    require(model.propagate(root, range(len(root))), "inconsistent initial domains")
    counts = Counter()
    records = iter(records)
    for a in range(1, MAX_A + 1):
        record = next(records, None)
        require(isinstance(record, list) and len(record) == 2 and record[0] == a,
                f"missing certificate for binary exponent {a}")
        if root[model.two] & (1 << a):
            domains = root.copy()
            domains[model.two] = 1 << a
            verify_node(model, domains, model.affected[model.two], record[1], counts)
    require(next(records, None) is None, "unexpected certificate records")
    print(f"Verified all {MAX_A} binary exponents with {counts[1]:,} integer inequalities, "
          f"{counts[0]:,} valuation contradictions and {counts[2]:,} exhaustive splits.")
    print("Only solutions:", ", ".join(str(n) for n in KNOWN))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path, default=CERTIFICATE)
    args = parser.parse_args()
    with lzma.open(args.certificate, "rt", encoding="utf-8") as stream:
        verify(build_model(), (json.loads(line) for line in stream))

