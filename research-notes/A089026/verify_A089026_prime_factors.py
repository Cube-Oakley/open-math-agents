"""Certify prime factors for all input sizes in the Eldar–Ordowski conjecture.

The argument and the meaning of an unresolved branch are in A089026-reduction.md.
"""

import argparse
from math import isqrt


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p) // p + 1)
    return (p for p in range(2, limit + 1) if sieve[p])


def check_prime(p):
    """Return first-digit exceptions, cube witnesses, and unexamined deeper nodes."""
    if p <= 3:
        return [], [], []
    modulus = p**2
    inverses = [0, 1] + [0] * (p - 2)
    total = 0
    roots = []
    for digit in range(1, p):
        if digit > 1:
            # modulus = quotient * digit + remainder, with 0 < remainder < digit.
            inverses[digit] = -(modulus // digit) * inverses[modulus % digit] % modulus
        total = (total + inverses[digit]**2) % modulus
        if total == 0:
            roots.append(digit)

    witnesses = []
    unresolved = []
    for root in roots:
        high_modulus = modulus**2
        root_sum = sum(pow(i, -2, high_modulus) for i in range(1, root + 1)) % high_modulus
        assert root_sum % modulus == 0
        if root_sum % p**3 == 0:
            witnesses.append(root)
        # Every full block of units has the same sum modulo p^2.
        child_sum = (root_sum // modulus + root * total) % modulus
        for digit in range(p):
            if digit:
                child_sum = (child_sum + pow(p*root + digit, -2, modulus)) % modulus
            if child_sum == 0:
                unresolved.append(p*root + digit)
    return roots, witnesses, unresolved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("limit", type=int, nargs="?", help="test all primes up to this bound (default 50000)")
    group.add_argument("--prime", type=int, help="test only this prime")
    args = parser.parse_args()
    if args.prime is not None:
        if args.prime < 2 or any(args.prime % d == 0 for d in range(2, isqrt(args.prime) + 1)):
            parser.error("--prime requires a prime")
        primes = (args.prime,)
    else:
        limit = 50_000 if args.limit is None else args.limit
        if limit < 2:
            parser.error("the prime bound must be at least 2")
        primes = primes_through(limit)
    certified = witnesses = pending = 0
    for p in primes:
        roots, cubes, deeper = check_prime(p)
        if roots:
            print(f"p={p}: first digits divisible at order two: {roots}", flush=True)
        for r in cubes:
            print(f"Counterexample n={p*(r+1)} from p={p}, index={r}")
        for r in deeper:
            print(f"Unresolved branch p={p}, index={r}")
        witnesses += len(cubes)
        pending += len(deeper)
        certified += not (cubes or deeper)
    print(f"Primes certified: {certified}; cube witnesses: {witnesses}; unresolved branches: {pending}")
    return bool(witnesses or pending)


if __name__ == "__main__":
    raise SystemExit(main())
