"""Check A397790 against the ten negative-k PDF tables of Bennett and Ghadermarzi.

Usage: python verify_A397790.py /path/to/pdf-directory [--hall b078933.txt]
Filenames are those on the authors' BeGa-data.html page or a397790-mordell-0.pdf
through a397790-mordell-9.pdf in order of increasing absolute k.
"""

import argparse
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path
import re
import zlib


# Published Table 2: number of negative-k curves with each number of signed points.
PUBLISHED = {
    0: 9165396, 1: 167, 2: 729968, 3: 23, 4: 67639, 5: 10, 6: 23531,
    7: 3, 8: 7318, 9: 6, 10: 2912, 11: 4, 12: 1351, 14: 655, 16: 340,
    18: 238, 20: 160, 22: 107, 24: 71, 26: 37, 28: 20, 30: 15, 32: 8,
    34: 8, 36: 2, 38: 1, 40: 1, 42: 1, 44: 2, 46: 2, 48: 1, 50: 2, 66: 1,
}
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


@lru_cache(maxsize=8192)
def prime(n):
    """Trial division for small n, then the twelve-base Sorenson–Webster bound."""
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    if n < 1_000_000:
        return all(n % d for d in range(39, isqrt(n) + 1, 2))
    if n >= 318665857834031151167461:
        raise ValueError(f"outside verified primality range: {n}")
    odd = n - 1
    while odd % 2 == 0:
        odd //= 2
    for base in SMALL_PRIMES:
        x = pow(base, odd, n)
        if x == 1 or x == n - 1:
            continue
        exponent = odd
        while exponent < (n - 1) // 2:
            x = x * x % n
            exponent *= 2
            if x == n - 1:
                break
        else:
            return False
    return True


def gap_at_midpoint(m):
    """Return half-width if m is an exact midpoint of consecutive primes, else zero."""
    if m < 3 or prime(m):
        return 0
    for d in range(1, m - 1):
        left, right = prime(m - d), prime(m + d)
        if left or right:
            return d if left and right else 0
    return 0


def pdf_text_blocks(path):
    # The supplied PDFs use unescaped ASCII numerals inside BT/ET text blocks.
    for stream in re.finditer(rb'\nstream\r?\n(.*?)\nendstream', path.read_bytes(), re.S):
        data = zlib.decompress(stream[1])
        for block in re.findall(rb'\bBT\b(.*?)\bET\b', data, re.S):
            yield re.findall(rb'\(([^()]*)\)', block)


def rows(path):
    k = None
    fragments = []
    for blocks in pdf_text_blocks(path):
        if blocks and re.fullmatch(rb'-\d+', blocks[0]):
            if k is not None:
                yield k, b''.join(fragments)
            k = -int(blocks[0])
            fragments = blocks[1:]
        else:
            fragments.extend(blocks)
    if k is not None:
        yield k, b''.join(fragments)


def points(k, row):
    # Require every character to parse, and count each sign exactly once.
    if not re.fullmatch(rb'\d+(?:\s*\[\d+,-?\d+\])+\s*', row):
        raise ValueError((k, row))
    coords = {(int(x), int(y)) for x, y in re.findall(rb'\[(\d+),(-?\d+)\]', row)}
    if len(coords) != int(row.split(b'[', 1)[0]):
        raise ValueError(f"wrong signed point count at {k}")
    for x, y in coords:
        if x**3 - y*y != k or (x, -y) not in coords:
            raise ValueError((k, x, y))
    return coords


def verify_tables(directory):
    counts = Counter()
    totals = Counter()
    last_k = 0
    closest = None  # (k, half-width, q, midpoint), minimizing k / half-width²
    for i in range(10):
        lo = '10^6' if i == 1 else f'{i}*10^6'
        hi = '10^7' if i == 9 else f'{i+1}*10^6'
        name = '0-10^6.pdf' if i == 0 else f'{lo}-{hi}.pdf'
        path = directory / name
        if not path.exists():
            path = directory / f'a397790-mordell-{i}.pdf'
        for k, row in rows(path):
            if not i*10**6 < k <= (i+1)*10**6 or k <= last_k:
                raise ValueError(f"curve outside file bounds or out of order: {k}")
            last_k = k
            coords = points(k, row)
            counts[len(coords)] += 1
            totals['signed points'] += len(coords)
            for q, m in coords:
                if m <= 0 or not prime(q):
                    continue
                totals['positive points with prime q'] += 1
                d = gap_at_midpoint(m)
                if d:
                    totals['prime-gap midpoints'] += 1
                    if closest is None or k * closest[1]**2 < closest[0] * d**2:
                        closest = (k, d, q, m)
                if d*d == k:
                    totals['square ties'] += 1
                if d*d > k:
                    print(f'witness: q={q}, a={m-d}, b={m+d}, k={k}', flush=True)
                    totals['witnesses'] += 1
        print(f'checked {path.name}', flush=True)
    counts[0] = 10**7 - sum(counts.values())
    if counts != PUBLISHED:
        raise ValueError(f"disagreement with published Table 2: {counts}")
    print(f"smallest midpoint ratio (k, half-width, q, m): {closest}")
    print(f"nonempty curves: {10**7 - counts[0]}; {dict(totals)}; "
          f"witnesses: {totals['witnesses']}; square ties: {totals['square ties']}")


def verify_cutoffs():
    # A prime on the far side of the largest root keeps both gap endpoints inside
    # the published survey even if its coverage is interpreted by upper endpoint.
    for limit, q_max, outside_prime in (
        (4 * 10**18, 2519842099789, 3999999999999999887),
        (10**20, 21544346900318, 99999999999999999989),
    ):
        if not (prime(outside_prime) and q_max**3 < outside_prime**2
                < limit**2 < (q_max + 1)**3):
            raise ValueError(f"invalid endpoint certificate at {limit}")
    print("Both prime-gap survey cutoffs verified with exact endpoint certificates")


def verify_hall(path):
    entries = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
               if line.strip() and not line.lstrip().startswith('#')]
    bases = [q for _, q in entries]
    if ([i for i, _ in entries] != list(range(1, 55)) or len(set(bases)) != 54
            or sum(q < 10**29 for q in bases) != 44):
        raise ValueError("expected the 54 indexed Hall examples")
    useful_sign = 0
    for _, q in entries:
        m = isqrt(q**3)
        k = q**3 - m*m
        if k*k >= q:
            if ((m+1)**2 - q**3)**2 >= q:
                raise ValueError(f"invalid Hall example {q}")
            continue
        # Every q of the required sign in this particular list has a small factor.
        if q < 4 or (q % 2 and all(q % d for d in range(3, min(8_000_000, isqrt(q)) + 1, 2))):
            raise ValueError(f"could not certify composite cube base {q}")
        useful_sign += 1
    print(f"Hall examples: {len(entries)}; positive k: {useful_sign}; all such bases composite")


def verify_oeis(prime_table, square_table):
    """Independent sieve and integer comparisons for the first 10,000 prime bases."""
    def read_table(path):
        entries = [line.split() for line in path.read_text().splitlines()
                   if line.strip() and not line.lstrip().startswith('#')]
        if [int(index) for index, _ in entries] != list(range(1, 10001)):
            raise ValueError(f"unexpected indices in {path}")
        return [int(value) for _, value in entries]

    nearest = read_table(prime_table)
    squares = read_table(square_table)
    # Bertrand's postulate provides a prime beyond the final square root.
    bound = 2 * (isqrt(104729**3) + 1)
    sieve = bytearray(b'\x01') * (bound + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1 + (bound - p*p) // p)
    bases = [q for q in range(2, 104730) if sieve[q]]
    if len(bases) != 10000:
        raise ValueError("unexpected sieve count")
    for q, expected_prime, expected_square in zip(bases, nearest, squares, strict=True):
        cube = q**3
        a = sieve.rfind(b'\x01', 2, isqrt(cube) + 1)
        b = sieve.find(b'\x01', isqrt(cube) + 1)
        closest_prime = a if 4*cube < (a+b)**2 else b
        closest_square = min((a*a, b*b), key=lambda s: abs(s - cube))
        if (a < 2 or b < 2 or 2*cube == a*a + b*b or closest_square != closest_prime**2
                or (closest_prime, closest_square) != (expected_prime, expected_square)):
            raise ValueError((q, a, b, expected_prime, expected_square))
    print("Both OEIS tables reproduced for all 10,000 prime bases through 104729")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--hall', type=Path)
    parser.add_argument('--oeis', type=Path, nargs=2, metavar=('B397789', 'B397790'))
    args = parser.parse_args()
    if args.hall:
        verify_hall(args.hall)
    if args.oeis:
        verify_oeis(*args.oeis)
    verify_cutoffs()
    verify_tables(args.directory)
