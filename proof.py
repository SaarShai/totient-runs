"""Check all centers through X, including X. Python 3.9+, no packages."""
from math import prod, gcd
from bisect import bisect_left
from sys import argv

expected = [1255062759604928928164666]
if "--extended" in argv:
    expected.append(2864557685187205403642674)
X = expected[-1]
P = []
for n in range(3, 10000, 2):
    if all(n % p for p in P):
        P.append(n)
assert 4 * prod(p-1 for p in P[:20]) > prod(P[:20])
assert prod(P[:19]) > X

def possible(k, a, b, j, limit):
    # Can the score a/b reach 1/k by using primes starting at P[j]?
    while k*a > b:
        p = P[j]
        j += 1
        a *= p-1
        b *= p
        if b > limit:
            return False
    return True

def qualifies(n):
    a = b = 1
    for j, p in enumerate(P):
        if n % p == 0:
            a *= p-1
            b *= p
            if 2*a <= b:
                return True
        if j % 16 == 15 and not possible(2, a, b, j+1, n):
            return False
    return None

def sums(values):
    s = [0]
    for v in values:
        s += [u+v for u in s]
    return s

def candidates(Q, M):
    e = [(M//p) * pow(M//p, -1, p) for p in Q]
    right = sorted(v % M for v in sums(e[9:]))
    right += [v+M for v in right] + [2*M]
    for u in sums(e[:9]):
        z = M + ((M+1)//2 - u) % M
        j = bisect_left(right, z-X//2)
        while right[j] < z:
            yield 2*(z-right[j])
            j += 1

leaves = roots = passed = canonical = 0
hits = []
def visit(Q, a, b, i):
    global leaves, roots, passed, canonical
    j = i
    while possible(4, a, b, j, X*X-1):
        if len(Q) < 19:
            p = P[j]
            visit(Q+[p], a*(p-1), b*p, j+1)
        j += 1
    if len(Q) == 19:
        leaves += 1
        next_primes = prod(P[i:j])
        skipped = prod(P[:i]) // b
        for m in candidates(Q, b):
            roots += 1
            t = m*m-1
            if gcd(t, next_primes) == 1:
                continue
            passed += 1
            if gcd(t, skipped) != 1:
                continue
            canonical += 1
            left = qualifies(m-1)
            if left is False:
                continue
            right = qualifies(m+1)
            if right is False:
                continue
            if left is None or right is None:
                raise ArithmeticError(("undecided pair", m))
            hits.append(m)

visit([], 1, 1, 0)
print(leaves, roots, passed, canonical, sorted(hits))
assert sorted(hits) == expected
