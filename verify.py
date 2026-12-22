#!/usr/bin/env python3
"""Finite proofs and reconstruction tests for Hamilton decompositions.

Run this file directly.  All data are embedded.  All checks are explicit
and remain active under Python optimization.  A failed condition
raises an exception before the final success message.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd


def require(condition, message="certificate or reconstruction check failed"):
    """Check an invariant. The traceback locates the failed expression."""
    if not condition:
        raise AssertionError(message)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def edge(a, b):
    return (a, b) if a < b else (b, a)


def short(n, a):
    return min(a % n, (-a) % n)


def marks(n, M):
    return tuple(sorted(short(n, d) for d in M))


def graph(n, M):
    need(n >= 3 and n % 2 == 1, "group must have odd order at least three")
    need(bool(M), "empty list cannot be a generating input here")
    need(all(0 < d < n for d in M), "step is zero or outside its representative range")
    need(len(set(marks(n, M))) == len(M), "two marks have the same inverse pair")
    a = n
    for d in M:
        a = gcd(a, d)
    need(a == 1, "proper cyclic subgroup contains all jumps")


def edges(w):
    return {edge(x, w[i-1]) for i, x in enumerate(w)}


def tour(n, C):
    """Read an undirected cycle from 0 towards its smaller neighbour."""
    need(len(C) == n, "factor has the wrong edge count")
    A = [-1]*n
    B = [-1]*n
    for x, y in C:
        need(0 <= x < y < n, "edge is a loop, reversed or out of range")
        if A[x] == -1:
            A[x] = y
        else:
            B[x] = y
        if A[y] == -1:
            A[y] = x
        else:
            B[y] = x
    need(-1 not in B, "factor has a vertex of degree other than two")
    # The first step fixes all indexed triples, independently of edge order.
    x, t = min(A[0], B[0]), 0
    w = [0]
    while x:
        w.append(x)
        x, t = (B[x] if A[x] == t else A[x]), x
    need(len(w) == n, "factor closes a proper circuit")
    return tuple(w)


def check(n, M, words):
    """Each positive tail of a canonical unsigned step has a single bit."""
    graph(n, M)
    used = {d: bytearray(n) for d in marks(n, M)}
    count = 0
    for w in words:
        count += 1
        need(len(w) == n and len(set(w)) == n and min(w) == 0 and max(w) == n-1,
             "tour fails the permutation test")
        tour(n, edges(w))
        a = w[-1]
        for b in w:
            d = (b-a) % n
            if d > n//2:
                d, x = n-d, b
            else:
                x = a
            if d not in used:
                raise ValueError("step %d does not occur in the Cayley input" % d)
            if used[d][x]:
                raise ValueError("tail %d of jump %d occurs twice" % (x, d))
            used[d][x] = 1
            a = b
    need(count == len(M), "Hamilton decomposition has incorrect valency")
    need(all(0 not in v for v in used.values()), "Cayley inventory has an unused positive tail")
    return count


def physical(n, inventory, W):
    actual = Counter()
    for w in W:
        need(len(w) == n and len(set(w)) == n, "bundle traversal misses a vertex")
        F = edges(w)
        tour(n, F)
        actual.update(F)
    need(actual == Counter(inventory), "labelled matching inventory differs after lifting")


def rainbow(n, W):
    c = [set() for _ in range(n)]
    half = pow(2, -1, n)
    for j, w in enumerate(W):
        for x, y in edges(w):
            c[(x+y)*half % n].add(j)
    return {x for x in range(n) if len(c[x]) == len(W)}


def center(h, x, d):
    b = d*pow(2, -1, h)
    return edge((x-b) % h, (x+b) % h)


def natural(h, M):
    return [tuple(i*d % h for i in range(h)) for d in M]


def stack(m, h, u):
    need(m >= 2 and (m != 2 or u != 0), "wire inventory requires a simple cycle or distinct seam")
    need(h >= 3, "short fibre")
    need(0 <= u < h, "closing translation is not reduced")
    return {edge(i+m*x, (i+1) % m + m*((x+(u if i == m-1 else 0)) % h))
            for i in range(m) for x in range(h)}


def lift(rows, L, u=1, path=False):
    """Exchange a matching per open interface, respecting actual row colours."""
    m = len(rows)
    h = len(rows[0][0])
    s = len(rows[0])
    need(len(L) == m-1, "incorrect number of open interfaces")
    ext = stack(m, h, u)
    assignment = []
    owners = []
    for i, W in enumerate(rows):
        need(len(W) == s, "row decompositions disagree in size")
        touched = set(L[i-1] if i else ()) | set(L[i] if i < m-1 else ())
        D = {e: j for j, w in enumerate(W) for e in edges(w) & touched}
        if i == 0 or path:
            pi = list(range(s))
        else:
            pi = [-1]*s
            for e in L[i-1]:
                need(e in D and e in old, "transfer edge absent in a row")
                pi[D[e]] = old[e]
            need(sorted(pi) == list(range(s)), "transfer fails to meet every colour exactly once")
        assignment.append(pi)
        old = {e: pi[j] for e, j in D.items()}
        owners.append(old)
    del D, old
    cuts = [[] for _ in range(s)]
    for i, A in enumerate(L):
        need(i == 0 or set(A).isdisjoint(L[i-1]), "successive switches spend a shared row edge twice")
        need(len({x for e in A for x in e}) == 2*len(A), "paired matching cuts share a tail")
        left, right = owners[i], owners[i+1]
        for e in A:
            need(e in left and e in right and left[e] == right[e], "horizontal colour mismatch")
            a, b = (i+m*x for x in e)
            cuts[left[e]].append((a, b))
            ext.remove((a, a+1))
            ext.remove((b, b+1))
            ext.update([(a, b), (a+1, b+1)])
    del left, right
    out = [tour(m*h, ext)]
    inverse = [[pi.index(j) for j in range(s)] for pi in assignment]
    for j in range(s):
        E = {(i+m*a, i+m*b) for i in range(m) for a, b in edges(rows[i][inverse[i][j]])}
        for a, b in cuts[j]:
            need((a, b) in E and (a+1, b+1) in E, "reused horizontal edge")
            E.remove((a, b))
            E.remove((a+1, b+1))
            E.update([(a, a+1), (b, b+1)])
        out.append(tour(m*h, E))
    return out


# Short-stack certificates use the exact indexing of catalogue().
SHORT = {
(9, 3, (1,)) : [([2, 0, 1, 0, 2, 1, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0])] ,
(5, 5, (1,)) : [([2, 1, 3, 2], [0, 0, 0, 0, 0]), ([3, 2, 0, 1], [0, 0, 0, 0, 0])] ,
(5, 5, (2,)) : [([1, 3, 2, 4], [0, 0, 0, 0, 0])] ,
(7, 7, (1,)) : [([4, 5, 0, 6, 1, 5], [0, 0, 0, 0, 0, 0, 0])] ,
(7, 7, (2,)) : [([4, 5, 0, 6, 1, 5], [0, 0, 0, 0, 0, 0, 0])] ,
(7, 7, (3,)) : [([1, 0, 3, 6, 4, 3], [0, 0, 0, 0, 0, 0, 0])] ,
(7, 7, (1, 2)) : [([8, 20, 33, 17, 8, 31], [3, 4, 5, 5, 7, 1, 6]), ([8, 48, 21, 11, 20, 46], [3, 1, 7, 1, 5, 5, 5]), ([27, 43, 19, 27, 6, 11], [7, 5, 4, 0, 0, 0, 5]), ([36, 7, 48, 30, 23, 45], [2, 7, 7, 1, 7, 3, 3]), ([27, 47, 42, 20, 43, 14], [7, 5, 2, 4, 4, 1, 6]), ([48, 29, 2, 17, 29, 24], [7, 1, 1, 5, 4, 0, 1]), ([4, 15, 42, 21, 26, 24], [0, 2, 2, 2, 2, 0, 6]), ([10, 2, 45, 30, 36, 41], [4, 1, 1, 1, 3, 6, 4]), ([46, 32, 28, 33, 9, 19], [5, 3, 2, 6, 5, 2, 1]), ([26, 3, 28, 22, 4, 30], [4, 2, 6, 0, 0, 1, 7]), ([46, 39, 23, 33, 22, 0], [7, 3, 6, 6, 5, 3, 3]), ([42, 18, 24, 37, 28, 11], [2, 2, 0, 1, 2, 0, 0]), ([46, 32, 26, 12, 43, 37], [3, 3, 0, 5, 3, 1, 7]), ([10, 24, 11, 41, 1, 32], [4, 1, 1, 5, 6, 5, 0]), ([31, 24, 10, 31, 45, 23], [6, 0, 1, 1, 1, 3, 0]), ([40, 23, 14, 3, 39, 24], [6, 6, 6, 6, 6, 6, 0]), ([39, 11, 41, 17, 10, 4], [6, 6, 1, 4, 4, 1, 0])] ,
(7, 7, (1, 3)) : [([37, 21, 12, 6, 26, 9], [5, 6, 3, 0, 1, 2, 4]), ([36, 3, 7, 0, 41, 12], [3, 2, 7, 6, 3, 3, 0]), ([48, 10, 48, 25, 47, 0], [3, 3, 3, 5, 3, 3, 2]), ([26, 30, 12, 2, 31, 5], [0, 0, 5, 6, 4, 0, 4]), ([36, 12, 28, 17, 43, 2], [2, 3, 0, 1, 1, 4, 4]), ([42, 7, 18, 11, 46, 10], [4, 4, 4, 0, 1, 7, 7]), ([23, 4, 31, 6, 32, 22], [4, 3, 3, 0, 2, 7, 3]), ([42, 29, 23, 10, 40, 25], [1, 4, 4, 3, 4, 1, 5]), ([36, 12, 29, 45, 43, 25], [4, 6, 0, 1, 1, 1, 4]), ([41, 7, 45, 22, 17, 4], [6, 7, 7, 5, 7, 0, 7]), ([11, 17, 24, 27, 4, 26], [1, 0, 5, 0, 0, 1, 2]), ([27, 19, 28, 33, 1, 11], [0, 6, 6, 6, 5, 1, 0])] ,
(7, 7, (2, 3)) : [([4, 22, 41, 3, 8, 48], [5, 1, 0, 4, 4, 2, 7]), ([44, 48, 30, 3, 7, 38], [5, 3, 4, 7, 7, 7, 4]), ([11, 25, 34, 26, 4, 24], [3, 7, 1, 2, 3, 5, 4]), ([26, 13, 36, 14, 48, 3], [2, 3, 5, 2, 7, 7, 3]), ([15, 42, 16, 42, 1, 40], [3, 3, 3, 0, 3, 3, 7]), ([10, 30, 38, 2, 11, 15], [7, 7, 6, 6, 6, 3, 3]), ([27, 17, 2, 22, 27, 7], [5, 6, 6, 0, 7, 7, 7]), ([32, 30, 37, 19, 7, 19], [0, 1, 6, 3, 0, 0, 6]), ([22, 7, 2, 41, 34, 19], [2, 0, 0, 0, 0, 6, 6]), ([9, 42, 29, 23, 7, 40], [5, 0, 6, 1, 0, 7, 7]), ([25, 13, 42, 46, 26, 46], [1, 3, 5, 3, 2, 3, 4]), ([8, 1, 37, 43, 29, 16], [4, 4, 3, 6, 4, 1, 1]), ([31, 33, 12, 30, 25, 39], [0, 1, 1, 6, 1, 7, 6]), ([32, 22, 9, 4, 28, 39], [4, 0, 0, 5, 3, 5, 7])] ,
(3, 9, (1,)) : [([3, 4], [0, 0, 0])] ,
(3, 9, (2,)) : [([1, 3], [0, 0, 0])] ,
(3, 9, (4,)) : [([6, 1], [0, 0, 0])] ,
(3, 9, (1, 2)) : [([20, 73], [0, 8, 4]), ([8, 48], [9, 2, 1]), ([43, 24], [3, 3, 8]), ([36, 97], [0, 2, 2]), ([67, 90], [5, 4, 4])] ,
(3, 9, (1, 3)) : [([20, 73], [2, 2, 4]), ([37, 52], [11, 11, 11]), ([62, 89], [16, 16, 3]), ([39, 12], [2, 0, 16]), ([93, 62], [16, 0, 7]), ([39, 93], [0, 0, 16]), ([35, 3], [1, 1, 15])] ,
(3, 9, (1, 4)) : [([72, 34], [3, 3, 3]), ([88, 62], [7, 7, 9]), ([22, 80], [4, 8, 6]), ([48, 31], [2, 2, 0]), ([23, 4], [5, 4, 9]), ([62, 47], [0, 0, 6]), ([94, 15], [5, 9, 2])] ,
(3, 9, (2, 3)) : [([20, 73], [2, 2, 6]), ([62, 89], [16, 9, 7]), ([93, 32], [17, 8, 2]), ([17, 96], [0, 2, 2]), ([75, 21], [8, 5, 13]), ([4, 81], [5, 5, 0]), ([77, 83], [16, 8, 5]), ([95, 25], [16, 9, 8]), ([9, 48], [13, 12, 13]), ([49, 35], [15, 16, 1]), ([82, 41], [12, 0, 0])] ,
(3, 9, (2, 4)) : [([28, 34], [0, 5, 5]), ([34, 16], [5, 5, 5]), ([65, 72], [8, 3, 8]), ([34, 6], [5, 2, 1]), ([43, 24], [1, 7, 7])] ,
(3, 9, (3, 4)) : [([71, 35], [5, 9, 1]), ([57, 4], [11, 11, 0]), ([70, 74], [13, 5, 11]), ([89, 54], [9, 9, 2]), ([23, 46], [13, 9, 9]), ([0, 34], [15, 2, 16])] ,
(9, 9, (1,)) : [([3, 4, 5, 4, 2, 1, 3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0])] ,
(9, 9, (2,)) : [([3, 1, 3, 1, 4, 3, 0, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0])] ,
(9, 9, (4,)) : [([2, 4, 6, 5, 8, 1, 6, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0])] ,
(9, 9, (1, 2)) : [([75, 21, 42, 23, 4, 70, 62, 47], [9, 2, 2, 2, 8, 8, 0, 0, 8]), ([94, 15, 0, 44, 39, 17, 36, 80], [4, 9, 7, 7, 0, 8, 0, 3, 3]), ([30, 95, 53, 9, 48, 78, 24, 55], [4, 3, 3, 9, 6, 8, 8, 8, 8]), ([87, 28, 35, 51, 95, 16, 64, 16], [5, 6, 9, 6, 3, 1, 1, 1, 6])] ,
(9, 9, (1, 3)) : [([37, 52, 88, 62, 89, 22, 75, 90], [11, 11, 12, 7, 16, 5, 11, 11, 7]), ([30, 6, 53, 30, 68, 17, 22, 40], [8, 8, 16, 1, 1, 10, 0, 6, 9]), ([56, 79, 19, 38, 73, 31, 82, 92], [12, 13, 13, 11, 15, 12, 6, 16, 17]), ([85, 90, 71, 27, 94, 41, 8, 57], [14, 7, 1, 14, 1, 16, 16, 15, 1]), ([52, 73, 94, 48, 84, 51, 78, 87], [7, 5, 4, 9, 7, 13, 2, 17, 9]), ([94, 42, 3, 86, 62, 55, 2, 31], [9, 1, 1, 7, 16, 2, 2, 6, 12]), ([27, 90, 91, 51, 45, 72, 94, 84], [1, 1, 2, 2, 2, 11, 3, 3, 15]), ([9, 92, 44, 58, 29, 3, 56, 80], [17, 12, 9, 10, 4, 7, 6, 3, 10]), ([41, 70, 86, 80, 77, 83, 35, 87], [5, 5, 10, 7, 14, 13, 1, 7, 15]), ([14, 83, 80, 12, 68, 32, 22, 83], [9, 6, 1, 8, 13, 13, 6, 5, 1]), ([1, 46, 11, 6, 17, 71, 82, 49], [8, 13, 5, 5, 9, 2, 14, 7, 17]), ([70, 40, 50, 81, 69, 13, 72, 28], [3, 0, 10, 8, 10, 10, 3, 7, 7]), ([39, 52, 21, 27, 77, 29, 69, 3], [0, 0, 5, 16, 13, 16, 3, 14, 6]), ([51, 86, 56, 28, 1, 47, 33, 54], [3, 2, 2, 2, 3, 7, 1, 0, 9])] ,
(9, 9, (1, 4)) : [([54, 30, 15, 7, 73, 14, 30, 77], [4, 0, 2, 6, 3, 6, 6, 8, 8]), ([1, 67, 2, 91, 98, 36, 21, 4], [2, 7, 7, 1, 9, 9, 7, 7, 7]), ([48, 57, 65, 8, 24, 64, 56, 79], [6, 0, 6, 6, 9, 9, 3, 4, 6]), ([78, 5, 35, 51, 45, 64, 13, 97], [8, 8, 2, 1, 9, 3, 9, 9, 9]), ([41, 5, 86, 58, 12, 73, 67, 74], [1, 8, 5, 3, 1, 8, 4, 4, 8]), ([80, 86, 65, 52, 91, 65, 57, 94], [6, 6, 6, 0, 9, 9, 6, 5, 5])] ,
(9, 9, (2, 3)) : [([24, 80, 54, 46, 3, 97, 2, 83], [9, 9, 7, 8, 4, 3, 5, 0, 8]), ([17, 96, 11, 75, 42, 24, 12, 53], [0, 2, 12, 4, 7, 2, 11, 15, 8]), ([83, 24, 3, 44, 39, 17, 80, 43], [5, 4, 11, 14, 1, 6, 10, 7, 7]), ([70, 55, 94, 59, 54, 9, 44, 30], [16, 13, 1, 9, 5, 7, 12, 15, 0]), ([61, 92, 79, 46, 66, 8, 82, 75], [8, 11, 9, 9, 12, 15, 0, 14, 0]), ([11, 87, 77, 44, 34, 30, 48, 70], [8, 14, 13, 14, 7, 14, 5, 16, 1]), ([77, 0, 68, 59, 39, 63, 48, 42], [7, 13, 13, 5, 16, 1, 13, 6, 5]), ([55, 2, 27, 70, 35, 63, 67, 92], [7, 7, 11, 16, 11, 1, 13, 6, 6]), ([77, 25, 87, 51, 92, 44, 80, 29], [16, 7, 12, 8, 8, 7, 6, 14, 12]), ([23, 39, 48, 89, 45, 63, 70, 9], [4, 6, 3, 16, 3, 13, 13, 13, 12]), ([67, 91, 2, 67, 18, 37, 48, 72], [6, 2, 7, 4, 4, 1, 13, 16, 10]), ([87, 49, 97, 75, 29, 36, 54, 35], [3, 1, 4, 4, 16, 16, 5, 14, 11]), ([7, 29, 70, 76, 24, 83, 50, 11], [3, 2, 14, 14, 4, 5, 16, 16, 1]), ([9, 81, 46, 29, 54, 42, 36, 48], [7, 13, 3, 12, 0, 5, 7, 16, 3]), ([67, 21, 62, 96, 79, 8, 25, 86], [13, 13, 17, 15, 5, 1, 0, 6, 8]), ([25, 63, 56, 82, 5, 39, 55, 77], [7, 8, 10, 6, 11, 16, 3, 13, 2]), ([97, 69, 65, 71, 59, 34, 52, 4], [3, 15, 16, 3, 9, 9, 17, 9, 13]), ([97, 87, 24, 97, 22, 18, 35, 61], [5, 13, 13, 4, 17, 1, 4, 4, 4]), ([67, 32, 98, 24, 13, 41, 36, 75], [6, 4, 12, 4, 9, 14, 10, 17, 8]), ([91, 53, 34, 6, 47, 16, 32, 43], [7, 2, 8, 5, 10, 10, 12, 13, 1]), ([79, 10, 47, 15, 27, 73, 3, 46], [5, 5, 16, 16, 6, 15, 6, 3, 8]), ([2, 70, 22, 10, 81, 48, 30, 83], [0, 16, 13, 12, 11, 11, 15, 5, 15]), ([21, 58, 2, 98, 71, 47, 24, 77], [14, 0, 3, 16, 10, 1, 2, 2, 13]), ([10, 40, 24, 56, 39, 94, 10, 66], [7, 5, 9, 11, 15, 15, 12, 9, 0]), ([36, 14, 78, 3, 74, 62, 96, 5], [10, 5, 16, 10, 9, 9, 1, 17, 3])] ,
(9, 9, (2, 4)) : [([42, 77, 83, 24, 44, 39, 93, 52], [4, 8, 8, 2, 7, 0, 0, 2, 0]), ([54, 9, 44, 30, 6, 53, 27, 18], [5, 2, 7, 6, 1, 2, 8, 4, 4]), ([49, 81, 59, 52, 85, 67, 32, 91], [5, 6, 9, 1, 2, 7, 0, 0, 7]), ([56, 64, 22, 15, 77, 44, 5, 35], [5, 1, 3, 9, 9, 9, 4, 6, 1])] ,
(9, 9, (3, 4)) : [([96, 21, 96, 51, 95, 0, 64, 15], [7, 13, 10, 10, 15, 16, 10, 8, 17]), ([22, 82, 34, 46, 7, 48, 88, 2], [11, 9, 16, 0, 2, 2, 9, 3, 3]), ([77, 44, 5, 35, 19, 45, 64, 44], [13, 14, 8, 14, 15, 1, 5, 5, 14]), ([97, 65, 91, 67, 19, 30, 74, 71], [12, 8, 6, 4, 9, 14, 15, 5, 15]), ([39, 63, 97, 79, 37, 13, 75, 7], [11, 1, 11, 8, 8, 5, 4, 10, 17]), ([1, 52, 72, 40, 3, 61, 73, 53], [0, 11, 10, 11, 13, 11, 11, 9, 7]), ([84, 12, 1, 49, 6, 49, 44, 97], [1, 5, 8, 3, 8, 8, 17, 8, 7]), ([59, 91, 82, 3, 55, 49, 97, 16], [4, 12, 16, 11, 11, 6, 0, 7, 7]), ([44, 35, 9, 57, 4, 82, 83, 13], [8, 15, 3, 12, 17, 9, 5, 16, 16]), ([7, 32, 43, 90, 67, 65, 14, 86], [10, 0, 0, 10, 7, 0, 8, 3, 11]), ([34, 85, 42, 69, 10, 48, 55, 49], [7, 15, 0, 2, 5, 13, 12, 6, 8]), ([50, 79, 54, 31, 46, 58, 6, 97], [12, 12, 4, 16, 2, 9, 3, 8, 7]), ([23, 67, 1, 46, 37, 17, 71, 82], [16, 7, 9, 0, 5, 11, 17, 9, 16]), ([61, 51, 36, 88, 56, 48, 5, 39], [11, 1, 11, 7, 6, 17, 15, 12, 6]), ([82, 27, 66, 36, 51, 81, 5, 66], [11, 4, 4, 6, 0, 5, 3, 15, 3]), ([30, 56, 69, 1, 17, 77, 6, 18], [11, 11, 6, 0, 11, 7, 7, 13, 17]), ([85, 28, 51, 8, 86, 37, 13, 97], [9, 0, 11, 17, 9, 5, 4, 7, 8])] ,
}
LONG = {
(9, 3, 1) : (1, (0, 1, 2, 2, 0)) ,
(15, 5, 1) : (1, (0, 0, 1, 2, 2)) ,
(25, 5, 1) : (1, (0, 0, 1, 1, 2)) ,
(35, 5, 1) : (1, (0, 0, 1, 1, 2)) ,
(15, 5, 2) : (2, (0, 0, 1, 2, 1)) ,
(25, 5, 2) : (2, (0, 0, 1, 1, 1)) ,
(35, 5, 2) : (2, (0, 0, 1, 2, 1)) ,
(21, 7, 1) : (1, (0, 0, 2, 0, 1)) ,
(35, 7, 1) : (1, (0, 0, 2, 0, 1)) ,
(49, 7, 1) : (1, (0, 0, 2, 0, 1)) ,
(63, 7, 1) : (6, (0, 0, 1, 1, 1)) ,
(77, 7, 1) : (1, (0, 0, 2, 0, 1)) ,
(21, 7, 2) : (2, (0, 0, 2, 2, 2)) ,
(35, 7, 2) : (2, (0, 0, 3, 0, 2)) ,
(49, 7, 2) : (2, (0, 0, 5, 2, 2)) ,
(63, 7, 2) : (2, (0, 0, 4, 1, 2)) ,
(77, 7, 2) : (2, (0, 0, 4, 0, 2)) ,
(21, 7, 3) : (3, (0, 0, 2, 0, 3)) ,
(35, 7, 3) : (3, (0, 0, 1, 0, 0)) ,
(49, 7, 3) : (3, (0, 0, 1, 0, 0)) ,
(63, 7, 3) : (3, (0, 0, 1, 0, 1)) ,
(77, 7, 3) : (3, (0, 0, 2, 0, 5)) ,
(27, 9, 1) : (1, (0, 0, 1, 0, 4)) ,
(45, 9, 1) : (8, (0, 0, 2, 3, 2)) ,
(63, 9, 1) : (1, (0, 0, 1, 0, 4)) ,
(81, 9, 1) : (1, (0, 0, 1, 1, 1)) ,
(99, 9, 1) : (1, (0, 0, 1, 1, 1)) ,
(117, 9, 1) : (1, (0, 0, 1, 1, 6)) ,
(135, 9, 1) : (1, (0, 0, 1, 3, 2)) ,
(27, 9, 2) : (2, (0, 0, 1, 3, 3)) ,
(45, 9, 2) : (2, (0, 0, 3, 3, 5)) ,
(63, 9, 2) : (2, (0, 0, 4, 3, 5)) ,
(81, 9, 2) : (2, (0, 0, 4, 3, 0)) ,
(99, 9, 2) : (2, (0, 0, 1, 3, 2)) ,
(117, 9, 2) : (2, (0, 1, 3, 3, 4)) ,
(135, 9, 2) : (2, (0, 0, 1, 3, 4)) ,
(27, 9, 4) : (4, (0, 0, 1, 4, 0)) ,
(45, 9, 4) : (4, (0, 0, 1, 1, 5)) ,
(63, 9, 4) : (4, (0, 1, 2, 3, 4)) ,
(81, 9, 4) : (4, (0, 0, 1, 1, 1)) ,
(99, 9, 4) : (4, (0, 0, 1, 0, 0)) ,
(117, 9, 4) : (4, (0, 0, 1, 0, 0)) ,
(135, 9, 4) : (4, (0, 0, 1, 0, 7)) ,
}

@lru_cache(None)
def catalogue(h, M):
    E = [(x, (x+d) % h) for d in M for x in range(h)]
    ids = {e: j for j, f in enumerate(E) for e in (f, f[::-1])}
    cycles = []

    def grow(x, S, P):
        if len(S) == h:
            if (x, 0) in ids and P[0] < ids[x, 0]:
                cycles.append(frozenset(P+[ids[x, 0]]))
        else:
            for y in range(h):
                if (x, y) in ids and y not in S:
                    grow(y, S+[y], P+[ids[x, y]])

    grow(0, [0], [])

    def covers(R):
        if not R:
            yield ()
        else:
            a = min(R)
            for C in cycles:
                if a in C and C <= R:
                    for tail in covers(R-C):
                        yield (C,)+tail

    hd = list(covers(frozenset(range(len(E)))))
    need(hd, "small row has no checked Hamilton decomposition")
    E = [edge(x, y) for x, y in E]
    W = [[tour(h, {E[i] for i in c}) for c in H] for H in hd]
    for w in W:
        check(h, M, w)

    def mask(A):
        return sum(1 << j for j, H in enumerate(hd) if all(len(set(A) & C) == 1 for C in H))

    mats = [A for A in combinations(range(len(E)), len(M))
            if len({x for i in A for x in E[i]}) == 2*len(A) and mask(A)]
    A = [tuple(E[i] for i in F) for F in mats]
    return W, A, [mask(F) for F in mats]


def short_checks():
    total = num = 0
    required = set()
    for h, p in ((3, 3), (9, 3), (5, 5), (7, 7)):
        for m in ((3, 9) if p == 3 else (p,)):
            if h*m < {3: 27, 5: 25, 7: 49}[p]:
                continue
            for s in range(1, 3 if h >= 7 else 2):
                for M in combinations(range(1, h//2+1), s):
                    if any(d % p for d in M):
                        required.add((m, h, M))
    need(set(SHORT) == required, "short-stack parameter family has a hole")
    for (m, h, M), recipes in sorted(SHORT.items()):
        W, A, _ = catalogue(h, M)
        n = m*h
        p = 3 if h == 9 else h
        gaps = {(a, b) for a in range(1, n) for b in range(a, n) if b <= n-a-b
                and (a % p or b % p)}
        total += len(gaps)
        for z, r in recipes:
            w = lift([W[i] for i in r], [A[i] for i in z])
            check(n, [1]+[m*d for d in M], w)
            R = rainbow(n, w)
            gaps = {(a, b) for a, b in gaps if not any((x+a+b) % n in R and
                    ((x+a) % n in R or (x+b) % n in R) for x in R)}
            num += 1
        need(not gaps, "uncovered admissible triple in a short stack")
    return [len(SHORT), num, total]


def doubled(m, h, v, tail):
    need(gcd(v, h) == 1, "bulk slope does not generate the height group")
    need(len(tail) == 5, "wrong number of exceptional doubled positions")
    A = [None]*(m-1)
    exc = dict(zip([0, 1, 2, m-3, m-2], tail))
    for r in range(m-1):
        i = ((r-1)*pow(2, -1, m)) % m
        y = exc.get(r, r*v)
        x = ((r+m*(y-v)-2*i-1)*pow(2, -1, m*h) % (m*h))//m
        A[i] = (edge(x, (x+v) % h),)
    need(all(x != y for x, y in zip(A, A[1:])), "two consecutive caps reuse the same row edge")
    return A


def long_checks():
    cases = 0
    for h in (3, 5, 7, 9):
        for d in range(1, h//2+1):
            if gcd(h, d) != 1:
                continue
            for n in range(3*h, 3*h+2*h*(h-2), 2*h):
                v, tail = LONG[n, h, d]
                need(short(h, v) == d, "signed bulk changes the horizontal mark")
                for m in (n, n+2*h*(h-2)):
                    W = lift([natural(h, (d,))]*m, doubled(m, h, v, tail))
                    check(m*h, [1, m*d], W)
                    good = rainbow(m*h, W)
                    need(all(t in good for t in range(m*h) if 4 <= 2*t % m < m-4),
                         "doubled bulk loses an interior midpoint")
                    cases += 1
    return cases


def passage(h, A, B):
    """Return indices of exits in sorted free-port order, or () on failure."""
    a = {x: y for e in A for x, y in (e, e[::-1])}
    b = {x: y for e in B for x, y in (e, e[::-1])}
    F = [x for x in range(h) if x not in b]
    out = []
    n = 0
    for x in range(h):
        if x in a:
            continue
        while x in b:
            x = b[x]
            if x not in a:
                return ()
            x = a[x]
            n += 1
        out.append(F.index(x))
    return tuple(out) if n == len(A) else ()


def compose(a, b):
    return tuple(b[i] for i in a)


def cyclic(p):
    j = 0
    for i in range(len(p)):
        j = p[j]
        if not j:
            return i == len(p)-1
    return False


def translate(h, A, q):
    return frozenset(edge((x+q) % h, (y+q) % h) for x, y in A)


def tiles(h, M):
    W, A, masks = catalogue(h, M)
    index = {frozenset(F): i for i, F in enumerate(A)}
    trans = {}
    neighbors = [set() for _ in A]
    for a, F in enumerate(A):
        for b, G in enumerate(A):
            if masks[a] & masks[b]:
                g = passage(h, F, G)
                if g:
                    trans[a, b] = g
                    neighbors[a].add(b)
    vertex = [sum(1 << i for i, F in enumerate(A) if all(x not in e for e in F))
              for x in range(h)]
    full = (1 << len(A))-1
    vertex.append(full)
    moves = []
    for x in range(h):
        D = {center(h, x, d) for d in M}
        mask = sum(1 << j for j, w in enumerate(W) if x in rainbow(h, w))
        ok = [0 if not D.isdisjoint(F) else masks[i] & mask for i, F in enumerate(A)]
        moves.append([sum(1 << b for b in neighbors[a] if ok[a] & ok[b]) for a in range(len(A))])
    moves.append([sum(1 << b for b in B) for B in neighbors])

    def step(z, v, x):
        if v:
            return z & vertex[x]
        w = 0
        while z:
            bit = z & -z
            z -= bit
            w |= moves[x][bit.bit_length()-1]
        return w

    for a in range(len(A)):
        z = 1 << a
        for _ in range(3):
            z = step(z, 0, h)
        need(z == full, "three free rows do not reset this boundary")
    Z = {0: {full}, 1: {full}}
    low = len(A)
    for _ in range(3):
        Q = {1-v: {step(z, v, x) for z in Z[v] for x in range(h)} for v in range(2)}
        Z = {0: set(), 1: set()}
        for v in range(2):
            B = Q[v]
            for i in range(7):
                low = min(low, min(bin(z).count('1') for z in B))
                Z[(v+i) % 2].update(B)
                B = {step(z, (v+i) % 2, h) for z in B}
    need(low > 0, "a constrained arc has no feasible state")
    P = list(permutations(range(h-4)))
    good = {a: sum(1 << i for i, b in enumerate(P) if cyclic(compose(a, b))) for a in P}
    allbits = (1 << len(P))-1

    def closes(a, b):
        v = 0
        for e in sorted(neighbors[a]):
            for c in sorted(neighbors[e]):
                ac = compose(trans[a, e], trans[e, c])
                for d in neighbors[b] & neighbors[c]:
                    v |= good[compose(compose(ac, trans[c, d]), trans[d, b])]
                    if v == allbits:
                        return True
        return False

    worst = 0
    for a, F in enumerate(A):
        if a == min(index[translate(h, F, q)] for q in range(h)):
            worst = max(worst, sum(not closes(a, b) for b in range(len(A))))
    need(worst < low, "the closure exceptions can exhaust the reachable set")

    # Physical realization of a twisted circuit of tiles, using empty seam at the end.
    m = 49 if h == 7 else 27
    for u in range(1, h):
        if gcd(h, u) != 1:
            continue
        found = False
        for a, F in enumerate(A):
            b = index[translate(h, F, -u)]
            free_a = [x for x in range(h) if all(x not in e for e in F)]
            close = tuple(free_a.index((x+u) % h) for x in range(h) if all(x not in e for e in A[b]))
            for e in sorted(neighbors[a]):
                for c in sorted(neighbors[e]):
                    ac = compose(trans[a, e], trans[e, c])
                    for d in sorted(neighbors[c] & neighbors[b]):
                        ab = compose(compose(ac, trans[c, d]), trans[d, b])
                        if cyclic(compose(ab, close)):
                            path = [a, e]*((m-5)//2)+[a, e, c, d]
                            rows = []
                            for i in range(m):
                                mask = (1 << len(W))-1
                                if i:
                                    mask &= masks[path[i-1]]
                                if i+1 < m:
                                    mask &= masks[path[i]]
                                rows.append(W[(mask & -mask).bit_length()-1])
                            w = lift(rows, [A[j] for j in path], u)
                            inv = stack(m, h, u) | {edge(i+m*x, i+m*((x+t) % h))
                                                   for i in range(m) for t in M for x in range(h)}
                            physical(m*h, inv, w)
                            found = True
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        need(found, "no physical closure for the specified twist")
    return [len(W), len(A), len(trans), low, worst]

def targets(n, p, T):
    need(p in (3, 5, 7), "not one of the three small-prime prescription cases")
    need(n >= {3: 27, 5: 25, 7: 49}[p], "prescription order below the cutoff")
    need(len(set(T)) == len(T) <= 3, "target list exceeds three or repeats a point")
    need(all(0 <= x < n for x in T), "unreduced target")
    need(max(Counter(x % p for x in T).values(), default=0) <= 2, "triple lies in a single prime residue")
    need(n == 27 or len({x % (p*p) for x in T}) == len(T), "targets collide modulo the prime square")


def phases(m):
    b = (m-2).bit_length()
    return [int(format(i, '0%db' % b)[::-1], 2) for i in range(m-1)], 1 << b


def phase_test(m, P, L):
    need(L >= m-1 and not (L & (L-1)) and L < 2*(m-1), "incorrect enclosing dyadic length")
    need(len(P) == m-1 and len(set(P)) == m-1, "phase count or multiplicity fails")
    old = set()
    for t in P:
        need(all((2*t-x) % L in old for x in old), "a reflected predecessor phase is missing")
        old.add(t)
    S = sorted(old)+[L]
    need(S[0] == 0 and all(b-a in (1, 2) for a, b in zip(S, S[1:])), "phase gaps are not one or two")



@lru_cache(None)
def tile_data(h, M):
    W, A, masks = catalogue(h, M)
    nxt = [set() for _ in A]
    tr = {}
    for i, F in enumerate(A):
        for j, G in enumerate(A):
            if masks[i] & masks[j]:
                p = passage(h, F, G)
                if p:
                    nxt[i].add(j)
                    tr[i, j] = p
    return nxt, tr


def tile_word(m, h, M, T):
    """Realize the free-gap proof with identity straight matchings."""
    W, A, masks = catalogue(h, M)
    nexts, tr = tile_data(h, M)
    index = {frozenset(F): i for i, F in enumerate(A)}
    free = [sorted(set(range(h))-set(x for e in F for x in e)) for F in A]
    n = m*h
    origin = next(a for a in range(m) if all(3 <= 2*(t-a) % m < m-6 for t in T))
    Y = [(t-origin) % n for t in T]
    rows = {y % m: y//m for y in Y}
    Z = [(y-pow(2, -1, n)) % n for y in Y]
    ext = {z % m: z//m for z in Z}
    need(len(ext) == len(T) == len(rows), "tile target projections must be different")
    target = {i: {center(h, x, d) for d in M} for i, x in rows.items()}
    valid = {i: sum(1 << j for j, q in enumerate(W) if x in rainbow(h, q))
             for i, x in rows.items()}

    def fits(i, a, b):
        v = masks[a] & masks[b]
        if i in target:
            if not target[i].isdisjoint(A[a]+A[b]):
                return 0
            v &= valid[i]
        return v

    def shift(a, d):
        return index[translate(h, A[a], d)]

    for first in range(len(A)):
        if 1 in ext and ext[1] not in free[first]:
            continue
        paths = {first: [first]}
        for i in range(2, m-3):
            new = {}
            for prev, w in paths.items():
                for j in sorted(nexts[prev]):
                    if j not in new and (i not in ext or ext[i] in free[j]) and fits(i, prev, j):
                        new[j] = w+[j]
            paths = new
            if not paths:
                break
        b = shift(first, -1)
        for a, word in paths.items():
            closing = tuple(free[first].index((x+1) % h) for x in free[b])
            for i, j in zip(word, word[1:]):
                closing = compose(closing, tr[i, j])
            for e in sorted(nexts[a]):
                for c in sorted(nexts[e]):
                    ac = compose(tr[a, e], tr[e, c])
                    for d in sorted(nexts[c] & nexts[b]):
                        ab = compose(compose(ac, tr[c, d]), tr[d, b])
                        if cyclic(compose(ab, closing)):
                            order = [shift(d, 1)]+word+[e, c]
                            data = []
                            for j in range(m):
                                mask = masks[order[0]] if j == 0 else masks[order[-1]] if j == m-1 else fits(
                                    j, order[j-1], order[j])
                                need(mask, "empty mask in the realized tile path")
                                data.append(W[(mask & -mask).bit_length()-1])
                            R = lift(data, [A[i] for i in order])
                            result = [tuple((x+origin) % n for x in w) for w in R]
                            check(n, (1,)+tuple(m*d for d in M), result)
                            need(set(T) <= rainbow(n, result), "the tile construction lost a protected edge")
                            return result
    raise ValueError("no connector in the free gap")


def tile_examples():
    count = 0
    for m, h in ((49, 7), (27, 9)):
        for M in combinations(range(1, h//2+1), 2):
            for T in ((0, 1, 3), (1, 12, 24), (0, m//3-1, 2*m//3+1)):
                tile_word(m, h, M, T)
                count += 1
    return count


def recipe(m, h, M, T):
    key = (m, h, M)
    W, A, _ = catalogue(h, M)
    n = h*m
    if key in SHORT:
        C = [lift([W[i] for i in r], [A[i] for i in z]) for z, r in SHORT[key]]
    elif key == (3, 3, (1,)):
        C = catalogue(9, (1, 3))[0]
    elif len(M) == 1:
        n0 = 3*h+(m-3*h) % (2*h*(h-2))
        v, t = LONG[n0, h, M[0]]
        C = [lift([W[0]]*m, doubled(m, h, v, t))]
    else:
        return tile_word(m, h, M, T)
    for w in C:
        good = rainbow(n, w)
        for a in range(n):
            for e in (1, -1):
                if all((e*(t-a)) % n in good for t in T):
                    return [tuple((e*x+a) % n for x in word) for word in w]
    raise ValueError("no translate in the small-row certificate table")


def power_order(n, d):
    return n//gcd(n, d)


def sparse(n, p, M):
    t = {3: 9, 5: 5, 7: 7}[p]
    orders = [power_order(n, d) for d in M]
    if sum(o <= t for o in orders) > (1 if p == 5 else 2):
        return False
    h, bound = t*p, 3
    while h < n:
        if sum(o <= h for o in orders) > bound:
            return False
        h *= p
        bound += 1
    return True


def thin_test(n, p, M):
    graph(n, M)
    need(sparse(n, p, M), "thin-list occupancy fails")


def protect(n, p, u, D, T, movable):
    """One reflected order, optionally passing risky marks to the second order."""
    if not D:
        return natural(n, (u,)), ()
    h = max(power_order(n, d) for d in D)
    m = n//h
    t = {3: 9, 5: 5, 7: 7}[p]
    inv = pow(u, -1, n)
    Y = [(x*inv) % n for x in T]
    if h <= t:
        A = marks(h, (d*inv//m for d in D))
        Q = recipe(m, h, A, Y)
        return [tuple(x*u % n for x in w) for w in Q], ()
    count = Counter(x % m for x in Y)
    pair = [j for j in count if count[j] == 2]
    a = pair[0] if pair else ((Y[0]-pow(2, -1, n)+1) % m if Y else 0)
    Z = [(x-a) % n for x in Y]
    new = [[z//m for z in Z if z % m == i] for i in range(m)]
    F = [(z-pow(2, -1, n)) % n for z in Z]
    P, L = phases(m)
    by = {short(h, d*inv//m): d for d in D}
    fixed = set(sorted(d for d in by if d % p)[:2])
    choices = []
    for b in range(h):
        C = [(b-j*pow(L, -1, h)) % h for j in sorted(P)]
        R = [new[i]+C[max(0, i-1):i+1] for i in range(m)]
        if not all(len(set(X)) == len(X) and
                   (h == 27 or len({x % (p*p) for x in X}) == len(X)) for X in R):
            continue
        risks = {short(h, 2*(x//m-C[x % m])) for x in F if x % m != m-1}
        H = risks & by.keys()
        if (H and not movable) or H & fixed or sum(power_order(h, d) <= t for d in H) > 1:
            continue
        choices.append((tuple(sorted(H)), C, R))
    need(choices, "no admissible phase translation")
    H, C, R = max(choices, key=lambda q: len(q[0]))
    A = tuple(sorted(set(by)-set(H)))
    rows = [prescribed(h, p, A, tuple(q)) for q in R]
    Q = lift(rows, [tuple(center(h, c, d) for d in A) for c in C])
    COUNTS['reflections'] += 1
    COUNTS['passed'] += len(H)
    return [tuple((x+a)*u % n for x in w) for w in Q], tuple(by[d] for d in H)


COUNTS = Counter()


def prescribed(n, p, M, T):
    targets(n, p, T)
    graph(n, M)
    units = [d for d in M if d % p]
    rest = [d for d in M if not d % p]
    t = {3: 9, 5: 5, 7: 7}[p]
    W = []
    if rest and len(units) == 1:
        thin_test(n, p, M)
        W, _ = protect(n, p, units.pop(0), rest, T, False)
    elif rest:
        freq = Counter(power_order(n, d) for d in rest)
        h = max([x for x, k in freq.items() if x > t and k >= 2], default=0)
        if h:
            core = [d for d in rest if power_order(n, d) <= h]
            W, spill = protect(n, p, units.pop(0), core, T, True)
            rest = [d for d in rest if d not in core]+list(spill)
        else:
            low = [d for d in rest if power_order(n, d) <= t]
            core = low[:1 if p == 5 else 2]
            W, _ = protect(n, p, units.pop(0), core, T, False)
            rest = [d for d in rest if d not in core]
        a = units.pop(0)
        thin_test(n, p, [a]+rest)
        Z, _ = protect(n, p, a, rest, T, False)
        W.extend(Z)
    W.extend(natural(n, units))
    check(n, M, W)
    need(set(T) <= rainbow(n, W), "an assigned target was lost in the recursion")
    return W


def outside(m, h, p, M):
    graph(h, M)
    P, L = phases(m)
    C = [(-x*pow(L, -1, h)) % h for x in sorted(P)]
    rows = []
    for i in range(m):
        T = C[max(0, i-1):i+1]
        if h == 9 and 3 in M:
            d = next(x for x in M if x % 3)
            W, _ = protect(h, 3, d, [3], T, False)
            W.extend(natural(h, [x for x in M if x != d and x != 3]))
        elif all(gcd(x, h) == 1 for x in M):
            W = natural(h, M)
        else:
            W = prescribed(h, p, M, tuple(T))
        rows.append(W)
    return lift(rows, [tuple(center(h, c, d) for d in M) for c in C])


def prime_tests():
    result = {}
    for p, n in [(3, 81), (3, 243), (5, 125), (7, 343)]:
        h = n//p
        def examples():
            for M in [(1, 2, p, 2*p, h//p), tuple(range(1, h//2+1))]:
                M = tuple(sorted(set(M)))
                W = outside(p, h, p, M)
                D = [1]+[p*d for d in M]
                if len(M) == h//2:
                    U = [j for j in range(2, n//2+1) if j % p]
                    D.extend(U)
                    def stream():
                        yield from W
                        for d in U:
                            yield tuple(i*d % n for i in range(n))
                    yield check(n, D, stream())
                else:
                    yield check(n, D, W)
        result[str(n)] = list(examples())
    for n, p, T in [(243, 3, (0, 3, 5)), (625, 5, (0, 5, 11)), (343, 7, (0, 7, 19))]:
        D = (1, 2)+tuple(range(p, n//2+1, p))
        prescribed(n, p, D, T)
    for m in range(3, 200, 2):
        phase_test(m, *phases(m))
    return result

# Physical check for square cells, and the paired horizontal construction.
SQ = ((0,1),(2,3),(0,2),(1,3))
TYPES = tuple(frozenset(e) for e in SQ)
PAR = (0,1,1,0)

def routes(n, E, ports):
    adj = [[] for _ in range(n)]
    for a,b in E:
        adj[a].append(b)
        adj[b].append(a)
    seen = set()
    for a,b in ports:
        x = a
        while True:
            require(x not in seen)
            seen.add(x)
            require(len(adj[x]) == 2-(x==a)-(x==b))
            if x == b: break
            nxt = [y for y in adj[x] if y not in seen]
            require(len(nxt)==1)
            x, = nxt
    require(len(seen)==n)

def paired(L,R,flip=0):
    return [(a,next(b for b in R if PAR[a%4]^PAR[b%4]==flip)) for a in L]

@lru_cache(None)
def single_route(L,R,Q,bit):
    require((L//2)!=(R//2))
    pulled = TYPES.index(frozenset(a^bit for a in TYPES[Q]))
    require(pulled in (L,R))
    C=[]
    for k in range(2):
        A,B=TYPES[L^k],TYPES[R^k]
        a,=A-B
        c,=B-A
        p,=set(range(4))-(A|B)
        def y(v):return 4+(v^bit)
        path=[a,p,y(p),y(c),c] if pulled==L else [a,y(a),y(p),p,c]
        E=[edge(u,v) for u,v in zip(path,path[1:])]
        routes(8,E,paired(A,B)+[(4+v,4+v) for v in TYPES[Q^k]])
        C.append(E)
    inv=[(i*4+a,i*4+b) for i in range(2)for a,b in SQ]+[(a,4+(a^bit))for a in range(4)]
    pay=[e for e in inv if e not in C[0]+C[1]]
    require(Counter(sum(C,[])+pay)==Counter(inv))
    require(len(pay)==4 and {u^v for u,v in pay}=={1,2})
    for i in range(2):
        require(len({u^v for u,v in pay if u//4==i})==1)
    return C,pay

def ordinary_route(a,b):
    require(a//2!=b//2)
    C=[]
    for k in range(2):
        A,B=TYPES[a^k],TYPES[b^k]
        x,=A-B
        y,=B-A
        z,=set(range(4))-(A|B)
        C.append([edge(x,z),edge(z,y)])
        routes(4,C[-1],paired(A,B))
    require(Counter(C[0]+C[1])==Counter(SQ))
    return C

@lru_cache(None)
def end_general(a,b,flips):
    E=list(SQ)+[(x+4,y+4)for x,y in SQ]+[(x,x+4) for x in range(4)]
    for perm in combinations(range(12),6):
        C=split_mask(E,sum(1<<i for i in perm))
        try:
            for k,A in enumerate(C):
                port=[(SQ[a^k][j],4+SQ[b^k][j^flips[k]]) for j in (0,1)]
                tour(8,set(A+port))
            return C
        except ValueError:
            pass
    raise AssertionError((a,b,flips))

# Folded four-row certificate and local transition checks.
GAP, STOP, EMPTY = -1, 4, ((), 0)

def pairing_token(token):
    P = tuple((ord(x.lower()) - 96) * (1 if x.isupper() else -1) for x in token[1:])
    f = int(token[0])
    require(f in (0, 1) and len(P) in (8, 12))
    for i, k in enumerate(P):
        j = abs(k) - 1
        require(0 <= j < len(P) and j != i)
        require(P[j] == ((i + 1) if k > 0 else -(i + 1)))
    return P, f


def plans(words):
    return [(int(a), int(b, 16)) for a, b in (w.split("/") for w in words)]


def read_rules():
    rows = []
    for line in RULES.strip().splitlines():
        head, end, *outs = (s.split() for s in line.split("|"))
        i, kind = map(int, head[:2])
        require(i == len(rows) and kind in (GAP, 0, 1) and len(outs) == 3)
        P = list(map(pairing_token, head[2:]))
        require(P and len(set(P)) == len(P))
        require(all(len(v) == (8 if kind == GAP else 12) for v, _ in P))
        require(kind != GAP or all(f == 0 for _, f in P))
        endbits = (0, 1) if kind == GAP else (1 - kind,)
        require(len(endbits) == len(end))
        finals = dict(zip(endbits, plans(end)))
        steps = {c: (int(q[0]), plans(q[1:])) for c, q in zip((GAP, 0, 1), outs)}
        rows.append((kind, P, finals, steps))
    return rows


def norm(p):
    """Canonical signed matching up to simultaneous translation and colour swap."""
    if not p:
        return (), 0, 0
    candidates = []
    for h in range(4):
        q = []
        swap = int(p[h] < 0)
        for i in range(len(p)):
            k = p[i ^ h]
            j = (abs(k) - 1) ^ h
            q.append(-(j + 1) if (k < 0) ^ swap else (j + 1))
        candidates.append((tuple(q), h, swap))
    return min(candidates)


@lru_cache(None)
def tile(old, c, flag, mask):
    """One prescribed step. Vertices 0..3 are in this column, 4..15 are ports.
    The implicit paths meeting those vertices are compressed to single edges.
    This checks exactly one given colouring, with no search for a good one.
    """
    p, last_flag = old
    init, final = not p, c >= STOP
    require(c in (GAP, 0, 1, STOP, STOP + 1))
    require(not init or c == GAP)
    require(flag in (0, 1))
    if len(p) == 12:
        require(flag == last_flag)
    elif c == GAP or final:
        require(not flag)
    count = 0 if final else (8 if c == GAP else 12)
    paths = [[], []]

    def landing(j):
        if j < 4:
            return j
        if j < 8:
            return ((j - 4) ^ (c - STOP)) if final else j
        return j - 8

    for j, k in enumerate(p):
        y = abs(k) - 1
        if j < y:
            paths[int(k > 0)].append((landing(j), landing(y)))
    new = []

    def cap(axis):
        new.extend((j, j ^ axis) for j in range(4) if not j & axis)

    if len(p) != 12:
        cap(1 if flag else 2)
    if final or c == GAP:
        cap(2 if flag else 1)
    if not final:
        for j in range(4):
            if init:
                new.append((j, 4 + j))
            new.append((j, 8 + j))
            if c != GAP:
                new.append((j, 12 + (j ^ c)))

    require(0 <= mask < (1 << len(new)))
    coloured = []
    for i, (x, y) in enumerate(new):
        bit = (mask >> i) & 1
        paths[bit].append((x, y))
        coloured.append((x, y, bit))

    q = [0] * count
    open_deg = [0] * count
    for bit, links in enumerate(paths):
        adj = [[] for _ in range(4 + count)]
        for x, y in links:
            adj[x].append(y)
            adj[y].append(x)
        require(all(len(adj[j]) == 2 for j in range(4)))
        for j in range(count):
            open_deg[j] += len(adj[4 + j])
        unused = {i for i, L in enumerate(adj) if L}
        if final:
            require(unused == set(range(4)))
        while unused:
            start = unused.pop()
            seen = {start}
            stack = [start]
            while stack:
                for y in adj[stack.pop()]:
                    if y not in seen:
                        seen.add(y)
                        unused.remove(y)
                        stack.append(y)
            if final:
                require(len(seen) == 4 and not unused)
            else:
                ends = [y - 4 for y in seen if y >= 4]
                require(len(ends) == 2, "closed path before last column")
                u, v = ends
                sign = 1 if bit else -1
                q[u], q[v] = sign * (v + 1), sign * (u + 1)
    require(all(j == 1 for j in open_deg) and all(q))
    name, h, swap = norm(q)
    result = (name, flag if count == 12 else 0)
    return result, h, swap, tuple(coloured)


def check_rules(rows):
    require(rows[0][0] == GAP and len(FIRST) == len(rows[0][1]))
    for q, mask in zip(rows[0][1], FIRST):
        require(tile(EMPTY, GAP, 0, mask)[0] == q)
    moves = stops = 0
    for kind, P, finals, arcs in rows:
        for t, (j, mask) in finals.items():
            require(0 <= j < len(P))
            require(tile(P[j], STOP + t, P[j][1], mask)[0] == EMPTY)
            stops += 1
        for c, (target, witnesses) in arcs.items():
            require(0 <= target < len(rows) and rows[target][0] == c)
            Q = rows[target][1]
            require(len(Q) == len(witnesses))
            for q, (j, mask) in zip(Q, witnesses):
                require(0 <= j < len(P))
                f = P[j][1] if c == GAP else q[1]
                require(tile(P[j], c, f, mask)[0] == q)
                moves += 1
    reached, todo = {0}, [0]
    while todo:
        for k, _ in rows[todo.pop()][3].values():
            if k not in reached:
                reached.add(k)
                todo.append(k)
    require(len(reached) == len(rows))
    require((len(rows),sum(len(r[1])for r in rows),len(FIRST),moves,stops)==(458,2782,11,6684,567))
    print(
        "Four-row certificate:",
        len(rows),
        "states,",
        sum(len(r[1]) for r in rows),
        "patterns,",
        len(FIRST),
        "starts,",
        moves,
        "transitions,",
        stops,
        "closures",
    )

FIRST = [1287, 2643, 2707, 2723, 1101, 2451, 2387, 1363, 2125, 3653, 3461]
RULES = '''
0 -1 0BAghfecd 0BAefcdHG 0BAeGchDf 0BADCghef 0CfAhgbed 0CeAgbHdF 0CeAFbDhg 0CDABfehg 0EhGFADCb 0EgFhACbd 0EGfhAcBd | 1/3 1/3 | 1 1/a9 9/e 6/72 6/2c 6/46 6/e4 1/f8 5/c6 10/b 2/29 2/78 2/43 2/e1 5/f2 4/c6 8/e4 8/72 10/5a 9/3a | 2 0/2aa 2/2e8 3/2a4 3/2a8 4/2a6 4/2aa 8/56 | 3 0/2a6 0/2aa 0/266 3/2a4 3/2a8 4/2aa 4/1a6 4/29a 4/296 4/156 4/19a
1 -1 0BAhfGdEc 0BAgedhcf 0BAgEDhcf 0BAgEDHcF 0BAfGHcDE 0BAeHcgfD 0BAdcfehg 0ChAgFEdb 0CgAhfebd 0CgAFHDbE 0CfAEDbhg 0CfAEDbHG 0CeAHbgfD 0CdAbghef 0CFAEDBhg 0EgHFADbC 0EfghAbcd 0EfGhAbCd 0EFghABcd | 0/a 1/b | 0 18/b 7/c6 11/2c 8/f2 17/e 0/a9 3/43 1/f8 16/4e 17/c6 18/a9 | 4 11/174 10/2b4 7/256 6/2aa 8/361 8/3b4 3/1d4 2/2e4 0/256 13/2aa 1/2c6 1/3d8 12/aa 9/96 9/56 4/66 5/96 4/2a1 5/1a1 12/1a1 12/1b4 18/296 15/2b4 15/151 15/2a1 | 5 7/3b4 14/16 6/266 8/223 8/296 8/29a 8/25a 8/19a 13/2aa 1/283 1/16a 18/256 18/296 18/266
2 0 1BAGHFECDjilk 0CiAHGjEDbflk 0CDABjHIFGelk 0CDABGHEFjilk 0CFAHkBIDGlej 0CFAHGBEDklij 0ElGHAjCDkfib | 5/0 | 6 1/b 5/3 5/31 6/39 | 2 0/55 2/54 3/95 3/55 5/65 5/55 4/54 | 3 0/59 0/55 0/99 3/95 3/55 5/55 5/69 5/95 5/a5 5/aa 5/99
3 1 1BAGHiJCDeFlk 1BAGHFECDjilk 1BAGKIjClEfDh 0CDABiHJFeGlk 0CDABGHEFjilk 0CFAHGBEDklij 0CFAKlBJihGDe 0CFAKGBEihlDj 0CFAKLBjihgDE 0CIAKghefBLDJ 0CIAKGhEfBlDj | 9/0 | 6 3/6 5/3 5/31 0/34 | 7 7/85 7/45 10/84 10/88 6/81 6/82 2/88 8/5 | 3 1/59 1/55 1/99 4/95 4/55 5/55 5/69 5/95 5/a5 5/aa 5/99
4 0 1BAlEDHKFjiGc 1BAjKFEilgcDh 0BAigKHdFclEj 1BADCFEHGjilk 1BAFKICjlEgDh 1BAHJilkCeDgf 0ClAEDJHGkFib 0CkAJGiElfDbh 1CiAfJdHGbElk 0CDABGHEFklij 0CGAJIkBlEDfh 0CHAKijlBefDg 0DlHAGJECkFib 0DkGAilCJeHbf 0DkGAiHCFelbj 1DkGAJiClfEbh 1DiEACJhgbFLK 0DgLAihbfeKJC 0DfEACbKJlHGi 1DfHAJbKClEGi 0DfJAKbilgCEh 1EFghABcdjiLK 1ELiKAJhgcFDB 1FkEGCADljibh 1HiljFEKAbdGc | 0/0 | 1 1/29 4/2 23/b 8/36 19/2c 11/2c 1/3c 7/31 10/2 18/2c 14/b 2/2e 5/34 7/3c 12/e 20/21 5/21 15/16 13/31 | 8 9/a5 9/95 9/55 | 5 22/21 16/5 3/99 24/dd 6/a5 6/95 6/96 6/99 9/55 17/a 0/a5 21/95 21/a5 21/99
5 1 1BAihJKLdcEFG 1BAghJIcdFELK 1BADCiJkLeFgH 1BAFHJCLDkEiG 0BAGJlkCIHDfe 0BAGJlHCFkDie 0BAGJlKCihDFe 0BAIKGhEfClDj 0CDABGHEFklij 0CFAEDBLKjiHG 1CIAJfeHGBDlk 1EFlhABKdjiGc 1EFghABcdjiLK 1EIlhAjKdBfGc | 10/0 | 0 12/3 1/30 0/21 3/1 2/1 2/14 11/23 9/1 11/36 13/32 12/29 | 7 5/52 5/51 7/84 7/88 6/81 6/82 2/22 4/50 | 9 8/a5 8/55
6 -1 0CeAFbDhg 0CDABghef 0CFAEDBhg 0EFhGABDc | 0/c 2/8 | 10 2/c4 3/4c 0/e4 3/43 3/78 | 8 1/294 1/2a4 1/2a8 | 9 1/294 1/2a8
7 0 0CkAHilJDeGbf 0CkAHiGFDelbj 0CdAbkJILGFeH 0CdAbihkfeLgJ 0DkfAicJleGbh 0DgfAicbleKJh 1EiGkAJCLbFdH 0EFjiABkldcgh | 0/1 | 10 7/33 4/1e 2/a 1/b 2/38 | 11 3/a6 3/aa 1/5e 4/ba 6/55 5/aa 5/a6 0/6a 0/5a | 12 3/aa 3/69 3/a9 3/a5 3/99 6/55 6/95 0/56 6/99 2/68 0/5a 0/a5
8 0 0CDABklIJGHef 0CDABkHIFGlej 0CDABGHEFklij | 0/0 | 13 0/30 1/a 1/38 2/31 | 8 2/a5 2/95 2/55 | 9 2/a5 2/55
9 1 0CDABlkJIHGfe 0CDABGHEFklij | 0/0 | 14 0/30 0/2 1/31 | 8 1/a5 1/95 1/55 | 9 1/a5 1/55
10 -1 0BAfedcHG 0BAfHgceD 0BAeHcgfD 0DfEACbhg 0EfghAbcd | 0/3 0/3 | 15 0/a9 0/f8 0/c3 1/e1 2/29 | 16 0/166 0/143 0/156 0/26a 0/256 3/2b4 0/3e4 0/3e8 1/1d8 2/aa 2/191 2/66 | 17 3/3a 3/2b8 0/143 0/156 0/243 0/3e8 2/2d4 2/2e8 2/6a 4/293 4/293
11 0 0CFAHkBIDGlej 0CFAHGBEDklij 0DfGAIbCJEHlk 0EkGHAjCDlfbi 1EFGHABCDjilk 0EGFHACBDlkji 0EGJHAkBDlCfi 0EKihAgfdcLBJ 0EKihALjdcgBF | 1/0 | 6 2/a 1/3 1/31 3/39 | 11 1/65 1/55 7/a1 6/51 4/55 5/55 5/65 8/95 8/a5 | 12 1/55 1/69 1/95 1/a5 1/99 4/55 4/95 8/a9 4/99 0/68 8/a5 8/5a
12 1 0CFAHGBEDklij 0CFAKlBJihGDe 0CFAKGBEihlDj 0CFAKLBjihgDE 0CIAKGhEfBlDj 1EFGHABCDjilk 1EFGKABCljiDh 0EGjhAKBdlcFi 1EIGKAjClBfDh 0EILfAdjkBghC 0EKihALjdcgBF 0GIledkAJBHfc | 11/2 | 6 9/38 0/3 0/31 6/2c | 7 2/85 2/45 4/84 4/88 1/81 1/82 8/88 3/5 | 18 0/55 0/69 0/95 0/a5 0/99 5/55 10/aa 10/a9 5/99 10/a5 7/e5 10/5a
13 -1 0BAghFEcd 0ChAEDgfb 0CfAHGbED 0CDABfeHG | 3/4 1/c | 15 0/a9 0/f8 3/c4 2/46 1/46 | 19 3/2a4 0/3e4 3/268 0/3d4 3/2a8 3/168 3/168 | 20 3/264 3/264 3/164 3/168
14 -1 0BAhgFEdc 0BAfedchg 0CDABfeHG | 1/b 1/b | 21 0/a9 0/f8 1/c3 1/a9 | 19 2/2a4 0/3e4 2/268 0/3d4 2/2a8 2/168 2/168 | 20 2/264 2/264 2/164 2/168
15 -1 0BAgedHcF 0BAdcfehg 0BAdcFEhg 0CfAGhbDe 0DhEACGFb | 4/2 0/a | 22 2/a9 0/a9 0/c3 3/72 | 23 2/256 2/296 1/391 1/266 1/2aa 0/19a 0/2aa 0/296 0/3d4 0/3e8 0/3d8 | 24 2/296 1/266 1/2aa 0/166 0/16a 0/156 0/1a6 0/266 0/26a 0/256 0/2aa 0/296
16 0 1BAjiFElKdcHg 0BAjiFEkldcgh 1BAjiFEHGdclk 1BAjedIhgFcLK 1BAjedIHGFclk 1BAiKFEjlcgDh 1BAdcjIklFegh 1BAdcFEkljigh 1CfAJibLkeDhG 1DiEACJHGbFlk 0DfEACbKihLGJ 1DeIAbJlKCFHg | 9/0 | 22 5/29 11/28 10/c 8/1c | 25 4/f4 1/f5 1/f9 0/e5 0/e9 3/a4 6/f4 0/d6 0/e6 7/f9 7/f5 2/f5 | 26 3/98 3/a8 3/a4 3/64
17 1 1BAlGJIDkFEhc 1BAjGFEDklchi 0BAijFElkcdhg 1BAijFEHGcdlk 0BAiedJlkcFhg 1BAdcFElkjihg 1DiFAjChgbeLK 1DiFAjCHGbelk 1DeJAbIHGFClk 0EFjKABLihcDG 1EFhKABLcjiDG | 8/0 | 27 9/11 3/33 4/36 10/9 9/1c | 25 6/e 2/f5 2/f9 1/b5 1/b6 7/5e 0/b0 1/79 1/b9 5/f9 5/f5 3/f5 | 26 7/9d 7/5d 7/5e 7/6e
18 1 0CFAHGBEDklij 0CFAKlBJihGDe 0CFAKGBEihlDj 0CFAKLBjihgDE 0CIAKGhEfBlDj 1EFGHABCDjilk 0EGjkAHBFlcdi 0EGjhAKBdlcFi 1EIGKAjClBfDh 0EKihALjdcgBF 0ELFjACiKgdHB 0GIledkAJBHfc | 11/2 | 13 3/c 10/21 10/2c 6/33 | 7 2/85 2/45 4/84 4/88 1/81 1/82 8/88 3/5 | 18 0/55 0/69 0/95 0/a5 0/99 5/55 9/aa 9/a9 5/99 9/a5 7/e5 9/5a
19 0 1BAdckIHGFlej 1BAdcjIKLFeGH 1BAdcjLhgKeIF 1BAdcijhgefLK 1BAdcfehgKLIJ 1BAdcFEijghLK 0BAdcKLijghEF | 6/2 | 21 5/29 5/3c 4/30 3/29 | 28 0/f4 5/a5 2/a4 2/94 2/64 4/90 4/a0 3/9a 1/54 6/a5 | 29 5/99 6/59 6/99 6/a5
20 1 1BAdciHkFeLgJ 0BAdcgHeFkLiJ 0BAdcgKeihLFJ 0BAdcLKjihgFE | 3/2 | 30 3/e 0/31 2/6 | 31 1/72 1/71 | 32 0/b1 0/b2 1/b1 1/71
21 -1 0BAhfGdEc 0BAdcfehg 0BADCfeHG 0BAFHgCeD | 0/a 3/2 | 33 2/a1 1/a9 3/52 0/a9 | 23 2/164 2/168 1/391 1/266 1/2aa 3/198 3/154 3/168 0/3d4 0/3e8 0/3e4 | 24 2/168 1/266 1/2aa 3/2a4 3/294 3/2a8 3/1a4 3/264 3/254 3/268 3/154 3/168
22 -1 0BAdcgHeF 0CfAhGbEd 0CdAbfeHG 0DgEAChbf | 0/9 0/a | 30 2/c6 1/c6 3/23 | 31 0/1ca 0/1c6 | 32 1/391 1/3a1 0/2c6 0/1c6
23 0 1BAdcjIhgFeLK 1BAdcFEhgjiLK 0BADClJkIHFge 1BADCjIlKFeHg 1BADCFEHGjilk 1CkAhJiLdfEbG 1CgAhfebdJILK 1CgAhFEbdjiLK 1CdAbijhgefLK 1CdAbijHGeflk 1CdAbijLkefhG | 6/2 | 22 1/29 3/28 2/30 10/1e | 34 7/8d 1/99 1/95 1/a5 4/55 8/8e 3/44 5/99 | 35 7/4d 0/a8 0/98 7/8d 9/de 9/ee 1/99 1/a5 4/99 4/95 8/8e 6/88 6/48 6/84 8/4d 5/66
24 1 1BAdcFEhgjiLK 1BADCiJkLeFgH 1BADCFEHGjilk 1ClAkiJHGeFdb 1ClAkfeHGJIdb 1ClAkFEHGjidb 1ClAhiJKdeFGb 1CiAedJkLbFgH 1CiAedJhgbFLK 1CiAedJHGbFlk 1CgAhfebdJILK 1CgAhFEbdjiLK | 4/2 | 33 0/29 2/29 7/16 1/14 | 36 11/8d 9/d5 8/85 3/d6 8/45 0/99 0/95 0/a5 4/d8 2/95 5/dd 6/c6 | 37 0/99 0/a5 2/99 2/95 2/55 10/88 10/84 6/c9 7/99
25 0 1BAlHIJkDEFgc 0BAjiFEKLdcGH 0BAjedIKLFcGH 1BAiKFEjLcgDH 1BAiKJgfLcEDH 1BAgEDKcLjiFH 1BAgKijcLefDH 1BAeGcIDLFkjH 1BAeKcIjLFgDH 1BAdcjIKLFeGH 1BAdcijhgefLK 1BADCFEKLjiGH | 5/0 | 27 2/a 1/e 6/1c 9/12 2/38 | 38 0/70 3/26 3/25 3/29 4/21 6/2a 8/24 | 39 7/38 11/5 10/9a 1/55 10/aa 1/95 10/99 4/12 5/15 8/18
26 1 1BAlEDjIKGfHc 1BAlEDGFKjiHc 1BAgEDLcKjiHF 1BAgJiLcKeDHF | 1/0 | 40 2/1c 2/9 3/1 0/12 3/14 | 41 2/29 1/55 1/a5 3/22 0/58 | 42 1/56 1/55 1/95 1/99
27 -1 0BAfHgceD 0BADCfeHG 0CeAFbDhg 0CeAHbgfD 0EfghAbcd | 2/c 0/3 | 43 2/2c 0/78 0/43 | 44 2/3a 2/274 2/2a1 2/291 2/251 2/9a 2/13 2/191 0/96 0/aa 0/1e8 0/6a | 45 2/2b4 4/3d1 2/174 1/168 0/2e8 3/3a 3/23 3/36
28 0 1BAlHIJkDEFgc 1BAijFEhgcdLK 1BAiKFEjLcgDH 1BAiKJgfLcEDH 1BAeKcIjLFgDH 1BADCjIKLFeGH 1BADCFEKLjiGH 1BAGHjICDFelk 1EiGHAjCDbflk 0KLijFEhgcdAB | 9/2 | 27 5/8 6/c 8/b 7/12 7/38 | 38 0/70 2/26 2/25 2/29 3/21 8/5d 4/24 | 20 1/99 9/99 9/95 9/a5
29 1 1BAjfIdKlEcGh 0GHjfIdABEclk 0GKjfIdAlEcBh 0LKjiFEhgdcBA | 3/2 | 30 3/e 0/32 1/3a | 31 2/d8 2/d4 | 32 0/e4 0/d4 2/e4 2/d4
30 -1 0BAdcFEhg 0CgAhFEbd 0CeAFbDHG | 2/4 1/a | 46 2/46 1/3a 1/f2 | 47 1/213 1/29a 1/296 1/223 1/2aa 0/266 0/256 0/296 | 48 2/174 2/1b8 2/178
31 0 0CdAbikJLeGfH 0CdAbigfLeKJH | 0/1 | 49 0/3 0/e | 50 1/4a 0/56 0/5a | 51 0/5a 0/a5 0/99
32 1 1CiAgjLdKbeHF 1CfAgjbdKLeHI 0CdAbkIlJFHeg 0CdAbjgfKLeHI | 2/2 | 52 1/a 0/e 2/2a | 53 1/4c 0/4e 2/e4 | 54 3/8c 2/d4 2/d8
33 -1 0BAdcgHeF 0BADCgHeF 0CgAedHbF 0CeAgbHdF | 0/9 0/a | 55 3/c6 2/c6 2/f2 | 31 0/1ca 0/1c6 | 56 2/351 3/266 0/2c6 0/1c6 1/264
34 0 1BAihLJkdcFgE 1BAdcjIlKFeHg 1BAdcjIhgFeLK 1BAdcFEhgjiLK 1BADCFEHGjilk 1BAEHCJkDlFgi 1EiGkAjClbfdh 1EiLkAhJfbGdC | 7/1 | 33 3/29 4/29 7/29 6/2b | 57 2/a4 3/a5 1/e4 5/62 5/61 0/b1 | 24 3/a5 4/99 4/55 7/6a 7/5a 7/aa 7/69 7/66 7/56 7/a6 7/55 7/a5
35 1 1BAliJGFkdEhc 1BAlGFEDKjiHc 1BAlGIjDKEfHc 1BAjhKIldFcEg 1BAihJKLdcEFG 1BAgedIcKFLHJ 1BAdciJkLeFgH 1BAdcFEhgjiLK 1BADCiJkLeFgH 1BADCiJHGeFlk 1BAEHCIlDFkjg 1BAFHJCLDkEiG 1BAFKJCLihEDG 1BAGJlICKFDHe 1BAJKhIleFCDg 1FiHgkAdCbLeJ | 15/1 | 40 9/34 9/21 8/1 2/12 8/14 | 58 13/40 9/92 13/80 7/99 7/95 7/a5 11/11 8/22 6/72 | 59 3/e8 3/e4 3/d4 7/99 7/a5 11/11 11/12 1/59 1/55 12/1 0/f1 14/80 0/f2 10/94 10/a8 2/54 5/90 4/62
36 0 1BAihLJkdcFgE 1BAiHGJEDcFlk 1BAgEDJcihFLK 1BAgHKJcDlFEi 1BAgIhJceDFLK 1BAdcjIlKFeHg 1BAdcjIhgFeLK 1BAdcFEhgjiLK 1BAdcIKjlEgFh 1BADCjIHGFelk 1BADCGJELkFiH 1EfiJAbKlcDGh | 11/1 | 49 2/1 8/32 | 57 6/a4 7/a5 5/e4 3/62 3/61 0/b1 | 60 6/a8 6/98 9/58 9/98 10/11 1/71 1/b1 4/20
37 1 1BAdciJkLeFgH 1BAdcFEhgjiLK 1BADCiJkLeFgH 1BADCiJHGeFlk 1BADCFEHGjilk 1BAFHJCLDkEiG 1BAGJlICKFDHe 1GhlKjIAbFeDc 1HiLkgJeAbFdC | 7/2 | 33 1/29 4/29 8/16 2/14 | 58 6/40 3/92 6/80 1/99 1/95 1/a5 5/11 2/22 0/72 | 24 1/a5 4/99 4/55 8/9a 8/5a 8/aa 8/96 8/99 8/59 8/a9 8/55 8/a5
38 0 1BAlHijKDefGc 1BAjKgIelFcDh 1BAjKFEilgcDh 1BAfKJcilgEDh 1DigAKJcLbFEH 1EiGHAJCDbFlk 1EhLiAjkbdfgC | 4/0 | 61 5/3 5/29 3/34 0/29 | 62 2/a5 2/a9 2/a6 4/26 3/a1 0/5a 5/55 | 63 6/ae 1/a8 3/91 4/15 3/92 3/52
39 1 1BAhKJilcfEDg 1BADCjiHGfelk 1BAGHiJCDeFlk 0BAGHFECDlkji 1BAGHFECDjilk 0BAGKFECjlhDi 1BAGKIjClEfDh 1DihAJKLcbEFG 1DiFAjCHGbelk 1FgLijAbkdehC | 7/0 | 21 1/29 1/3c 3/e 4/29 | 64 8/5e 5/89 3/55 9/ae 0/a1 2/52 6/88 7/15 | 26 8/9d 8/5d 8/5e 8/6e
40 -1 0BAhGFEDc 0BAgFhDce 0CfAhgbed 0CfAGhbDe 0CeAgbHdF | 4/c 2/e | 65 4/c6 2/f2 2/c6 | 66 4/3b8 2/3b8 2/3a1 1/2d4 1/ca | 60 0/1d4 0/1d8 0/96 0/9a 2/3b8 2/3a1 2/391 3/23
41 0 1BAgKJiclfEDh 1DEFABCHGjilk 1DIJAfeHGBClk 1EiGkAJCLbFdH 1EghiAJbcdFLK | 2/0 | 61 3/3 3/29 0/34 4/16 | 67 1/95 1/55 1/99 1/5a 1/66 | 68 1/95 1/55 1/56 1/66
42 1 1DEFABCkLjigH 1DEFABCHGjilk 1DEIABjHGCflk 1DEIABjKlCfGh | 1/0 | 40 2/38 2/12 3/2 0/9 3/28 | 67 1/95 1/55 1/99 1/5a 1/66 | 68 1/95 1/55 1/56 1/66
43 -1 0BAgEDHcF 0CeAFbDhg 0CeAFbDHG | 1/c 0/8 | 43 1/2c 0/43 0/78 | 44 1/3a 1/274 1/2a1 1/291 1/251 1/9a 1/13 1/191 0/1e8 0/1d4 0/96 0/2d4 | 48 2/174 2/1b8 2/178
44 0 1BAlHIJkDEFgc 0BAiEDhkfcLgJ 1BAiGFEDLckjH 1BAiKFEjLcgDH 1BAiKJgfLcEDH 0BAgKIHcFElDj 1BAgKIJcLEFDH 1BAeKcIjLFgDH 1CiAEDJhgbFLK 1CiAEDJHGbFlk 1CfAJibHGeDlk 1CeAIbJHGDFlk | 8/0 | 46 11/12 8/c 10/3c | 69 0/70 3/26 3/25 6/20 3/29 2/35 5/64 1/31 4/21 7/24 | 70 10/99 9/55 9/59 9/5a
45 1 0BAjEDKlihcFg 1BAhKjiLcfeDG 0BAeJchlfKDIg 1BAdcFEhgjiLK 1CiAFjDHGbelk 1DlGAJICkFEhb 1DkHAJILCFEbG 1DgLAJIbkFEhC | 0/2 | 14 0/e 0/3c 2/30 | 71 3/99 3/a5 6/24 1/1a 5/98 7/24 | 48 4/5d 4/6e 4/5e
46 -1 0BAhEDgfc 0BAghFEcd 0BAdcghef | 2/b 2/b | 72 1/a9 1/f8 1/c3 0/29 | 73 1/3d4 1/391 1/296 1/3a1 1/3d4 2/3d4 2/2aa 0/aa 0/83 0/2d8 0/2e8 0/2e4 0/2a1 0/2e4 0/261 0/1e8 0/1a1 | 74 1/256 1/266 1/3d4 1/391 1/2a6 1/296 1/3e4 2/391 2/143 2/2aa 0/2d8 0/2d8 0/2e4 0/291 0/9a 0/ca 0/1d8
47 0 1BAjhiLkdecgF 0BAjhgLedKcIF 0BAjhKLidgcEF 1BAgedjclKfIh 0BAgedhcfKLIJ 1BAdcjIlKFeHg 1BAdcjIhgFeLK 1BAdcFEhgjiLK | 2/2 | 13 2/e 1/38 1/a 4/30 | 75 6/a4 7/99 7/a5 0/ba 0/b6 5/e4 | 76 6/98 7/a5 3/e8 3/e4 0/ba 0/75
48 1 1BAlFGDEKjiHc 1BAgFiDcKeLHJ 1BAgFLDcKjiHE | 0/0 | 77 2/9 1/1 1/14 | 78 0/5a 0/55 0/99 0/66 0/65 0/a5 | 79 0/5a 0/55 0/95 0/99
49 -1 0BAgedhcf 0HGfedcBA | 1/3 0/b | 14 1/c3 1/b 0/c3 | 80 0/296 0/2aa 0/19a | 81 0/2aa 0/19a 0/266 0/16a
50 0 0DfGAIbCJEHlk 0EGjhALBdkciF 0EKjhALidgcBF | 2/2 | 82 1/13 0/a | 83 2/95 2/a5 | 84 0/54 0/94 1/79 2/99 2/a5 2/5a
51 1 0ELihAKjdcgFB 0HIledkJABGfc 0JLikgHeFcAdB | 1/2 | 49 0/3 0/31 | 31 2/72 2/71 | 51 0/a5 0/5a 0/66
52 -1 0BAeGcHDF 0EhFgACdb 0GhEfCdAb | 0/1 2/3 | 85 1/f2 1/c6 | 86 0/1d8 0/1d8 1/156 1/391 | 87 0/66 0/a6 1/236 1/2aa
53 0 1BAgKiJcLeFDH 1EhLiAjKbdfGC 0GkJfIdAlECbh | 2/2 | 88 1/e 0/1 0/14 | 31 2/d8 2/d4 | 32 1/4e 1/4d 2/e4 2/d4
54 1 0DiFAJCLkbEhG 0GlFiJCAkdEhb 0HkJediLAfCbG | 2/1 | 82 0/11 1/23 | 89 2/55 2/5a 2/a5 2/99 | 90 2/56 2/5a
55 -1 0ChAgFEdb 0CgAhFEbd 0CdAbghef | 0/a 1/a | 91 1/c6 0/c6 0/ac 2/c6 | 8 2/296 2/2a6 2/2aa | 9 2/296 2/2aa
56 1 1ClAiJGFkdEhb 0CeAgbHdFkLiJ 0CdAbkIlJFHeg 0CdAbjgfKLeHI 0CdAbiHkFeLgJ | 2/2 | 55 1/31 4/31 1/3c | 92 0/d5 0/da 0/e6 | 54 3/8c 2/d4 2/d8
57 0 1BAgKFEcLjiDH 1BAdcFEhgjiLK 1EiLhAjKdbfGC 1EfikAbJLcGdH 1EfigAbdLcKJH 1ELhiAjKcdfGB | 3/1 | 77 0/9 5/3c 5/29 | 93 0/25 0/29 1/99 1/95 1/a5 4/69 4/59 | 94 4/9a 4/95 4/99 4/a9 4/96 4/a6 2/4e
58 0 1BAjFiDklecgh 1BAgKJiclfEDh 1BAfJickleDgh 1BAdcjIlKFeHg 1BAdcjIhgFeLK 1BAdcFEhgjiLK 1BAFHiCkDelgj 1EiGkAJCLbFdH 1EiLhAJkdbFgC | 6/2 | 61 7/3 7/29 1/34 8/29 | 75 4/a4 5/99 5/a5 0/ba 0/b6 3/e4 | 76 4/98 5/a5 2/b2 2/b1 0/ba 0/75
59 1 1BAlijGFKdeHc 1BAjhKiLdfcEG 1BAgfjdcKLeHI 1BAdciJkLeFgH 1BAdcFEhgjiLK 1BAFHjClDkeig 1BAFKjCliheDg 1BAHGiJDCeFlk 1BAHGFEDCjilk 1DlGAjiCkfehb 1DlGAJICkFEhb 1DkHAJILCFEbG 1DgLAJIbkFEhC 1EHLgAidBfkjC 1FijkHALEbcdG 1FiHGjADCbelk 1FiJedAlkbChg 1FiLJgAekbDhC | 17/1 | 82 9/1e 16/36 | 71 4/99 4/a5 11/24 15/5e 10/98 12/24 | 95 4/99 4/a5 8/59 8/55 0/d9 14/7d 13/aa 6/89 1/66 1/6a 2/58 13/96 1/56 5/99 5/9a 7/51 9/6e 3/b1
60 1 1BAlGFEDKjiHc 1BAlGIjDKEfHc 1BAhKFElcjiDg 1BAhKIjlcEfDg 1CEAGBiDkflhj 1CEAHBiLDfkjG 1CEAKBiLjfhDG 1DlGAJICKFEHb | 4/2 | 96 5/1c 7/2 6/c | 97 5/25 5/15 5/19 5/2a 5/1a | 98 2/a9 2/a5 5/26 7/44 0/59 0/55 7/84 3/a4 1/54 4/66 6/6
61 -1 0CDABfehg 0CFAHgBeD 0DfEACbhg 0EGfhAcBd | 0/c 0/c | 55 3/c3 1/c4 1/c | 99 2/aa 2/a6 2/66 1/198 1/8a | 100 2/aa 2/9a 1/2a4 1/264 1/2a8 1/1a4 1/254 1/294 1/46
62 0 1BAihFEjdcgLK 1BAihJgfdcELK 1BAgfJdcihELK 1EkihAJLdcFbG 1EgihAjbdcfLK 1EFghABcdjiLK 1EFGHABCDjilk | 4/3 | 61 6/3 6/29 3/13 5/29 | 101 0/a6 0/a5 0/a9 1/a1 2/a1 5/a5 6/55 | 102 1/a2 2/91 2/92 2/52
63 1 1CiAHjGFDbelk 1CiAHJGFDbElk 1EljhAiKdfcGb 1EHFkAClBjidg 1EHIkAjLBCfdG 1GIlJfeAKBDHc | 5/0 | 77 4/12 2/3e 2/2b | 103 1/66 1/55 1/5a | 102 0/5d 3/e6 3/d6 3/da
64 0 1BAgEDKcLjiFH 0BAeKcIjlFgDh 0BAGHFECDlkji 1CiAGHjDEbflk 1EihgAjdcbfLK 1EighAJcdbFLK 1EiGkAJCLbFdH 1FGEkCABljidh | 0/0 | 61 6/3 6/29 1/38 5/29 | 92 3/5d 3/ad 3/6e | 104 2/55 2/95 0/15 3/5e 6/95 6/99 4/ae 7/e5 1/68
65 -1 0ChAgFEdb 0CDABghef 0CFAEDBhg | 0/a 2/8 | 91 2/c4 0/c6 0/ac 1/c4 | 8 1/294 1/2a4 1/2a8 | 9 1/294 1/2a8
66 0 0CdAbGjElkfih 0CDABiHkFelgj 1CEAHBjKDlfGi 0DlIAfekJCHgb 0DiEACJkLbFgH | 0/3 | 105 4/11 2/6 | 99 3/a8 3/68 3/64 1/66 0/dd | 100 3/a8 3/98 1/95 1/99 1/55 1/69 1/a9 1/a5 0/ee
67 0 1BAFGjCDIHelk 1BAFGHCDEjilk 1BAFKjClIHeDg 1BAFKLChgjiDE 1BAHIjKlCDeFg | 3/0 | 106 0/12 2/28 2/2 4/28 | 107 1/55 1/65 1/66 1/99 1/a5 | 42 1/59 1/55 1/65 1/66
68 1 1BAFGiCDJeHlk 1BAFGHCDEjilk 1BAFGKCDljiEh 1BAHJiLkCeDgF | 1/0 | 77 2/6 3/1 3/14 | 41 2/86 1/55 1/a5 3/22 0/52 | 42 1/59 1/55 1/65 1/66
69 0 1BAlHijKDefGc 1BAjKgIelFcDh 1BAjKFEilgcDh 1BAgKijclefDh 1BAfKJcilgEDh 1BADCiJHGeFlk 0CfAGJbDlkEih 0CfAJIbKlEDGh 1DigAKJcLbFEH 1EhLiAjkbdfgC | 8/0 | 77 5/21 6/3 7/28 | 62 2/a5 2/a9 2/a6 8/26 4/a1 0/5a 3/aa | 63 9/ae 1/a8 4/91 8/15 4/92 4/52
70 1 1BAlhGjEdKfIc 1BAFHGCEDjilk 1BAFKGCEljiDh 1BAFKLChgjiDE | 3/0 | 30 3/c 0/32 2/2c | 80 1/5a 1/55 1/66 | 81 1/55 1/66 1/99 1/a5
71 0 1BAdcjIlKFeHg 1BAdcFEhgjiLK 1DELABjkihfgC 1EihgAjdcbfLK 1EiLJAhkfbDgC 1FKjgiAdlecBh | 4/1 | 108 1/29 0/32 | 109 5/e6 1/99 1/95 1/a5 2/2a 2/29 | 110 5/e5 1/99 1/95 1/a5 2/26 2/25 2/15 3/ae
72 -1 0BAgedHcF 0BAdcfehg 0BAdcfeHG 0DeHAbGFC | 3/4 0/a | 22 2/a9 0/a9 0/c3 3/2c | 23 2/166 2/16a 1/391 1/266 1/2aa 0/19a 0/2aa 0/296 0/3d4 0/3e8 0/3d8 | 24 2/16a 1/266 1/2aa 0/166 0/16a 0/156 0/1a6 0/266 0/26a 0/256 0/2aa 0/296
73 0 0BAijFEKLcdGH 0BAihLjKdcfGE 1BAghFEcdjiLK 0BAgfidcLeKJH 1BAdcijhgefLK 0CDABijhgefLK 1CDABFEHGjilk 1DlHAFEKCjiGb 0DlHAIJKCEFGb 1DkGAjIClFebh 1DkGAFECljibh 1DkGAJiClfEbh 0DkHAGJEClFbi 0DkJAGiElfCbh 0DkLAGJEihFbC 0DgFAKCbljiEh 0DgHAKJbClFEi | 6/0 | 21 15/29 2/3c 0/e 4/29 | 111 2/a5 10/9e 7/8d 6/55 8/44 4/9a 0/55 4/aa 5/a 13/aa 12/95 12/56 12/65 1/9a 11/96 | 112 2/a5 4/a9 4/99 14/25 16/85 16/86 3/52 1/5a 9/6c
74 1 1BAlhFEKdjiGc 1BAlhIjKdEfGc 0BAjiFELKdcHG 0BAjhKiLdfcEG 1BAghiJcdeFLK 1BAghFEcdjiLK 1BAdcjikLfegH 0CDABkIlJFHeg 0CDABfeLKJIHG 1CDABFEHGjilk 0DlFAiCJkeGhb 1DlGAiJCkeFhb 1DlGAIjCkEfhb 0DlHAkIJCFGeb 1DkHAiJLCeFbG 0DiFAJCLkbEhG 1DgLAiJbkeFhC | 9/0 | 82 15/11 4/34 | 113 0/d5 0/d6 5/a5 8/0 9/55 2/59 6/76 3/aa 7/60 12/9c 10/9a 16/16 14/26 | 94 11/6a 11/65 11/66 11/a6 11/69 11/a9 1/e4
75 0 1BAgKFEcLjiDH 1BAdcjIlKFeHg 1BAdcFEhgjiLK 1ElFHACkDjigb 1ElJHAikDfCgb 1EiLhAjKdbfGC | 3/2 | 108 2/29 1/32 | 93 0/25 0/29 2/99 2/95 2/a5 4/69 4/65 | 94 4/a6 4/56 4/66 4/6a 4/96 4/9a 5/4e
76 1 1BAlGIjDKEfHc 1BAdcFEhgjiLK 1DFGAjBCKleHi 1DFLAjBiKgeHC 1EkFHAClDjibg 1GiljFEAKbdHc | 5/2 | 114 1/29 3/c | 109 2/46 1/99 1/95 1/a5 4/5d 4/6d | 110 2/4a 1/99 1/95 1/a5 4/9d 4/ad 4/ae 0/54
77 -1 0BAgFhDce 0CfAhgbed 0CeAgbHdF | 2/c 1/e | 65 2/c6 1/f2 1/c6 | 66 2/3b8 1/3b8 1/3a1 0/2d4 0/ca | 115 1/2aa 1/1a6 1/29a 1/296 1/156
78 0 1CEAFBDhgjiLK 1CEAFBDHGjilk 1CEAJBiLkfDhG 1CHAKjIlBFeDg 1CHAKFElBjiDg 1CIAJfeHGBDlk | 5/0 | 106 4/6 3/28 3/2 2/14 | 116 0/5 1/55 1/aa | 117 1/66 1/55 1/56
79 1 1CEAFBDhgjiLK 1CEAFBDHGjilk 1CEAIBjHGDflk 1CEAIBjKlDfGh | 0/0 | 77 2/12 3/2 3/28 | 116 0/5 1/55 1/aa | 117 1/66 1/55 1/56
80 0 1CFAEDBhgjiLK 1CFAEDBHGjilk 1CFAIjBlKDeHg | 0/0 | 118 0/c 2/28 2/2 | 119 1/66 1/55 1/a5 | 120 1/66 1/55 1/5a 1/99
81 1 1CFAEDBHGjilk 1CFAJiBkLeDgH 1CGAKIjBlEfDh 1CIAJfeHGBDlk | 3/0 | 121 3/30 2/28 2/2 1/14 | 119 0/66 0/55 0/a5 | 120 0/66 0/55 0/5a 0/99
82 -1 0CfAEDbhg 0CeAFbDhg | 1/c 0/c | 122 0/2c 1/2c 1/46 | 123 1/3a 0/23 1/278 1/274 1/2b8 1/2a1 1/2b8 1/291 1/251 1/9a 0/36 1/13 1/1a1 1/191 | 124 1/66 1/278 1/274 1/2b4 1/178 1/174
83 0 0ELihAgfdcKJB 0ELihAKjdcgFB | 1/2 | 49 1/3 1/31 | 50 0/a1 1/95 1/a5 | 51 1/a5 1/5a 1/66
84 1 0EHFkAClBjidg 0EHIkAjlBCfdg 0EHIkAjLBCfdG 0EKjhAlIdGcBf 0EKjhALidgcBF 0GIlfkdAJBHec | 5/2 | 105 2/a 0/23 | 31 3/d8 3/d4 | 125 3/e4 3/d4 4/99 1/d4 0/d6
85 -1 0BAgedhcf 0GHfedcAB | 1/c 0/b | 14 1/cc 1/b 0/c3 | 80 0/296 0/2aa 0/19a | 81 0/2aa 0/19a 0/266 0/16a
86 0 1CkAGJiDLfEbH 0CfAGJbDLkEiH 0EGljAHBFkdic 1ELhiAjKcdfGB | 2/2 | 77 1/11 3/3c 3/29 | 97 0/25 0/15 0/19 0/2a 0/1a | 126 3/aa 3/a5 3/66
87 1 1CkAHiJlDeFbg 1ChAKiJlbeFDg 1EKhjAIlcFdBg 0FHljGAEBkdic | 3/2 | 77 1/2c 0/3c 0/16 | 127 2/d4 2/d8 2/e4 2/e8 | 126 0/aa 0/a5 0/99
88 -1 0CgAhFEbd 0CfAhgbed 0CeAgbHdF | 2/c 0/a | 65 2/c6 1/f2 1/c6 | 127 0/351 0/361 0/391 0/3a1 | 115 1/2aa 1/1a6 1/29a 1/296 1/156
89 0 0FGjkHABElcdi 0FKjgLAdihcBE 0HIledkJABGfc 0HIledKjABgFc | 2/2 | 128 1/3 0/33 3/2a | 89 1/55 1/a5 1/5a 1/66 | 90 1/95 1/a5
90 1 0FLighAdecKJB 0FLigKAdjchEB | 1/2 | 129 1/3 1/e 1/31 | 130 1/a5 1/5a 1/66 | 131 0/a1 1/95 1/a5
91 -1 0BAfedcHG 0BAefcdHG 0BAdcgHeF 0CDABfeHG | 0/3 0/3 | 132 1/a9 0/a9 0/f8 0/c3 | 31 2/1ca 2/1c6 | 20 3/264 3/264 3/164 3/168
92 0 1DiHAGJECbFlk 1DiLAKJhgbFEC 1DeHAbJlCKFIg | 1/0 | 118 1/c 2/28 2/2 | 133 0/55 0/66 0/a5 | 134 0/55 0/5a
93 0 1BAgKFEcljiDh 1BAgKJiclfEDh 1BAdcjIlKFeHg 1BAdcjIhgFeLK 1BAdcFEhgjiLK 1EigHAlcDbKJf 1EigHAKcDblFj | 6/2 | 108 4/29 2/32 | 135 3/a4 4/99 4/a5 5/69 5/65 2/e4 | 136 0/95 0/a5 5/a6 5/56 6/6e 5/66 6/6d 1/a2 6/9d 1/92 5/96 5/9a 6/9e
94 1 1EilGAKDjbhFc 1EihKAGFcblDj 1EflGAbDjKhIc 1EflGAbDIHkjc 1FilKhAJebGDc 1FilKGAEjbhDc 1FiLgjAdKbeHC | 5/2 | 137 1/b 0/1e 6/e | 138 2/ac 5/9d 2/9c 2/5c 3/7c 6/4e | 139 2/5c 4/69 4/59 4/a9 4/65 1/ad 1/6d 1/6e 0/6d
95 1 1BAdciJkLeFgH 1BAdcFEhgjiLK 1BAHGiJDCeFlk 1BAHGFEDCjilk 1DeHAbJLCkFiG 1DEHABILCFkjG 1FklGHADEjibc 1FkHJiALCeDbG 1FkLgiAdJeHbC 1FkLgHAdEjibC 1FijgLAdkbchE 1FieGcADlbKJh 1FiEgCAdLbkjH 1FiHedAkCbLgJ 1FiHedAJCbGlk 1FiHGjADCbelk 1FiHJkAlCbDeg 1FiLgjAdKbeHC | 16/1 | 108 1/29 17/e | 71 1/99 1/a5 5/24 15/5e 4/26 10/bd | 95 1/99 1/a5 3/59 3/55 9/9d 6/7d 11/55 14/d9 8/99 8/a9 12/ad 11/69 8/95 13/99 13/95 2/51 7/19 0/b1
96 -1 0BAeGcHDF 0BADCghef 0EhFgACdb | 0/1 1/3 | 85 2/f2 2/c6 | 86 0/1d8 0/1d8 2/156 2/391 | 87 0/66 0/a6 2/236 2/2aa
97 0 1BAlGikDJeHfc 1BAlGiHDFekjc 1BAlKiHjFegDc 1BAhKigfceLDJ 1BAhKiLjcegDF | 2/2 | 140 3/14 | 141 2/a6 2/56 2/66 2/5a 1/76 3/22 4/26 | 142 2/a5 2/66 2/99 1/75 2/aa 3/22 0/72
98 1 1BAhgiJdceFLK 1BAhgFEdcjiLK 1BAhGjlDcKeIf 1BAEGCiDkflhj 1BAHGiJDCeFlk 1BAHGFEDCjilk 1BAHIjklCDefg 1FihgjAdcbeLK 1FiHGjADCbelk 1FeHgbAdCkLiJ 1FeJibAlkdChg | 2/2 | 106 2/38 3/16 3/3 9/29 | 143 10/d5 10/da 3/99 6/64 9/66 | 144 1/a9 1/a5 5/59 5/55 0/a1 7/ad 4/51 8/5d 9/99
99 0 0BAiHGJEDcFlk 0BAiHKJlDcFEg 0BAeHcJlDKFIg 0CfAhGbEdkLiJ 0CdAbihkfeLgJ | 4/3 | 145 2/30 4/3c 0/16 | 146 4/a6 4/aa 2/60 1/62 | 115 4/aa 4/69 4/a9 4/a5 4/55
100 1 0BAjHGIEDFclk 0BAjKGIElFcDh 0CiAklHJFbGde 0CiAkgHeFbLdJ 0CiAkGHEFbldj 0CiAhlKJdbGFe 0CiAhgKedbLFJ 0CiAhLKjdbgFE 0CdAbjHlFkeig | 8/3 | 147 6/21 1/38 | 148 8/ed 8/ee 3/66 4/dd 5/c6 7/8d | 149 2/d9 8/dd 3/55 0/b8 7/4d
101 0 1BAjhgIedFcLK 1BAjhFEidgcLK 1BAgedIcjFhLK 1DfGAIbCJEHlk 1EhgiAjcbdfLK 1EFghABcdjiLK 1EFGHABCDjilk | 3/0 | 61 6/3 6/29 2/38 5/29 | 62 1/a5 1/a9 1/a6 3/98 2/a4 5/a5 6/55 | 63 4/ae 0/a8 2/64 3/54 2/68 2/58
102 1 1DiGAJHCFbElk 1EhljAiKbfdGc 1GiFKJCAlbEDh 1HIJkfeLABCdG | 3/0 | 77 2/6 1/3e 1/2b | 133 0/55 0/99 0/5a | 134 0/55 0/a5
103 0 1DEGABiCkfLhJ 1DEGABHCFjilk 1DFLAKBhgjiEC | 2/0 | 118 2/c 0/14 0/1 | 133 1/55 1/99 1/5a | 134 1/55 1/a5
104 1 0BAGHFECDlkji 0BAGKFECjlhDi 1DiFAjCHGbelk 1DeHAbIJCFGlk 1EFGKABCljiDh 1EIGKAjClBfDh 1FiHGjADCbelk 1FghijAbcdeLK 0GiFKJCAlbEDh | 3/0 | 82 6/b 8/21 | 64 2/5e 1/89 0/55 7/ae 6/5e 4/85 5/88 3/54 | 26 2/9d 2/5d 2/5e 2/6e
105 -1 0CeAFbDhg 0DfEACbhg | 0/c 1/c | 122 1/2c 0/2c 0/46 | 123 0/3a 1/23 0/278 0/274 0/2b8 0/2a1 0/2b8 0/291 0/251 0/9a 1/36 0/13 0/1a1 0/191 | 124 0/66 0/278 0/274 0/2b4 0/178 0/174
106 -1 0BAhEDgfc 0ChAfGdEb 0CeAgbhdf 0CdAbGhEf | 2/e 1/c | 150 3/c6 2/f2 2/ac | 151 0/2a1 0/251 0/261 0/191 0/1a1 0/161 | 152 3/19a 2/2aa 2/374 0/2d8 0/2d4 0/2e8 0/1d8
107 0 1DEFABCHGjilk 1DEJABiHGfClk 1DEJABiLkfChG 1DGLAJiBkfEhC 1DIJAfeHGBClk | 4/0 | 106 1/21 2/14 2/1 3/14 | 67 0/95 0/55 0/99 0/5a 0/66 | 68 0/95 0/55 0/56 0/66
108 -1 0BAdcgHeF 0FhEgCAdb | 0/9 0/a | 129 1/e 1/3a 1/c6 | 31 0/1ca 0/1c6 | 153 0/361 0/351
109 0 1BAlHiKjDegFc 1BAdcjIlKFeHg 1BAdcjIhgFeLK 1BAdcFEhgjiLK 1EiFHACKDblGj 1EiJHAlKDbCGf | 0/2 | 108 3/29 1/32 | 75 2/a4 3/99 3/a5 5/45 5/49 1/e4 | 76 2/98 3/a5 4/4d 4/4e 5/45 5/8a
110 1 1BAhKjLicgeDF 1BAdciJkLeFgH 1BAdciJhgeFLK 1BAdcFEhgjiLK 1EGhKAIBcFlDj 1ELhKAIjcFgDB 1FiljGAEkbdhc 1FiHGjADCbelk | 0/1 | 114 3/29 1/31 | 154 4/54 2/92 4/98 5/24 5/28 3/99 3/95 3/a5 6/fd 7/6e 7/5e | 155 4/64 4/a8 3/99 3/a5 6/fd
111 0 1BAghFEcdjiLK 1BAgHIlcDEKJf 1BADCljKIHfGe 1BADCGHEFjilk 0BAFHiCkDelgj 1BAGHjICDFelk 0BAGHFECDklij 1BAGHFECDjilk 0BAGHIJCDEFlk 0CfAghbdeLKJI 0CEAHBkJDlGfi 0CEAHBKjDlgFi 0CFAKHBjElgDi 0EkGhALCdjibF 1EfHgAbdClKJi | 3/0 | 21 2/28 0/3c 6/e 7/29 | 156 0/a9 0/a5 7/59 8/50 7/55 3/55 9/88 9/48 11/45 5/54 1/60 | 112 0/a5 7/95 7/99 10/52 12/85 12/86 13/ad 4/5a 14/c6
112 1 1BAghFEcdjiLK 1BAGKFECljiDh 1BAGKIjClEfDh 0ClAHkiJDfGeb 0DlGAkiCJfHeb 0DlGAhiCefKJb 0EijhAKldbcFg 0EiFhACjdbgLK 1GhlKJiAbfEDc | 8/2 | 77 1/6 2/2 2/28 | 151 5/8a 5/49 5/89 5/46 5/86 5/85 | 157 6/ee 0/99 7/8d 4/aa 4/a6 3/9a 3/96
113 0 1BAlHFEKDjiGc 1BAlHJiKDfEGc 1BAghFEcdjiLK 0BAdcijklefgh 1BADCGHEFjilk 0BAHGlIDCFkje 1EihkAJLcbFdG 0EiHjAGFCbdlk 0EiJfAdklbCgh 1EiJfAdkLbCgH 0EgjKAHbFlcDi 1EfliAbkJdHgc 1EfikAbJLcGdH | 4/0 | 147 10/39 8/23 | 156 2/a9 2/a5 0/59 3/fa 0/55 4/55 7/dd 7/ed 5/54 1/51 11/f9 | 136 2/95 2/a5 9/a6 9/56 12/b9 9/66 12/79 6/75 12/76 6/79 9/96 9/9a 12/b6
114 -1 0BAdcgHeF 0EgFhACbd | 0/9 0/a | 49 1/e 1/c6 | 31 0/1ca 0/1c6 | 51 1/296 1/16a 1/19a
115 1 0CFAHGBEDklij 0CFAKlBJihGDe 0CFAKGBEihlDj 0CFAKLBjihgDE 0CIAKghefBLDJ | 4/0 | 158 3/c 3/1 0/31 | 159 2/45 0/65 0/55 1/81 3/5 | 115 0/55 0/69 0/95 0/a5 0/aa
116 0 1BAhgIJdcEFLK 1BAEGCHDFjilk 1BAIKfehgCLDJ | 2/0 | 160 0/30 1/29 1/16 | 78 1/5a 1/55 1/66 1/99 1/95 1/a5 | 79 1/5a 1/55 1/65 1/66
117 1 1BAEGCjDlKfIh 1BAEGCHDFjilk 1BAEGCKDljiFh | 1/0 | 77 2/6 0/2 0/28 | 78 1/5a 1/55 1/66 1/99 1/95 1/a5 | 79 1/5a 1/55 1/65 1/66
118 -1 0BAghFEcd 0CfAhGbEd 0CeAgbhdf | 2/e 1/c | 161 0/a9 0/f8 0/c3 1/c6 2/f2 2/c6 | 162 2/2aa 2/296 2/196 2/156 2/19a | 163 0/361 0/391 1/3b4 1/3b8 2/3b8
119 0 1BAFHjClDKeIg 1BAFHGCEDjilk 1BAGIfeCJDHlk | 1/0 | 118 2/30 0/28 0/2 | 80 1/5a 1/55 1/66 | 81 1/55 1/66 1/99 1/a5
120 1 1BAFHiCkDeLgJ 1BAFHGCEDjilk 1BAFKLChgjiDE 1BAIKGjElCfDh | 2/0 | 121 2/c 0/14 0/1 3/28 | 80 1/5a 1/55 1/66 | 81 1/55 1/66 1/99 1/a5
121 -1 0BAdcFEhg 0CgAedHbF 0CfAhgbed 0CdAbgHeF | 1/c 2/e | 150 3/c6 2/f2 2/ac | 164 0/266 0/296 2/3b8 2/3b4 2/374 | 115 2/2aa 2/1a6 2/29a 2/296 2/156
122 -1 0BAhFGDEc 0BAgEDHcF 0BAfGHcDE | 0/8 1/8 | 82 0/43 1/43 | 165 1/1d4 0/261 2/2e8 | 166 0/1e8 0/1d4 0/2d4 0/2e4 2/5a 2/6a 2/56 2/9a
123 0 1BAlHIJkDEFgc 1BAlHIJKDEFGc 0BAiEDlkJcHgf 0BAiEDhkfcLgJ 0BAiEDHkFclgj 1BAiGFEDLckjH 1BAiHFEkDclgj 1BAiKFEjLcgDH 1BAiKJgfLcEDH 0BAgKIHcFElDj 1BAgKIJclEFDh 1BAgKIJcLEFDH 1BAeGcIDLFkjH 1BAeKcIjLFgDH | 4/2 | 167 7/9 10/30 1/30 9/38 2/16 | 69 0/70 7/26 7/25 11/20 7/29 5/35 9/64 3/31 8/21 13/24 | 168 10/90 11/10 6/b5 6/b9 7/15 12/38 7/19 5/35 1/90 4/b5 4/b9 9/54
124 1 0BAlGJhDfKEIc 0BAjEDklIHcfg 0BAjEDhlfKcIg 0BAjEDKlihcFg 0BAeJcklIHDfg 0BAeJchlfKDIg | 3/2 | 14 3/e 3/3c 5/30 | 169 4/70 0/a0 2/94 2/98 2/64 2/68 2/58 5/50 1/78 | 170 2/a4 2/94 2/a8 5/a0 5/90
125 1 0CdAbkIlJFHeg 0CdAbjgfKLeHI 0EKjhAlIdGcBf 0GilFjDAKbeHc 0GiFKJCAlbEDh | 0/2 | 82 3/b 4/21 | 31 2/d8 2/d4 | 54 1/8c 0/d4 0/d8
126 1 1EiHkAGFCbldj 1EiLgAKdjbhFC 1FiLkgAeJbHdC | 2/1 | 140 0/2b | 171 2/aa 2/99 2/66 2/65 0/dd | 172 2/99 2/95 2/a5 1/8d
127 0 1BAliHjKEdfGc 1BAledjKIHfGc 1BAjgiKdLecFH 1BAhedjKcLfGI | 1/2 | 173 3/38 2/3c 2/3 2/16 | 174 2/66 2/6a 2/5a 2/56 | 175 0/d6 0/d5 0/e6 0/da 0/d9 2/aa 2/a5
128 -1 0BAhedgfc 0DCBAfeHG 0GhEfCdAb | 0/b 1/4 | 108 1/a1 2/c6 | 107 0/2aa 0/1aa 0/19a 0/266 0/16a | 42 0/2a6 0/2aa 0/1aa 0/19a
129 -1 0BAhfgdec 0FEhgBAdc 0GHefcdAB | 0/b 2/3 | 160 1/c3 0/a9 0/5a | 78 0/296 0/2aa 0/19a 0/266 0/26a 0/16a | 79 0/296 0/2aa 0/1aa 0/19a
130 0 0FLigKAdjchEB 0GIlfkdAJBHec 0JLikGhEfcAdB | 1/2 | 129 0/3 0/e 0/31 | 130 0/a5 0/5a 0/66 | 153 2/72 2/71
131 1 0DeHAbIJCFGlk 0FHjgLAdBkciE 0FKjgLAdihcBE | 2/2 | 82 0/a 1/13 | 89 2/55 2/a5 2/5a 2/66 | 90 2/95 2/a5
132 -1 0BAhfGdEc 0BAgedHcF 0BAdcfehg 0BAdcFEhg | 0/a 1/a | 33 3/a9 2/a9 1/5a 0/a9 | 23 3/256 3/296 2/391 2/266 2/2aa 1/19a 1/2aa 1/296 0/3d4 0/3e8 0/3e4 | 24 3/296 2/266 2/2aa 1/166 1/16a 1/156 1/1a6 1/266 1/26a 1/256 1/2aa 1/296
133 0 1CEAHBGFDjilk 1CFAKjBlIHeDg 1CFAKLBhgjiDE | 2/0 | 118 2/c 1/28 1/2 | 103 0/66 0/55 0/5a | 176 0/66 0/55 0/a5
134 1 1CEAHBGFDjilk 1CEAKBLhgjiDF | 1/0 | 140 0/16 | 103 0/66 0/55 0/5a | 176 0/66 0/55 0/a5
135 0 1BAgKFEcLjiDH 1BAdcjIlKFeHg 1BAdcFEhgjiLK 1ElgHAicDfKJb 1ElgHAKcDjiFb 1EiLhAjKdbfGC | 4/2 | 108 2/29 1/32 | 93 0/25 0/29 2/99 2/95 2/a5 3/69 3/65 | 94 3/a6 3/56 3/66 3/6a 3/96 3/9a 5/4e
136 1 1BAlhFEKdjiGc 1BAghFEcdjiLK 1EilFADKjbhGc 1EijKAGFlbcDh 1EfljAbIkGdhc 1EflIAbKjDhGc 1EfgjAbckLdhI 1EFlGABDKjiHc 1EGlKAIBjFhDc 1EIHkAjLCBfdG 1GilKhJAebFDc 1GilKFEAjbhDc 1HILkJgfABEdC | 11/2 | 177 0/23 10/29 7/3 | 178 0/d5 6/bc 1/a5 5/5c 4/fc 10/96 12/60 9/98 7/55 7/95 | 179 0/e5 8/a8 3/6d 3/5d 3/6e 3/ad 2/9d
137 -1 0DeHAbgfC 0EgfhAcbd 0FhEgCAdb | 2/a 1/b | 129 2/e 2/3a 2/c6 | 130 2/296 2/16a 2/19a | 131 0/6a 2/256 2/296
138 0 1ClAkiJHGeFdb 1CkAGJiDLfEbH 1CiAfJdkLbEgH 1ChAgiJdbeFLK 1DlHAiJKCeFGb 1EiLhAjKdbfGC | 0/2 | 180 0/36 3/2c 5/e | 97 1/25 1/15 1/19 1/2a 1/1a | 181 4/45 4/49 4/46 4/4a 2/65 5/4e 2/95
139 1 1ChAgjIdbFeLK 1DlhAiJKceFGb 1DlhAfeKcJIGb 1DlhAFEKcjiGb 1DghAiJbceFLK 1DeGAblCKJIHf 1DeGAbJCKlFHi 1DeLAbJiKgFHC 1ELHjAIkCFdgB | 0/2 | 114 5/28 7/c | 182 6/85 6/45 6/46 3/9d 8/a8 8/a4 2/58 | 183 2/64 3/ad 1/6a 1/65 1/66 1/69 1/a9 4/29
140 -1 0DCBAgHeF | 0/1 0/2 | 184 0/c4 0/a1 | 185 0/86 0/141 0/8a 0/198 0/198 | 186 0/86 0/264 0/141 0/46 0/221
141 0 1CkAhfeLdJIbG 1CkAhFELdjibG 1CkAhJiLdfEbG 1CgAhFEbdjiLK 1CfAGJbDLkEiH 1DEGABJCLkFiH 1EkJGAiDLfCbH | 3/2 | 118 3/e 2/16 2/3c | 182 6/25 6/15 6/19 0/98 4/2a 4/1a 1/ad | 187 5/11 5/21 5/12 5/22
142 1 1ClAkfeHGJIdb 1ClAhIjKdEfGb 1CiAedJkLbFgH 1CiAGFEDKblHj 1CgAhfebdJILK 1DEGABICKFlHj 1EKhjAIlcFdBg | 0/2 | 121 0/32 2/16 2/3c 1/2a | 127 6/d4 6/d8 6/e4 6/e8 | 188 5/44 4/88 3/4e 4/44
143 0 1FiljHAKEbdGc 1FiEKCAjlbgDh 1GiLkJhAfbEdC 1HIlKgJeABFDc 1JiLkGhEfbAdC | 4/1 | 184 3/30 4/16 | 171 2/aa 2/66 2/99 2/95 0/dd | 172 2/66 2/65 2/a5 1/8d
144 1 1BAhgiJdceFLK 1BAhgFEdcjiLK 1BAHGiJDCeFlk 1BAHGFEDCjilk 1FihgjAdcbeLK 1FihgJAdcbELK 1FiHGjADCbelk 1FiHGJADCbElk 1FeHgbAdCkLiJ | 8/1 | 189 6/b 2/21 0/34 4/b 2/34 | 190 6/5e 4/ae 8/55 8/95 8/65 8/a5 8/99 8/69 5/95 7/95 8/66 | 144 1/a9 1/a5 3/59 3/55 0/a1 4/ad 2/51 6/5d 8/99
145 -1 0CgAhFEbd 0CDABghef 0CEAGBhDf | 2/2 0/a | 191 0/f2 2/c 2/52 | 127 0/351 0/361 0/391 0/3a1 | 9 1/294 1/2a8
146 0 0CFAHkBIDGlej 0CFAHGBEDklij 0EiJfAdklbCgh 0EiLJAhkfbDgC | 1/0 | 147 3/11 2/23 | 192 1/65 1/55 0/54 | 115 1/55 1/69 1/95 1/a5 1/aa
147 -1 0ChAGFEDb 0CgAHFEbD | 0/2 1/2 | 122 1/72 0/72 0/e4 | 193 1/151 1/191 1/1a1 1/161 | 124 0/1b8 0/5a 0/9a 0/96 0/6a 0/aa
148 0 0CdAbkjIlGfeh 0CdAbGjElkfih 0CdAbGiEkfLhJ 0CDABGJELkFiH 0DifAJcKlbEGh 0ELhiAJkcdFgB | 1/3 | 55 2/31 4/31 2/3c | 194 0/dc 1/ed 1/dd | 163 5/72 5/b1 1/ed 1/ee 3/11
149 1 0CkAJiHLFeDbG 0CdAbgiekfLhJ 0CdAbghefJILK 0CIAKjhLfBeDG 0FGliJABkdEhc | 1/3 | 147 4/36 3/8 | 162 1/aa 1/a5 1/95 1/55 1/99 | 195 0/19 2/88 1/a6 1/aa
150 -1 0CdAbfeHG 0CDABghef 0CDABgHeF | 0/6 0/6 | 196 0/c6 2/c4 | 8 1/294 1/2a4 1/2a8 | 9 1/294 1/2a8
151 0 0DkHAGJEClFbi 0DkLAhJIeGFbC 0DkLAGJEihFbC 0DgHAlJbCKFIe 0DgHAKJbClFEi 0DgLAKJbihFEC | 5/0 | 158 5/c 5/1 0/e | 197 2/15 4/85 1/14 3/44 5/5 | 198 2/25 4/85 4/86 4/8a 5/5 5/9
152 1 0CdAbgHeFkLiJ 0CEAGBHDFklij 1CIAKjhlfBeDg 1DlGAiJCkeFhb 1DlGAfeCkJIhb 1DlGAFECkjihb 1DgLAiJbkeFhC | 1/0 | 150 0/31 1/3 2/28 | 162 1/55 1/a5 1/a9 1/aa 1/99 | 183 4/64 5/ad 3/6a 3/65 3/66 3/69 3/a9 6/29
153 1 0CdAbkiLJfHeG 0CdAbhiLefKJG | 0/1 | 129 0/3 0/31 0/e | 130 0/5a 0/a5 0/99 | 131 1/4a 0/56 0/5a
154 0 1BAlEDjHGkfic 1BAlHJiKDfEGc 1BAlIgjeKDfHc 1BAjgiKdlecFh 1BAhedjkcLfgI 1BAdcjIlKFeHg 1BAdcjIhgFeLK 1BAdcFEhgjiLK 1CkAGIJDLEFbH 1EihkAjLcbfdG 1EihgAjdcbfLK | 0/1 | 108 7/29 5/32 | 193 3/ea 3/e6 3/d6 3/da | 199 6/98 7/95 7/a5 8/18 4/b8 2/58 2/54 1/92 10/ae 9/7e
155 1 1BAhEDiKcflGj 1BAhJgiecfDLK 1BAdciJkLeFgH 1BAdcFEhgjiLK 1ClAGJIDKFEHb | 1/1 | 114 3/29 2/31 | 164 3/99 3/a5 4/44 4/84 4/88 | 200 0/a6 0/aa 0/66 0/6a
156 0 1BAghjIcdFeLK 1BAghFEcdjiLK 1BAGHjICDFelk 0BAGHijCDeflk 1BAGHFECDjilk 1CDABFEHGjilk 0DEGABJCLkFiH 0DFLAIBKjEhGC 0EkHGAjDClfbi 1EiGHAjCDbflk 1EfiJAbklcDgh | 5/0 | 105 9/b 0/38 | 201 1/a9 1/a5 4/59 4/55 2/54 10/b9 | 202 1/a5 5/95 5/55 6/11 4/95 7/8 10/b5 10/ba 10/b9 2/58 3/5a 10/b6 8/5e 10/76
157 1 0BAljGiEkfdhc 1BAlhIjKdEfGc 0EKjhAIldFcBg 0FHjkGAEBlcdi 0FHekcAJBlGdi 0FKljGAEihdBc 0FKledAJihGBc | 3/2 | 114 2/2a 1/32 | 169 4/f2 0/f5 5/e9 5/d9 5/e6 5/d6 5/da 3/fa 6/d2 | 170 5/e5 5/e9 5/d5 3/f5 3/f9
158 -1 0BAghFEcd 0BAfedchg 0CFAEDBhg | 1/b 1/b | 203 2/38 2/c4 0/f8 0/c3 1/a9 | 204 2/294 0/3e4 2/16 2/3 1/3e8 1/2aa 1/266 1/391 1/16a | 205 0/266 0/2a6 0/296 1/2aa 1/26a 1/166
159 0 0CkAHiGFDelbj 0CFAHkBIDGlej 0CFAHGBEDklij 0DkfAicJleGbh 0EFjiABkldcgh | 2/0 | 10 4/33 3/1e 1/a 0/b 1/38 | 192 2/65 2/55 1/54 | 115 2/55 2/69 2/95 2/a5 2/aa
160 -1 0BAfedcHG 0CEAGBhDf 0CHAFgDeB | 0/3 0/3 | 206 0/a9 1/c4 | 207 0/16a 0/3e8 2/86 2/8a | 208 2/294 1/198 2/86 2/46 1/8a
161 -1 0BAgedHcF 0BAdcfehg 0BAdcfeHG 0CgAhFEbd 0CDABghef 0CEAFBDhg | 5/8 0/a | 91 3/c6 5/c4 2/a9 4/c4 | 127 3/351 3/361 3/391 3/3a1 | 24 2/16a 1/266 1/2aa 0/166 0/16a 0/156 0/1a6 0/266 0/26a 0/256 0/2aa 0/296
162 0 0CEAGBHDFklij 0CEAKBLijghDF 0CIAKgleJBHDf 0CIAKghefBLDJ 0CIAKgHeFBlDj | 3/0 | 209 1/c 1/1 0/3 0/31 | 162 0/55 0/a5 0/a9 0/aa 0/99 | 210 2/80 4/84 4/88
163 1 0BAlfjdIKGeHc 0BAjhKiLdfcEG 0CdAblIJKFGHe 0CdAbjHlFkeig 0CDABjHlFkeig | 3/3 | 55 4/31 1/e 4/3c | 211 4/66 4/55 3/ed 3/ee 0/e4 | 212 2/c8 3/ed 3/dd
164 0 1BAdcjIlKFeHg 1BAdcFEhgjiLK 1CEAGBjDlkfih 1CEAKBjilgfDh 1CIAKgjelBfDh | 4/2 | 108 1/29 0/32 | 213 1/99 1/a5 4/88 2/99 3/89 | 214 1/99 1/a5 4/88 4/44 3/86 3/46 2/66 2/55
165 0 1CiAEDJHGbFlk 0CiAJLhkfbDgE 0DeLAbhKfJIGC | 0/0 | 147 1/11 2/8 | 119 0/66 0/55 0/a5 | 120 0/66 0/55 0/5a 0/99
166 1 1CiAFJDhgbELK 1CiAFJDHGbElk 1CfAIJbHGDElk 1CfAIJbKlDEGh 1DlGAiJCkeFhb 1DlGAfeCkJIhb 1DlGAFECkjihb 1DgLAiJbkeFhC | 0/0 | 77 2/12 3/2 3/28 | 116 0/5 1/55 1/aa | 183 5/64 6/ad 4/6a 4/65 4/66 4/69 4/a9 7/29
167 -1 0BAhFgDec 0BAefcdHG 0BAGHfeCD 0ChAGFEDb 0GhfEDcAb | 0/9 1/3 | 132 1/a9 2/a1 1/f8 1/c3 | 215 1/26a 1/3a1 3/274 0/9a 4/63 | 124 3/1b8 3/5a 3/9a 3/96 3/6a 3/aa
168 1 1BAlhjiKdfeGc 1BAlGjiDkfehc 1BAjKFELihcDG 1BAjKIhLfEcDG 1BAiGFEDkclhj 1BAhKJilcfEDg 1BAfGIcDkElhj 1BADCjIHGFelk 1BAGKjiClfeDh 0CkAJlIHGFDbe 0CkAJgIeLFDbH 0CiAGFEDkblhj | 9/0 | 189 5/34 0/36 8/2c 1/13 0/23 | 216 9/54 2/15 9/64 4/b5 9/98 9/94 9/a4 4/b6 5/91 5/a1 8/8a 8/89 | 217 11/6e 11/6d 7/98 10/28 10/24 10/18 3/24 10/14 6/74
169 0 0BAgKIJclEFDh 0ClAkIJHGEFdb 0CkAGhJDeLFbI 0CkAGLJDihFbE 0CgAKlJbIHFDe 0CgAKHJbElFDi 0CgAKLJbihFDE 0CIAJfeKLBDGH 0EgiKAJblcFDh | 6/0 | 203 6/c 8/31 7/0 0/30 1/2a | 197 3/15 5/85 2/14 4/44 6/5 | 198 3/25 5/85 5/86 5/8a 6/5 6/9
170 1 0ClAGkIDJFHeb 0ClAGhIDeFKJb 0ClAGHIDEFkjb 0CEAFBDLKjiHG 0CEAIBjLKDfHG | 0/0 | 177 4/8 1/28 3/1 | 218 1/84 3/5 2/5c 2/6c 3/9 2/9c 0/54 0/64 0/58 0/68 0/a4 0/94 | 219 2/5c 0/58 0/68
171 0 1ClAkFEHGjidb 1ClAgjIdKFeHb 1CiAfJdLkbEhG 1ChAgJidbfELK 1DEGABJCLkFiH | 0/2 | 106 3/2c 2/16 2/3c 1/2a | 220 4/11 2/55 2/66 2/a5 2/a6 2/5a 2/96 2/95 2/99 | 187 4/11 4/21 4/12 4/22
172 1 1CkAgiJdLeFbH 1ChAgiJdbeFLK 1ChAgFEdbjiLK 1EKhjAIlcFdBg | 2/2 | 77 1/2c 0/3c 0/16 | 127 3/d4 3/d8 3/e4 3/e8 | 126 0/aa 0/a5 0/99
173 -1 0BAgEDhcf 0CgAhfebd 0CfAghbde 0FgHedAbC | 3/3 0/9 | 140 2/ac | 221 0/2d4 0/2e8 0/2e4 0/1d4 0/1e8 | 188 1/3b8 1/223 1/391 1/113
174 0 1EkLhAiJdfGbC 1EkLhAGFdjibC 1EiFhACjdbgLK 1EiFhACLdbkjG | 2/2 | 173 3/b 0/3c 0/3 0/29 | 174 0/99 0/a9 0/a5 0/95 | 175 1/6d 1/5d 1/6e 1/ad 1/9d 0/aa 0/5a
175 1 1DiGAlJCKbFHe 1DiGAFECKblHj 1DiLAgJeKbFHC 1DfGAlbCKJIHe 1DfGAIbCKElHj 1ElHkAGFCjidb 1FiLjKAhgbdEC | 6/2 | 140 5/2b | 193 0/45 0/46 0/86 0/85 | 222 3/44 4/4c 0/45 0/4a 3/88 1/8d 1/4e 1/8e 1/4d 2/9 2/5
176 1 1DEGABjClKfIh 1DEGABHCFjilk 1DELABKhgjiFC | 2/0 | 223 2/c 0/2 1/3 1/29 | 133 1/55 1/99 1/5a | 134 1/55 1/a5
177 -1 0BAhGfeDc 0DfhAGbEc 0DCBAfehg | 2/c 2/c | 224 0/e1 2/a1 2/c4 | 225 2/294 2/264 2/264 2/241 2/1a4 2/1a4 2/281 1/63 | 217 0/191 0/1a1 0/1d8 1/1f4 1/2f4 1/1f8 1/1f8 1/2f8 1/ba
178 0 1BAlHFEKDjiGc 1BAjFiDKlecGh 1BAghFEcdjiLK 1CgAhiJbdeFLK 1CdAbijkLefgH 1DlgAJicKfEHb 1DcbAijlKefHg 1EihkAJLcbFdG 1EFHGABDCjilk 1EFHKABlCjiDg | 3/2 | 177 6/1e 5/16 8/3 | 201 2/a9 2/a5 0/59 0/55 9/45 4/6e | 136 2/95 2/a5 1/59 1/a9 3/46 1/99 3/86 7/75 3/89 7/79 1/69 1/65 3/49
179 1 1BAhKFELcjiDG 1BAeJcihgfDLK 1DiGAlJCKbFHe 1DiGAFECKblHj 1DiLAgJeKbFHC 1DfGAlbCKJIHe 1ElGIAjCKDfHb | 1/1 | 224 0/9 1/14 3/e | 193 2/45 2/46 2/86 2/85 | 222 5/44 6/4c 2/45 2/4a 5/88 3/8d 3/4e 3/8e 3/4d 4/9 4/5
180 -1 0BAhFGDEc 0BAgFhDce 0EgFhACbd | 0/8 2/a | 49 2/e 2/c6 | 226 0/43 1/ca 2/256 2/296 2/213 | 51 2/296 2/16a 2/19a
181 1 1BAlHjGFDkeic 1BAlKjGFiheDc 1BAgHjLcDkeiF 1BAgKjLciheDF 1EfjGAbDIHclk 1FiLgjAdKbeHC 1FhlKGAEbjiDc | 6/2 | 137 0/13 3/9 5/e | 138 2/35 6/9d 2/36 2/3a 4/7c 5/4e | 139 2/3a 1/69 1/a9 1/59 1/6a 0/7a 0/79 0/b9 3/29
182 0 1BAlHikJDeGfc 1BAlHiGFDekjc 1BAlHiKjDegFc 1BAlHIKjDEgFc 1BAgKihcfeLDJ 1BAgKiLcjehDF 1BAgKILcjEhDF | 0/1 | 227 2/3 5/1c 4/14 3/12 1/13 2/29 | 228 1/76 2/56 2/66 2/5a 0/72 | 229 1/79 1/75 1/b9 1/7a 5/26 6/24 2/a5
183 1 1BAlGJhDfKEIc 1BAhKJLicgEDF 1EilGAKDjbhFc 1EihKAGFcblDj 1EflGAbDjKhIc 1FilKhAJebGDc 1FilKGAEjbhDc 1FGlKJABihEDc | 6/2 | 206 1/14 0/30 | 221 7/a1 7/51 7/91 7/a2 7/52 | 139 4/5c 5/69 5/59 5/a9 5/65 3/ad 3/6d 3/6e 2/6d
184 -1 0CdAbfeHG 0CdAbGhEf | 0/6 0/6 | 196 0/c6 1/c6 | 230 0/236 0/136 0/13a 0/266 | 231 0/236 0/136 0/113 0/13a 0/266
185 0 0CdAbkJILGFeH 1CdAbijHGeflk 0CdAbihkfeLgJ 0CdAbGkEihLfJ 1CdAbJkLihEfG | 2/3 | 191 1/3e 3/3c 4/16 | 192 2/a6 2/aa 0/54 | 115 2/aa 2/69 2/a9 2/a5 2/55
186 1 0CdAblIJKFGHe 0CdAbkHiFgLeJ 1CdAbjiHGfelk 0CdAbjHlFkeig 0CdAbgiekfLhJ | 3/3 | 191 2/3e 1/3c 3/2b | 162 4/aa 4/a5 4/95 4/55 4/99 | 212 0/c8 3/ed 3/dd
187 1 1BAFHjClDkeig 1BAFKjCliheDg 1BAGJliCkfDhe 1BAIKjhlfCeDg | 3/2 | 232 0/29 2/34 0/3 3/28 | 233 3/88 3/44 2/91 0/55 1/86 1/46 | 200 0/a9 0/aa 0/99 0/9a
188 1 1BAEGCiDkflhj 1BAFHJCLDkEiG 1BAHJkIlCFDeg 1BAIKJhLfCEDG | 0/2 | 234 0/16 0/3 3/0 2/30 | 220 1/11 0/aa 0/66 0/5a 0/56 0/a5 0/96 0/9a 0/99 | 187 1/11 1/12 1/21 1/22
189 -1 0CfAEDbhg 0CfAGhbDe 0DeFAbChg 0EfhgAbdc 0FehgbAdc | 2/c 0/c | 189 4/ec 3/7a 3/ec 4/2b 3/2b | 216 2/2b8 2/2b8 2/1b8 2/291 2/274 2/278 2/178 2/251 4/193 4/293 3/2a3 3/263 | 235 1/96 1/161 1/1a1 1/1b8 1/191
190 0 1EihgAjdcbfLK 1EiHGAjDCbflk 1FiHkGAECbldj 1FiHgKAdCblEj 1FiLkGAEjbhdC 1FiLgKAdjbhEC 1FeHgbAdCKlIj 1FeLkbAIjGhdC 1FElgBAdKjiHc 1FEHKBAlCjiDg 1JiLkGhEfbAdC | 10/1 | 189 8/23 0/1e 1/b 9/2c 0/b | 236 4/ad 4/9d 6/cc 2/ed 3/cd 5/8d | 237 4/ad 6/cc 2/dd 7/6c 7/5c 5/8d
191 -1 0BAdcghef 0CdAbghef 0CdAbGhEf | 0/b 0/b | 238 2/c6 0/a9 | 8 1/296 1/2a6 1/2aa | 9 1/296 1/2aa
192 0 0CFAHkBIDGlej 0CFAHGBEDklij 0ElGHAjCDkfib | 1/0 | 239 2/b 1/3 1/31 0/38 2/39 | 192 1/65 1/55 0/54 | 115 1/55 1/69 1/95 1/a5 1/aa
193 0 1BAjHiGFDeclk 1BAjHiKlDecFg 1BAfHiclDeKJg 1BAfHicJDeGlk | 3/1 | 173 2/34 1/3c 1/3 1/16 | 174 1/66 1/6a 1/5a 1/56 | 175 0/79 0/75 0/b9 0/7a 0/76 1/aa 1/a5
194 0 0CfAJibkLeDgH 0CdAbkJILGFeH 0CdAbihkfeLgJ | 2/3 | 239 0/1c 2/3c 2/31 1/38 0/11 | 192 2/a6 2/aa 1/54 | 115 2/aa 2/69 2/a9 2/a5 2/55
195 1 0CiAJkHlFbDeg 0CDABGIEKFlHj 0CEAGBkDIHlfj 0CEAGBHDFklij | 3/0 | 150 0/31 3/3 1/28 | 162 3/55 3/a5 3/a9 3/aa 3/99 | 240 3/65 3/55 2/54
196 -1 0BAdcFEhg 0CdAbfeHG | 1/6 1/6 | 241 0/a9 1/3a | 230 1/236 1/136 1/13a 1/266 | 231 1/236 1/136 1/113 1/13a 1/266
197 0 0CkAHGjEDlfbi 0DkGAljCIHfbe 0DfgAIbcLEKJH 0EkGiAjCldfbh 0EFjiABkldcgh | 0/1 | 242 4/3e 4/33 2/18 3/2b | 243 0/5d 0/6d 1/5c | 244 0/5e 0/9e 0/6e 0/ae 1/5c 4/f5 1/9c 4/f9
198 1 0ClAHkiJDfGeb 0DlGAkiCJfHeb 0DlGAhiCefKJb 0DgLAhibefKJC 0EFijABlkcdhg 0EIfjAclkBdhg | 3/1 | 85 0/3c 0/e | 151 2/8a 2/49 2/89 2/46 2/86 2/85 | 245 5/f4 4/f9 1/aa 1/6a 0/9a
199 1 1BAlGIjDKEfHc 1BAdciJhgeFLK 1BAdcFEhgjiLK 1BAEKCiljfhDg 1BAFHjCLDkeiG 1CeAHbkLDJIfG 1CeAKbhLfJIDG 1EILgAjdkBfhC 1FiHGjADCbelk 1FiLgjAdkbehC | 3/2 | 189 8/b 0/12 7/38 9/b 0/38 | 154 4/15 1/92 4/26 5/18 5/28 2/99 2/95 2/a5 6/8 8/6e 8/5e | 155 4/19 4/2a 2/99 2/a5 6/8
200 1 1FlHkiAJCeGdb 1FlHkGAECjidb 1FiHedAkCbLgJ 1FiHedAJCbGlk | 1/2 | 232 2/29 0/23 2/3c 1/2b | 233 1/dd 1/ee 0/e6 2/aa 3/d6 3/e6 | 200 2/59 2/55 2/99 2/95
201 0 1BAghjIcdFeLK 1BAghFEcdjiLK 1BAGHjICDFelk 1BAGHFECDjilk 1EiGHAjCDbflk 1EfihAbKdcLGJ | 5/1 | 105 4/b 0/38 | 246 1/a9 1/a5 3/59 3/55 2/54 5/99 | 247 1/95 1/a9 1/a5 3/59 3/55 3/95 5/55 5/65 5/99 0/a8 2/58 4/5e 4/6e 0/68 4/9e 5/66
202 1 1BAghFEcdjiLK 1BADCiHJFeGlk 1BADCGHEFjilk 0BAFHjClDkeig 1BAGKFECljiDh 0ChAKjilbfeDg 1EijhAKLdbcFG 1EiGFADCkblhj 1EfjhAbLdKcIG 1EFhKABlcjiDg 0EFghABcdjiLK 1EHLkAijBfgdC 0FEiKBALjchDG 1GIlKjhAfBeDc | 2/0 | 206 0/29 3/e | 248 4/85 13/98 5/8e 12/15 8/ac 8/9c 9/95 | 249 1/51 10/a5 6/5d 7/ad 7/ae 7/6e 11/a6 8/6c 6/6e
203 -1 0BAghFEcd 0BAfedcHG 0BAdcfehg 0BAdcfeHG 0BAFHgCeD | 1/3 1/3 | 241 3/a9 0/c3 | 23 3/166 3/16a 2/391 2/266 2/2aa 4/198 4/154 4/168 4/2a 4/16 4/1a | 24 3/16a 2/266 2/2aa 4/2a4 4/294 4/2a8 4/1a4 4/264 4/254 4/268 4/154 4/168
204 0 1BAjhFEidgcLK 0BAifJdKLcEGH 1BAghIJcdEFLK 1BAdcijklefgh 1BADCijHGeflk 1BAFEDCHGjilk 1BAFIjClKDeHg 0BAFKiCjLegDH 1BAJIfeHGDClk | 5/0 | 196 8/30 7/c | 250 0/a5 0/a9 2/a0 4/5a 0/a6 5/55 3/fa 6/84 1/51 | 205 4/99 4/9a 4/5a 5/55 5/95 5/a9
205 1 1BAlhIjKdEfGc 1BAghiJcdeFLK 1BAghFEcdjiLK 1BAFEDCHGjilk 1BAFJiCHGeDlk 1BAIJfekLCDgH | 3/0 | 180 5/10 4/21 0/32 | 251 2/a9 2/a5 4/52 3/55 3/99 3/a9 1/a2 | 205 2/99 2/a9 2/a5 3/55 3/95 3/a9
206 -1 0BAgedHcF 0ChAgFEdb | 1/a 0/a | 252 1/3a 0/5a 0/f8 | 253 1/391 1/296 1/3b8 0/1aa 0/196 0/19a 0/2aa 0/296 | 254 1/25a 1/29a 1/296 1/26a 1/2aa 1/3b8 0/266
207 0 1BAjiFEhgdcLK 1BAdcFEkljigh 0CdAbkJILGFeH 0CdAbihkfeLgJ | 3/3 | 241 0/29 1/33 | 192 3/a6 3/aa 2/54 | 115 3/aa 3/69 3/a9 3/a5 3/55
208 1 0CkAfldJIHGbe 0CeAgbHdFkLiJ 0CdAblIJKFGHe 0CdAbjHlFkeig 0CdAbgiekfLhJ | 3/3 | 206 0/2a 1/31 | 162 4/aa 4/a5 4/95 4/55 4/99 | 212 2/c8 3/ed 3/dd
209 -1 0BAhgFEdc 0BAefcdhg 0CDABghef 0CEAFBDhg | 1/b 1/b | 241 3/52 0/c3 | 8 2/294 2/2a4 2/2a8 | 9 2/294 2/2a8
210 1 0CiAFJDLKbEHG 0CdAbliJkfGhe 0CdAbgiekfLhJ | 2/3 | 255 1/2e 0/1 1/23 | 162 2/aa 2/a5 2/95 2/55 2/99 | 256 2/a6 2/aa 1/ea
211 0 0CiAkGhEfbLdJ 0CiAkGHEFbldj 0CdAbkjIlGfeh 0CdAbGjElkfih 0HIledJkABFgc | 3/3 | 238 4/32 1/2b | 194 2/dc 3/ed 3/dd | 257 0/a5 3/ed 0/69 3/ee 0/66 0/65 0/55
212 1 0CeAJbiLkfDhG 0CdAbliJkfGhe 0CdAbgiekfLhJ | 2/3 | 258 1/2e 0/1c | 162 2/aa 2/a5 2/95 2/55 2/99 | 256 2/a6 2/aa 1/ea
213 0 1BAdcjIlKFeHg 1BAdcFEhgjiLK 1CFAHIBKDElGj 1EiGkAhCfbLdJ 1EiGJAkCLbDfH | 3/1 | 108 1/29 0/32 | 259 1/99 1/a5 3/95 3/55 3/99 | 260 1/99 1/a5 3/55 2/44 2/88 4/15
214 1 1BAdciJkLeFgH 1BAdcFEhgjiLK 1CFAHJBLDkEiG 1CIAKJhLfBEDG 1EHLgAIdBFkjC 1FiekcAlJbHdg 1FiHkgAeCbLdJ 1FiHkGAECbldj | 6/1 | 114 1/29 0/31 | 261 2/21 2/11 5/fa 5/f9 5/f6 5/f5 3/0 | 262 4/a4 4/94 4/98 1/a5 2/11 5/f9 6/99 7/dd
215 0 1BAifJdhgcELK 0BAgfIdclEKJh 0BAgKIHcFElDj 1CkAGJiDLfEbH 1GkJfidAleCbh | 4/3 | 147 2/38 1/22 | 97 3/25 3/15 3/19 3/2a 3/1a | 48 0/a2 0/91 0/a1
216 0 0BAjEDHkFlcgi 1BAjHFEkDlcgi 0BAjIlHkFDcge 1BAjKFEiLgcDH 0BAfEDckihLgJ 0BAfEDckJlHgi 0BAfIlckJDHge 1BAfKJciLgEDH 1EihkAjLcbfdG 1EihgAjdcbfLK 1EiHGAJDCbFlk 1EiLGAJDkbFhC | 0/2 | 255 1/13 10/3 9/b | 263 3/19 3/25 2/74 5/72 6/70 | 264 3/15 1/b5 0/b5 2/b8 0/79 0/b9 5/b2 5/72 6/b0 4/32 10/55 10/59 11/29 9/ae 8/7e 7/12
217 1 0BAhGJlDcKEIf 0BAhGJKDclEFi 1BAhKIjlcEfDg 0ClAiJGFKdEHb 0ClAfJdIKGEHb 0CkAedILJFHbG 1CiAgJLdKbEHF 0ChAedILbFKJG 1CeAgbidKfLHJ | 5/0 | 265 6/6 0/2 5/a 2/38 5/38 | 266 4/c8 3/c5 3/c9 7/44 2/a8 2/98 7/84 1/91 1/61 0/50 8/4a 5/54 5/64 6/49 5/94 5/a4 | 267 7/44 6/86 7/48 6/85 5/54 5/58
218 0 0DigAKJcLbFEH 0DEFABCkljigh 0DEFABCKljiGh 0DEJABiKlfCGh 0DGLAijBkefhC 0DGLAiJBkeFhC 0FHiEDAkBclgj 0FHeIcAkBDlgj 0FLiEDAkjchgB 0FLeIcAkjDhgB 0GklfIdAJEHbc 0GIFjkCAlBdeh | 10/2 | 268 4/1c 10/3a 2/21 | 269 6/75 6/79 6/b9 6/7a 6/b6 6/76 | 270 7/b8 3/42 9/38 5/21 1/a5 4/2a 0/15 0/16 4/29 8/35 6/75 6/b5 11/e8 11/d8
219 1 0DEFABCLkjihG 0FKjEDAlihcBg 0FKeJcAlihDBg | 1/2 | 82 0/11 2/34 | 89 1/55 1/a5 1/5a 1/66 | 90 1/95 1/a5
220 0 1BAFHiCkDelgj 1FlHkGAECjidb 1FlHgjAdCKeIb 1FiEgCAdjbhLK 1FiEgCAdKblHj 1FiLjKAhgbdEC 1FhLkjAIbGedC 1FhLkGAEbjidC 1GiLkJhAfbEdC | 0/2 | 252 5/e 0/16 8/3 | 236 7/ad 7/9d 2/cc 1/ed 4/cd 3/8d | 237 7/ad 2/cc 1/dd 6/6c 6/5c 3/8d
221 0 1CkAGfeDlJIbh 1CkAGFEDljibh 1CkAGJiDlfEbh 1CgAKfeblJIDh 1CgAKFEbljiDh | 3/2 | 118 4/e 2/16 2/3c | 271 2/9a 2/aa 2/99 2/95 2/a5 | 272 1/6e 0/58 3/88 2/66
222 1 1BAljGiEkfdhc 1BAjEDiLkfchG 1BAiHjGFDcelk 1BAiKjLhgceDF 1BAgedickfLhJ 1BADCkiLJfHeG 1BADCkIlJFHeg 1BADCjgfKLeHI 1BADCjGFKleHi 1CiAedJLKbFHG 1CgAhJIbdFELK | 3/1 | 206 5/14 0/33 | 273 4/b1 1/35 6/60 6/a0 0/fa 7/8 | 274 2/7a 2/79 8/89 5/12 10/84 9/4a
223 -1 0BAhgFEdc 0CfAhgbed 0CDABfehg 0CEAGBhDf | 2/c 1/e | 65 3/c4 1/f2 1/c6 | 275 0/3d4 0/296 0/3d4 2/254 2/264 3/86 3/46 | 115 1/2aa 1/1a6 1/29a 1/296 1/156
224 -1 0BAhEDgfc 0BADCgHeF 0BADCfeHG | 1/1 1/2 | 276 2/a1 1/a1 | 151 0/2a1 0/251 0/261 0/191 0/1a1 0/161 | 257 1/294 1/86 1/1a4 1/46 1/264 1/2a4 1/2a8
225 0 0BADClkIJGHfe 0BADClHjFKgIe 1BADClIjKFgHe 1BADCjIKLFeGH 1BADChILeFkjG 0BADChLIeGkjF 1BADCFEKLjiGH 0CiAhLjkdbfgE | 0/0 | 258 7/39 3/8 | 277 6/5 1/44 1/84 5/14 4/14 2/44 | 278 5/28 5/24 4/28
226 0 0CiAEDjklbfgh 0DiEACJkLbFgH 0EGjhALBdkciF 0EKjhALidgcBF 1EKigAJdLcFBH | 3/2 | 258 0/39 4/21 | 83 3/95 3/a5 | 84 1/15 1/16 2/79 3/99 3/a5 3/5a
227 -1 0CgAhfebd 0CgAHfebD 0CDABgHeF 0DgFAhCbe 0DfHAgbeC 0EfGhAbCd | 3/3 0/e | 77 1/e4 5/e 5/a3 | 279 0/2a6 0/266 0/296 0/25a 4/23 2/141 | 188 0/3b8 0/223 0/391 0/113
228 0 1DfGAJbCLkEiH 1EkFhACLdjibG 1EkJhAiLdfCbG 1EgFhACbdjiLK 1ELihAJkdcFgB | 3/2 | 280 1/b 0/9 | 281 2/99 2/95 2/a5 | 282 4/b1 2/66 2/56 1/6e 4/72
229 1 1DiGAlJCKbFHe 1DiGAFECKblHj 1DiLAgJeKbFHC 1DfGAlbCKJIHe 1ElGIAjCKDfHb 1EKhjAILcFdBG 1JlIkfeHGCAdb | 6/2 | 258 0/6 5/12 | 193 0/45 0/46 0/86 0/85 | 222 3/44 4/4c 0/45 0/4a 3/88 1/8d 1/4e 1/8e 1/4d 2/9 2/5
230 0 1BAdcljKIHfGe 1BAdcigfLeKJH 1BAdciKjLegFH 0BAdcgHeFKlIj | 0/2 | 283 2/3 2/29 2/16 | 228 1/62 2/56 2/66 2/5a 0/d8 | 153 3/d8 3/d4
231 1 1BAdckiLJfHeG 1BAdcjgfKLeHI 1BAdcjHlFkeig 1BAdcjLiKgeHF 0BAdcgHeFkLiJ | 0/1 | 284 3/3 2/33 0/31 3/29 | 31 4/72 4/71 | 285 1/58 1/98 3/59 3/99 3/5a 0/72
232 -1 0CfAhGbEd 0CfAGhbDe 0CeAgbhdf 0CDABgHeF | 2/e 0/c | 238 3/c4 2/ac | 162 2/2aa 2/296 2/196 2/156 2/19a | 235 1/96 1/161 1/1a1 1/1b8 1/191
233 0 1CEAGBJDLkFiH 1CIAKgJeLBFDH 1EifkAcJlbGdh 1EiFkACHGbldj 1FGLjIABkEdhC 1GifkJcAlbEdh | 3/2 | 55 2/33 5/33 1/0 | 261 0/21 0/11 5/fa 5/f6 5/f9 5/f5 1/0 | 286 4/64 4/68 0/21 0/22 2/fa 1/0
234 -1 0ChAfGdEb 0CeAgbhdf 0CdAbghef 0EhFgACdb | 1/e 0/c | 206 3/a3 0/c6 | 162 1/2aa 1/296 1/196 1/156 1/19a | 9 2/296 2/2aa
235 1 0DgLAJKbihEFC 1DeGAblCKJIHf 1DeGAbJCKlFHi 1DeHAbJlCkFig 1DeLAbJiKgFHC | 0/0 | 114 1/28 4/c | 271 3/56 3/55 3/66 3/a6 3/a5 | 287 1/48 1/88 2/49 2/4a
236 0 1CkAGfeDLJIbH 1CkAGJiDLfEbH 1CdAbIjKlEfGh 1CEAKBJiLgFDH 1DlHAIjKCEfGb 1FKjgIAdlEcBh | 2/2 | 280 3/4 4/a | 97 1/25 1/15 1/19 1/2a 1/1a | 288 3/1 3/2 5/d8 5/d4 0/18 5/e4
237 1 1ClAGfeDKJIHb 1CdAbJiLkfEhG 1CEAGBIDKFlHj 1DcbAiJlKeFHg 1DcbAfelKJIHg 1FLigJAdkcEhB | 1/2 | 289 0/2 2/2 | 290 4/a8 4/68 1/55 1/95 1/a5 1/66 1/69 5/b1 1/99 | 291 4/98 3/95 1/66 3/99
238 -1 0CdAbfeHG 0CDABgHeF | 0/6 0/6 | 196 0/c6 1/c4 | 230 0/236 0/136 0/13a 0/266 | 231 0/236 0/136 0/113 0/13a 0/266
239 -1 0BAeGchDf 0CDABghef 0CFAEDBhg 0EfghAbcd 0EFhGABDc | 0/3 2/8 | 105 3/ec 4/43 | 8 1/294 1/2a4 1/2a8 | 9 1/294 1/2a8
240 1 0CEAGBkDIHlfj 0CEAGBHDFklij 0FlHGjADCkeib | 1/0 | 258 0/a 2/b | 162 1/55 1/a5 1/a9 1/aa 1/99 | 256 1/65 1/55 0/54
241 -1 0BAdcgHeF 0BAdcfeHG | 0/9 0/a | 276 1/a9 0/a9 | 31 0/1ca 0/1c6 | 153 0/361 0/351
242 -1 0BAghfecd 0BAfedcHG 0DehAbGFc 0FgHedAbC | 1/3 1/3 | 292 3/a3 3/e | 277 0/3e8 3/113 3/213 2/2f8 2/2f8 3/113 | 278 2/1f4 2/2f4 2/1f4
243 0 0CkAHGJEDlFbi 0CgAHKJbDlFEi 0EFjiABkLdcgH | 0/0 | 258 2/13 1/21 | 293 0/65 0/55 1/45 | 294 0/65 0/55 0/95 0/a5 0/aa 0/99
244 1 0ClAHkIJDFGeb 0ClAKhIJeFGDb 0CgAHkIbDFLeJ 0CgAKhIbeFLDJ 0EFijABlKcdHg 0EFijABLKcdHG 0EIfjAclKBdHg 0EIfjAcLKBdHG | 3/0 | 258 7/a 4/23 | 295 1/84 4/e5 5/55 5/95 7/68 2/28 2/24 6/e8 | 296 0/58 0/68 0/a8 0/98
245 1 0CeAJbIlkFDhg 0EIfjAcLKBdHG 0FHjkGAEBlcdi 0FHjkLAiBgcdE 0FKljGAEihdBc | 2/2 | 258 1/a 0/38 | 269 3/75 3/79 3/b9 3/7a 3/b6 3/76 | 170 4/e5 4/e9 4/d5 2/f5 2/f9
246 0 1BAghjIcdFeLK 1BAghFEcdjiLK 1BAGHjICDFelk 1BAGHFECDjilk 1EiGHAjCDbflk 1EfGhAbCdkLiJ | 5/1 | 105 4/b 0/38 | 246 1/a9 1/a5 3/59 3/55 2/54 5/99 | 247 1/95 1/a9 1/a5 3/59 3/55 3/95 5/55 5/65 5/99 0/a8 2/58 4/5e 4/6e 0/68 4/9e 5/66
247 1 1BAlhFEKdjiGc 1BAghiJcdeFLK 1BAghFEcdjiLK 1BAGHiJCDeFlk 1BAGHFECDjilk 1BAGKFECljiDh 1EiGkAHCFbldj 1EiLkAHjFbgdC 1EfGhAbCdKlIj 1EFlGABDKjiHc 1EFhKABlcjiDg 1EFhKABLcjiDG 1EIhKAjLcBfDG 1EIHkAjLCBfdG 1EILgAjdKBfHC 1JiLkgHeFbAdC | 15/1 | 177 0/23 14/28 9/3 | 297 5/85 4/55 7/ad 8/cc 6/dd 11/15 10/95 9/95 | 298 2/a9 2/a5 4/55 15/99 15/a5 3/51 1/a1 9/59 11/29 13/54 12/24
248 0 1BAgKFEcljiDh 1CkAGJiDLfEbH 0DEHABjKClfGi 0ElHGAjDCkfib 1EiFjACkLbdgH 1EiJfAdkLbCgH 1EFlgABdKjiHc | 4/2 | 280 2/21 3/b | 97 1/25 1/15 1/19 1/2a 1/1a | 136 0/95 0/a5 5/a6 5/56 4/6e 5/66 4/6d 6/d5 4/9d 6/d6 5/96 5/9a 4/9e
249 1 1CiAFjDHGbelk 0EFghABcdjiLK 1EGHkAIBCFldj 1EKLgAIdjFhBC 1FijkHAlEbcdg 1FiekcAlJbHdg 1FieJcAHGbDlk 1FiJedAlKbCHg 1FiLJgAeKbDHC | 6/1 | 241 3/28 1/31 | 273 2/e4 7/ca 5/f6 5/f5 8/5 4/fd | 48 0/5d 0/6e 0/5e
250 0 1BAihFEjdcgLK 1BAihJgfdcELK 1BAghijcdefLK 1BAghFEcdjiLK 1BAgfJdcihELK 1BAFEDCHGjilk 1BAGHijCDeflk 1CiAgKjdlbfEh 0ElGHAjCDkfib | 5/0 | 280 7/2e 8/b | 101 0/a6 0/a5 0/a9 1/a1 4/a1 6/5a 2/aa | 205 3/99 3/a9 3/a5 5/55 5/95 5/a9
251 0 1BAghjIcdFeLK 1BAghFEcdjiLK 1BAgEDKcljiFh 1BAFEDCHGjilk 1BAFIjClKDeHg 1BAJIfelKDCHg 1EiGHAJCDbFlk | 3/0 | 61 6/3 6/29 0/38 2/29 | 299 1/a5 5/40 3/55 3/99 3/a9 4/84 | 205 1/99 1/a9 1/a5 3/55 3/95 3/a9
252 -1 0BAhgFEdc 0CgAedHbF 0CdAbfehg | 1/c 2/e | 300 0/a9 0/f8 1/c6 1/f2 | 275 0/3d4 0/296 0/3d4 2/256 2/266 1/3b4 1/3b8 | 301 0/391 1/361 1/3b4 1/374
253 0 1BAihLjKdcfGE 0BAigKLdjchEF 0BAdciHkFelgj 1CkAhfeLdJIbG 1CkAhFELdjibG 1CkAhJiLdfEbG 1CgAhfebdJILK 1CgAhFEbdjiLK | 0/1 | 252 1/e 0/29 2/3e | 271 5/9a 5/aa 5/99 5/95 5/a5 | 272 4/6e 3/58 6/88 5/66
254 1 0BAjgLkdIHcfE 0BAjgLhdfKcIE 0BAjgLKdihcFE 0BAhfldJcKGIe 0BAhfgdecKLIJ 0BAdcjHlFkeig 1CiAedJkLbFgH | 2/2 | 252 2/e 6/16 5/3e | 169 3/d0 5/f5 1/94 1/98 1/64 1/68 1/58 4/50 0/78 | 170 1/a4 1/94 1/a8 4/a0 4/60
255 -1 0BAfGhcDe 0DCBAfehg 0FehgbAdc | 0/3 1/c | 302 2/e3 1/a1 1/c4 | 303 1/294 1/264 1/264 1/1a4 1/1a4 1/281 | 304 0/aa 0/6a 0/66
256 1 0CEAGBkDIHlfj 0CEAGBHDFklij 0FlHGjADCkeib | 1/0 | 258 0/a 2/b | 162 1/55 1/a5 1/a9 1/aa 1/99 | 256 1/65 1/55 0/54
257 1 0CdAblkHGJIfe 0CdAblIJKFGHe 0CdAblJKihFGe 0CdAbjHlFkeig 0CdAbiHkFeLgJ 0CdAbiHJFeGlk 0CdAbghefJILK | 3/3 | 305 0/2a 5/2e 4/31 5/23 4/3c | 306 0/e4 1/c4 5/d6 5/da 3/ed 3/ee 6/88 2/c6 | 212 1/c8 3/ed 3/dd
258 -1 0BAfGhcDe 0BAfHgceD | 0/3 1/3 | 105 1/78 0/78 | 307 1/96 1/aa 1/66 | 304 0/aa 0/6a 0/66
259 0 1BAdcjIlKFeHg 1BAdcFEhgjiLK 1CfAhkbLdJIeG 1CfAhgbedJILK 1CfAhJbLdkEiG | 3/2 | 108 1/29 0/32 | 213 1/99 1/a5 3/88 4/99 2/98 | 214 1/99 1/a5 3/88 3/44 2/68 2/64 4/66 4/55
260 1 1BAdciJkLeFgH 1BAdcFEhgjiLK 1CfAhgbedJILK 1CFAHjBlDkeig 1CIAKjhlfBeDg 1ElGFADCkjihb | 4/2 | 114 1/29 0/31 | 213 1/99 1/a5 2/88 3/66 5/9d | 214 1/99 1/a5 2/88 2/44 5/6d 5/6e 3/99 3/aa
261 0 1BADCkjIlGfeh 1BADCiHkFelgj 1ClAkijHGefdb 1ClAgijdKefHb 1CiAfJdklbEgh 1ChAgijdbefLK 1CdAbijklefgh | 1/2 | 289 2/3e 6/3e | 308 4/ea 4/e9 4/e5 4/e6 5/8e 5/4e | 309 2/de 1/95 1/99 1/55 1/69 1/a9 1/a5 1/aa 6/dd 3/ce 0/a8 0/64
262 1 1BAhFjDicgeLK 1BAhFjDKcleGi 1BAhIjlKcDeGf 1BAdcFEhgjiLK 1BADCjHlFkeig 1CkAgjidLfebH 1CeAgbJdLkFiH 1CEAGBIDKFlHj | 0/1 | 280 2/38 5/1e | 164 3/99 3/a5 7/44 7/84 7/88 | 310 4/99 0/29 1/a9 1/69 1/6a 2/a8 6/99 2/68
263 0 1BAiGJkDlcEfh 1BAiKFEjlcgDh 0CkAiGjELdfbH 0DkfAicJLeGbH 0DfJAibKLeCGH | 2/1 | 108 1/29 0/31 | 243 2/5d 2/6d 3/3a | 244 2/5e 2/9e 2/6e 2/ae 3/3a 4/a 3/36 4/9
264 1 1BAjGFEDklchi 1BAiKFELjchDG 0ClAJkIHGFDeb 0CgAedibKfLHJ 0CgAEDIbLFkjH 0CgAJkIbLFDeH 0DliAjGFKceHb 0DlfAjcIKGeHb 0DiFAjCLKbeHG 0DiFAJCLkbEhG 1EFHGABDCjilk 1EIHGAjDCBflk 1EILgAjdkBfhC 1FiHGjADCbelk 1FiLgjAdkbehC 1FhiKjAlbceDg | 2/0 | 189 8/9 11/12 12/38 14/b 11/38 | 311 2/54 1/15 0/b5 8/e 6/6e 15/ae 4/2c 13/6e 13/5e 10/55 10/95 5/24 | 312 2/98 2/a8 6/5d 7/5c 3/4a
265 -1 0BAhEDgfc 0ChAgfedb 0DgEAChbf 0DeFAbChg 0EghfAdbc | 1/e 2/3 | 268 3/e4 2/23 4/ec | 151 0/2a1 0/251 0/261 0/191 0/1a1 0/161 | 187 1/3b8 1/378 1/3b4 1/374
266 0 0BAgKIjclEfDh 0DEFABCKljiGh 0DGLAiJBkeFhC 0EkiGAjDlcfbh 1EiHGAJDCbFlk 1EiLGAJDkbFhC 0EgiKAjblcfDh 0EGLkAjBihfdC 0EKHgAjdClfBi 0FiEjCAklbdgh 1FEjKBAiLgcDH 0FHjEDAkBlcgi 0FHjIlAkBDcge 1GIFkjCAlBedh 0GIFedCAlBkjh 0GIJedkAlBCfh | 15/2 | 177 0/38 2/14 4/3 | 313 2/12 1/85 7/99 9/ed 10/25 11/75 10/26 10/29 11/b5 12/74 | 314 14/e8 14/d8 2/21 6/ae 4/55 4/59 5/29 13/e8 10/15 3/7e 8/c6 12/b8
267 1 0EljGAiDkfchb 1FlhiJAKcdEGb 0FhiKjAlbceDg 1FghiJAbcdELK 0FHiEDAlBckjg 0FKiEDAljchBg | 5/2 | 105 4/13 2/39 | 315 2/9e 1/d5 0/bd 4/b5 3/95 3/65 5/65 5/95 5/a5 5/5a | 316 5/a9 5/a5
268 -1 0BAfHgceD 0CeAFbDHG 0DeFAbChg | 1/4 0/3 | 43 2/2c 0/78 0/43 | 307 0/96 0/aa 0/66 | 48 1/174 1/1b8 1/178
269 0 0FGEjCABLkdiH 0FGIjkABLCdeH 0FKIjgAeLCdBH 0GlfkicAJeHdb 0GhjkiLAbecdF 0GhfkicAbeLdJ | 3/3 | 317 5/1e 0/e | 318 2/44 4/be 3/fa 1/54 1/64 1/58 | 296 1/58 1/68 1/a8 1/98
270 1 0CkAijHLFdebG 0CiAgjLdkbehF 0CiAFJDlKbEHg 0DihAjKlcbeFg 0EFigABdjchLK 0EFiGABDKclHj 0EHFkAClBjidg 0EHIkAjlBCfdg 0EIHjAkLCBdfG 0FEjiBAlKdcHg 0FGEiCABKdlHj 0FLEiCAjKdgHB 0GliFjDAKceHb 0GlfIjcAKDeHb | 0/1 | 258 8/a 3/39 | 319 0/9e 0/6e 11/46 11/49 10/c5 4/65 4/95 5/55 9/e5 2/46 2/49 12/ae | 320 11/85 6/d5 1/ad 13/5c 3/ad 12/5d 12/5e 7/d4 6/d6
271 0 1EiHkAlJCbGdf 1EiHkAGFCbldj 1EiLkAhJfbGdC 1EiLgAhdfbKJC 1EiLgAKdjbhFC | 2/1 | 140 1/2b | 141 2/59 2/a9 2/99 2/a5 3/89 1/dd 0/d9 | 142 2/5a 2/99 2/66 3/8a 2/55 1/dd 4/8d
272 1 1BAlGJhDfKEIc 1BAhKJLicgEDF 1BAFHJCLDkEiG 1FiHgkAdCbLeJ | 3/1 | 206 1/14 0/30 | 220 2/11 3/55 3/99 3/a5 3/a9 3/5a 3/69 3/65 3/66 | 187 2/11 2/12 2/21 2/22
273 0 1BAFKiCjLegDH 1ClAkIjHGEfdb 1CiAfJdklbEgh 1ChAgijdbefLK 1ChAgIJdbEFLK 1DlHAIJKCEFGb | 1/2 | 206 4/28 0/c | 308 2/ea 2/e9 2/e5 2/e6 3/8e 3/4e | 187 5/44 5/48 5/84 5/88
274 1 1DeGAblCKJIHf 1DeGAbJCKlFHi 1DeLAbJikgFhC 1ELjgAidkfchB 1ELjgAIdKFcHB 1FLiKjAhgceDB | 5/1 | 280 2/1c 3/39 | 97 4/58 4/54 4/64 4/a8 4/a4 | 287 0/48 0/88 1/49 1/4a
275 0 0BAjiFEKLdcGH 1BAhgFEdcjiLK 1BAdcijhgefLK 0BADCkhIfGLeJ 0BADCgHeFKlIj 0CdAbkjIlGfeh 0CdAbGjElkfih | 6/3 | 21 1/29 1/3c 0/e 2/29 | 194 5/dc 6/ed 6/dd | 210 3/20 4/84 4/88
276 -1 0BAdcgHeF 0CdAbGhEf | 0/9 0/a | 184 1/c6 0/a9 | 31 0/1ca 0/1c6 | 153 0/361 0/351
277 0 1BADCijHGeflk 0CkAiGjEldfbh 0CkAedjIlGfbh 0DgfAIcbLEKJH 1DfgAIbcLEKJH 1EkGiAjCldfbh | 1/3 | 321 0/29 1/2b 5/3e | 322 1/dd 1/ed 2/dc | 323 0/99 1/ee 3/14 4/14 5/ee
278 1 0DliAJGFKcEHb 0DlfAJcIKGEHb 1DilAJGFKbEHc | 0/0 | 255 1/a 2/3 1/38 | 324 0/55 0/99 0/65 0/a9 0/aa | 325 0/95 0/55 1/54
279 0 0BAFHkCIDGlej 0BAFHgCeDKlIj 0BAGIklCJDHef 0BAGIkLCjDheF 1ClAHIJKDEFGb 1CdAbijHGeflk | 2/0 | 289 5/3e 4/2 | 318 1/44 3/14 2/50 0/54 0/64 0/58 | 296 0/58 0/68 0/a8 0/98
280 -1 0BAgEDhcf 0BAeGchDf | 1/3 0/9 | 326 0/43 1/29 1/78 1/43 1/e1 | 221 0/2d4 0/2e8 0/2e4 0/1d4 0/1e8 | 327 0/291 1/96 1/aa 1/83 1/1e4
281 0 1EiLhAkJdbGfC 1EiLhAgfdbKJC 1EiLhAKjdbgFC | 0/1 | 283 0/3 0/16 0/29 | 228 1/89 0/95 0/99 0/a5 2/8d | 328 1/86 1/8a 1/46 1/85 1/89 2/8d 0/5a
282 1 1EKjhAiLdfcBG 1FiLgkAdJbHeC 1FiLghAdebKJC 1FiLJgAeKbDHC 1GIlfjdAKBeHc | 1/1 | 284 1/3 3/c 4/32 1/29 | 281 0/99 0/95 0/a5 | 285 2/85 2/89 1/95 1/99 1/a5 4/d8
283 -1 0CgAhfebd 0EfGhAbCd 0HgFedCbA | 2/3 0/e | 292 2/a3 2/e | 329 2/113 2/213 1/361 | 188 0/3b8 0/223 0/391 0/113
284 -1 0ChAgfedb 0ChAgFEdb 0FEhgBAdc 0GhEfCdAb | 0/e 3/3 | 108 1/ac 3/c6 | 330 1/236 2/3c1 0/3b8 0/19a 0/15a | 187 0/3b8 0/378 0/3b4 0/374
285 1 1DeHAbkLCJIfG 1DeHAbJLCkFiG 1FkEgCAdLjibH 1FkJgiAdLeCbH 1FhEgCAdbjiLK 1FLigJAdkcEhB | 4/2 | 331 2/b 1/9 3/3 | 281 3/66 3/56 3/5a | 332 1/1a 2/9d 1/19 3/99 3/95 3/a5 0/18 5/b1 4/8d
286 1 1BAhEDiKcflGj 1BAhJliKcfDGe 1BADCliJkfGhe 1BADCjhlfKeIg 1ClAkjiHGfedb 1CdAbjilkfehg | 3/2 | 289 4/3e 5/3e | 233 3/88 3/44 1/91 0/55 2/92 2/91 | 200 0/a6 0/aa 0/66 0/6a
287 1 1BAjgLidkfchE 1BAhfjdlcKeIg 1BAhKjGFcleDi 1BAhKjLicgeDF | 3/1 | 333 3/1c 0/39 1/32 3/9 | 334 1/e8 1/e4 1/d8 0/ba 0/7a 0/b9 0/b5 0/75 | 335 2/a9 2/69 1/e8 0/ba 3/2a 0/b6 3/29
288 1 1BAjEDilkfchg 1BAeJcilkfDhg 1BAdckiLJfHeG 1BAdcjgfKLeHI 1BAdcjLikgehF 1BAdcjLiKgeHF | 2/1 | 317 4/39 1/31 | 334 1/b2 1/b1 1/72 0/ba 0/7a 0/b9 0/b5 0/75 | 285 3/58 3/98 5/59 5/99 5/5a 2/72
289 -1 0BAdcghef 0CDABghef | 0/b 0/b | 336 0/a9 1/c4 | 8 1/294 1/2a4 1/2a8 | 9 1/294 1/2a8
290 0 1BAlGHJDEkFic 1BAlKHJiEgFDc 1FiHkGAECbldj 1FiLkGAEjbhdC 1FiLgKAdjbhEC 1FeHgbAdCKlIj 1FeLkbAIjGhdC 1FKjgiAdLecBH 1JiLkGhEfbAdC | 8/1 | 317 1/21 0/31 | 281 7/66 7/56 7/5a | 237 3/ad 5/cc 2/dd 6/6c 6/5c 4/8d
291 1 1BAhGKIDcFlEj 1EiHgALdCbkjF 1FeHgbAdCkLiJ 1FeLkbAiJgHdC | 2/1 | 337 3/3 0/12 3/16 3/29 | 338 1/9d 2/55 2/95 2/65 2/a5 3/99 3/96 3/66 2/66 | 339 0/64 1/9d 2/99 3/99 3/59
292 -1 0ChAfGdEb 0CgAedhbf | 1/e 0/c | 65 0/c6 1/f2 1/c6 | 340 0/3b4 0/374 1/361 1/196 1/19a | 341 0/196 0/19a 0/156 0/296 0/1a6 0/3b4 0/3b8
293 0 0CFAHlBIDGkje 0CFAHGBEDlkji 0EkGHAjCDlfbi | 1/0 | 258 2/b 0/a | 293 1/65 1/55 0/54 | 294 1/65 1/55 1/95 1/a5 1/aa 1/99
294 1 0CFAHkBJDlGei 0CFAHGBEDlkji 0CFAKGBEjlhDi 0CFAKLBijghDE 0CIAKhgfeBLDJ 0CIAKGlEjBhDf | 4/0 | 342 3/c 5/28 1/31 0/6 | 343 2/85 2/45 | 294 1/65 1/55 1/95 1/a5 1/aa 1/99
295 0 0DlfAIcKJEHGb 0EFjKABiLgcDH 0EFHGABDCklij 0EFHKABiCglDj 0FILedAkjBhgC 0GkFjICALEdbH 0GkJfidAleCbh 0HilEDjKAbfGc | 0/0 | 82 4/38 7/b | 343 6/da 6/ea | 344 6/ea 6/e9 5/6c 1/15 3/85 2/55 4/a8 0/54 1/19 2/59 4/98 0/64 0/a4
296 1 0ELFiACjkdghB 0ELIfAdjkCghB 0GlikJHAFcEdb 0HkLJgieAfDbC | 2/2 | 49 0/3c 0/31 | 269 1/a8 1/68 1/64 1/58 1/94 1/98 | 170 3/1a 3/16 3/2a 2/f5 2/f6
297 0 1BAgKFEcljiDh 1BAGHFECDjilk 1ClAHfeKDJIGb 1CdAbiJkLeFgH 1CFAHIBKDElGj 1EiGHAjCDbflk 1EFlgABdKjiHc 1EFHKABlCjiDg | 3/2 | 289 2/2 4/2 | 246 0/a9 0/a5 1/59 1/55 7/45 3/66 | 247 0/95 0/a9 0/a5 1/59 1/55 1/95 3/55 3/95 3/66 6/d5 7/85 5/5e 5/6e 6/d6 5/9e 3/99
298 1 1BAghiJcdeFLK 1BAghFEcdjiLK 1BAGHFECDjilk 1CdAbiJkLeFgH 1CdAbfeHGJIlk 1EFlGABDkjihc 1EFhKABLcjiDG 1EIHGAjDCBflk 1EILgAjdkBfhC 1FiHGjADCbelk 1FiLgjAdkbehC | 4/2 | 189 9/b 7/12 8/38 10/b 7/38 | 246 1/a9 1/a5 2/59 2/55 6/15 3/66 | 247 1/95 1/a9 1/a5 2/59 2/55 2/95 3/55 3/95 3/66 5/75 6/25 0/a1 0/91 5/79 0/61 3/99
299 0 1BAghFEcdjiLK 1BAgKIJcLEFDH 1BAFEDCHGjilk 1BAFIjClKDeHg 1BAJIfelKDCHg 1CiAgKjdlbfEh | 2/0 | 280 5/2e 1/10 | 299 0/a5 4/40 2/55 2/99 2/a9 3/84 | 205 0/99 0/a9 0/a5 2/55 2/95 2/a9
300 -1 0BAhfGdEc 0BAdcfehg 0CgAhFEbd 0CdAbghef | 0/a 2/a | 345 2/c6 1/a9 0/5a 0/c3 | 127 2/351 2/361 2/391 2/3a1 | 9 3/296 3/2aa
301 1 0BAigjLdKceHF 1CkAediLJfHbG 0CdAbliJkfGhe 0CdAbgiekfLhJ | 3/3 | 206 1/16 0/e | 162 3/aa 3/a5 3/95 3/55 3/99 | 256 3/a6 3/aa 2/ea
302 -1 0BAfHgceD 0BADCgHeF 0BADCfeHG | 1/1 0/3 | 276 2/a1 1/a1 | 307 0/96 0/aa 0/66 | 257 1/294 1/86 1/1a4 1/46 1/264 1/2a4 1/2a8
303 0 0BADClkIJGHfe 0BADClHjFKgIe 1BADClIjKFgHe 1BADChILeFkjG 0BADChLIeGkjF 1BADCFEKLjiGH | 0/0 | 292 1/28 2/2 | 277 5/5 1/44 1/84 4/14 3/14 2/44 | 278 4/28 4/24 3/28
304 1 1DiFAJCHGbElk 1DfIAJbHGCElk 1DfIAJbKlCEGh | 0/0 | 77 1/12 2/2 2/28 | 67 0/95 0/55 0/99 0/5a 0/66 | 68 0/95 0/55 0/56 0/66
305 -1 0BAgedHcF 0ChAEDGFb 0CgAhFEbd 0CfAGhbDe 0CdAbghef | 1/2 0/a | 22 2/ac 0/a9 0/c3 3/72 | 127 2/351 2/361 2/391 2/3a1 | 9 4/296 4/2aa
306 0 0BAledJkIHFgc 0CiAEDjKlbfGh 0CfAEDbKJlHGi 0CfAIlbKJDHGe 0CdAbkjIlGfeh 0CdAbGjElkfih 0CDABGJELkFiH 0EifJAcKlbDGh | 5/3 | 238 0/32 6/14 | 194 4/dc 5/ed 5/dd | 346 5/ed 5/ee 7/99 7/a5 2/4a 3/48 1/4e 3/44
307 0 1CiAEDJhgbFLK 1CiAEDJHGbFlk 1CeAIbJlKDFHg | 0/0 | 118 0/c 2/28 2/2 | 119 1/66 1/55 1/a5 | 120 1/66 1/55 1/5a 1/99
308 0 1CiAHFEkDblgj 1CiAHJlkDbEgf 1CeAHblkDJIgf 1CeAHbIkDFlgj 1CEAHBJkDlFgi 1CFAKiBjLegDH | 0/2 | 347 0/1e 2/38 4/34 5/c 3/1a | 348 1/69 1/6a 2/64 2/68 1/66 1/65 | 349 4/52 4/91 0/9d 5/9
309 1 1BAihJKLdcEFG 1CiAklJHGbFde 1CiAkgJeLbFdH 1CiAkFEHGbldj 1CiAhlJKdbFGe 1CiAhgJedbFLK 1CiAhFEjdbgLK 1CfAhgbedJILK 1CIAKjhlfBeDg 1DlGAJiCkfEhb 1ElGFADCKjiHb 1GIfKJcAlBEDh | 3/2 | 232 9/16 5/2c 9/3 7/28 | 271 9/95 9/55 9/99 9/9a 9/5a | 350 6/8d 1/e9 10/4e 11/50 2/a5 5/49 5/85 8/88 7/88 7/44 4/c9 0/62
310 1 1CeAgbJdLkFiH 1FlJGiADKeCHb 1FklGiADJeHbc 1FieGcADlbKJh 1FieGcADJbHlk 1FiEGCADKblHj 1FiHkgAeCbLdJ 1FiJGlADKbCHe | 4/1 | 280 2/13 1/6 | 334 5/4d 5/4e 5/8d 7/45 7/85 7/46 7/4a 7/8a | 310 6/99 4/79 3/59 3/69 3/65 2/75 0/99 2/79
311 0 0BAiEDHkFclgj 1BAiHFEkDclgj 1BAiKFEjLcgDH 0CfAJIbklEDgh 0DkLAIhJfEGbC 1DiHAGjECbflk 0DfJAibKleCGh 1EihkAjLcbfdG 1EihgAjdcbfLK 1EFHGABDCjilk 1EFHKABlCjiDg 0GkJfidAleCbh | 0/2 | 255 6/2c 9/3 8/b | 343 11/da 11/ea | 351 1/b5 2/15 4/24 0/b5 5/5e 9/59 10/86 3/94 8/ae 7/7e
312 1 0BAjEDhlfKcIg 0BAeJchlfKDIg 0DlHAJGFCkEib 0FEijBAlKcdHg 0FLiEDAjKcgHB | 1/2 | 258 4/11 3/23 | 324 2/55 2/99 2/65 2/a9 2/aa | 170 0/a4 0/94 0/a8 1/a0 1/90
313 0 0DigAKjclbfEh 0DfHAibJCeGlk 0EfJiAbLkdChG 0EKigAjdlcfBh 1FEiKBAjlcgDh 0FGEiCABLdkjH 1FIeKcAjlBgDh 1FILjhAkeBdgC 0FKEiCAjLdgBH 0GkEiCjALdfbH | 9/1 | 280 3/2e 0/39 | 352 7/a4 8/45 6/a4 2/99 1/6a 1/5a 4/a9 5/55 5/65 4/a6 4/a5 5/59 | 102 7/a8 6/64 6/68 6/58
314 1 0DliAjGFKceHb 0DlfAjcIKGeHb 0DihAjKlcbeFg 0DiGAjHCFbelk 1EFHGABDCjilk 1EIHGAjDCBflk 1EILgAjdkBfhC 1FliGjADKceHb 1FkHGjADClebi 0FiLgjAdkbehC 0GhlKJiAbfEDc 0HkFijCLAdebG | 0/1 | 189 3/b 5/12 6/38 2/b 5/38 | 353 0/5e 0/6e 0/9d 9/ae 9/6e 4/55 4/95 7/5d 8/6d 7/5e 8/5e 7/6e 8/6e 8/9e 7/9e 11/5e 11/ae | 354 0/5d 0/9d 10/66 10/56 1/5c
315 0 0DiHAKjlCbfEg 1EiHGAJDCbFlk 0EiLhAjkdbfgC 0FhjgiAdbecLK 1FEliBAjKdgHc 1FEjgBAdKlcHi 0FGikLABjchdE 0FKigHAdEclBj 0FKigLAdjchBE 0GIledkAJBHfc | 9/2 | 177 2/39 0/29 1/3 | 353 7/e5 7/e6 7/d9 3/ae 3/6e 1/55 1/95 4/d5 5/d6 4/e5 5/e5 4/e6 5/e6 5/e9 4/e9 6/b5 6/ba | 316 8/a9 8/a5
316 1 0FHigLAdBckjE 0FKigLAdjchBE | 1/2 | 355 1/3 0/13 1/e 1/31 | 356 1/55 1/65 1/a5 1/5a | 316 1/a9 1/a5
317 -1 0DhEACgfb 0DEFABChg | 1/8 0/3 | 357 1/38 1/a1 1/52 1/c | 358 1/2a8 1/264 1/198 0/aa 0/66 | 359 1/198 1/194 1/294 1/294
318 0 0CfAhIbKdELGJ 0EliHAjkDcfgb 0EFijABklcdgh 0EGFjACBlkdih 0EGJfAdBlkCih 0EKFjACilgdBh | 3/2 | 360 2/3e 2/33 0/28 3/2e | 361 5/c5 2/f5 3/d5 3/e5 | 362 0/44 4/e2 5/c5 2/f5 2/f9 3/e5 3/e9 3/ea 1/be 3/e6
319 0 0ClAKIgfJEHDb 0ChAGIkDbELfJ 0DkLAGjEihfbC 0DgHAKjbClfEi 0DEFABCkLjigH 0EFljABiKgdHc 0EFigABdKclHj 0EFHGABDCklij 0FEiKBAjLcgDH 0FHlIjAkBDegc 0GIFkjCAlBedh 0HlikGjEAcfdb | 11/3 | 268 6/23 11/3b 4/11 | 295 0/48 6/e5 7/55 7/95 8/29 1/28 1/18 10/d4 | 363 2/2d 2/2e 3/8e 5/d5 7/55 7/59 8/15 9/b8 4/15
320 1 0DlHAkiJCfGeb 0EGlFADBKjiHc 0FEjKBAlihcDg 0FEijBAlKcdHg 0FEiKBAljchDg 0FHEjCALBkdiG 0FKEjCALihdBG 0GilFjDAKbeHc 0GiFKJCAlbEDh | 0/1 | 258 6/21 3/23 | 364 7/5e 4/a5 4/a9 5/55 0/99 0/5a 5/aa | 365 1/55 1/59 4/a5 2/a5 8/45 5/55 0/5a
321 -1 0BAgedHcF 0CgAedHbF 0CfAhgbed | 1/c 0/a | 238 0/c3 2/ac | 366 1/196 1/19a 1/156 1/256 1/3b4 1/3b8 | 115 2/2aa 2/1a6 2/29a 2/296 2/156
322 0 0CkAiGJELdFbH 0CkAedJILGFbH 0DfJAibkLeCgH | 0/0 | 258 2/1c 1/a | 293 0/65 0/55 1/54 | 294 0/65 0/55 0/95 0/a5 0/aa 0/99
323 1 1BAlhIjKdEfGc 0CgAedIbKFLHJ 0DliAjGFkcehb 1DilAjGFkbehc 1HiFkjClAbedg | 1/0 | 292 1/28 4/3e | 329 1/44 1/84 0/d8 | 278 2/7d 2/bd 3/7d
324 0 0DEHABGFCklij 0DELABhJfkGiC 0DELABGFjkhiC 0DILAkhJfBGeC 0DILAghefBKJC | 4/0 | 317 2/11 0/31 | 324 0/55 0/99 0/65 0/a9 0/aa | 210 3/20 1/21 1/22
325 1 0DEHABkICGlfj 0DEHABGFCklij 0FlHGjADCkeib | 1/0 | 258 0/a 2/b | 324 1/55 1/99 1/65 1/a9 1/aa | 325 1/95 1/55 0/54
326 -1 0ChAGFEDb 0CgAFHDbE 0CfAEDbhg 0CfAEDbHG 0CeAHbgfD | 0/2 1/2 | 280 0/2c 3/2c | 367 3/1b4 2/174 4/66 1/174 4/5a 4/96 | 124 0/1b8 0/5a 0/9a 0/96 0/6a 0/aa
327 1 0ClAHkIJDFGeb 1CiAFJDhgbELK 1CiAFJDHGbElk 0CiAFJDLKbEHG 0CeAKbiJlfGDh | 1/0 | 255 4/2c 3/1 4/21 | 116 1/5 2/55 2/aa | 296 0/58 0/68 0/a8 0/98
328 1 1DiGAlJCKbFHe 1DiGAFECKblHj 1DiLAgJeKbFHC 1DfGAlbCKJIHe 1DfGAIbCKElHj 1EKjhAIldFcBg 1JlIkfeHGCAdb | 6/2 | 241 3/28 5/32 | 193 0/45 0/46 0/86 0/85 | 222 3/44 4/4c 0/45 0/4a 3/88 1/8d 1/4e 1/8e 1/4d 2/9 2/5
329 0 0CkAiGjEldfbh 0CkAedjIlGfbh 1EiLhAJkdbFgC | 0/3 | 368 2/3 0/2b 2/29 | 322 0/dd 0/ed 1/dc | 369 0/ed 0/ee 1/ec 2/95 2/a5 2/99
330 0 1BAjgIKdlEcFh 1BAdcijKLefGH 1BAFHiCkDelgj 0BAIKgHeFClDj 0BAIKgLejChDF | 2/2 | 368 1/3 2/16 1/29 | 127 0/e8 0/d8 0/e4 0/d4 | 210 4/8 3/84 3/88
331 -1 0BAhFgDec 0BAfHgceD 0CfAghbde | 0/9 1/3 | 140 2/ac | 307 1/96 1/aa 1/66 | 370 0/96 2/3b8 2/2aa 2/296 2/3a1 2/361
332 1 1FijgLAdKbcHE 1FiegcAdkbLhJ 1FiegcAdKbLHJ 1FiLgkAdJbHeC 1FiLghAdebKJC 1FiLgKAdjbhEC 1FLigjAdkcehB 1FLigjAdKceHB 1FLigJAdkcEhB | 2/1 | 337 3/3 1/39 3/16 3/29 | 371 6/b5 7/55 3/a5 2/65 0/9d 7/99 7/69 8/b1 7/66 | 285 4/85 4/89 3/95 3/99 3/a5 5/8d
333 -1 0BAfEDchg 0BAfGhcDe 0DEFABChg 0EghfAdbc | 1/3 0/9 | 357 2/38 2/a1 2/52 2/c | 269 3/2a3 3/1a3 3/193 3/163 3/253 3/263 | 304 1/aa 1/6a 1/66
334 0 1DEHABjKClfGi 1DELABjKihfGC 1DELABJkihFgC 1FkEGCADljibh 1FgEKCAbljiDh 1FHjKiAlBecDg 1FLjKiAhgecDB 1HiljFEKAbdGc | 7/2 | 108 2/14 1/c | 372 6/16 3/ae 3/9e 3/ad 3/9d 5/aa 5/96 5/5a 5/56 4/8d | 373 2/11 0/85 0/45 0/46 3/5d 3/6d
335 1 1DehAblKcJIGf 1DehAbJKclFGi 1DEHABiLCfkjG 1FlEGCADkjihb 1FlEGCADKjiHb 1FlJGiADkeChb 1FlJGiADKeCHb | 3/2 | 280 0/38 6/6 | 374 4/4d 4/8d 0/54 0/94 5/9a 0/58 0/98 2/2a 2/15 | 375 1/a9 1/69 0/a8 0/68
336 -1 0CDABgHeF 0CDABfeHG | 1/4 1/4 | 196 1/c4 0/c4 | 19 1/2a4 1/26 1/268 1/2a 1/2a8 1/168 1/168 | 20 1/264 1/264 1/164 1/168
337 -1 0ChAgfedb 0DgEAChbf 0FeHgbAdC 0GhEfCdAb | 0/e 1/3 | 376 0/ac 0/c6 3/a3 2/c6 | 377 0/3b8 0/3b8 0/296 0/19a 0/15a 1/1b8 1/66 2/331 3/296 | 187 0/3b8 0/378 0/3b4 0/374
338 0 1ELhGAJDckFiB 1FiHkGAECbldj 1FiHgKAdCblEj 1FiLkGAEjbhdC 1FiLgKAdjbhEC 1FeIjbAlKCdHg 1GhLkjIAbFedC 1GhLkJiAbfEdC 1JiLkGhEfbAdC | 8/1 | 337 7/3 0/11 7/29 7/16 | 236 3/ad 3/9d 5/cc 1/ed 2/cd 4/8d | 237 3/ad 5/cc 1/dd 6/6c 6/5c 4/8d
339 1 1EKhGAiDcflBj 1EKhGAIDcFlBj 1FeHgbAdCkLiJ 1FeJibAkLdCgH 1FeJibAhgdCLK | 2/1 | 331 4/2c 1/12 3/3 | 271 0/59 0/55 0/99 0/a9 0/a5 | 291 4/89 3/59 2/99 3/99
340 0 0CdAbkJILGFeH 0CdAbihkfeLgJ 1CGAJikBLeDfH 0CKAIgleJDHBf 0CKAIgHeFDlBj | 1/3 | 276 2/14 4/28 | 192 1/a6 1/aa 0/54 | 210 3/80 4/84 4/88
341 1 0CkAilHJFdGbe 0CkAigHeFdLbJ 0CkAiGHEFdlbj 0CkAfldJIHGbe 0CkAfLdjIHgbE 0CdAblIJKFGHe 0CdAbjHlFkeig | 6/3 | 238 1/31 2/2b | 306 3/e4 5/c4 0/d6 0/da 6/ed 6/ee 2/dd 4/6c | 212 5/c8 6/ed 6/dd
342 -1 0BAghFEcd 0CgAedHbF 0CFAEDBhg 0DhFAgCeb | 1/c 2/8 | 241 2/52 0/c3 | 366 1/196 1/19a 1/156 1/256 1/3b4 1/3b8 | 210 3/23 1/3b4 1/374
343 0 0ClAHikJDeGfb 0ClAHiGFDekjb | 0/1 | 49 0/3 0/e | 50 1/5e 0/56 0/5a | 51 0/5a 0/a5 0/99
344 1 0CkAHjGFDlebi 0ChAKjGFbleDi 0CFAJiBlKeDHg 0EFjGABDklchi 0EFjKABlihcDg 0EFHGABDCklij 0EHFkACLBjidG 0EHFjAClBkdig 0EIjGAlDkBchf 0EIHGAkDCBlfj 0GIlEDjAKBfHc 0GIfEDcAkBlhj 0GIfJlcAkBDhe | 12/2 | 255 9/a 6/3 9/38 | 378 0/5e 2/42 4/65 3/b5 5/55 5/95 7/d5 7/e5 9/68 | 363 11/78 11/74 1/4d 3/75 5/55 5/59 9/54 8/74 10/54
345 -1 0BAfedcHG 0BADCgHeF 0ChAfGdEb 0CdAbfeHG | 0/3 0/3 | 206 0/a9 2/c6 | 230 3/236 3/136 3/13a 3/266 | 257 1/294 1/86 1/1a4 1/46 1/264 1/2a4 1/2a8
346 1 0CdAblIJKFGHe 0CdAbjHlFkeig 0ElGhAjCdKfIb 0EiFhACjdbgLK 0EgjiALbKdcHF 0ELjgAIdKFcHB 0FgLijAbKdeHC 0FHikjAlBcedg | 1/3 | 379 5/38 7/3e 6/29 4/b 3/29 | 380 6/4e 1/ed 2/cc 1/ee 3/8d 7/f9 7/f6 | 212 0/c8 1/ed 1/dd
347 -1 0BAhFGDEc 0BAgFhDce 0BAfHGcED 0EhFgACdb 0GhFedCAb | 0/8 2/1 | 326 2/78 0/e1 0/43 0/78 0/29 | 221 2/6a 2/56 2/66 2/aa 2/96 | 381 1/2e4 1/2e8 3/391 3/2aa 3/29a 4/3a1
348 0 1EflJAbiKgDHc 1EflJAbHGkDic 1EfikAbJlcGdh 1EfigAbdlcKJh 1EfiGAbDkcLhJ 1EfiGAbDJcHlk | 1/1 | 347 1/39 5/13 3/23 2/33 4/19 | 348 0/69 0/a9 5/b9 5/79 0/99 0/59 | 349 3/da 3/e6 1/76 2/f6
349 1 1BAlHkiJDfGec 1BAlKGiEjfhDc 1BAlKGIEjFhDc 1HgLkjibAfedC | 1/2 | 147 3/b 2/38 | 221 3/5e 3/ae 3/6e 3/5d 3/ad | 172 1/66 1/6a 1/5a 0/72
350 1 1BAjhKIldFcEg 1BAeKcIJlFGDh 1BAEKCiLjfhDG 1ClAkjiHGfedb 1CiAhFEjdbgLK 1CiAKhJLebFDG 1CfAHkbLDJIeG 1CEAGBIDKFlHj 1CFAHJBLDkEiG 1CIAKJhLfBEDG 1DieAcJLkbFhG 1FiLJgAekbDhC | 11/1 | 289 3/3e 7/2 | 261 8/21 8/11 2/5 2/6 2/9 2/a 9/0 | 382 0/d8 0/e4 4/8d 6/28 0/d4 10/3a 5/a 10/36 1/60 10/39 5/9 10/35
351 1 1BAjKFELihcDG 1BAiGFEDkclhj 0CkAedILJFHbG 0CkAJlIHGFDbe 1CeAGbIDJFHlk 1EIHGAjDCBflk 1EILgAjdkBfhC 0EILfAdjKBgHC 1FiHGjADCbelk 1FiLgjAdkbehC | 2/0 | 189 8/b 5/12 6/38 9/b 5/38 | 216 3/54 0/15 3/64 1/b5 3/98 3/94 3/a4 1/b6 8/6e 8/5e 6/a8 6/98 | 267 7/44 4/68 7/84 4/58 2/54 2/58
352 0 1DfGAIbCJEHlk 0EkHGAjDClfbi 1EhgiAjcbdfLK 0EfLkAbJihGdC 0EFliABjKdgHc 0EFjgABdihcLK 1EGhkALBcjidF 0EGHFADBClkji 0EGHJAkBClDfi 1EKlgAHdFjiBc 1EKhgALdcjiBF 0EKHFADjClgBi | 0/0 | 258 1/b 4/23 | 383 3/59 3/99 5/a5 4/e5 10/65 11/45 7/55 7/59 10/95 10/a5 | 63 2/ae 9/d5 6/b9 0/54 6/79 6/7a
353 0 0DkHAIlJCEGbf 0DkLAIhJfEGbC 0DgHAIKbCElFj 0EiHGAjDCbflk 0EiLGAjDkbfhC 1EFHGABDCjilk 1EFHKABlCjiDg 1FkHGIADCElbj 1FhLGIADbEkjC 1FEjKBAiLgcDH 1FEiKBAjLcgDH 1FIjKgAeLBcDH 1FIeKcAjLBgDH 1FILjhAKeBdGC 1FILedAKjBhGC 0FKiEDAjLcgBH 0GkliHjAEdfbc | 16/3 | 177 3/b 14/28 5/3 | 384 2/4c 15/25 13/84 15/19 12/14 4/1d 12/24 5/55 10/25 9/25 10/26 10/29 0/58 0/64 0/68 | 385 8/2c 7/5c 1/24 11/18 1/14 15/15 5/55 5/59 6/86 10/15 9/15 3/5e 0/54
354 1 0DlHAJGFCkEib 0DgHAJLbCkEiF 0FeJibAkLdCgH 0FeJibAhgdCLK 0FEijBAlKcdHg | 0/0 | 331 3/2c 4/23 2/3 | 324 0/55 0/99 0/65 0/a9 0/aa | 325 0/95 0/55 1/15
355 -1 0BAhfgdec 0CeAFbDhg 0FEhgBAdc 0GHfedcAB | 0/b 3/3 | 160 2/c3 0/a9 0/5a | 78 0/296 0/2aa 0/19a 0/266 0/26a 0/16a | 124 1/66 1/278 1/274 1/2b4 1/178 1/174
356 0 0FGikHABEcldj 0FGikLABjchdE 0FKigLAdjchBE 0GIledkAJBHfc | 3/2 | 386 2/3 0/33 1/1e | 356 2/55 2/65 2/a5 2/5a | 316 2/a9 2/a5
357 -1 0BAhgFEdc 0BAhfGdEc 0BAgedHcF 0BAdcghef | 1/a 2/a | 238 1/c3 3/a9 | 387 1/143 1/183 1/2c6 1/243 1/283 1/2ca 3/391 3/243 3/351 3/3a1 3/283 | 388 0/391 1/1ca 3/361
358 0 0BAliGHEFdkjc 0BAledHjFKgIc 0BAjglHdFKcIe 0DlEACHKFjiGb 0DhEACiKbfLGJ | 0/2 | 238 4/c 3/29 | 387 4/5 4/6 1/e4 4/9 4/a 1/e8 3/4e 0/f9 3/8e 3/4d 0/f5 | 153 2/d8 2/d4
359 1 1BAigkJdLcFeH 0BAighKdecLFJ 1BAigFEdjchLK 0BAigLKdjchFE | 3/2 | 114 2/29 0/31 | 151 1/a2 1/61 1/62 1/91 1/92 1/52 | 389 2/a5 3/a9 3/a5
360 -1 0BAghfecd 0BAefcdHG 0CeAgbHdF 0EHFgACdB | 1/3 1/3 | 21 1/a9 1/f8 0/c3 0/a9 | 390 0/3e4 2/19a 2/3b8 3/116 3/394 | 391 0/26a 0/266 2/3b4 2/374
361 0 0EFijABkLcdgH 0EFijABKLcdGH 0EGFjACBLkdiH 0EKFjACiLgdBH | 2/0 | 239 0/13 2/3 2/31 3/2c 0/1e | 392 3/45 0/75 2/55 2/65 | 393 0/b5 1/95 2/65 0/b9 2/96 2/aa
362 1 0CiAkjHlFbedg 0CiAkjHLFbedG 0EFjiABlKdcHg 0EFjiABLKdcHG 0EIjfAdLKBcHG 0ELFiACjKdgHB 0ELIfAdjKCgHB 0GlikjHAFcedb 0GilFjDAkbehc 0HkLJgIeAFDbC | 7/3 | 394 4/a 0/2b 1/b 6/28 8/1b 4/38 | 395 5/85 5/45 9/24 2/e5 3/95 | 396 7/fd 7/fe 9/18 9/28 9/14
363 1 0ClAediJKfGHb 0CgAedibKfLHJ 0DcbAjGFKleHi 0EFjGABDKlcHi 0EFHGABDCklij 0EIHGAkDCBlfj 0FlHGjADCkeib 0FkHijALCdebG 0FGlEDABkjihc | 1/1 | 258 5/a 6/b | 397 2/5e 2/9e 2/6e 8/b9 8/b5 3/55 4/55 3/95 6/5e 7/5e 0/c6 1/4a 1/46 1/45 1/89 | 398 0/ca 1/8a 1/4a
364 0 0EhigAjdbcfLK 0FEigBAdjchLK 0FHlgKAdBjiEc 0FHEGCADBklij 0FKljgAeIHdBc 0FKhjLAicgdBE 0JLIKghefCADB | 6/0 | 355 5/3 0/39 5/e 5/31 | 364 2/e5 1/a5 1/a9 3/55 5/99 5/a5 3/aa | 153 4/d8 4/d4
365 1 0EHFGACDBjilk 0EHIGAjDBCflk 0FEjgBAdihcLK 0FEigBAdjchLK 0FHEkCAlBjidg 0FHEGCADBklij 0FKhjLAicgdBE | 5/0 | 355 6/3 1/a 6/e 6/31 | 364 4/e5 3/a5 3/a9 5/55 6/99 6/a5 5/aa | 399 0/55 3/a5 2/a5 1/54 5/55 0/56 6/a5
366 0 0CkAiGlEJdHbf 0CkAiGhEfdLbJ 0CkAiGHEFdlbj 0CkAedHIFGlbj 0CdAbkjIlGfeh 0CdAbGjElkfih | 5/3 | 238 1/31 2/2b | 194 4/dc 5/ed 5/dd | 400 3/dc 3/ec 0/d6 0/da 5/ed 5/ee
367 0 0BAiEDlKJcHGf 0BAfJgcelKDIh 0DlHAgJeCKFIb 0DiEACHKFblGj 0DhLAkJIbGFeC 0DhLAKJibgFEC | 1/2 | 336 3/29 1/30 | 318 2/44 4/14 5/5 0/51 0/91 0/52 | 296 0/52 0/92 0/a2 0/62
368 -1 0BAghfecd 0CgAedHbF 0EGfhAcBd | 1/c 2/9 | 55 2/c3 1/c6 1/f2 | 366 1/196 1/19a 1/156 1/256 1/3b4 1/3b8 | 391 0/26a 0/266 1/3b4 1/374
369 1 0ClAedIJKFGHb 0CgAedIbKFLHJ 0DiFAjClKbeHg 1EFlhABKdjiGc 1EFghABcdjiLK 1EIlhAjKdBfGc | 1/0 | 401 2/29 3/23 3/36 4/29 | 329 1/44 1/84 5/d8 | 402 1/84 1/88 0/c8
370 1 1ClAGfeDKJIHb 1DEGABiCkflhj 0DEGABHCFklij 0DELABKjihgFC 1DFGAjBCKleHi 1DFLAJBikgEhC | 3/0 | 289 0/2 2/3 | 271 1/95 1/55 1/99 1/9a 1/5a | 287 5/21 5/22 4/49 4/4a
371 0 1FijgKAdLbcEH 1FiHkGAECbldj 1FhEgCAdbjiLK 1FhLkGAEbjidC 1FejgbAdlKcIh 1FeHgbAdCKlIj 1FeLkbAIjGhdC 1FKjgiAdLecBH 1JiLkGhEfbAdC | 8/1 | 331 0/b 4/3a 7/3 | 281 7/66 7/56 7/5a | 237 3/ad 5/cc 1/dd 6/6c 6/5c 2/8d
372 0 1BAlHIgfDEKJc 1EiljAHkFbdgc 1EilfAdkJbHgc 1EihjALkcbdgF 1EihfAdkcbLgJ 1EiHjAGFCbdlk 1EiHfAdlCbKJg 1EiLjAKhgbdFC 1EiLfAdhgbKJC 1ELhiAJkcdFgB | 7/2 | 280 8/2c 4/39 | 403 3/bd 4/b5 4/b9 4/79 4/75 1/fd 2/f9 5/dd | 382 9/72 9/b1 7/8d 3/7d 9/71 6/ca 0/a0 6/c9 2/f6 6/c6 0/90 6/c5
373 1 1BAljGiEkfdhc 1BAlGkiDJfHec 1BAlGHiDEfkjc 1BAlGKiDjfhEc 1FiEGCADKblHj 1FiJGlADKbCHe | 1/1 | 284 3/3 0/33 1/31 3/16 | 334 4/4d 4/4e 4/8d 5/45 5/85 5/46 5/4a 5/8a | 285 2/7a 2/76 3/56 3/66 3/5a 1/72
374 0 1DEHABjKClfGi 1DELABJkihFgC 1EiljAHkFbdgc 1EilfAdkJbHgc 1EilKAHjFbgDc 1EihjALkcbdgF 1EihfAdkcbLgJ 1FiljHAKEbdGc 1FiEGCADlbkjh | 4/2 | 280 8/b 6/39 | 403 5/bd 6/b5 6/b9 6/79 6/75 2/fd 3/f9 7/dd | 373 1/11 0/85 0/45 0/46 8/5d 8/6d
375 1 1FilGkADJbHec 1FilGhADebKJc 1FiEGCADKblHj 1FiJGlADKbCHe | 0/1 | 333 0/13 3/6 2/e 0/39 | 334 2/4d 2/4e 2/8d 3/45 3/85 3/46 3/4a 3/8a | 335 1/65 1/69 2/4d 3/45 0/75 3/49 0/79
376 -1 0BADCgHeF 0BAEFCDhg 0CgAedHbF 0FhEgCAdb | 0/1 0/2 | 132 1/a1 3/a3 1/3 1/38 | 366 2/196 2/19a 2/156 2/256 0/211 0/111 | 257 0/294 0/86 0/1a4 0/46 0/264 0/2a4 0/2a8
377 0 0BADCiHkFelgj 1BAFHiCkDelgj 0BAHJklICGDef 0BAIKgHeFClDj 0BAIKgLejChDF 0ClAKiHjFegDb 0ChAEDiKbfLGJ 0CdAbIjKlEfGh 0GlIfkdAJCHeb | 1/2 | 252 2/30 1/16 0/3c | 380 5/4e 3/84 7/cc 3/44 8/d8 6/6 6/9 | 210 4/8 3/84 3/88
378 0 0DlGAIkCJEHfb 0EhLiAJKbdFGC 0EFliABjKdgHc 0EFiKABjLcgDH 0EFHGABDCklij 0EFHKABiCglDj 0EGjFADBLkciH 0EKjFADiLgcBH 0FILedAkjBhgC | 0/0 | 258 3/11 2/23 | 343 7/25 7/15 | 344 7/15 7/16 6/39 1/45 5/85 4/55 8/a8 0/54 1/46 4/59 8/98 0/64 0/a4
379 -1 0BAeGcHDF 0ChAgfedb 0CfAhGbEd 0CfAGhbDe 0FHegcAdB | 0/1 2/c | 337 4/b 3/72 4/5a 4/a9 | 194 0/ca 2/3b4 2/374 | 187 1/3b8 1/378 1/3b4 1/374
380 0 0CiAhLjKdbfGE 0CdAbkjIlGfeh 0CdAbiJkLeFgH 0CdAbGjElkfih 0ELihAJkdcFgB 0FeIjbAklCdgh 0GhLkijAbefdC | 3/3 | 404 2/3 3/2b 4/16 0/29 | 194 1/dc 3/ed 3/dd | 405 6/5e 6/ae 3/ed 3/ee 5/ec 2/95 2/a5 2/66 4/72
381 1 1DkHAiJlCeFbg 1DkHAFElCjibg 1EKhjAiLcfdBG 0FHljGAEBkdic 0FKljGAEihdBc 1GliFjDAKceHb | 3/2 | 331 1/b 5/b 0/3 | 271 2/59 2/55 2/99 2/a9 2/a5 | 170 4/e5 4/e9 4/d5 3/f5 3/f9
382 1 1BAlfjdIKGeHc 1BAjhKiLdfcEG 1BAjhKIldFcEg 1BAgfjdckLehI 1BAgfjdcKLeHI 1DklAJiHGfEbc 1DklAJIHGFEbc 1DkgAJicLfEbH 1DieAcJlkbFhg 1DieAcJlKbFHg 1DieAcJLKbFHG 1DhgAJicbfELK | 0/2 | 406 2/32 1/3c 1/3 10/1c | 407 5/75 5/79 3/b8 3/b4 3/78 6/b8 8/b6 1/aa 9/a6 7/39 | 408 9/95 11/26 1/66 1/6a 4/58 4/98 1/5a 1/56 9/99 9/9a 0/d8
383 0 0EfJiAbhgdCLK 0EfJiAbLkdChG 0EFjgABdihcLK 0EFjKABiLgcDH 1EHlgAKdBjiFc 0EHjFADkBlcgi 0EHFGACDBlkji 0EHJGAkDBlCfi 1ELhkAGFcjidB 1ELhgAKdcjiFB | 5/2 | 280 0/2c 3/11 | 352 8/b5 7/51 4/e5 1/99 2/65 2/a5 9/95 6/55 6/59 9/65 9/a5 6/65 | 102 8/75 4/e6 4/d6 4/da
384 0 0CiAEDjKlbfGh 0DkHAilJCeGbf 1DigAKJcLbFEH 0DgHAiKbCelFj 1ElHiAjkCdfgb 0EiGkAjCLbfdH 1EhLiAjkbdfgC 1EFHGABDCjilk 1FEjKBAilgcDh 1FEiKBAjlcgDh 1FIjKgAelBcDh 1FILedAkjBhgC 0FKiEDAjlcgBh 0HlFKiCjAegDb 0HlJKigfAeCDb | 2/0 | 177 5/b 4/2b 7/3 | 409 3/4e 14/4a 13/4e 0/8d 12/99 8/a6 12/a5 9/a5 1/6a 1/5a 8/a9 8/a5 1/66 | 63 6/ae 10/a8 11/64 2/15 11/68 11/58
385 1 1BAhKJilcfEDg 1BAHGjIDCFelk 0CkAedILJFHbG 1CiAgJLdKbEHF 0ChAedILbFKJG 0DlHAjGFCkeib 1EFHGABDCjilk 1EIHGAjDCBflk 1EILgAjdkBfhC 1FlHGjADCkeib 1FkHGjADClebi 0FihgjAdcbeLK 0FGjEDABklchi | 2/0 | 189 0/34 7/12 8/38 1/38 7/38 | 353 5/5e 5/6e 5/9d 11/ae 11/6e 6/55 6/95 9/5d 10/6d 9/5e 10/5e 9/6e 10/6e 10/9e 9/9e 12/b5 12/ba | 267 4/44 3/86 4/48 3/85 2/54 2/58
386 -1 0BAhfgdec 0DCBAfeHG 0EghfAdbc | 0/b 1/4 | 241 1/a1 1/38 | 269 2/2a3 2/1a3 2/193 2/163 2/253 2/263 | 79 0/296 0/2aa 0/1aa 0/19a
387 0 0ClAkijHGefdb 0ClAgijdKefHb 0CkAfIdJlEGbh 0CiAfJdklbEgh 0ChAgijdbefLK 0ChAedjKbLfGI 0CDABlJkIHFge 0CDABjIKLFeGH 0CDABigfLeKJH 0CDABiGFLekjH 0CDABFEKLjiGH | 2/2 | 206 0/2b 6/30 | 410 10/5 10/9 2/d8 5/8c 3/e9 2/d4 3/e6 4/8e 1/ce 7/4 | 411 0/ee 2/e4 1/ce 8/2 9/25 1/cd 7/8 6/90
388 1 0BAigjLdKceHF 0CkAediLJfHbG 0CDABkiLJfHeG | 1/1 | 206 2/14 0/e | 356 1/aa 1/9a 1/5a 1/a5 | 316 1/56 1/5a
389 1 1BAjgFEdihcLK 0FHijLAkBcdgE 0FKijLAhgcdBE | 2/2 | 357 2/e 0/16 0/29 2/3 | 269 1/75 1/79 1/b9 1/7a 1/b6 1/76 | 359 0/99 2/95 0/a5 2/a5
390 0 1BADCjIklFegh 0CiAkGhEfbLdJ 0CdAbGjElkfih 1EHlFADkBjigc 0EKjFADiLgcBH | 2/3 | 105 3/13 0/38 | 343 4/25 4/15 | 257 1/a5 2/ed 1/69 2/ee 1/66 1/65 1/55
391 1 1BAGKFECljiDh 1BAGKIjClEfDh 0CdAbliJkfGhe 0CdAbgiekfLhJ | 3/3 | 77 0/6 1/2 1/28 | 162 3/aa 3/a5 3/95 3/55 3/99 | 256 3/a6 3/aa 2/ea
392 0 0ElGHAjCDkfib 0ElGHAJCDkFib 0EGFHACBDklij 0EGJHAlBDkCif | 2/0 | 239 0/b 2/3 2/31 3/34 0/39 | 392 3/51 0/5d 2/55 2/65 | 393 0/5e 1/95 2/65 0/6e 2/96 2/aa
393 1 0EFjKABLihcDG 0EFGKABCihlDj 0EGIHAkBDClfj 0EIjKAhLfBcDG 0HILEDkjABgfC 0JLIKghefCADB | 5/0 | 258 1/21 0/11 | 412 3/18 4/24 4/28 | 413 1/45 0/25 2/54 2/64 0/26 0/29 2/68 2/94 2/a4
394 -1 0BAeGchDf 0CfAhGbEd 0CfAEDbhg 0DhfAGcEb 0EgfHAcbD 0FehgbAdc | 0/3 1/c | 258 2/e4 5/e3 | 412 3/2f4 4/93 4/a3 | 400 0/ca 0/c6 0/1a1 0/161 1/3b4 1/3b8
395 0 0CkAHljIDGfbe 0CkAHGjEDlfbi 0CdAbikJleGfh 0EFiKABjLcgDH 0EFHKABjClgDi | 1/1 | 258 3/11 4/21 | 243 1/5d 1/6d 0/5c | 413 3/15 4/85 2/ea 2/e6 4/89 4/86 2/d6 2/e9 2/e5
396 1 0CiAFJDLKbEHG 0CfAIJbLKDEHG 0CdAbkilJfHeg 0CdAbjgfkLehI 0CdAbjGFklehi | 2/3 | 177 1/8 4/2b 0/1 | 218 4/de 0/5 3/ac 3/6c 0/9 3/9c 2/ea 2/e6 2/da 2/d6 2/e5 2/e9 | 219 3/ac 2/da 2/d6
397 0 0DlHAIkJCEGfb 0DlHAIgfCEKJb 0DhLAIkJbEGfC 0EkhiAjLcdfbG 0EghiAjbcdfLK 0EFHGABDClkji 0EFHGABDCklij 0EFHKABjClgDi 0FEjKBAiLgcDH 0FEiKBAjLcgDH 0FIjedAkLBcgH 0FKjEDAiLgcBH 0FKjIgAeLDcBH 0HkliGjEAdfbc 0HgledjbAKfIc | 13/3 | 258 9/11 7/21 | 414 3/bd 12/24 1/48 14/ec 4/ad 5/95 9/25 2/18 | 415 11/15 5/55 6/55 6/59 9/15 8/15 0/54 0/58 10/b8
398 1 0FEijBAlKcdHg 0FGiEDABKclHj 0FLiEDAjKcgHB | 1/0 | 258 2/11 0/23 | 416 1/55 1/65 1/aa | 417 1/55 1/95
399 1 0EGHFADBCjilk 0FEjgBAdihcLK 0FEigBAdjchLK 0FHEkCAlBjidg 0FHEGCADBklij 0FHLEDAkBjigC 0FKhjLAicgdBE | 4/0 | 355 6/3 5/11 6/e 6/31 | 364 3/e5 2/a5 2/a9 4/55 6/99 6/a5 4/aa | 365 0/55 0/59 2/a5 1/a5 5/15 4/55 6/a5
400 1 0CkAHJiLDfEbG 0ChAKJiLbfEDG 0CeAFbDJKlGHi 0CeAIblJKDGHf 0CdAblIJKFGHe 0CdAbjHlFkeig | 5/3 | 418 0/11 0/1c 5/2b 3/28 | 419 0/19 0/16 4/c4 5/ed 5/ee 3/44 2/89 1/5 1/6 2/86 | 212 4/c8 5/ed 5/dd
401 -1 0CfAhGbEd 0CeAFbDhg 0EhGFADCb 0EGfhAcBd | 1/c 0/c | 283 3/b 3/5a 3/a9 | 194 2/231 0/3b4 0/374 | 124 1/66 1/278 1/274 1/2b4 1/178 1/174
402 1 0ClAediJkfGhb 0CgAedibkfLhJ 0CeAJbiLkfDhG | 1/3 | 258 0/2e 2/1c | 416 1/aa 1/a9 1/55 | 417 1/aa 1/a6
403 0 1BAihLjkdcfgE 1BAgFiDcjehLK 1BAgFiDcKelHj 1BAgJilcKeDHf 1BAgJihcfeDLK 1ClAHIJKDEFGb 1DlgAijcKefHb 1DEGABJCLkFiH | 4/1 | 420 2/3 6/1e 5/2 0/13 | 421 4/22 2/a6 2/aa 0/b9 1/26 2/66 2/6a 3/62 | 187 7/11 7/21 7/12 7/22
404 -1 0CfAhgbed 0CdAbgHeF 0EGfhAcBd 0FgHedAbC | 3/3 0/e | 292 3/a3 3/e | 422 2/243 2/283 2/3c1 1/19a 2/256 2/266 2/283 2/296 | 115 0/2aa 0/1a6 0/29a 0/296 0/156
405 1 0CkAHfelDJIbg 0CkAHFElDjibg 0CdAblIJKFGHe 0CdAbjHlFkeig 0DlGAJiCkfEhb 0EiLkAHjFbgdC 0EiLhAKjdbgFC 0EfGhAbCdKlIj 0GIlfjdAKBeHc | 3/3 | 418 1/b 0/a 3/2b 8/2a | 423 5/9d 2/c4 3/ed 7/cc 3/ee 4/96 4/56 4/99 4/59 6/8d | 212 2/c8 3/ed 3/dd
406 -1 0BAefcdHG 0ChAgfedb 0CfAghbde 0EgHFADbC | 0/3 0/3 | 140 2/ac | 334 2/23a 2/13a 2/236 3/151 3/161 3/191 3/291 3/2a1 | 187 1/3b8 1/378 1/3b4 1/374
407 0 1BAlGHJDEkFic 1BAlKHJiEgFDc 1BAEGCjDLkfiH 1BAEKCjiLgfDH 1BAHJilKCeDGf 1BAIKgJelCFDh 1DfHAJbkClEgi 1EiHjAGFCbdlk 1EhLgAidbfKJC 1HglKiJbAeFDc | 9/2 | 317 1/21 0/31 | 403 4/42 2/1a 2/19 2/29 2/2a 5/80 3/9 7/dd | 375 6/95 6/96 8/8a 8/86
408 1 1EkHgALdCjibF 1EKhGAIDcFlBj 1FkLgiAdJeHbC 1FkLgHAdEjibC 1FijgLAdkbchE 1FiegcAdkbLhJ 1FiEgCAdjbhLK 1FiEgCAdLbkjH 1FeJkbAiLgCdH 1FeJkbAHGlCdi 1FLigJAdkcEhB | 6/2 | 331 7/b 1/12 2/3 | 424 5/b5 3/ad 3/9d 4/bd 10/b1 10/72 | 408 8/59 0/9d 2/99 2/a9 7/ad 7/9d 2/a5 2/95 8/99 8/a9 6/8d
409 0 0CiAhLjKdbfGE 0DkGAIlCJEHbf 0EhLiAjKbdfGC 0EhLiAJkbdFgC 0EGhiAkBcdLfJ 1EHlgAKdBjiFc 0EKhiALjcdgBF 1EKhgALdcjiBF 0ELjkAGFihcdB 0ELjgAKdihcFB 1ELhkAGFcjidB 1ELhgAKdcjiFB 0ELfkAcJihGdB | 1/0 | 360 3/3c 3/31 2/29 1/38 | 409 4/b1 8/b5 12/b1 0/8d 9/99 7/65 9/a5 11/a5 6/95 6/a5 7/95 7/a5 6/99 | 102 10/75 5/e6 5/d6 5/da
410 0 0BAEFCDkljigh 0BAEJCiklfDgh 0CkAfidJLeGbH 0CiAEDJkLbFgH 0CiAHJlkDbEgf 0ChAedJkbLFgI 0CeAHbIkDFlgj 0CEAHBJkDlFgi 0DkGAIjClEfbh 0DiEACjklbfgh | 2/1 | 280 7/6 9/39 | 425 5/a4 4/69 6/6c 0/a9 1/a1 2/56 2/5a | 426 3/16 4/a6 8/5c 5/a4 5/a8 2/5a 2/99 2/a5
411 1 0BAgedIcKFLHJ 0CkAedIlJFHbg 0DlGAJiCkfEhb 0DlGAJICKFEHb 0DiEACKljbhFg 0DgLAJibkfEhC 0DeJAbilkfChg 0FiJedAlkbChg | 1/2 | 206 4/29 0/30 | 427 3/84 1/e4 7/e6 1/d4 2/56 5/25 6/aa | 428 1/d8 1/d4
412 0 0CiAhLJKdbFGE 0GkfJicAleDbh 0HliEDJKAcFGb | 2/0 | 429 1/1e 2/3 0/21 | 430 1/ba 2/55 2/95 | 431 2/55 2/65 2/99 2/a5 2/69 2/aa
413 1 0EFiGABDkclhj 0EFiKABljchDg 0EGiFADBkclhj 0EGfIAcBkDlhj 0EIfKAcljBhDg 0EILjAgfkBdhC 0ELfIAcjkDghB 0GlFKjCAiheDb 0HkledIJAFGbc | 8/2 | 432 0/13 4/38 | 433 3/b8 3/78 6/38 1/95 4/a8 7/8e | 434 3/74 8/f8 5/a4 2/75 0/79 7/8d
414 0 0CiAhLjkdbfgE 0CdAbikJleGfh 0DlfAIcKJEHGb 0DiEACjKlbfGh 0DfHAibJCeGlk 0EFHKABjClgDi 0FEjKBAilgcDh 0GkJfidAleCbh | 1/3 | 360 4/3 6/31 3/29 2/38 | 343 7/da 7/ea | 413 0/ae 5/85 1/ea 1/e6 5/89 5/86 1/d6 1/e9 1/e5
415 1 0DkHAjGFClebi 0EFHGABDClkji 0EFHGABDCklij 0EIHGAkDCBlfj 0FlHGjADCkeib 0FkHGjADClebi 0FGiEDABkclhj 0FLiEDAjkcghB 0HiFkjCLAbedG | 0/1 | 258 3/a 4/b | 397 0/5e 0/9e 0/6e 8/6e 8/5e 1/55 2/55 1/95 4/5e 5/5e 7/39 6/b5 6/b9 6/ba 6/76 | 398 7/35 6/75 6/b5
416 0 0FGHEDABCklij 0FGLEDABjkhiC 0JKLIghefDABC | 2/0 | 317 1/11 0/31 | 416 0/55 0/65 0/aa | 417 0/55 0/95
417 1 0FGHEDABCklij 0FGHJlABCkDie | 0/0 | 435 1/6 0/3 0/31 1/34 | 416 0/55 0/65 0/aa | 417 0/55 0/95
418 -1 0BAhFgDec 0BAeGcHDF 0CdAbGhEf 0EGfhAcBd | 0/9 3/9 | 283 3/b 3/5a 3/a9 | 422 3/243 3/283 3/3c1 2/266 3/256 3/266 3/283 3/296 | 436 1/161 0/2d4 2/296 3/391
419 0 0BAlKiHjFegDc 0BAhGiLDcekjF 0CiAEDjKlbfGh 0CdAbkjIlGfeh 0CdAbGjElkfih 0EGikAjBlcfdh 0FljedAKIHcGb 0FiEjCAklbdgh 0FeIjbAklCdgh 0HKlJigfAeDBc | 4/3 | 437 5/3e 4/2b 7/2b 2/29 | 194 3/dc 4/ed 4/dd | 438 0/96 6/ec 4/ed 4/ee 9/52 8/ec 1/39
420 -1 0CfAhgbed 0CeAFbDhg 0CDABghef 0EhGFADCb | 1/c 0/e | 336 0/ac 2/c4 | 192 0/2a6 0/2aa 3/56 | 124 1/66 1/278 1/274 1/2b4 1/178 1/174
421 0 1CFAHIBKDElGj 1ElGkAiCJfHdb 1ElGkAHCFjidb 1EkGJAiClfDbh 1EkGJAiCLfDbH 1EiGfAdCkbLhJ 1EiGfAdCJbHlk 1EiGJAkCLbDfH | 2/2 | 420 3/3c 4/9 0/2 4/1c | 421 2/dd 5/59 5/55 7/19 6/d9 5/99 5/95 1/d9 | 126 3/aa 3/5a 3/66
422 0 1CkAhijLdefbG 1CgAhijbdefLK 1CdAbijKLefGH 0CdAbGhEfkLiJ 1EkFhACLdjibG 1EkJhAiLdfCbG 0EiFjACKLbdGH 1EgFhACbdjiLK | 7/2 | 439 0/1e 3/31 6/29 1/e | 281 5/99 5/95 5/a5 | 282 2/4e 5/66 5/56 4/6e 2/8d
423 0 0ClAHjIKDFeGb 0CiAEDjKlbfGh 0CdAbkjIlGfeh 0CdAbiJkLeFgH 0CdAbGjElkfih 0EiHgAldCbKJf 0EiHgAKdCblFj 0EiLkAhJfbGdC 0EiLkAGFjbhdC 0ELihAJkdcFgB | 4/3 | 404 3/3 4/2b 9/16 1/29 | 194 2/dc 4/ed 4/dd | 438 7/69 6/ce 4/ed 4/ee 8/ad 0/4c 5/c6
424 0 1DeHAblkCJIgf 1DeHAblKCJIGf 1DeHAbIKCFlGj 1FKjgiAdlecBh 1FKjgiAdLecBH 1HIledjKABfGc | 5/2 | 331 0/38 2/a 4/3 | 281 4/66 4/56 4/5a | 287 1/48 1/88 3/e9 3/e5
425 0 0EgihAjbdcfLK 0EflJAbiKgDHc 0EfJiAbKldCGh 0EFijABlKcdHg 0EFiKABjLcgDH 0EGihALBdckjF 0EKihALjdcgBF | 6/2 | 258 4/11 3/23 | 440 6/a5 | 426 0/9e 1/9a 2/c5 5/b5 5/75 6/a5 6/66 6/5a
426 1 0DiGAjKClbeFh 0EihFADKcblGj 0EiFjAClKbdHg 0EgjhAibdfcLK 0EHFkACLBjidG 0EKihALjdcgBF 0GIljKhAfBdEc 0GIledkAJBHfc | 7/2 | 177 3/39 0/29 4/3 | 440 5/a5 | 441 6/e4 2/ce 1/ad 1/ae
427 0 0BAHJilkCeDgf 0CkAfIdJlEGbh 0CiAGJkDlbEfh 0ChAedjKbLfGI 0EiHgAKdCblFj 0FijgKAdlbcEh 0FEHGBADClkji | 1/2 | 206 5/2b 2/31 | 442 1/d8 3/8c 6/95 | 441 1/e4 4/ce 0/52 0/51
428 1 0CkAediLJfHbG 0ChAediLbfKJG | 0/1 | 355 0/3c 1/2c 0/31 0/e | 356 0/aa 0/9a 0/5a 0/a5 | 316 0/56 0/5a
429 -1 0BAeHcgfD 0CDABghef 0DeFAbChg | 2/c 0/3 | 432 2/e4 0/78 | 8 1/294 1/2a4 1/2a8 | 9 1/294 1/2a8
430 0 0ElGHAjCDkfib 0EGFHACBDklij 0EGJHAlBDkCif | 1/0 | 239 0/b 1/3 1/31 2/34 0/39 | 392 2/51 0/5d 1/55 1/65 | 431 1/55 1/95 1/99 1/a5 1/96 1/aa
431 1 0EGFHACBDklij 0EGFKACBihlDj 0EGIKAhBfClDj 0ELFKACjihgDB 0HILEDkjABgfC 0JLIKghefCADB | 5/0 | 158 3/c 3/1 0/31 | 443 2/88 2/84 1/85 4/28 | 431 0/55 0/95 0/99 0/a5 0/96 0/aa
432 -1 0BAfHgceD 0DeFAbChg | 1/c 0/3 | 43 1/2c 0/78 0/43 | 307 0/96 0/aa 0/66 | 444 1/2b4 1/1b8 1/1b4 1/2b4
433 0 0CkAiGjELdfbH 0CkAedjILGfbH 0CiAEDJKlbFGh 0EFigABdKclHj 0FHlEDAKBjiGc 0HliEDjKAcfGb | 0/1 | 432 3/23 2/21 | 243 0/5d 0/6d 1/5c | 445 0/5e 0/9e 0/6e 1/5c 3/d5 1/9c 3/d6 4/65 5/ae
434 1 0CgAedibKfLHJ 0CeAJbiLKfDHG 0DeHAbIJCFGlk 0EHFjACLBkdiG 0EIHjAkLCBdfG 0GlfIjcAKDeHb | 0/1 | 435 4/a 3/3 3/31 4/38 | 446 3/95 3/99 3/69 3/a5 2/54 1/9 | 398 5/5c 0/8a 0/4a
435 -1 0BAfGhcDe 0DCBAghef 0DEFABChg 0FehgbAdc | 0/3 1/3 | 357 2/38 2/a1 2/52 2/c | 447 2/2a4 2/264 2/198 0/6a 0/151 3/2ba | 359 2/198 2/194 2/294 2/294
436 1 0CkAGliDJfHbe 0CkAJfelIHDbg 0CdAblkJIHGfe 0HkJedIlAFCbg | 0/1 | 418 1/38 1/a 3/2a 2/2a | 356 0/aa 0/9a 0/5a 0/a5 | 316 0/56 0/5a
437 -1 0CgAhfebd 0CdAbgHeF 0EGfhAcBd 0FgHedAbC | 3/3 0/e | 292 3/a3 3/e | 422 2/243 2/283 2/3c1 1/19a 2/256 2/266 2/283 2/296 | 188 0/3b8 0/223 0/391 0/113
438 1 0ClAhiJKdeFGb 0ChAKJiLbfEDG 0CdAblIJKFGHe 0CdAbjHlFkeig 0DlGAfeCKJIHb 0DlGAJiCkfEhb 0DieAcJlKbFHg | 3/3 | 108 4/28 5/e | 448 2/c4 3/ed 3/ee 5/96 5/56 5/99 6/65 0/c6 1/5 1/6 | 212 2/c8 3/ed 3/dd
439 -1 0BAfHgceD 0CdAbfeHG 0DEGABhCf 0DFEACBhg | 1/6 0/3 | 206 3/a1 2/38 | 307 0/96 0/aa 0/66 | 231 1/236 1/136 1/113 1/13a 1/266
440 0 0EKihALjdcgBF | 0/2 | 85 0/3 0/31 | 440 0/a5 | 449 0/a5 0/5a
441 1 0CkAedIlJFHbg 0ChAKJiLbfEDG 0EKLgAIdjFhBC 0FijkHAlEbcdg | 0/2 | 206 2/28 1/c | 450 0/e8 0/e4 3/fd 3/fe | 428 0/d8 0/d4
442 0 0CkAfidJLeGbH 0CiAEDJkLbFgH 0FEHKBAjClgDi | 0/1 | 432 2/21 1/11 | 440 0/5a | 449 0/5a 0/a5
443 0 0CkAiGJELdFbH 0CkAedJILGFbH 0ELFiACkjdhgB 0HliEDJKAcFGb | 0/0 | 85 2/3c 2/31 | 293 0/65 0/55 1/54 | 431 3/55 3/65 3/99 3/a5 3/69 3/aa
444 1 0BAiEDKljchFg 1BAiHkJlDcFeg 0BAiJhKlecDFg 1BAiKFEljchDg | 0/2 | 114 3/29 1/31 | 151 2/a2 2/61 2/62 2/91 2/92 2/52 | 389 3/a5 0/a9 0/a5
445 1 0ClAHkIJDFGeb 0ClAKhIJeFGDb 0CgAHkIbDFLeJ 0EFijABlKcdHg 0EFiGABDKclHj 0EIfjAclKBdHg 0EIHjAkLCBdfG 0FGEKCABljiDh 0GlikjHAFcedb | 8/3 | 432 3/23 7/21 | 295 1/84 3/e5 4/55 4/95 6/68 2/28 2/24 5/e8 | 296 0/58 0/68 0/a8 0/98
446 0 0EGLFADBjkhiC 0EGLJAhBfkDiC 0EKHJAliCgDBf 0EKLFADijghBC 0FGEkCABljidh 0FIjedAKLBcGH | 3/0 | 432 5/a 4/23 | 318 1/11 2/41 3/5 0/15 0/19 0/25 | 296 0/25 0/29 0/2a 0/26
447 0 1BAliFEjKdgHc 0BAledHjFKgIc 0BAjglHdFKcIe 1DfJAIbHGEClk 0DeJAbgfLKCIH 1EiHGAjDCbflk | 3/0 | 432 0/23 5/b | 450 1/d4 1/e4 4/8 4/4 | 153 2/d8 2/d4
448 0 0CiAEDjKlbfGh 0CdAbkjIlGfeh 0CdAbGjElkfih 0EiHgAldCbKJf 0EiHgAKdCblFj 0EiLkAhJfbGdC 0EhLkAGFbjidC 0EfiJAbKlcDGh 0FiEjCAklbdgh 0FeIjbAklCdgh | 2/3 | 404 7/3 2/2b 8/2b 0/29 | 194 1/dc 2/ed 2/dd | 438 5/69 4/ce 2/ed 2/ee 6/ad 9/ec 3/c6
449 1 0EKihALjdcgBF 0GIledkAJBHfc | 1/2 | 85 0/3 0/31 | 440 0/a5 | 449 0/a5 0/5a
450 0 0ClAiHjKEdfGb 0CkAfIdJlEGbh 0DlHAIJKCEFGb 0DhLAIJKbEFGC | 1/2 | 451 2/28 1/2a | 452 1/e8 1/d8 0/cd | 453 2/44 2/48 1/e4 3/4 3/8 0/ce
451 -1 0BAFHgCeD 0CgAedHbF | 1/c 0/2 | 184 0/38 1/ac | 366 1/196 1/19a 1/156 1/256 1/3b4 1/3b8 | 454 1/391 0/46 1/3b4 0/16 1/374
452 0 0ClAiHJkEdFgb 0CkAfidJLeGbH 0DiEACJkLbFgH | 1/1 | 105 2/11 0/23 | 440 1/5a | 449 1/5a 1/a5
453 1 0BAFHjClDkeig 0BAFKjCliheDg 0CkAedIlJFHbg 0CkAHjilDfebg 0ChAKjilbfeDg 0DeJAbIlKFCHg | 2/2 | 455 0/e 0/3c 3/39 4/29 5/28 3/b | 456 2/e8 2/e4 3/5e 0/59 1/8a | 428 2/d8 2/d4
454 1 1ClAfJdIkGEhb 0CgAedIbKFLHJ 0CdAbliJkfGhe 1CdAbjiHGfelk 0CdAbgiekfLhJ | 1/0 | 289 3/3e 4/3c | 329 1/44 1/84 0/d8 | 256 4/a6 4/aa 2/ea
455 -1 0ChAgFEdb 0CgAhfebd 0CfAGhbDe 0DEGABhCf 0EhGfAdCb 0FhEGCADb | 0/a 1/e | 252 0/3a 4/a3 3/3 | 457 0/19a 1/2a6 1/266 1/296 1/25a 2/178 4/361 5/2b8 | 188 1/3b8 1/223 1/391 1/113
456 0 0ClAiHjKEdfGb 0CkAfIdJlEGbh 0EihjALKcbdGF 0EiFgACdKblHj 0FlHEDAKCjiGb | 1/2 | 451 4/29 1/2a | 452 1/e8 1/d8 0/cd | 441 1/e4 3/ce 2/ad 2/ae
457 0 0BAljgHeFKdIc 0BAFHkCIDGlej 0BAFHgCeDKlIj 0BAGIklCJDHef 0BAGIkLCjDheF 1DeHAblkCJIgf 1EhLiAJkbdFgC 1HiljFEkAbdgc | 3/0 | 418 5/38 7/3b 0/2a 6/29 | 318 2/44 4/14 3/50 1/54 1/64 1/58 | 296 1/58 1/68 1/a8 1/98
'''

# The two rails. All port numbers within a bank are in actual XOR order.
# The low bit of a side index changes the side within its type.
SIDES = SQ
BINARY = (0,1)

def trace_ports(n,E,L):
    """A graph on n vertices with half-edges at the ordered list L.
    Return the exact boundary pairing, rejecting any closed component."""
    adj=[[] for _ in range(n)]
    for u,v in E:
        adj[u].append(v)
        adj[v].append(u)
    for j,u in enumerate(L):
        adj[u].append(~j)
    if any(len(a)!=2 for a in adj):
        return None
    out=[None]*len(L)
    c=0
    for i,x in enumerate(L):
        if out[i] is not None:
            continue
        prev=~i
        while x>=0:
            a,b=adj[x]
            require(prev in (a,b))
            prev,x=x,(a if a!=prev else b)
            c+=1
        require(out[~x] is None and i!=~x)
        out[i]=~x
        out[~x]=i
    if c==n:
        return tuple(out)


def glue_pairing(source,prior,E,land):
    # Keep both the old external positions and the old outgoing positions.
    M=0
    L=[]
    if prior:
        wires,matching=prior
        M=len(matching)
        keep=M-len(wires)
        P=[(u,v) for u,v in enumerate(matching) if u<v]
        P.extend((keep+i,M+x) for i,x in enumerate(wires))
        L=list(range(keep))
    else:
        P=[]
    P.extend((M+x,M+y) for x,y in E)
    return trace_ports(M+4,P,L+[M+x for x in source+land])


@lru_cache(None)
def bank_step(state,cap,L,final):
    # A cell with one remaining matching, or with both (cap=2).
    E=SIDES[2*cap:2*cap+2] if cap!=2 else SIDES
    res=set()
    for m in range(1<<len(E)):
        for t in range(1 if final else 16):
            A=[]
            for k in BINARY:
                P=[i for i in range(4) if t>>i&1==k] if not final else []
                R=glue_pairing([i for x in L for i in SIDES[x^k]],
                               state[k] if state else (),
                               [e for i,e in enumerate(E) if m>>i&1==k],P)
                if R is None:
                    break
                A.append((tuple(P),R))
            else:
                res.add(tuple(A))
    return frozenset(res)


@lru_cache(None)
def prefixes(cap,L):
    V=bank_step((),cap,L,False)
    stages=[V]
    for _ in range(6):
        V=frozenset(w for v in V for w in bank_step(v,2,(),False))
        stages.append(V)
    require(stages[3:5]==stages[5:7])
    if cap==2:
        require(stages[0]<=stages[4])
    return stages


@lru_cache(None)
def strand(left,L,right,R,r):
    return frozenset(tuple(y for x,y in w)
                     for v in prefixes(left,L)[r]
                     for w in bank_step(v,right,R,True))


def normal(A,B,r,ga,gb):
    # ga=1 reverses the default Y at A; gb=1 reverses X at B.
    a,b=A
    c,d=B
    if ga==gb==0:
        if r==0:
            return (a==b==1 and c!=d) or (c==d==0 and a!=b)
        return (a!=b and c!=d) or (a==b and c==d and (a==0 or c==1))
    if ga==gb:
        if not r:return (a==b==0 and c!=d) or (c==d==1 and a!=b)
        return (a!=b and c!=d) or (a==b and c==d and (a==1 or c==0))
    if r==0:
        return a==b and c==d and a!=c
    return (a!=b)^(c!=d)


def local_tests():
    checked=0
    for ga,gb in product(BINARY,repeat=2):
        for a,b,c,d in product(range(4),repeat=4):
            for r in (0,3,4):
                i,j,k,l=(v//2 for v in (a,b,c,d))
                if not normal((i,j),(k,l),r%2,ga,gb):
                    continue
                if i==j and b!=(a^(i!=(1-ga))):
                    continue
                if k==l and d!=(c^(k!=gb)):
                    continue
                if r==0 and ga==gb:
                    if (i==j and a not in (c,d)) or (k==l and c not in (a,b)):
                        continue
                T=strand(1-ga,(a,b),gb,(c,d),r)
                require(any(all(set(P[:2])=={2,3} and set(P[4:6])=={6,7} for P in R)
                           for R in T),(ga,gb,a,b,c,d,r))
                checked+=1
    for a,b in product(range(4),repeat=2):
        for flags in product(BINARY,repeat=2):
            end_general(a,b,flags)
        if a//2!=b//2:
            ordinary_route(a,b)
            for q,bit in product((a,b),BINARY):
                side=TYPES.index(frozenset(x^bit for x in TYPES[q]))
                single_route(a,b,side,bit)
    return checked


def join_special(a,b,x,y):
    E=[(j,8+(j^x)) for j in BINARY]+[(j+2,6+(j^y)) for j in BINARY]
    for o,P in ((0,a),(6,b)):
        E.extend((o+j,o+e) for j,e in enumerate(P) if j<e)
    z=trace_ports(12,E,[4,5,10,11])
    return z and min(z[:2])>=2


@lru_cache(None)
def completes(A,B):
    # Bijections across the two already processed rail stretches can
    # differ between the two colours.
    return all(any(join_special(a[0],b[0],x,y) and join_special(a[1],b[1],w,z)
                   for a,b in product(A,B)) for x,y,w,z in product(BINARY,repeat=4))


@lru_cache(None)
def robust(top,bottom):
    def choices(spec,cap):
        a,b,c,r=spec
        return {strand(2,(2*a+i,),cap,(2*b+j,2*c+k),r)
                for i,j,k in product(BINARY,repeat=3)}
    return all(completes(A,B) for A in choices(top[:4],top[4]) for B in choices(bottom[:4],bottom[4]))


def equations(A,B,r,ga,gb,I,J):
    v=[]
    if A[0]==A[1]:v.append((I,I+1))
    if B[0]==B[1]:v.append((J,J+1))
    if not r and ga==gb:
        if A[0]==A[1]:
            v.append((I,J+B.index(A[0])))
        else:
            v.append((J,I+A.index(B[0])))
    return v

def forest(prior,vertices,edges,keep):
    groups=list(range(vertices))
    for i,x in enumerate(prior):
        groups[i]=x
    for l,r in edges:
        a,b=groups[l],groups[r]
        if a==b:return None
        groups=[a if z==b else z for z in groups]
    Q=[groups[i] for i in keep]
    return tuple(Q.index(v) for v in Q)


def start_sets():
    for u,v in product(BINARY,repeat=2):
        Q=set()
        for a,b,c,d,e,g,h,k,l in product(BINARY,repeat=9):
            if normal((a,b),(g,h),v,0,0):
                F=forest((),7,equations((a,b),(g,h),v,0,0,0,5),(1,2,3,4,6))
                if F is not None:
                    Q.add(((g,d,c,3*u,1-l),b,c,d,e,h,k,l,F))
        yield frozenset(Q)


@lru_cache(None)
def next_front(x,u,v):
    q,a,b,c,d,e,j,k,F=x
    R=set()
    for t,y,g,f in product(BINARY,repeat=4):
        if not (normal((d,y),(e,g),u,t,j) and normal((a,b),(g,f),v,j,k)):
            continue
        # relabel first four old and new A types 0..5, B types 6..8.
        P=forest(F[:4]+(4,5,(6 if F[4]==4 else F[4])),9,
            equations((d,y),(e,g),u,t,j,3,6)+equations((a,b),(g,f),v,j,k,0,7),
            (2,3,4,5,8))
        if P is not None:
            for l,z in product(BINARY,repeat=2):
                R.add((q,c,d,y,z,f,l,t,P))
    return frozenset(R)


def successor(j,n):
    if j%2:
        return j-2 if j>1 else 0
    if j+2<n:
        return j+2
    return n-1 if j==n-2 else n-2


@lru_cache(None)
def finish_front(x,P):
    q,a,b,c,d,e,l,h,F=x
    n=len(P)+2
    # Translate the current even index to 2. The top is n-1.
    for w in product(BINARY,repeat=(n-5)+(n-2)+(n-4)):
        A=[None,a,b,c,d]+list(w[:n-5])
        B=[None,None,e]+list(w[n-5:2*n-7])
        H=[None,l,h]+list(w[2*n-7:])
        require((len(A),len(B),len(H))==(n,n+1,n-1))
        T=None
        E=[]
        for j,u in enumerate(P,2):
            r=successor(j,n)
            if r==n-1:
                T=(A[n-1],B[j],B[j+1],3*u,H[j-1])
            elif not normal(A[r:r+2],B[j:j+2],u,H[r],H[j-1]):
                break
            else:
                E.extend(equations(A[r:r+2],B[j:j+2],u,H[r],H[j-1],r-1,n-1+j-2))
        else:
            init=F[:4]+tuple(range(4,n-1))+((n-1 if F[4]==4 else F[4]),)
            if forest(init,2*n-2,E,()) is None:continue
            require(T is not None)
            if robust(T,q):
                return True
    return False


def rails():
    # Integer subset automaton with subsumption by smaller sets.
    basis={}
    rev=[]
    def code(x):
        if x not in basis:
            basis[x]=len(rev)
            rev.append(x)
        return basis[x]
    def mask(D):
        return sum(1<<code(x) for x in D)
    def members(X):
        while X:
            b=X&-X
            yield rev[b.bit_length()-1]
            X-=b
    @lru_cache(None)
    def next_mask(x,u,v):
        return mask(next_front(x,u,v))
    sets=list(start_sets())
    H=[(mask(V),(i,),sum(divmod(i,2))%2) for i,V in enumerate(sets)]
    memo=[[],[]]
    for X,k,z in H:memo[z].append(X)
    for i,(X,key,z) in enumerate(H):
        if any(Y!=X and X&Y==Y for Y in memo[z]):continue
        require(X,key)
        for n in (3,4):
            for P in product(BINARY,repeat=n):
                if (sum(P)+n+z)%2!=1:continue
                require(any(finish_front(x,P) for x in members(X)),(n,P,key))
        for u,v in product(BINARY,repeat=2):
            R=0
            for x in members(X):R|=next_mask(x,u,v)
            zz=z^u^v
            if any(R&Y==Y for Y in memo[zz]):continue
            memo[zz]=[Y for Y in memo[zz]if Y&R!=R]+[R]
            H.append((R,key+((u,v),),zz))
    # Check that the final smaller sets alone form an induction certificate.
    for i,V in enumerate(sets):
        z=sum(divmod(i,2))%2
        Z=mask(V)
        require(any(Y&Z==Y for Y in memo[z]))
    for z in BINARY:
        for X in memo[z]:
            require(X)
            for n in (3,4):
                for P in product(BINARY,repeat=n):
                    if (z+n+sum(P))%2:
                        require(any(finish_front(x,P) for x in members(X)))
            for u,v in product(BINARY,repeat=2):
                R=0
                for x in members(X):
                    R|=next_mask(x,u,v)
                require(any(Y&R==Y for Y in memo[z^u^v]))
    return len(H),len(rev),[len(V)for V in memo]

def split_mask(E,m):
    return tuple([e for i,e in enumerate(E) if ((m>>i)&1)==1-k] for k in range(2))


def inventory(n,D):
    return [{edge(4*x+a,4*((x+d)%n)+(a^b)) for x in range(n) for a in range(4)}
            for d,b in D]+[{(4*x+a,4*x+b) for x in range(n) for a,b in SQ}]


def named_triples(w):
    circular=w+w[:2]
    return [circular[i:i+3] for i in range(len(w))]


def seeds(W,pack=False):
    # T certificates only for the finite small starts. Both orientations
    # are tested. The optional packing includes the two initial triples.
    L=[named_triples(w) for w in W]
    for i,A in enumerate(L):
        for x,y,z in A:
            if {(x^y)%4,(y^z)%4}!={1,2}:
                continue
            b=6-(x%4+y%4+z%4)
            for j,B in enumerate(L):
                if i==j:
                    continue
                for q in B:
                    for u,v,w in (q,q[::-1]):
                        if u%4==v%4==b and (v^w)%4 in (1,2) and w not in (x,y,z):
                            D=set((x,y,z,u,v,w))
                            require(len(D)==6)
                            if not pack:
                                return True
                            # Only t=3,n=5 needs this auxiliary calculation.
                            require(len(L)==4)
                            c,d=[e for e in range(4) if e not in (i,j)]
                            if any(D.isdisjoint(p) and D.isdisjoint(r) and set(p).isdisjoint(r)
                                   for p in L[c] for r in L[d]):
                                return True
    return False


def base_inputs():
    for n in (5,7,9):
        for m in range(1,1<<(n-1)):
            D=tuple((i//2+1,i%2) for i in range(n-1) if m>>i&1)
            if len(D)>4 or len({d for d,_ in D})==len(D) or not any(gcd(n,d)==1 for d,b in D):
                continue
            yield n,m,D
SMALL_WORDS={
 (5,3): ('02j376beafig14859cdh', '0157ab98cefdghji2364', '0549d8a627bfjei31hcg') ,
 (5,7): ('0236ec9hd84gifjba751', '05419bej3f762ia8cdgh', '0895hji6b372aefd1gc4', '0g85d946afb7j2ei31hc') ,
 (5,11): ('0gd941c857362fibaejh', '0d45ce72ijfb6a318hg9', '015gcdh489bei76faj32', '046j2b7a8dfe3ig1hc95') ,
 (5,12): ('023f7e6ja8gib9h54cd1', '089gh4d576fe2aijb31c', '0df2ba3ec5g46i7jh819') ,
 (5,13): ('02aefb3159dc8467ijhg', '019hd45gce2i6f7bj3a8', '0981df3e7j62baig4h5c', '04c1h8g9bie6ajf2375d') ,
 (5,14): ('013ighj6eb2fa75498dc', '0h58ab32eji76fd4g1c9', '0d5g819hc463fe7jbia2', '05ce3aj27fi6b9gd14h8') ,
 (5,15): ('02e6iajf3b75d19h8g4c', '059bjef72a63ig1hcd84', '0hd946bfaei2j73158cg', '01c5g98a3e7ib2f6jh4d', '08145hgdfij3267abec9') ,
 (7,3): ('058a67bfdhlgko1pr32qmnjiec94', '027afighcd8954136bejmklnrqop', '01573qnimr2648cgd9baefjhkplo') ,
 (7,7): ('057326ecdfabjinmrqokh941plg8', '048d5913njebfimq2a67rphgcklo', '02rjfnq36b7aiemkgd98chl1o45p', '0kpogiq64c9b3rnldhjm27fea851') ,
 (7,11): ('0451oq3762rpklnjabeimfdgh8c9', '02ne7a63rqmjfbiglchd9485ok1p', '018dcgkhlop46rijefa3mnq72b95', '0lpg98aec57b6finrmkd4132qjho') ,
 (7,12): ('023biajrq64dk189ghpo5ce7fmnl', '013nemklcdf6rpgo457qijh8a2b9', '08gir76efn2m3abjqoh91ld5p4ck') ,
 (7,13): ('01lkc8giabjfn3m26e7qrp459dho', '0kgcef6a32bir75op184dlnmqjh9', '08aemiq2njr64c5df73b91koghpl', '02ajienr315pg98hlcdkmfb76qo4') ,
 (7,14): ('02nf6riq7em3bja8glop54dchk19', '085dg9hoq36b2aijr7fmnecl14pk', '05oghprmjeb981327afinq64ckdl', '01o49c576efd8hjqr2mkln3abigp') ,
 (7,15): ('0kc4og8ab32me6qijr7fnld5ph91', '02b754pkm3nia6rqjefdc9glh81o', '058choqmiben2ajf673rpgdkl149', '089d463qnmr27aecgifbjhko51pl', '048dhgk13afmjnrie7q26b95clop') ,
 (7,19): ('02ifjebnm63rqa75lgc849dhkp1o', '013q2rpd8ol95hcefb7nji6amkg4', '051dcop9brfa8k46273jmqeinlhg', '0plkoqnrmigdf32eab67jh14589c') ,
 (7,23): ('02mrqnf3jiea64glkp1d857b9hco', '0kce26maqig89pdfj7nbr31h5lo4', '01ok849cghjeb63qmifa27rnld5p', '0gd9l154khprjmn32i67abfeqo8c', '05914cdhlpogkme6q2rf73bjnia8') ,
 (7,27): ('0pl5hc9b2ne7a63jfrqmigkd148o', '013mf62eqa8dgco57njibrpkhl94', '051p98kolcd46mafir273qnbejhg', '02q76bf3rnieajmklg9dh1op458c', '095cefdpg4k18hoqj7ba32i6rmnl') ,
 (7,28): ('0k4d5pgh819lnb32ef76majirqoc', '01kdlcen3mf6rjho8gib2aq754p9', '02iqj7e64go5cdprba89h13fnmkl', '08kc4oph5l1dfr7n2meq6ia3jb9g') ,
 (7,29): ('0cen2i6qm3fbaj7rpl154kdhg98o', '02b3nfd9hjie76rqamkl5co4p18g', '08h1d46ea32qjrimf7bnlckgop59', '019bj3rn75hldpgia2m6feqok8c4', '0k137qibrfjnme26a84gcd5ohp9l') ,
 (7,30): ('0p4o57nb23fdce6riqjma89ghk1l', '02mejr7f6q3abinlc49hogpk85d1', '0g4dkloc9brfen2ijaq76m318hp5', '08gdprmfn3bjh1oqe72ai64kc5l9', '0kmnqr2eb63j7afigld8op9145hc') ,
 (7,35): ('0hlp15gkoq3ran6j2fd9bm7iec84', '0598prnjh4lkmq276abfe3ig1cdo', '0236bejmrqnifa758dglo149chkp', '0dhgcpo9k5462rea8lnmijfqb731') ,
 (7,39): ('023niafqrejmb6759dhp8lkgo4c1', '0o9148cdlnme6ar7f2qi3bjhg5pk', '0451plh9banq3eckodfj62rm7ig8', '0d5khcg136qbefnrjim27a894lop', '058dgl1oqmk9cpr37bfiea2jn64h') ,
 (7,43): ('048dholcg51kprmjnq327aeif6b9', '0hko59gpl8c146jq7erib2nm3afd', '01gijhl4dop89kmbanec5736rqf2', '0pc9oqmfeb7in62jar31854hgdkl', '05kglnr2qbfje3im76a8hcd94p1o') ,
 (7,44): ('08gia2m7fqo4ld5phjre6n3b91ck', '02fnmkl81g9ho5cpribq7e3aj64d', '01lnar76qi32jbmefdc45k98pogh', '09odk13mf6rqji75gp4h8ab2necl') ,
 (7,45): ('08pogkmib91lcd57efn32qra6jh4', '098giajn2b31phdlk5c46remf7qo', '0h845plna3m2jri7bfq6ecg1k9od', '0kohg59df62abjiqm73enrp4l8c1', '02fjqbmn67r3iea815o4dkcpg9hl') ,
 (7,46): ('0kcdol1458gh9b3a27qj6nmefirp', '091gpc57eb6f2jmrq3ina8ho4dkl', '02re67fmk5dgiajbqo98p4hcln31', '05g9c1opkhjra7ib2m3enfq64ld8', '0dfabm7r632nqijec49k18lgo5ph') ,
 (7,48): ('023frbn75l89pdoceqamk4hj6ig1', '0hg546mnab9lk8oprqfe2i7j31dc', '0g4ln67mbqo9k5h1cp8are3ij2fd') ,
 (7,49): ('0467imnaqfbre2j31h5gkod9lp8c', '0hlk954gijf26nb7mqr3ea8opdc1', '0d1ghj6mk57nl489pcei23frabqo', '02qefdh4k8l51prnj73i6amb9ocg') ,
 (7,50): ('0g5hcej76bamni2rfq314l8k9odp', '0hg45kl9p8afi63jmrbe27nqocd1', '0df23eraqbm75ln6jig1hk498opc', '02jh46mkprqef3i7anb9c1olgd85') ,
 (7,51): ('02eqabfjhd9colk84gimrp136n75', '0d1gl946j2rf3qnbm7iea8ch5kpo', '01o854kghlp9bejnr32qma76ifdc', '041hko95lnmji3726afqbrecgd8p', '0g51cpdoqrani2fe3j7b6mk98l4h') ,
 (7,52): ('0g5d1h46ef7mbjiaqrp9kco8ln32', '013ecp89og4km6n7i2fqbarjh5ld', '08a2emnbr76j3fdoqighp54c19lk', '0h9b3i6qerfnam2j75k8g1l4opdc') ,
 (7,53): ('08p159l4okcdfba62eqr3jnm7igh', '0d19ogcera2m6i3nbqf7jh48lp5k', '0g4kl5h13ei2qamb7n6jfrpd98oc', '04c1ldoph9k8g573bjrnaimq6ef2', '01gkmea8cp9br7645dhlnf32jiqo') ,
 (7,54): ('08od576q31gl94chprjiaf2ebnmk', '0541cpklo98dfnqa72merb3j6igh', '01ln63eqfi2arm7jb9hk4op58gdc', '0g46ej2rf3i7nambqock8l5h19pd', '023niqr7fec9k5go1dl4hjm6ba8p') ,
 (7,56): ('0d13fmn2ij67erqohg45klcp8ab9', '023anec5odk98l4pribqf6m7jh1g', '0h5ln7qamb2j3efr6ig9pd4k18oc', '01cdf2eqjarbn64h8km3i75gpo9l') ,
 (7,57): ('0op8ln62qb9km7era31c54hgijfd', '09g4k5od1prqmanb2f6j7i3ec8hl', '0ho9pl57qaen2j3mfbir64dk81gc', '023rnjqfeimb76a89dcokl4pg5h1', '048oqe2i6mn73frbajhdpcl951kg') ,
 (7,58): ('02bif6rm3ajenq75k1hg4dp8olc9', '0c5oh81dk4pg9bm72eqj6i3franl', '05l46mafqo9pc132rinbe7jhk8dg', '0dco14h58aqbre3j2fmn67igl9kp', '0hcefdoprq36ba7n2ijmkl8945g1') ,
 (7,60): ('0gi7j3nbre2fqam64k8odp9l1h5c', '0891dl54ghpocef3bj67narqi2mk', '02jqe3abi6nlc4dk18ho57mfrpg9', '01g5k9oq7en2bm3ir6fdcp4hja8l', '0h9bq6emnf7rjia231ckl4og8p5d') ,
 (9,3): ('02zuy315946a7bejnqvrmifd8chkglpotxsw', '04589dhgceijfab6732ywtpkmqrnlosuvzx1', '057263zyvtspruqoklhjmnigdc9bfea841wx') ,
 (9,7): ('051w463yusxtvrz27aeimqokphgc9bfjnld8', '02yz3bjrpswtoglhd94ckme67fnvuqia85x1', '048cefd57zurmnqvy6ba2319hjigkltsopxw', '0skhcdg89541tplowyqrnifa62umjeb73vzx') ,
 (9,11): ('02zx154dclohjmry3uvqnifbe76a89gkptsw', '0tkhlnmv26495c8dgib7yw13aefjqzurpsox', '018hc9df6b23zyvrquslgpw57ajneimkotx4', '05841sxwtvz6372yunrijecghdklpoqmfab9') ,
 (9,12): ('08hpowxz6emuvtskc54dlnf7yqrjig9b2a31', '09hogpw4x57zry6fecdktls18ajqib3vmnu2', '0t198ghjbairpxoqzyw5dfmklc467env23us') ,
 (9,13): ('0wx1tvz6459dkmqyu32bija8ghoprnf7ecls', '04dltxphjrqokg98c5wyz73bfmia26envus1', '02v3zry76abjnlptkswogiqumefdc4x518h9', '084wpgcklhd57b913aeirvmnu2y6fjqzxost') ,
 (9,14): ('05cltsuzrpkmnv3yqoxw14672afebijh8dg9', '013uria8gotw5d49hkce7y6zqjb2vmfnlspx', '02zx54cdlks1tvunqighpowyrjme6f7a3b98', '0tkdfinejab632umrqvyz75819cholgpw4xs') ,
 (9,15): ('08cgkosptldh9541xzvnqibjmru23af6e7yw', '0tkd4xw5cls18hopryvmf72benu36zqjaig9', '058a6491wtoqrzuy2v37bfjiemnlgdchpksx', '015762ab3zyqvtxolkmuswpghjrinfec9d84', '02z7aejnrvuqmifd5xplhkc4wog89b6y31ts') ,
 (9,19): ('0oqmr32yaecdfighj7bnzvu64swtplk859x1', '048d9cotvrpsglnmy31wkh576abfjie2quzx', '051498wyz2736bejvqnimafrusxthlokpdgc', '026iuyv7a8chd1post54gkmjnrqef3zb9lxw') ,
 (9,23): ('08aeqolkptsx5762uymifb913rnzvjhgdc4w', '02yzb63famej7vruqniglphckoswt145d89x', '0159dpsuvtlhkmnfrjiabe6yq237zxwogc84', '0ocefjmrpxt58w1dh9lnb3yvqiuz27a64gks', '05htop1xldf7bjnv3zrqmu6ie2aywk8gs49c') ,
 (9,27): ('0w1326aenruifb7yvzqjmkpt59lochgd84sx', '0oh894x1572z63yrfdkwpgiebajnmquvtslc', '02bir3aymf67ec9glkhjvqopsunzxtw854d1', '0tkoxlhdprmv2qnijefa73uzyw5c81sg46b9', '05htoswx9dcgk8ami6uy2eqrv7jf3zbnlp14') ,
 (9,28): ('0s4x5wk89ld1tv2qrfnz7emy6u3biajhgpoc', '0tkslnb9xzqjvmfe6iu2ay75cd4w8gohpr31', '081pxowyqe23f67jirzbamnvusg45dkclth9', '02bjryz64cenumklxwpdf7v3a8h5ts19giqo') ,
 (9,29): ('0w8a3bjhos459lkd1tpxzy7fnmqrvu2e6igc', '0tkw4dlph518gsunrf3vjaiqz67b2ymecox9', '089baeqyuirznj7vmf6231powxt5dhlc4gks', '04x1stlne75wprya6u3zv2qjfbimk8cd9hgo', '02amuqokc5xlswy648htvnbz73rjiefdpg91') ,
 (9,30): ('02qnvu3rmjafdphkst19x458wy7zbe6iglco', '0s4cktld18gprunemvqohj75wxzy6fia32b9', '0xspwtolnbiu63yvjrfeqz27amk8h5dc9g41', '089lx5tv2umyab3fnzrqije764dkpow1sghc', '05ce2a8dgoxp13v7fmniryqjb6zuslkw49ht') ,
 (9,35): ('02367bfd8459cgkxwyzaeimnjhlprquvtso1', '0462finlkoqvy3157abejmruzx89wshcdgtp', '058ce3qfanybmz2rv6ju7iglotw149dhkpsx', '0wl8a6b9kmqnrefjivz372yus5gh4tx1cpod') ,
 (9,39): ('0d8419cea23bfqy675gimjnvuzrphskoltwx', '08xsurmqna72yz3v6bejifd951t4hklwogcp', '02fj6a85xzvierqosw49kptgdchlnmb7uy31', '045spxtvqujh98gldo1ckmz7inr263efabyw', '05dhgkx1w9bjrvynf73qiaz2ume64c8lpots') ,
 (9,43): ('02rvuqmny76z3ec5wxt4hgibajfd9kposl81', '0x89546a3qzvy2fbminrpto1su7ejhkdcglw', '04doh8aenlkxzmfqryujiv62b9wstg5731cp', '058dgkoxsplhc941wy36beifa72zurmjnqvt', '0dhs51x48cloqj6feri7byzanu32vmktwpg9') ,
 (9,44): ('0dk9ghjbmf6v2renlc45st1oq3u7ia8xzywp', '019birynu23vmzajqfe764w5xpg8hodcktls', '0tgivus18lkmna3ec57zqrj6yb2fd4xwoph9', '02ab31cprz6emujiqy7fnvt4hskxog5dlw98') ,
 (9,45): ('048cd915xtplkmnrvz37bfjhgiea62yuqosw', '018aivujrpgtks5clwxoh4dfnyz67emq32b9', '0dokc13banlh8g9wpxzqjiref2umv6y754ts', '0tv3a2ryqf7zmibj64x8ldkgcenus1ow59hp', '02vnjazrqi7u3e6fmbyw4cpog5dhslt1xk98') ,
 (9,46): ('09h4wtkmrqnyvuz72a8gold5xspcefibj631', '023bai7erujmzyqv6fnlstopkdgh89c14xw5', '08lt19giqoxpwybmu2fd4c576env3azrjhks', '0d8xkclw9b2vmfa7yrinu3ejqz64tg5s1ohp', '0tvijanmeb6y3qf7ushcdow18549klgpr2zx') ,
 (9,49): ('045su67jf23eaybzx9w8koqmightvrnlpc1d', '0wxlkg59doptsh48ceq2rfbnzyma6jvui731', '0ocdprefq3zanyujhl89bmkwsg4tx157vi62', '0p1os46vzmnjie2ywl9kx8ab7uqr3fdh5tgc') ,
 (9,50): ('0c945hk8wyaz236uifdglo1prqnmbej7vtsx', '0od857641w9xklnabzmjigthsuvy3rf2qecp', '0dpot5gs4hc13ermkwlxzynivqfa89b6ju72', '05spk9l8xwt4ghjv6i7amybnzur2ef3qocd1') ,
 (9,51): ('0ostvzy2eafquigch5736bnjmrpk8d149wlx', '05s467ijeq2fruvy3zb9dpo1xwthgklnma8c', '01w89kxzminyabfe3qr26v7jushlot45gdcp', '02zu7bymqna6jvif3recokwsx9lgtp1584hd', '0wyu6iebmkhjfdoqvrnza7231c95tx8lpsg4') ,
 (9,52): ('02aiqyzrpoghtv3bj76efd1c45xk9w8lnmus', '0dl9xwk8azmbynf3ecoq2rju6iv75gt4shp1', '08gi7u23rfqemyabznvj64wodcks5h91tlxp', '0o13qre2f7zx89bnamklwy6vuijh4gst5dpc') ,
 (9,53): ('048cg5d9hprf2qe3v6iju7bmzaynlkswxt1o', '0doshjnaervz7fby2u64t59x8gkmiq31cplw', '023zba6efd1px57jvnrqymuigh4stl8w9koc', '08a2emnf3b915sgoquyw4ckxzrj67ivthldp', '01xl98kwoptg45hdceiamqfjbnzy62r37vus') ,
 (9,54): ('023vqfebzany6ijmru75gld8khtspo14wx9c', '0sklt5xph9by3q2erjvuzmafni764c1dg8wo', '019wkchjb63eqia854tgsumnvyz72frpdolx', '05dcoqya2uje6v7fig4hsx89kmb3rznlwt1p', '0df31wymecpkxz2rqnba7j6uivtogh5s49l8') ,
 (9,56): ('0tvji67ecpw5g4hodk98xlsunmyazb2fqr31', '0opgt4xzqe2rf3a8l9wkmv6juibny75hs1dc', '09giv23qoxwybmaj7u6znlkth81c5s4dferp', '02qjhgst546fmzyri7vu3enab9xk8wlco1pd') ,
 (9,57): ('0w89byuqo1cpgslxkt5732erfmi6vzanjhd4', '0dfqenuj7645shoxtgiv2bz3amyrp18clkw9', '0pt48hg59lws1xznyabiu3rq26jfe7vmkodc', '02f3qmb7yz6uvrnl8ajiec5wx9kg4htsopd1', '0tvjqzmnbf6ae315hlpwy2ri7us4x8kd9gco') ,
 (9,58): ('0pkhg4s57ivtw18abyz23rqnu6jmfecdoxl9', '02qv7yrfiu3ajeb6znmkd14985gsxwpcloht', '0xzaf3qe27ujvywlnbmrpst5h46igd8k9co1', '054toqf2re31chsuv67jinaymzb9wkx8lgpd', '0op1slktg9x4df63yne7amv2biruzqjh8w5c') ,
 (9,60): ('0s5g4x8wybnaij6vumz7f2er3qo1dcphtkl9', '08gpdltskmv23abirqf6e7junyzxw54coh91', '0t18k9gsu2azqiv3bjh5cemnfd467yrpxlwo', '0dkw4sh89x57iu31pogtvjqefr2bmay6znlc', '02qymf3env7u6igh4t5doxkc1sl8ajrzb9wp') ,
 (9,67): ('02yust9p5467bfea8dx1hlnrvz3jimqokgcw', '04opr7n315lkm2iyec8swxtd9ba6quvfzjhg', '05984khcdfa72zurmjeb63yvqnigw1lotpsx', '0kplgdhxzywtvbrqaueifjnm623758osc941') ,
 (9,71): ('0ws8ckopr73zfvnimuqyea26bjhxtl1495dg', '05pkgw1h9cstdlo84672urmnqvy3bafiejzx', '04cwoqaiyuvt91xd8ghkspl57fnj36mebrz2', '0klhdcgiq6efbv3nrjm2yw45xp98a7zusot1', '085132ijfd9b7nlgo4kmqrvzy6auechptwxs') ,
 (9,75): ('048cghlp513jn7rquy26aeimvzfb9dktxosw', '02bifeja36zqnmruvt98schxdglopk41wy75', '0klnua81stdfvrb7645ceyijhoqm23zxwpg9', '0tp95wclsue73nryzjfm6qabv2igko8hd4x1', '0gwto49cd85l1hkmjqvy3uz27af6benirpsx') ,
 (9,76): ('0ks8ohp5c4wxdl13biaqjry6mnfz7eu2vt9g', '089h1tlkcdf6457ywogpxzqrijb2a3vnemus', '023uajzrp9bvfmktsln76qox4d5wceyigh81', '0tdk4opwg8abr7fe6zyqi2mvun3jhx5lcs19') ,
 (9,77): ('0gwcs8oh1x4d95lptkmqaeijf67brvzyun32', '0kdxhg8cl154osuvt9pribajn73zq6efm2yw', '089gpw5c4koxzrne7y6aiqjhldfb2vmu31ts', '019hpx57zfv3bjrqueyigowskcdtlnm62a84', '0txw46zj3au2imecgkls18hd5poqyr7fnvb9') ,
 (9,78): ('02mn3jhcefvurpks81l5xwgd49b6z7yiaqot', '0k4cd5wtlsu36fiqyenvmjbrz27a8gop91hx', '08hpgldxowyrmue6457nqvbafzji231sckt9', '05cw14olkh98dtspxzunfmejqr76yv2a3big', '01tv3yzq6mkdf7eb2uajrinlc9gho85pw4xs') ,
 (9,83): ('0gwcsxhdt9p584kmyuebfz2i6aqrvj7n31lo', '041wtospkh59d8ceam6urb723fjzyvqniglx', '057rfeyw8ab94stxzvuim2q63jnlhcokgdp1', '02eijht5467vbnzuqmr3yafd1x98oplkwsgc', '0k8sua73zb62yifvtprnmjeqo4gh15l9cdxw') ,
 (9,92): ('0kcl5d4wx98sune7vf6zjba31thpgoqirym2', '0t5xdp9gijrq2ec4owkmnvb3f7zy6ua8h1ls', '0918ghoxpwy7rzbi6qa2uemfn3jvtldks45c', '08ocdfeyaium67jqznlx4kts1pr3v2b9h5wg', '01dt9lk8wcsg46eqyi23uvmajhxzfrbn75po') ,
 (9,99): ('04koqv6jmrbeifd9wtpsuyn723za8l5gchx1', '059tswcerpod8467iybfvujh13qanlgkm2zx', '02yefq63njzua7rvimb9plhkxtos8541cdgw', '0k94ol15shdtginqm6ab73jeur2fzvywx8cp', '0gh4tvb62ijfae3yzmnrqu75pklw1o89csxd') ,
 (9,108): ('0s5wclktgiba8o1hxd46mfv23une7yzjqrp9', '02fzreujiybvmnld576qa31t9gowpc4hskx8', '0kdc189hj6yqia2rb3emuvnf7zxop54tslwg', '0tvi2b91l5gpxw4kmz6fq3jr7uanyecs8hod', '01su2mbjazqo4x5ck9wyri7n3v6efdtl8ghp') ,
 (9,112): ('0pcsu6vi7r3qabm2eynl9t5g4k8wxdfzjh1o', '0kxh4s5pdtgi6q2rfeu7nzmaybvj31lw98oc', '0gshtvuj76mk9xzbreqf3na8l54op1dcwyi2', '01ce32fv75hgwklx8st46jiuazymnb9prqod') ,
 (9,113): ('02q6iuefdprbzn7vj315hxlw9tgsoc8aymk4', '0dh1l5g4txzybmna6ju7ivrqf23ecs89pokw', '0gwyijh457b9kx8lnr3fzaeqm26vustdo1cp', '0cgi2reyu67jfbn3qamzvthswx1d95plk84o', '0kghl9xdcw8oquabvfr73zjny2eim64s5tp1') ,
 (9,114): ('02mk9b63qo4htsxlgwyerfvj7niuza85p1dc', '0572ebaf3nl9cwxh146iymzjuvqrpsgdto8k', '0odfi2qnzbyv6j3rma7uec1l5s4tghkp9w8x', '01wkl8sur7ivbm6qany32zfejhcopdx9t54g', '0d894kxzyau67vtwlo13eqf2rbnmjig5hscp') ,
 (9,116): ('0k98gs4thjr3fe2anbz7v6muiqywx5ldop1c', '02mklwcdf7j3qrzaig5hpx8st19bvnyeu64o', '08kwog4h1lnfzmayijb3vt9xd5pceq67r2us', '0dt54ksco132i7uvj6emnzybrfqa8wghxl9p', '0gtl8oq2fvi6ymbaujzxkc4w9hs57n3erpd1') ,
 (9,120): ('0th1op98l5gscefmv2rbzqan3j76uiywx4kd', '0ghji2euvfzynm6qo4ts57r31pw9ba8klxdc', '023frqeybmk9xzaus4gpdocwln7i6jvt5h81', '0kw8xohs1d46fq2mzjunbv7ya3erigt9lc5p', '09gw54hxktdf2biv6zne7u3qjamyrpc1ls8o') ,
 (9,131): ('0548po9cdgk13zify2jevab7qmn6rustxwhl', '0wspklotchd8951xgi3m7aezvrqbfuyjn264', '023ywdfjmieb6758arnlptvquzxcghkos941', '0hjinqo5kmrp4lg1wt8cefa6372zyvub9dsx') ,
 (9,135): ('05kg13imqvec489dwotxsphj2uy67zrabfnl', '08cdfiezvy32nqr6a75xwhgo9subjmk1tlp4', '0hd854lksoptwyfaiz3vrjn627qumeb9cgx1', '02a8pkolgd5149hcxzyjiqb36ef7mnruvtsw', '0xprm37b64w195oqy2zufjeavnig8tckhlds') ,
 (9,139): ('0541wtolginqvy36bejmruz27afd89chkpsx', '04859s1xwdctkmn6firaevz37yub2jqopghl', '02vajyfunr6zei3m7qb9o5cxg1kdsl4pt8hw', '0tvu32nlpwsok518a67bijhd4xzyrqmfecg9', '0hoxtsuqzimvrp8clkgd9462yw57enjfba31') ,
 (9,140): ('0hjizxgp46rq7em3vuba2nfyw5o98tcdlk1s', '0tvnmuf6ecl45xpohwdks91g8arz7yqi3bj2', '09goxc57fenu3ajqz6yrib2vmkt18hpw4dsl', '08prjyzevaigh9bqowx4ck5dfm76nltsu231') ,
 (9,141): ('02ubijaenfdhgclpx59oqzrywsk1tv3m7648', '019hpwog8tkmizx4d5cefbjr6a3uq7y2vnls', '098ab7f6emuvrnj23zyqig15osdkltp4cxwh', '0wd9b2nufjy6zvmqraie731stxgpoh8ck54l', '0tcdlhjqb3irp81xokg9suyfmn62avez75w4') ,
 (9,142): ('0h9be632avq7fyjrumnizxck1tsp4w58dgol', '081wtvnqbi3y6ra7z2jmefusldkhgpox45c9', '019gija8tce7yzrqohwpx5kln2buv3mf64ds', '02vmkto9s14clgxwdfaiqyrp8hjb3unez675', '0tl498g13ab6nfirm72uzqjevywo5dchpksx') ,
 (9,147): ('0chwdsg1kp458toq72jveb6ufy3marnizx9l', '059dhlkwsoc84gxtva7bfeimqnjyuz326rp1', '0wyznm7vr3fi64suq2ejh51xlptc9ba8dgko', '041dps9olgcxw8kmy2n6aezvqburfji375th', '0xstw1367jmrqecdfayvuighk5op894lnbz2') ,
 (9,156): ('02qzevnu6riamkltsdf754co9hpxg13bjyw8', '01dpr32biz7meck8g4sl9x5woqy6nfuvajht', '09gp18h5tcdl46eq7vmyabnzrf3ij2uskwxo', '0hgo5clxz6iumfyra3v2ne7jqb98pw4dkt1s', '0cx4pohwd5k19sgiqrjvt8a2ef67yzbu3mnl') ,
 (9,163): ('0wdhcg5ol849kptsxz2na6vi7qfyjurebm31', '0dfaezvy364hgxtw1c85suqmijnrplko9b72', '041573qbuf2raveizyn6jmkgtcx8pod9wshl', '0xwyuz3267abfinmrvqot895k1gl4psdcejh', '054tvu7mza8dgi3efj2yb6rqnlwhkx1os9cp') ,
 (9,172): ('089stve3iqjbuf6zra2ny7mk1g5dowl4cxph', '0tkxw54dslcpgo18hjr2vi7umza3qfne6yb9', '0s576nu2jyrqbavm31t8x4pohw9gizefdckl', '0dl8gtc1sk9h4wyqo5xz7f2b3uv6jianmerp', '023vnlt46ribmfyzq7ec5kdwp8ajushgxo91') ,
 (9,176): ('0op8k9l4ts5g1dcefybar2q3ivu7j6nmzxwh', '02frpdwlx98aynzijv7qe31kmbu64sgth5oc', '0dfqbzer32nav6igxct8lkwym754hjus9o1p', '01cp4ghsdoqr67iuf3mazyj2evt5kx8w9bnl') ,
 (9,177): ('0dhjnzvam759byuf2qo13i6rectp4sgxw8kl', '0c8aymkwh5stg46vjubn2r3ezi7qfd9lx1po', '0h4lnm3qu762evijyfbzarp89so5txkg1cdw', '015ko9wsdplhgcx84tvuimz37bqea6jfrny2', '045gief32j7vrqmban6usht8lwyzx9k1docp') ,
 (9,178): ('02fqb9lnym76r3ezavijust8pdo1k54ghwxc', '058dw9xs4lkhj6igtc13ybnq27vuzmaferpo', '01wth57ayvq32ru649ocpsgdfinzbejmk8lx', '0d14pkw89chs5toqev6n2jyf3mrabu7izxgl', '0h4tvj7qrfui36bmna8xk9sdce2zywlo5g1p') ,
 (9,180): ('0cefn2rju7mkld54p8wxzy6i3qbavtshg19o', '0h46u2evijbznarq7fdpocxl98gt5skwym31', '0sdct1k9x57zr3fuig4woq2a8lnv6embyjhp', '02j76rezmaiqfynb3vus4ck8tlw9h5ogxp1d', '08xk5gs9bumn6jv7izayqe32frpc1odwht4l') ,
 (9,184): ('02n6zmfyjuve7q3ib9sl4xghwdpra81k5oct', '0oq2rywp89xlktgi7jabmv6f3unzecd1s45h', '0do9wl8kxziubnyam3erqf2jvtsh4675g1cp', '013r6us5t4dfe2bqzy7mnavijh8wk9gpoxcl', '09lneqj6irfu7v23azbymkdsg4p1oht8xw5c') ,
 (9,192): ('0hxgiyecwdstvaq6nm7rp89bufzj231l5o4k', '01gwhjyzefvuabr64p9tdxcs8oq75km3i2nl', '02m67n3jizxwyfdct8arqbveus9op54lk1hg') ,
 (9,193): ('0gxwyiz31kl45os89barptvufecdhjn67qm2', '0hgimn3jzxcwst8auevb7rqo9dfy264k5pl1', '04p8okm6rvfbuqaezyj2i37nlh159sdxtcgw', '0kg1xhwdt9po48csuyeijfzva6qbrn23m75l') ,
 (9,194): ('0kp5lo41whcts89buevqar763yjmn2ifzxdg', '02m6rbq7n3jecsxh1lk4p9tdwgizyvfua8o5', '0hj27afezurm3iywc9opsd8tvb6qnl45k1gx', '0132zjin649suvabeyfdcxwtoqrp857mkhgl') ,
 (9,195): ('02ievbfy3m7n6aqruzjhwtsxc8415o9dgkpl', '054l1hgxtoq6b98pswcdfjyeuavz237rnimk', '01kos859ptchxdwglnqvubefarmj3izy2764', '0w1giyvfuq7abrp5lhk4o8tds9cejn2m63zx', '0gcsuywx13nmqb75klop49tvr62jifzea8dh') ,
 (9,196): ('0h1kcxw45dts8p9ogi2j3varzfye67qbumnl', '0k57m3ijrpxhg1lt8owyzevn2ufdc46qab9s', '0gwhjbr7nfem6yqizx5op4kldsctvua89132', '08gxdwceuskm2aiyjz7fvb3n6rqo4l5ph9t1') ,
 (9,197): ('0hjfz32m6nr7qiavtsc45dxwyeub9po8g1kl', '0gw4osdfbrvuaeij3n7mq62yzxp5kctl1h98', '02imkgxhwcezvf731tdlnjbar6yuqo59s8p4', '019t8a2umefnv3bqyigowdcx5lhprjz764ks', '0ko9dhgc84lptx157bve6aqrzi3mn2jyfusw') ,
 (9,198): ('0gi276qbarzj3mnfuevywck5ot19hxsdl4p8', '0hpkst98gow413iaubvfyqrj2m6ezxcd57nl', '0khjiqav3bey6n2zf7mrus854op9ctdxwgl1', '05pxg1klt8a7ziyjbr64chwdfemu23nvqo9s', '02afinq7rpscejmk49b63yzuvtw1hgd8ol5x') ,
 (9,200): ('0t8s1kl54xdcwpo9buvaq7ezyfmn6ri23jhg', '0k5csdt9p4oq6m7rbigxzj2vfeywh8au3nl1', '0ho89g13ajqbveustkm2n764dfziyrp5wxcl', '02barqz6funectvm3ijy75oxh18pgwdk4ls9') ,
 (9,201): ('09osdkm37rqunjaevbizf62ywh81gcxtp45l', '0wstkoq6auyeim7bfj2nrvz31hlpgxd95c84', '0hgkls9baqzji32mfvuen67yrp8tcd4oxw51', '0t9pwcs8o5k4l1xhdfe7qjyz6ravmn3ub2ig', '02vtdwg98a3jhop57nlcezx46mqbriyfus1k') ,
 (9,202): ('0tsl498ave7yi2zjm3n6fubrqopg1k5cdwhx', '05p41lkmnqvb9cefa7236ruzywto8sxdgijh', '09gwps18hox4576zqja3uneyrib2vmfdktcl', '02jebq64olgxzfvy3in7mrauscw58dt9pkh1', '0k4ds9o5ln2m6baq7rp8tvuezifyj31wxchg') ,
 (9,204): ('08hpwck546funlt19ba32vme7yigoqrjzxds', '0g8ts1lkdceuavf7qzi2n6m3bjyrp5xw4oh9', '0kt9ghxpo8slc4dfeyw57nmuvbrz6qia2j31', '0hwd5o9su2bqji3nfyzevtcxg1km76ra8p4l', '02mfz7ribu3vne6yqajh189pgwox4ksc5ldt') ,
 (9,208): ('0oct9bufzyijvamnlxg4pds8kwh576rqe231', '0gw8o4k1hxzj7rbn2i6qaueym3fvtdcs9p5l', '0kl1dwyarfezn645thgsui3j2m7vbqop89xc', '02q7n3rp1gizba8ts4l9o5km6uvecwxdfyjh') ,
 (9,209): ('0489sgh1dxwyfubvzn6mij32ectpraq75lko', '0154km7vabnjy26r3fziueqocdht9xlp8swg', '0k5o9p1gxtvea8cwdsuqm2iyz3nl467rbfjh', '02nmayezb95ts4opdfrq6uvj73igcx1k8whl', '0wkg4p5hxzj2qb7nrvfei6auym31l9dt8osc') ,
 (9,210): ('02nmkw8p49xl13yvt5ocsuijzeq76brafdgh', '01dpsxc9twhk58o463m72jyfrqbevauznigl', '0k4l5po9stcwd8aq6nbvueyif3r7jm2zxh1g', '0ch54sdtoqvje23i6rmyzfuba7nlk89p1wgx', '057vfecdxwyam6urpk14gs8thj3nq2izb9lo') ,
 (9,212): ('0kmu2qoghp13ij7zn64l5t9s8avbrfeywdxc', '0gstldfzyqeu6iar3m7vj2nb98p5xh1k4cwo', '023bzevuam67nfyjrqig8wxpdth54skco91l', '08o4gx9pr6yme2izjhwkln3vfubaq75dsct1', '0h9lxzr7f3jbq6ecd1gw4po5k8tvnm2ayius') ,
 (9,216): ('01kt9g46r7ji23amnuvfeyzbqop5wcds8hxl', '0k576qezfywh13mvaj2nbusgirp89l4ocxdt', '02qrf6zj3uabiym7venl1ghtsc5o8kdwp4x9', '0ohjq7yra8t5lk4s1dfm2vb9pgwxzi3n6uec', '0gxo9slctvjyaqzn7e2br3fui6mkw81pd45h') ,
 (9,224): ('0k5p4t8lnmzj3ev6qfyi2r7uab9o1hsdcxwg', '0hgizxk4o8aq32fdwcp9stvuerbm6jyn75l1', '02m7ivan31gtcs546rpoqbyezfujhwlk98xd', '0p8subvfec1km3ij2n67qrazyw9tdo5gxh4l') ,
 (9,225): ('0hwds9o57mierquy26nabvfjz31gxct8p4lk', '02mzvefqosuj3iynl8xkgt4h15pra67b9dcw', '01ok48cgws5lhji2fuvae3q7nm6rbyzxdt9p', '04odhx1ceziv6jn32r7ubfywlpts8aqmk95g', '0dfzaueyj2nrvtxw98opcshgi73mbq645k1l') ,
 (9,226): ('014kmz2feuj3q6vybr7a8tshwc9po5lnigxd', '0gwdfyij675sxc13nqazer2mbuvto98pkh4l', '02n7izyjm3evb645prqfaus8xw9tchgdo1lk', '0hjebanm72ifvqolwy36ruzxk1g58dt49scp', '05k9bq7ufzj23ivarm6nyecdsp4o8lgtw1hx') ,
 (9,228): ('02r6n7mzi3qfuabjyevt9wc4ph1gx5kldo8s', '0kcprav3nfz7iq6em2jh4l5o91tsubywdx8g', '08azji2nltghxce3mu7qrbv6yfd5p9sk4wo1', '0h98tdsc132uj67ferzyivnaqbmkxpo45gwl', '0dct46mnyqogia2fvuezxwhs57rj3b9k1l8p') ,
 (9,232): ('0h1ls8xwdc57r6mna3euv2bqjzfyig9po4tk', '0t8p46zxkdfeyr2j3nuaq7ivmb9shgwc1o5l', '02ijhod4xclkm3qf6nezy7ubrpgtva81s5w9', '0dstcerq67mfvbizaju32nywhxg1k9o8l45p', '013irabyj6ve7nlwpcsuf2mzqoxdt98h4k5g') ,
 (9,240): ('02nbam7r6jh4g5p9l8oq3euiyzxwk1dfvtsc', '0pcdo13rqfe2mna8x9k4tgh5su76ivjzbywl', '0oc1prfzn3igsht9w8k57j2qeymbvau64lxd', '0km6qarbufyj32izev7nl1hwds9o54p8tcxg', '0hxkl5tdpo4s89bq7ijuv6nyazm3f2recwg1') ,
}

def small_checks():
    require(set(SMALL_WORDS)=={(n,m) for n,m,D in base_inputs()})
    count=Counter()
    for n,m,D in base_inputs():
        W=[tuple(int(x,36) for x in w) for w in SMALL_WORDS[n,m]]
        physical(4*n,[e for E in inventory(n,D) for e in E],W)
        require(len(W)==len(D)+1 and seeds(W,n==5 and len(D)==3))
        count[n]+=1
    return dict(count)


def contact_nine():
    # The two four-pair matchings with centres 0 after independent shifts.
    # Choose three nonzero translations. Marks in the first
    # layer and in the other layer must not request opposite assignments.
    def pair(i):
        return min(i%9,-i%9)
    steps=0
    for order in permutations(range(1,5)):
        p=(0,)+order
        for U in combinations_with_replacement(range(1,9),3):
            if U[0]==U[2]:continue
            for A in product(range(9),repeat=3):
                B=[(x+u)%9 for x,u in zip(A,U)]
                if len(set(A))<3 or len(set(B))<3:
                    continue
                if not ({pair(x) for x in A} & {p[pair(y)] for y in B})-{0}:
                    break
            else:
                raise AssertionError((order,U))
            steps+=1
    return steps
def odds():
    W=[(0,1,2,5,6,3,4,7,8),(0,3,2,8,5,4,1,7,6)]
    check(9,(1,3),W)
    require({0,3,4,5,6}<=rainbow(9,W))
    s=short_checks()
    e=long_checks()
    require(s==[27,167,6190] and e==86)
    print("Odd small orders and one-direction periods",s,e,flush=True)
    rows=[tiles(7,(1,2)),tiles(9,(1,2)),tiles(9,(1,3))]
    require(rows==[[8,49,910,12,0],[10,99,2394,38,2],[18,99,2358,39,2]])
    print("Two-direction state tables",rows,flush=True)
    check_rules(read_rules())
    bases, contacts = small_checks(), contact_nine()
    require(bases == {5: 7, 7: 30, 9: 81} and contacts == 2688)
    print("Physical prism bases", bases, "height-nine assignments", contacts, flush=True)
    routes, frontier = local_tests(), rails()
    require(routes == 408 and frontier[2] == [187, 187])
    print("Two rails: local routings", routes, "frontier counts", frontier, flush=True)

def audit_even(n,M,W):
    require(len(M)==len(W) and len(set(marks(n,M)))==len(M))
    require(all(0<short(n,d)<n//2 for d in M))
    inv=[edge(i,(i+d)%n) for i in range(n) for d in M]
    require(len(set(inv))==n*len(M))
    physical(n,inv,W)

def path_marks(h,D):
    P=[{},{}]
    z=0
    for i,d in enumerate(sorted(D,reverse=True)):
        require(0<2*d<h)
        y=z+(-1)**i*d
        P[i%2][d]=edge((-z)%h,(-y)%h)
        P[1-i%2][d]=edge(z%h,y%h)
        z=y
    return P

# Complete small dyadic terminal test. The recursive search only produces
# witnesses. seed_check validates them independently in the original coordinates.
def rotmask(n,A,s):
    s%=n
    return ((A<<s)|(A>>(n-s)))&((1<<n)-1)


def own_tails(n,W):
    return {d:sum(1<<x for x in range(n) if edge(x,(x+d)%n) in E)
            for d,w in W.items() for E in [edges(w)]}


def base_words(n,T):
    m=min(gcd(n,d) for d in T)
    h=n//m
    M=tuple(d//m for d in T)
    P=[list(z.values()) for z in path_marks(h,M)]
    for H in small_words(h,M,m>2):
        row=[H[d] for d in M]
        W=dict(zip((1,)+T,lift([row]*m,[P[i%2] for i in range(m-1)],path=True)))
        yield W,own_tails(n,W)


class WordBank:
    def __init__(self,it):
        self.words=[]
        self.it=it

    def __iter__(self):
        i=0
        while True:
            if i==len(self.words):
                w=next(self.it,None)
                if w is None:return
                self.words.append(w)
            yield self.words[i]
            i+=1


@lru_cache(None)
def bank(n,T):
    return WordBank(base_words(n,T))


def small_words(n,M,both_marks=True):
    V=tuple(d for d in M if d%2==0)
    U=tuple(d for d in M if d%2)
    if not V:
        yield dict(zip(U,natural(n,U)))
        return
    P=path_marks(n,M)
    Y={d:[x if (y-x)%n==d else y for A in P[:1+both_marks] for x,y in [A[d]]] for d in M}
    for u in U:
        a=pow(u,-1,n)
        T=marks(n,(a*d for d in V))
        for W,B in bank(n,T):
            F=(1<<n)-1
            for d in (u,)+V:
                c=a*d%n
                for x in Y[d]:
                    if c*2<n:F&=rotmask(n,B[c],-x*a)
                    else:F&=rotmask(n,B[n-c],-x*a-c)
                if not F:break
            while F:
                shift=(F&-F).bit_length()-1
                yield {d:(tuple(u*(x-shift)%n for x in W[short(n,d*a)]) if d==u or d%2==0
                          else tuple(d*x%n for x in range(n))) for d in M}
                F&=F-1


def seam_connected(h,A):
    # Wire tour of two layers after the caps. Each vertex has one seam
    # edge. Walk it, then the other edge, until the starting point recurs.
    mate=list(range(h))
    for x,y in A:
        mate[x]=y
        mate[y]=x
    x=i=0
    for j in range(h):
        x=(x+2*i-1)%h
        i^=1
        if mate[x]==x:i^=1
        else:x=mate[x]
        if x==i==0:return j+1==h
    return False


def terminal_seed(h,M):
    for a in range(1,h,2):
        H=marks(h,(d*a for d in M))
        W=next(small_words(h,H),None)
        if W is None:continue
        inv=pow(a,-1,h)
        def back(x):return x*inv%h
        A,B=[{short(h,d*inv):edge(back(x),back(y)) for d,(x,y) in J.items()}
             for J in path_marks(h,H)]
        if not seam_connected(h,A.values()):continue
        V={short(h,d*inv):tuple(back(x) for x in w) for d,w in W.items()}
        return V,A,B,a
    raise AssertionError(('uncovered dyadic mask',h,M))


def seed_check(h,M,W,A,B):
    # No use of the searcher's masks. Check canonical tails, every
    # prescribed edge and the exact graph of the two matchings afresh.
    require(set(M)==set(W)==set(A)==set(B))
    expected=(1<<h)-1
    seen={d:0 for d in M}
    available=expected
    for d,w in W.items():
        require(len(w)==len(set(w))==h and min(w)==0 and max(w)==h-1)
        used=0
        S=0
        for i,x in enumerate(w):
            y=w[i-1]
            z=(y-x)%h
            if 2*z>h:z,x,y=h-z,y,x
            seen[z]|=1<<x
            e=edge(x,y)
            if e==A[d]:used|=1
            elif e==B[d]:used|=2
            elif z==d:S|=1<<((x+y)%h)
        require(used==3)
        available&=S|rotmask(h,S,1)
    require(all(v==expected for v in seen.values()))
    for C in (A,B):
        require(len({x for e in C.values()for x in e})==2*len(M))
        require(all(short(h,x-y)==d for d,(x,y) in C.items()))
    # One even path, no spare circuits.
    adj=[[]for _ in range(h)]
    for x,y in list(A.values())+list(B.values()):
        adj[x].append(y)
        adj[y].append(x)
    x,y=[j for j,L in enumerate(adj)if len(L)==1]
    vertices={x}
    while x!=y:
        x,=[v for v in adj[x] if v not in vertices]
        vertices.add(x)
    require(len(vertices)==1+2*len(M))
    # Reconstruct the wire cycle on the two layers by explicit edges.
    E={edge(2*x+1,2*((x+1)%h))for x in range(h)}
    E.update((2*i,2*i+1)for i in range(h))
    for x,y in A.values():
        E.remove((2*x,2*x+1))
        E.remove((2*y,2*y+1))
        E.update(((2*x,2*y),(2*x+1,2*y+1)))
    tour(2*h,E)
    j=[a for a in range(h) if (available>>a)&1]
    pair=next(((a,b)for a,b in combinations(j,2)if (a-b)%2==0),None)
    require(pair is not None)
    return pair


def small_dyadic_checks():
    sizes=[]
    for h in (4,8,16,32):
        count=changed=0
        for b in range(1,1<<(h//2-1)):
            M=tuple(i for i in range(1,h//2)if b>>(i-1)&1)
            if not any(d%2 for d in M):continue
            W,A,B,a=terminal_seed(h,M)
            seed_check(h,M,W,A,B)
            count+=1
            changed+=a!=1
        require(count==(1<<(h//2-1))-(1<<(h//4-1)))
        sizes.append((count,changed))
    return sizes


def own_edge(n,w,d,c):
    """Lexicographically first unordered edge, with its smaller endpoint first."""
    return min(e for e in edges(w) if short(n,e[1]-e[0])==d and (sum(e)-c)%n==0)


def doubling(n,W,S,T,u,other):
    require(S%2==T%2==0 and 0<=S<n and 0<=T<n and S!=T)
    require(u%2)
    C=(2*S+u)%(2*n)
    def L(x):return 2*x
    def R(x):return (C-2*x)%(2*n)
    out={}
    F=edges(natural(2*n,[u])[0])
    for d,w in W.items():
        a,b=own_edge(n,w,d,S+(u if d%2 else 0))
        own_edge(n,w,d,C-T if d%2 else T)
        A={edge(f(x),f(y))for f in (L,R)for x,y in edges(w)}
        for f in (L,R):
            e=edge(f(a),f(b))
            A.remove(e)
            require(e not in F)
            F.add(e)
        for x,y in ((a,b),(b,a)):
            e=edge(L(x),R(y))
            F.remove(e)
            require(e not in A)
            A.add(e)
        out[2*d]=tour(2*n,A)
    v=short(2*n,u)
    out[v]=tour(2*n,F)
    require({sum(e)%(2*n)for e in F if short(2*n,e[1]-e[0])==v}==set(range(1,2*n,2)))
    out.update(dict(zip(other,natural(2*n,other))))
    audit_even(2*n,list(out),list(out.values()))
    return out,2*T,(2*C-2*T)%(2*n)


def grow_dyadic(h,M,m,first):
    W,A,B,_=terminal_seed(h,M)
    j,k=seed_check(h,M,W,A,B)
    n=m*h
    row=[W[d]for d in M]
    words=lift([row]*m,[list((A,B)[i%2].values()) for i in range(m-1)],path=True)
    V=dict(zip([1]+[m*d for d in M],words))
    V[3]=natural(n,[3])[0]
    audit_even(n,list(V),list(V.values()))
    u=next(x for x in (first,-first) if ((-1-x-m*j)%(2*m))<m)
    i=((-1-u-m*j)%(2*m))//2
    S,T=2*i+m*j,2*i+m*k
    for x in (u,3,9):
        V,S,T=doubling(n,V,S,T,x,[5,7])
        n*=2
    for d,w in V.items():
        if d%2==0:
            own_edge(n,w,d,S)
            own_edge(n,w,d,T)
    return n,len(V),n*len(V)



def packs64(W,T):
    E={}
    for d,w in W.items():
        if d%2:
            A=set()
        else:
            A={own_edge(64,w,d,T)}
        E[d]=[]
        for a,b,c in named_triples(w):
            f=(edge(a,b),edge(b,c))
            if A.isdisjoint(f):
                E[d].append(((1<<a)|(1<<b)|(1<<c),f))
    return E

def four_special():
    counts=[]
    # Height four with donor starts of opposite parity.
    for g in (2,4,6,8,10,12,14):
        n=4*g
        V=list(combinations(range(n),2))
        masks=[sum(1<<k for k,e in enumerate(V)if a in e)for a in range(n)]
        ALL=(1<<len(V))-1
        one=sum(1<<k for k,(x,y) in enumerate(V) if (x-y)%n not in (g,n-g))
        left={u:(one if u==1 else ALL) for u in range(1,n//2+1,2)}
        tot=sum(bin(y).count('1')for y in left.values())
        def words(A):
            if len(A)==g-1:yield A;return
            for d in (range(4) if not A else ((A[-1]+1)%4,(A[-1]-1)%4)):
                yield from words(A+[d])
        for A in words([]):
            X=set();Y=set()
            for j,r in enumerate(A):
                X.update((j+g*r,j+g*((r+1)%4)))
                Y.update((j+g*r,j+1+g*r))
            F=[(x,(x+1)%n) for x in range(n) if x not in X]+[(x,(x+g)%n) for x in Y]
            try:tour(n,{edge(*e) for e in F})
            except ValueError:continue
            tour(n,{edge(x,(x+1)%n) for x in X}|{edge(x,(x+g)%n)for x in range(n)if x not in Y})
            for s in range(n):
                if -s%n in X:continue
                bad=0
                for v in Y:bad|=masks[(v+s)%n]
                for u in list(left):
                    if (u-s)%n not in X:
                        left[u]&=bad
                        if not left[u]:del left[u]
            if not left:break
        require(not left)
        counts.append(tot)

    return counts

def gap_step(h,W,S,T,u,m,v,pattern=None):
    # Carry out the bank exchanges physically, then test the two phases
    # by traversal on the actual graph. This routine exercises test 2.
    n=h*m
    require(m%2==0 and u%2 and v%2 and S!=T and S%2==T%2==0)
    def pos(i,x):
        return (m*x if not i else i*u+m*(S-x))%n
    coord={pos(i,x):(i,x)for i in range(m)for x in range(h)}
    require(len(coord)==n)
    wire={edge(x,(x+u)%n)for x in range(n)}
    horizontal={}
    def change(B,F,d,i,j,a,b,rev=False):
        p,q=pos(i,a),pos(i,b)
        r,s=pos(j,a),pos(j,b)
        if rev:r,s=s,r
        for e in edge(p,q),edge(r,s):
            B.remove(e)
            require(e not in F)
            F.add(e)
        for e in edge(p,r),edge(q,s):
            F.remove(e)
            require(e not in B and short(n,e[0]-e[1])==short(n,u))
            B.add(e)
    kept={}
    for d,w in W.items():
        B={edge(pos(i,x),pos(i,y)) for i in range(m) for x,y in edges(w)}
        a,b=own_edge(h,w,d,S+u*(d%2))
        kept[d]=own_edge(h,w,d,2*S+u-T if d%2 else T)
        change(B,wire,d,0,m-1 if d%2 else 1,a,b,True)
        horizontal[d]=B
    incoming=short(n,u)
    W0=tour(n,wire)
    require({sum(e)%n for e in wire if short(n,e[0]-e[1])==incoming}==set(range(1,n,2)))
    s,t=m*T,m*((2*S+u-T)%h)
    blocked=set()
    for target in (s+v,2*s+v-t):
        x,y=own_edge(n,W0,incoming,target)
        i,a=coord[x]
        j,b=coord[y]
        if i and j:
            require(a==b)
            blocked.add(a)
    if m>2:
        fixed={}
        if pattern:
            avail={4*r:edges(W[4*r])-{kept[4*r]} for r in pattern}
            for j in range(h//4):
                B={4*r:tuple(4*((v+j)%(h//4)) for v in tr) for r,tr in pattern.items()}
                if all(blocked.isdisjoint((a,b,c)) and
                       {edge(a,b),edge(b,c)}<=avail[d] for d,(a,b,c) in B.items()):
                    fixed=B
                    break
            require(fixed and len(fixed)==31)
        for d in list(fixed)+[d for d in W if d not in fixed]:
            w=W[d]
            a,b,c=fixed[d] if d in fixed else next((x,y,z) for x,y,z in named_triples(w)
                       if blocked.isdisjoint((x,y,z)) and
                       kept[d] not in (edge(x,y),edge(y,z)))
            require(blocked.isdisjoint((a,b,c)))
            blocked.update((a,b,c))
            for path in ([(a,b),(b,c)],[(b,c),(a,b)]):
                F=wire.copy()
                B=horizontal[d].copy()
                if any(edge(pos(i,x),pos(i,y)) not in B for i,(x,y) in
                       [(1,path[0]),(m-1,path[1])]):continue
                for i in range(1,m-1):
                    change(B,F,d,i,i+1,*path[(i-1)%2])
                try:tour(n,F)
                except ValueError:continue
                wire=F
                horizontal[d]=B
                break
            else:raise AssertionError('no successful phase')
    V={m*d:tour(n,B) for d,B in horizontal.items()}
    V[incoming]=tour(n,wire)
    audit_even(n,list(V),list(V.values()))
    for d,w in V.items():
        own_edge(n,w,d,s+v*(d%2))
        own_edge(n,w,d,2*s+v-t if d%2 else t)
    return V,s,t

def gap_examples():
    examples=[]
    for h,M,m,Q in [(32,(1,2,8),2,(4,2,4)),(32,tuple(range(1,16)),8,(4,2)),
                    (16,(1,4,7),4,(8,2)),(32,(3,4,5,8),2,(4,4))]:
        W,A,B,_=terminal_seed(h,M)
        j,k=seed_check(h,M,W,A,B)
        words=lift([[W[d]for d in M]]*m,[list((A,B)[i%2].values()) for i in range(m-1)],path=True)
        n=m*h
        W=dict(zip([1]+[m*d for d in M],words))
        audit_even(n,list(W),list(W.values()))
        first=1 if M==(1,2,8) else 13
        u=next(x for x in (first,-first)if ((-1-x-m*j)%(2*m))<m)
        i=((-1-u-m*j)%(2*m))//2
        S,T=2*i+m*j,2*i+m*k
        for g,v in zip(Q,(7,-3,5)):
            W,S,T=gap_step(n,W,S,T,u,g,v)
            n*=g
            u=v
            if n==256 and M==(1,2,8):
                require(sorted(W)==[1,4,8,16,64])
            examples.append((n,len(W)))
    return examples

def terminal_set(C,n,alpha,beta):
    adj=[[] for _ in range(4*n)]
    for x,y in C:
        adj[x].append(y)
        adj[y].append(x)
    require(abs(len(C)-(4*n-6))==0)
    seen=set()
    out=[]
    for x in alpha:
        require(len(adj[x])==1)
        while x not in beta:
            require(x not in seen)
            seen.add(x)
            x,=[y for y in adj[x]if y not in seen]
        out.append(beta.index(x))
        seen.add(x)
    require(sorted(out)==[0,1] and len(seen)==4*n-4)
    return out[0]


def finish_simple(root, bits, single):
    n=len(root)
    used={x for e in single for x in e}
    require(len(used)==2*len(single))
    j=next(i for i in range(n)if root[i-2] not in used and root[i-1] not in used)
    W=root[j:]+root[:j]
    ix={x:i for i,x in enumerate(W)}
    Z=[0]
    for i,x in enumerate(W):Z.append(Z[-1]^bits[edge(x,W[(i+1)%n])])
    first={}
    last={}
    for (a,b),(e,owner)in single.items():
        x,y=sorted((ix[a],ix[b]))
        require(y<n-2)
        first[x]=y,e^Z[x]^Z[y],owner
        last[y]=x
    L=[0]
    turn={}
    for i in range(n-2):
        t=True
        if i in first:t=bool(L[-1]//2)
        if i in last:t=not turn[last[i]]
        turn[i]=t
        L.append(L[-1]^(2*int(t)))
    for x,(y,b,owner) in sorted(first.items(),reverse=True):
        if turn[x] and L[y]//2:
            require(L[x]//2)
            z=x
            while z>=0 and L[z]//2:
                L[z]=L[y]^b
                z-=1
    def v(i,r):return 4*W[i]+(r^Z[i])
    flip=Z[-1]
    C=[[],[]]
    for i in range(n-2):
        if i in last:continue
        if i in first:
            j,b,owner=first[i]
            x,y=(i,j) if turn[i] else (j,i)
            A,pay=single_route(L[x],L[x+1],L[y],b)
        else:
            x=y=i
            A=ordinary_route(L[x],L[x+1])
        def phi(u):return v(x if u<4 else y,u%4)
        if i in first:
            owner.extend(edge(phi(a),phi(b)) for a,b in pay)
        for k in range(2):C[k].extend(edge(phi(a),phi(b))for a,b in A[k])
    for i in range(n-1):
        for k in range(2):
            for a in SQ[L[i]^k]:
                C[k].append(edge(v(i-1 if i else n-1,a^(flip if not i else 0)),v(i,a)))
    b=TYPES.index(frozenset(a^flip for a in TYPES[L[0]]))
    flips=tuple(terminal_set(C[k],n,[v(n-2,z)for z in SQ[L[-1]^k]],[v(n-1,z)for z in SQ[b^k]]) for k in range(2))
    for k,F in enumerate(end_general(L[-1],b,flips)):
        C[k].extend(edge(v(n-2+a//4,a%4),v(n-2+b//4,b%4)) for a,b in F)
    return C

def ternary_row():
    # Height 243. Two copies of 4 and of 3,6,...,120.
    n=243
    h=81
    M=tuple(range(1,41))
    C=[0,40]
    rows=[prescribed(h,3,M,R)for R in [(0,1),tuple(C),(40,)]]
    W=lift(rows,[tuple(center(h,c,d)for d in M)for c in C])
    E={edge(3*a,3*b)for a,b in (center(h,1,d) for d in M)}
    contacts=[(2,3)]
    for w in W[1:]:
        e,=E.intersection(edges(w))
        contacts.append(e)
    D=[(d,b)for d in [4]+[3*x for x in M]for b in range(2)]
    single={}
    guests=[]
    for b in (0,1):
        def proj(x):return (b+(4 if b==0 else -4)*x)%n
        for i,w in enumerate(W):
            z=tuple(map(proj,w))
            if i==0 and b==0:
                root=z
                continue
            e=edge(*map(proj,contacts[i]))
            require(e in edges(z) and e not in single)
            F=[edge(4*x+u,4*y+(u^b))for x,y in edges(z)-{e} for u in range(4)]
            guests.append(F)
            single[e]=(b,F)
    C=finish_simple(root,{e:0 for e in edges(root)},single)
    V=[tour(4*n,set(F)) for F in guests+C]
    physical(4*n,[e for E in inventory(n,D) for e in E],V)
    return V,D

def seed_packing(V):
    L=[named_triples(w)for w in V]
    for i,A in enumerate(L):
        for x,y,z in A:
            if {(x^y)%4,(y^z)%4}!={1,2}:continue
            b=6-(x%4+y%4+z%4)
            for j,B in enumerate(L):
                if i==j:continue
                for p in B:
                    for u,v,w in (p,p[::-1]):
                        if u%4==v%4==b and (v^w)%4 in (1,2) and w not in (x,y,z):
                            P={i:(x,y,z),j:(u,v,w)}
                            D={x,y,z,u,v,w}
                            require(len(D)==6)
                            for k,F in enumerate(L):
                                if k in P:continue
                                q=next(q for q in F if D.isdisjoint(q))
                                P[k]=q
                                D.update(q)
                            require(len(D)==3*len(V))
                            return P
    raise AssertionError('no T')

def physical_extension(V,D,m):
    P=seed_packing(V)
    n=m*(len(V[0])//4)
    checks=[]
    for bit in (0,1):
        def pt(i,x):return 4*(i+m*(x//4))+(x%4^(bit*i%2))
        E={edge(4*y+z,4*((y+1)%n)+(z^bit))for y in range(n)for z in range(4)}
        A=[]
        for step,(k,(a,b,c)) in enumerate(P.items()):
            B={edge(pt(i,x),pt(i,y)) for x,y in edges(V[k])for i in range(m)}
            for r,s in ((a,c),(c,a)):
                F=E.copy()
                G=B.copy()
                for i,x in enumerate((r,s)*((m-1)//2)):
                    for v in (b,x):
                        e=edge(pt(i,v),pt(i+1,v))
                        F.remove(e)
                        G.add(e)
                    for j in (i,i+1):
                        e=edge(pt(j,b),pt(j,x))
                        G.remove(e)
                        F.add(e)
                if step or bit:
                    try:tour(4*n,F)
                    except ValueError:continue
                A.append(tour(4*n,G))
                E=F
                break
            else:raise AssertionError('wire did not join')
        A.append(tour(4*n,E))
        inp=[(1,bit)]+[(m*d,b)for d,b in D]
        physical(4*n,[e for F in inventory(n,inp)for e in F],A)
        require(seeds(A))
        checks.append((4*n,len(A),4*n*len(A)))
    return checks


def eight_names():
    T=[tuple([(i+a)%3+3 for i in range(3)]+
             [(0,1,2,6,7)[(i+a+1)%5]for i in range(5)]) for a in range(3)]
    require(all(sorted(v)==list(range(8)) for v in T))
    require(all(len({x}|{v[x]for v in T})==4 for x in range(8)))
    require({v[0]for v in T}=={v[1]for v in T}=={3,4,5})

def twisted_strip(h,m,c,W):
    n=m*h
    t=len(W)
    require(t%2 and c%2==0 and c>=4*t and h>=6*c+9*t)
    require(h%c==0 and m>=4 and m%2==0)
    E=stack(m,h,c)
    A=[{edge(i*h+x,i*h+y)for i in range(m)for x,y in edges(w)}for w in W]
    E={edge((x%m)*h+x//m,(y%m)*h+y//m)for x,y in E}
    inv=list(E)+[e for B in A for e in B]
    require(len(set(inv))==len(inv))
    def switch(B,F,i,p):
        for x in p:
            e=(i*h+x,(i+1)*h+x)
            F.remove(e)
            require(e not in B)
            B.add(e)
        for j in i,i+1:
            e=edge(*(j*h+x for x in p))
            B.remove(e)
            require(e not in F)
            F.add(e)
    part=list(range(c))
    def merge(x,y):
        a,b=part[x%c],part[y%c]
        require(a!=b)
        part[:]=[a if k==b else k for k in part]
    taken=set()
    touched=set()
    base=[]
    for k,w in enumerate(W):
        p=next((x,w[i-1]) for i,x in enumerate(w)
               if not {x%c,w[i-1]%c}<=touched and x%c!=w[i-1]%c
               and taken.isdisjoint((x,w[i-1])))
        taken.update(p)
        touched.update(x%c for x in p)
        merge(*p)
        base.append(edge(*p))
        switch(A[k],E,2,p)
    support=set()
    j=0
    for i,x in enumerate(W[0]):
        y=W[0][i-1]
        if part[x%c]==part[y%c]:continue
        merge(x,y)
        support.update((x,y))
        switch(A[0],E,j%2,(x,y))
        j+=1
    require(len(set(part))==1 and j==c-1-t)
    tour(n,E)
    for left,right,U in [(0,2,support),(3,m-1,set())]:
        if left==right:continue
        for k,w in enumerate(W):
            if k==0 and not left:continue
            a,b,d=next((a,b,d)for a,b,d in named_triples(w)
                       if U.isdisjoint((a,b,d))and base[k] not in (edge(a,b),edge(b,d)))
            U.update((a,b,d))
            for p,q in ((a,d),(d,a)):
                F=E.copy()
                B=A[k].copy()
                for i in range(left,right):
                    switch(B,F,i,((p,q)[(i-left)%2],b))
                try:tour(n,F)
                except ValueError:continue
                E=F
                A[k]=B
                break
            else:raise AssertionError('alternate phase')
    physical(n,inv,[tour(n,F) for F in [E]+A])
    return n,len(A)+1,len(inv)

def tree_examples():
    eight_names()
    return [twisted_strip(256,m,16,natural(256,(1,3,9))) for m in (4,8)]+[
            twisted_strip(512,8,32,natural(512,(1,5,9,27,35,49,93)))]


def candidate(q,M):
    def match(t,used,P):
        if t==len(M):
            yield tuple(P);return
        d=M[t]
        for x in range(1 if not t else q):
            z=edge(x,(x+d)%q)
            if not used.isdisjoint(z):continue
            yield from match(t+1,used|set(z),P+[z])
    allm=list(match(0,set(),[]))
    for bump in range(1,60):
      for j,A in enumerate(allm):
        if not seam_connected(q,A):continue
        B=allm[(j+7*bump)%len(allm)]
        B=tuple(edge((a+bump)%q,(b+bump)%q)for a,b in B)
        if not set(A)&set(B):yield A,B

def universal(q,M,limit=50):
    n=64
    g=n//q
    D=[1]+[g*d for d in M]
    V=[]
    count=0
    for A,B in candidate(q,M):
        try:W=lift([natural(q,M)]*g,([A,B]*g)[:g-1],path=True)
        except ValueError:continue
        audit_even(n,D,W)
        L=own_tails(n,dict(zip(D,W)))
        count+=1
        if all(((r>>32)|r)&((1<<32)-1)==(1<<32)-1 for d,r in L.items() if d!=1):
            if 32-bin((L[1]|(L[1]>>32))&((1<<32)-1)).count("1")>(4 if q==8 else 3):continue
            V.append(L)
            if len(V)>=limit:break
        if count>10000:break
    require(V)
    return test_family(V,n)
    
def test_family(V,n):
    bounds=[]
    for d in V[0]:
        P=set()
        for x in range(n):
            y=(-x-d)%n
            if x>=y:continue
            m=sum((rotmask(n,L[d],-x)&rotmask(n,L[d],-y))<<(i*n)for i,L in enumerate(V))
            P.add(m)
        bounds.append(P)
    # Enumerate all conditions on the first k-2 directions. For the
    # final two, accumulate exactly the covered pairs in one integer.
    bounds.sort(key=len)
    ranges=[sorted(B)for B in bounds]
    X,Y=ranges[-2:]
    needed=(1<<(len(X)*len(Y)))-1
    cover=[]
    for t in range(len(V)*n):
        yy=sum(1<<j for j,y in enumerate(Y)if y>>t&1)
        cover.append(sum(yy<<(i*len(Y))for i,x in enumerate(X) if x>>t&1))
    for cond in product(*ranges[:-2]):
        m=(1<<(len(V)*n))-1
        for c in cond:m&=c
        u=0
        while u!=needed:
            require(m)
            bit=m&-m
            u|=cover[bit.bit_length()-1]
            m-=bit
    total=1
    for L in ranges:total*=len(L)
    return total

def group64():
    cases=[]
    for q in (8,16):
        Z=tuple(range(1,q//2,2))
        for k in range(2,len(Z)+1):
            for M in combinations(Z,k):
                cases.append(universal(q,M))
    return cases

# Height 64 with arbitrary further continuation
def init64():
    return {w:[(1<<a)|(1<<b)|(1<<c)for a,b,c in named_triples(natural(64,[w])[0])]
           for w in range(3,32,2)}
def build64(T):
    g=min(gcd(64,d)for d in T)
    h=64//g
    M=tuple(d//g for d in T)
    W,A,B,_=terminal_seed(h,M)
    j,k=seed_check(h,M,W,A,B)
    row=[W[d]for d in M]
    words=lift([row]*g,[list((A,B)[i%2].values()) for i in range(g-1)],path=True)
    V=dict(zip([1]+[g*d for d in M],words))
    audit_even(64,list(V),list(V.values()))
    return V,g,j,k

def oddreps():
    cand=set()
    for U in combinations(range(1,32,2),3):
        cand.add(min(marks(64,(d*pow(v,-1,64) for d in U))[1:]for v in U))
    for k in range(3,32,2):
        require(any(k in p or short(64,pow(k,-1,64))in p for p in cand))
    require(all(a!=b for a,b in cand))
    return sorted(cand)
def packing_family(A,extra,pairs,start):
    # One fixed triple in colour one, covering 32 antipodal pairs.
    L=len(A)
    todo={p:0xffffffff for p in pairs}
    for turn in range(24 if L<=13 else 80):
        u=start
        for i in range(L):
            d=(i+turn)%L
            arr=A[d]
            j=(23*d+19*turn+7*turn*turn)%len(arr)
            for q in arr[j:]+arr[:j]:
                if q&u==0:
                    u|=q
                    break
            else:break
        else:
            require(bin(u).count("1")==3*(1+L))
            free=0xffffffff^(u&(u>>32))
            G={}
            for pair in list(todo):
                if not todo[pair]&free:continue
                a,b=pair
                if a not in G:G[a]=[x for x in extra[a]if not x&u]
                if b not in G:G[b]=[x for x in extra[b]if not x&u]
                for x in G[a][:5]:
                    v=u|x
                    ok=todo[pair]&free
                    if not ok:break
                    if not ok&~(v&(v>>32)):continue
                    hit=0
                    for y in G[b]:
                        if y&x:continue
                        w=v|y
                        # v is disjoint from y and x is disjoint from u.
                        # Keep only the uncovered antipodal constraints.
                        todo[pair]&=w&(w>>32)
                        hit+=1
                        if not todo[pair]&free or hit==4:break
                if not todo[pair]:del todo[pair]
            if not todo:return turn,0
    # Treat each remaining required index separately. Charging a
    # single index here means that at least one antipode must be free.
    for (a,b),req in todo.items():
        G=[extra[a],extra[b]]+A
        for x in range(32):
            if not(req>>x&1):continue
            for turn2 in range(1024):
                ban=1<<(x+32*(turn2%2))
                if start&ban:continue
                U=start|ban
                for s in range(len(G)):
                    d=(s+turn2//2)%len(G)
                    L=G[d]
                    j=(19*d+13*(turn2//2)+5*d*(turn2//2))%len(L)
                    for q in L[j:]+L[:j]:
                        if not q&U:U|=q;break
                    else:break
                else:
                    require(bin(U).count("1")==4+3*len(G))
                    break
            else:raise AssertionError((a,b,x,start))
    return turn,len(todo)

def prove64():
    pairs=oddreps()
    require(len(pairs)==35)
    E=init64()
    c=0
    fallback=0
    for b in range(1<<15):
        if bin(b).count('1')<5:continue
        D=tuple(2*i+2 for i in range(15)if b>>i&1)
        W,g,j,k=build64(D)
        for i in range(g//2):
            c+=1
            A=packs64(W,2*i+g*k)
            first=A.pop(1)
            M=[[x for x,e in q]for q in A.values()]
            require(set(first[0][1]).isdisjoint(first[32][1]))
            for l in (0,32):
                require(not first[l][0]&(first[l][0]>>32))
                _,f=packing_family(M,E,pairs,first[l][0])
                fallback+=f
    return c,len(pairs)*c,fallback

def row125(mixed):
    n=125
    extra=[2,3,4,6,7,8]
    D=[]
    W=[]
    for bit in (0,1):
        L=extra if not mixed else ([2,3,6,8] if not bit else [2,4,6,7])
        D.extend((x,bit)for x in [1,5]+L)
        W.extend((w,bit)for w in outside(5,25,5,(1,))+natural(n,L))
    root,b0=W[0]
    used={root[0],root[1]}
    C=[]
    marks0={}
    for w,bit in W[1:]:
        e=next(e for e in sorted(edges(w))if used.isdisjoint(e))
        used.update(e)
        F=[edge(4*x+z,4*y+(z^bit))for x,y in edges(w)-{e}for z in range(4)]
        C.append(F)
        marks0[e]=(bit,F)
    C.extend(finish_simple(root,{e:b0 for e in edges(root)},marks0))
    V=[tour(4*n,set(F))for F in C]
    physical(4*n,[e for E in inventory(n,D)for e in E],V)
    return V,D

def dense128():
    # Two reconstruction tests with the actual cyclic steps.
    cases=[]
    for T in (tuple(range(2,32,2)),(2,3,4,6)):
        W,g,j,k=build64(tuple(d for d in T if d%2==0))
        extras=range(3,32,2) if len(T)==15 else [3]
        for d in extras:W[d]=natural(64,[d])[0]
        audit_even(64,list(W),list(W.values()))
        u=next(x for x in (1,-1)if ((-1-x-g*j)%(2*g))<g)
        i=((-1-u-g*j)%(2*g))//2
        S,T0=2*i+g*j,2*i+g*k
        if len(T)==15:
            W,S,T0=gap_step(64,W,S,T0,u,2,1)
            W,S,T0=gap_step(128,W,S,T0,1,4,7)
            require(sorted(W)==[1,4]+list(range(8,256,8)))
            cases.append((512,len(W)))
        else:
            W,S,T0=gap_step(64,W,S,T0,u,4,1)
            W,S,T0=gap_step(256,W,S,T0,1,4,7)
            require(sorted(W)==[1,4,16,32,48,64,96])
            cases.append((1024,len(W)))
    return cases



def main():
    odds()
    examples = tile_examples()
    require(examples == 27)
    print("Two-direction reconstructions", examples, flush=True)
    print("Projected prime-power construction tests",prime_tests(),flush=True)
    print("Ternary physical inventories",physical_extension(*ternary_row(),3),flush=True)
    for mix in (False,True):print("Order 625 including mixed lifts",mix,physical_extension(*row125(mix),5),flush=True)
    print("Additional cyclic instances",dense128(),flush=True)
    sizes=small_dyadic_checks()
    require(sizes==[(1,0),(6,0),(120,0),(32640,57)])
    print("Dyadic base counts",sizes,flush=True)
    counts=four_special()
    require(counts==[48,464,1632,3936,7760,13488,21504])
    print("Four-height prescriptions",counts,flush=True)
    groups=group64()
    require(groups==[30752]*7+[953312]*4+[29552672])
    print("Height-64 independent reflected demands",groups,flush=True)
    q=prove64()
    require(q[:2] == (30856, 1079960))  # Fallback frequency is diagnostic.
    print("Height-64 continued gaps",q,flush=True)
    packing_tests()
    repeated = grow_dyadic(16, (1, 2, 4), 4, 1)
    require(repeated == (512, 14, 7168))
    print("Three successive doublings", repeated, flush=True)
    print("Dyadic gap examples",gap_examples(),flush=True)
    print("Nongenerating return examples",tree_examples(),flush=True)
    print("All finite assertions and listed reconstruction tests passed.")


# Dyadic block and packing checks. The infinite inductions are analytic.
def sums_of(n,w,d):
    return {sum(e)%n for e in edges(w) if short(n,e[1]-e[0])==d}


def orbit_lists(q,keys,sigma,lifts,sign):
    t=sign
    signed={}
    for _ in range(q//4):
        signed[short(q,t)]=t%q
        t=-3*t%q
    require(len(signed)==q//4 and t==sign%q)
    I,J=[],[]
    for d,j in zip(keys,lifts):
        r=signed[d]
        x=((sigma-r)%q)//2+j*(q//2)
        y=(x+r)%q
        I.append(edge(x,y))
        J.append(edge(y,(y+r)%q))
    for a in I,J:
        require(len({v%(q//2)for e in a for v in e})==2*len(keys))
    return I,J


def check_lifted_orbits():
    count=0
    for q in (8,16,32):
        keys=tuple(range(1,q//2,2))
        for sign in (1,-1):
            for bits in product((0,1),repeat=q//4):
                I,J=orbit_lists(q,keys,1,bits,sign)
                # The alternating caps connect opposite free banks in paths.
                p={v:w for a,b in I for v,w in ((a,b),(b,a))}
                r={v:w for a,b in J for v,w in ((a,b),(b,a))}
                U=set()
                for x in range(q):
                    if x in p:continue
                    require(x not in U)
                    U.add(x)
                    while x in r:
                        y=r[x]
                        require(y in p and y not in U)
                        x=p[y]
                        require(x not in U)
                        U.update((x,y))
                require(len(U)==q)
                count+=1
            for g in (2,4,8):
                I,J=orbit_lists(q,keys,3,[(i+1)%2 for i in range(q//4)],sign)
                W=lift([natural(q,keys)]*g,([I,J]*g)[:g-1],path=True)
                M=[1]+[g*d for d in keys]
                audit_even(g*q,M,W)
                require(all(len(sums_of(g*q,w,d))==g*q//2 for d,w in zip(M,W)))
    return count


def check_strikes():
    # Translate the wire to zero and normalize the horizontal step to 1.
    count=0
    for q in (8,16,32):
        # Different marked edges can project to the same start.
        for Y in combinations_with_replacement(range(q),3):
            for j in (0,1):
                totals=[]
                for t in (1,-1):
                    bad=set(Y)|{(y-t)%q for y in Y}
                    bad.update(((-j*t)%q,(-1-j*t)%q))
                    totals.append(sum(1 for x in bad if x<q//2 and x+q//2 in bad))
                require(max(totals)<=4 and min(totals)<4)
                count+=1
    return count


def parity_turns():
    count=0
    for g in (2,4,6,8,10):
        for p in (0,1):
            for a in product((0,2),repeat=g-1):
                L=[(edge(b+(p+i)%2,(b+(p+i)%2+1)%4),) for i,b in enumerate(a)]
                W=lift([natural(4,[1])]*g,L,path=True)
                audit_even(4*g,[1,g],W)
                require(all(len(sums_of(4*g,w,d))==2*g for w,d in zip(W,(1,g))))
                count+=1
    return count


def common_templates(q,missing):
    # All classes except 'missing'. Invert y -> 2y-1 modulo 2q.
    V={}
    v=(-3*missing)%(2*q)
    for i in range(q//4-1):
        b=(v+i*q)%(2*q)
        tr=tuple(((z+1)//2)%q for z in (-b,b,3*b))
        d=short(q,b)
        require(short(q,tr[1]-tr[0])==short(q,tr[2]-tr[1])==d)
        V[d]=tr
        v=-3*v%(2*q)
    require(sorted(V)==[d for d in range(1,q//2,2)if d!=missing])
    require(len({x for t in V.values()for x in t})==3*len(V))
    return V


def test_templates():
    total=0
    for c in range(3,12):
        q=2**c
        for d in range(1,q//2,2):
            total+=len(common_templates(q,d))
    for c in range(12,18):
        q=2**c
        total+=len(common_templates(q,3))
    return total


def rotated_block(n,u,labels,locks):
    # Construct a block of 8.1 or a four-height block of 8.2.
    g=gcd(n,labels[0])
    q=n//g
    inv=pow(u,-1,n)
    seam=min(locks[u]) if locks[u] else None
    def start(d,e):
        a,b=e
        return a if (a+d-b)%n==0 else b
    origin=0 if not seam or q==4 else (start(u,seam)+u)%n
    def fold(x):return ((x-origin)*inv)%n
    def back(x):return (x*u+origin)%n
    K=[short(n,d*inv)//g for d in labels]
    def folded_constraints():
        wire=set()
        hor={k:set() for k in K}
        for d in [u]+labels:
            r=short(n,d*inv)
            for e in locks[d]:
                a=start(r,tuple(fold(x) for x in e))
                if d==u:wire.add(a)
                else:hor[r//g].add(a)
        return wire,hor
    def ok(j,k,e,wire,hor):
        if j==g-1:return True
        a,b=e
        x=a if (a+k-b)%q==0 else b
        return (j+g*a not in wire and j+g*b not in wire and
                j+g*x not in hor[k] and j+1+g*x not in hor[k])
    L=None
    if q==4:
        for origin in range(g):
            wire,hor=folded_constraints()
            for p in (0,1):
                A=[]
                for i in range(g-1):
                    e=next((edge(x,(x+1)%4) for x in range((p+i)%2,4,2)
                         if ok(i,1,edge(x,(x+1)%4),wire,hor)),None)
                    if e is None:break
                    A.append([e])
                if len(A)==g-1:L=A;break
            if L:break
    else:
        wire,hor=folded_constraints()
        for sign in (1,-1):
            for sigma in range(1,q,2):
                P=[orbit_lists(q,K,sigma,[j]*len(K),sign) for j in (0,1)]
                X=[]
                for a,k in enumerate(K):
                    b=next((j for j in (0,1) if all(ok(i,k,P[j][i%2][a],wire,hor)
                             for i in range(g-1))),None)
                    if b is None:break
                    X.append(b)
                if len(X)==len(K):
                    L=[[P[b][i%2][a]for a,b in enumerate(X)]for i in range(g-1)]
                    break
            if L:break
    require(L is not None)
    W=lift([natural(q,K)]*g,L,path=True)
    V={d:tuple(map(back,w))for d,w in zip([u]+labels,W)}
    audit_even(n,list(V),list(V.values()))
    for d,w in V.items():
        require(locks[d]<=edges(w) and len(sums_of(n,w,d))==n//2)
    return V


def block_exercises():
    count=0
    for q in (8,16,32,64,128):
        for g in (2,4,8):
            n=q*g
            for st in range(4):
                u=1+2*st
                labels=[g*(2*i+1)for i in range(q//8)]
                locks={d:{edge(x,(x+d)%n) for x in
                           [(37*i+13*d+st)%n for i in range(2 if d==u else 3)]}
                       for d in labels+[u]}
                rotated_block(n,u,labels,locks)
                count+=1
    return count

# The half-layer calculation at height 128.
CENTRES=(38,11,26,32,9,33,36,25,47,56)
EBITS=sum(1<<x for x in CENTRES)
SHIFTS=[rotmask(64,EBITS,i)for i in range(64)]


def fill_layer(A,res):
    # There are two bits per antipode class. Cover a class by any
    # successful packing on which at least one of its two bits is zero.
    require(not res&(res>>32))
    todo=(1<<32)-1
    allowed = [res | q for q in SHIFTS if not res & q]
    require(allowed, "no translate avoids the reserved vertices")
    # Prefer translates missing all antipodes of the reservations. A demand
    # concerns just one pair, so this preference must never exclude a witness.
    antipodes = rotmask(64, res, 32)
    P = [u for u in allowed if not u & antipodes] or allowed
    length=len(A)
    for j in range(140):
        U=P[(j+j//(2*len(P)))%len(P)]
        if not todo&~(U&(U>>32)):continue
        for b in range(length):
            d=(b+j)%length
            M=A[d]
            t=(19*d+17*j+7*j*j+j//5)%len(M)
            for q in M[t:]+M[:t]:
                if not q&U:
                    U|=q
                    break
            else:break
        else:
            todo&=U&(U>>32)
            if not todo:return j
    for x in range(32):
        if not todo>>x&1:continue
        def extend(L,U):
            if not L:return True
            M=[]
            for row in L:
                V=[q for q in row if not U&q]
                if not V:return False
                M.append(V)
            M.sort(key=len)
            return any(extend(M[1:],U|q)for q in M[0])
        require(any(not bit&u and extend(A,bit|u)for u in allowed
                   for bit in (1<<x,1<<(x+32))), (x,length,res))
    return 140


def cap_test(W,S):
    Z=packs64(W,S)
    odd=Z.pop(1)
    require(len(Z)>=3, "three distinct caps are required")
    A=[[q for q,_ in z]for z in Z.values()]
    U=0
    peak=0
    for d in list(Z)[:3]:
        a,b=own_edge(64,W[d],d,S)
        p=(1<<a)|(1<<b)
        require(not p&U)
        U|=p
        used=set()
        for q,es in odd:
            if q&p or (q|p)&((q|p)>>32) or not used.isdisjoint(es):continue
            peak=max(peak,fill_layer(A,q|p))
            used.update(es)
            if len(used)==6:break
        require(len(used)==6)
    return peak


def skip_test(W,T):
    z=[]
    for a,b,c in named_triples(W[1]):
        ep={edge(a,b),edge(b,c)}
        if z and not ep.isdisjoint(z[0][1]):continue
        v=[x//2 for x in (a,b,c) if x%2==0]
        p=sum(1<<x for x in v)
        if len(v)<2 or p&(p>>32):continue
        z.append((p,ep))
        if len(z)==2:break
    require(len(z)==2)
    L=[]
    for d,w in W.items():
        if d==1:continue
        e=own_edge(128,w,d,T)
        A=[(1<<(a//2))|(1<<(b//2))|(1<<(c//2))for a,b,c in named_triples(w)
           if (a|b|c)%2==0 and e!=edge(a,b) and e!=edge(b,c)]
        require(A)
        L.append(A)
    return max(fill_layer(L,p)for p,_ in z)


def layers128():
    hit=miss=peak=0
    for b in range(1,1<<15):
        if bin(b).count('1')<3:continue
        D=tuple(2*i+2 for i in range(15)if b>>i&1)
        W,g,j,k=build64(D)
        for i in range(g//2):
            peak=max(peak,cap_test(W,2*i+g*j))
            hit+=1
        if len(D)>=8:
            h=64//g
            M=tuple(d//g for d in D)
            Y,A,B,_=terminal_seed(h,M)
            row=[Y[d]for d in M]
            words=lift([row]*(2*g),[list((A,B)[i%2].values()) for i in range(2*g-1)],path=True)
            V=dict(zip([1]+[2*d for d in D],words))
            audit_even(128,list(V),list(V.values()))
            for i in range(g):
                peak=max(peak,skip_test(V,2*i+2*g*k))
                miss+=1
    return hit,miss,peak


def check_centres():
    # The endpoints at the odd vertices 2y+1 of a progression with
    # centre 2x and odd length 2i+1 have y=x+i and y=x-i-1.
    A=[[((1<<((x+i)%64))|(1<<((x-i-1)%64)),1<<x) for x in CENTRES]
          for i in range(32)]
    require(all(len(set(V))==10 for V in A))
    count=0
    for M in combinations(A,6):
        def fit(j,L,R):
            if j==6:return R
            for a,b in M[j]:
                if a&R==0 and b&L==0:
                    z=fit(j+1,L|b,R|a)
                    if z:return z
            return 0
        first=fit(0,0,0)
        require(first)
        second=fit(0,0,first)
        if not second or not fit(0,0,second):
            # If any pair blocks every solution it hits the first.
            while first:
                x=first&-first
                first-=x
                B=fit(0,0,x)
                require(B)
                if fit(0,0,B):continue
                B^=x
                while B:
                    y=B&-B
                    B-=y
                    require(fit(0,0,x|y))
        count+=1
    return count


def crowded_layer():
    # The two holes are at 0 and j. A single hole can be padded by
    # a hole at odd distance. Count both holes in the covered mask.
    A=[[(sum(1<<((x+i*d)%64) for i in range(3)),
         (1<<x)|(1<<((x+d)%64)))for x in range(64)]
       for d in range(3,32,2)]
    count=0
    for j in range(1,64,2):
        holes=1|(1<<j)
        for k in range(32):
            for l in range(k,32):
                target=(1<<k)|(1<<l)
                seen=[(1<<64)-1]*15
                for turn in range(2000):
                    U=holes
                    picks=[0]*15
                    for r in range(15):
                        i=(r+turn)%15
                        L=A[i]
                        t=(17*i+13*turn+5*i*turn+7*turn*turn+turn//5)%64
                        for m,e in L[t:]+L[:t]:
                            if not m&U:
                                if (U|m)&((U|m)>>32)&target:continue
                                picks[i]=e
                                U|=m
                                break
                        else:break
                    else:
                        # Reconstruct the occupied vertices from the edge tails
                        # before using these edge masks in the intersection.
                        occupied = holes
                        for d, tails in zip(range(3,32,2), picks):
                            vertices = tails | rotmask(64, tails, d)
                            require(bin(tails).count("1") == 2 and bin(vertices).count("1") == 3)
                            require(not occupied & vertices)
                            occupied |= vertices
                        require(occupied == U and not occupied & (occupied >> 32) & target)
                        seen=[v&e for v,e in zip(seen,picks)]
                        if not any(seen):break
                else:raise AssertionError((j,k,l))
                count+=1
    return count


def middle_arithmetic():
    # The fifteen progressions are a finite witness for Section 11.2.
    starts=(3,45,21,1,50,39,15,30,0,8,32,11,52,55,38)
    require(len({(x+j*d)%64 for d,x in zip(range(2,32,2),starts)
                for j in range(3)})==45)
    # Numerical cross-checks only. The counts of exclusions and the
    # extension to unbounded exponents are proved in the paper.
    require(sum(2*(64//q)*2*(q//4)for q in (4,8,16,32))==256)
    require(256-(16-2)<4*64)
    # Section 8.3.  At b=8 there can be eleven block donors and
    # the order-four label.  The bound is 93, out of 128 residues.
    for b in range(8, 101):
        B = max(9, 2*b-5)
        cost = 4*(B+1) + 9 + 36
        require(cost < 1 << (b-1))
        if b == 8:
            require(cost == 93)
    # Section 8.4 treats b=7 separately.
    require(64-8-9-32 == 15)
    require(10-40//15>=8)
    for s in range(2,8):
        for r in range(1,17):
            if 2*s+3*r>25:require(r-4*r//23>=8-s)
            else:require(3*(2*s+1+3*(r-2))+2<64)
    for s in range(1,10):
        for r in range(1,33):
            if s==1 and r>10:require(r-1-(4*(r-1))//15>=8)
            elif s>1 and s+r>=10:require(r-(4*r)//55>=10-s)
            else:
                require(6*s+3+9*(r+3-(s==1))+7<128)
                if s>1:require(128-3*29-2>5*(s-2)+2*4)
    require(9*7+6*8+3+6+5<128)
    require(128-3*27-2>5*6+8)
    require(9*(11+10+6+7-1)-30+15==282<288)
    require(9*(11+8+2+2+1+7-1)-30+13==253<256)
    require(9*64+35==611<640)
    require(512-8+128-32-6>9*(13+10+6+31-1)+5)
    for a in range(11,101):
        Q=1<<(a-2)
        require(9*(2*a-7)+5<Q)
        require(9*(4*a-16)+7<2*Q)
        require(9*(4*a-14+Q//4-2)+17<3*Q)
        require(9*(4*a-15+Q//4-1)<4*Q+4)
    return len(starts)


def packed_example():
    # A full order-128 orbit except for the donor, in one of four
    # cosets at height 512. Also carry 24 labels from below order 128.
    D=tuple(range(2,20,2))
    W,g,j,k=build64(D)
    W.update({d:natural(64,[d])[0]for d in range(3,31,2)})
    u=next(x for x in (1,-1)if (-1-x-g*j)%(2*g)<g)
    i=((-1-u-g*j)%(2*g))//2
    W,S,T=doubling(64,W,2*i+g*j,2*i+g*k,u,list(range(3,64,2)))
    W,S,T=doubling(128,W,S,T,3,[])
    W,S,T=doubling(256,W,S,T,5,[])
    A=common_templates(128,1)
    V,s,t=gap_step(512,W,S,T,7,4,9,A)
    require(len(V)==59 and len(V)*2048==120832)
    return 2048,len(V),len(V)*2048


def packing_tests():
    orbits = check_lifted_orbits(), check_strikes(), parity_turns()
    require(orbits == (552, 13840, 1364))
    print("Lifted orbits, obstructions, four-row turns", *orbits, flush=True)
    trials = test_templates(), block_exercises()
    require(trials == (413008, 60))
    print("Progressions, prescribed block trials", *trials, flush=True)
    require(middle_arithmetic()==15)
    print("Mixed-order gap inventory",packed_example(),flush=True)
    x=crowded_layer()
    require(x==16896)
    print("Crowded half-layer",x,flush=True)
    x=layers128()
    require(x[:2]==(32748,32768))
    print("Height-128 layer tests",x,flush=True)
    x=check_centres()
    require(x==906192)
    print("Six odd lengths with two holes",x,flush=True)

if __name__=="__main__":
    main()
