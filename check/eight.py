"""Verify seven K8 coefficient consequences with exact integers only.

The code uses Conjecture 2.2 of arXiv:1008.3660 directly.  No series
or parallel reduction is used.  Vertex o of the preliminary ZT example
does not appear.  The two test edges in K8 are (0,1) and (6,7).
"""
from collections import Counter
from itertools import combinations


def edge(i, j):
    if j < i:
        i, j = j, i
    return (i, j)


e = edge(0, 1)
f = edge(6, 7)
matching = [edge(2, 3), edge(4, 5), f]
S = frozenset(matching[:2])
words = [(1, 2, 3), (-2, -1, 3), (-2, -3, 1), (3, 2, 1),
         (-3, 2, 1), (-3, -2, 1), (-3, -2, -1)]


def cycle(word):
    p = [0]
    for z in word:
        i, j = matching[abs(z) - 1]
        p.extend((i, j) if z > 0 else (j, i))
    p.append(1)
    return frozenset(edge(i, j) for i, j in zip(p, p[1:])) | {e}


def subsets(X):
    for k in range(len(X) + 1):
        for Y in combinations(sorted(X), k):
            yield frozenset(Y)


def forest(A):
    p = list(range(8))
    for i, j in A:
        u, v = p[i], p[j]
        if u == v:
            return False
        p = [v if z == u else z for z in p]
    return True


def eligible(A):
    # A+e+f must have its unique cycle through both markers.
    if not (forest(A | {e}) and forest(A | {f})):
        return None
    T = A | {e, f}
    if forest(T):
        return None
    return frozenset(g for g in T if forest(T - {g}))


def key(C, D, S):
    return (frozenset([C, D]), S)


def coefficient(R, D):
    # Compute [w_R^2 w_D] (Z_e Z_f - Z Z_ef) and RHS Gram products.
    left = 0
    admissible = {}
    for X in subsets(D):
        A, B = R | X, R | (D - X)
        left += int(forest(A | {e}) and forest(B | {f}))
        left -= int(forest(A) and forest(B | {e, f}))
        C = eligible(A)
        if C:
            admissible[X] = C
    factors = Counter()
    for X, C in admissible.items():
        for Y, F in admissible.items():
            I = X & Y
            if X | Y == D and I <= C & F:
                factors[key(C, F, I)] += 1
    return left, factors


def check(C, F):
    R = C & F - {e, f} - S
    D = (C | F) - {e, f} - R
    known = {}
    for U in subsets(D):
        b, coefficients = coefficient(R, U)
        residual = {}
        for k, a in coefficients.items():
            if len(k[0]) == 1:
                b -= a
            elif k in known:
                b -= a * known[k]
            else:
                residual[k] = a
        if not residual:
            assert b == 0
        elif sum(residual.values()) == abs(b):
            for k in residual:
                known[k] = 1 if b > 0 else -1
    assert known[key(C, F, S)] == -1
    return tuple(sorted(R)), tuple(sorted(D))


if __name__ == '__main__':
    cycles = [cycle(w) for w in words]
    graph = frozenset.union(*cycles)
    print(len(graph), 'edges', sorted(graph))
    for i, C in enumerate(cycles):
        F = cycles[(i + 1) % len(cycles)]
        R, D = check(C, F)
        print('Forced -1 on comparison', i+1, 'R', R, 'D', D)
    print('Odd cycle of forced negations verified.')
