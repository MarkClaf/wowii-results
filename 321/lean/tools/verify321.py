#!/usr/bin/env python3
"""Exact exhaustive checker for the finite part of WOWII #321. Python stdlib only."""
from collections import Counter, deque
from itertools import combinations
from math import comb

def breadth_first(adj, start):
    distance = [-1] * len(adj)
    distance[start] = 0
    queue = deque([start])
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            if distance[w] == -1:
                distance[w] = distance[v] + 1
                queue.append(w)
    return distance

def floyd(adj):
    n = len(adj)
    d = [[0 if i == j else 1 if j in adj[i] else n for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d

def minimal_sizes(adj):
    n = len(adj)
    masks = [sum(1 << w for w in neighbors) for neighbors in adj]
    def td(s):
        return all(s & m for m in masks)
    return {s.bit_count() for s in range(1 << n)
            if td(s) and not any(td(s ^ (1 << w)) for w in range(n) if s & (1 << w))}

def minimal_sizes_private(adj):
    n = len(adj)
    result = set()
    for k in range(1, n + 1):
        for subset in combinations(range(n), k):
            intersections = [neighbors.intersection(subset) for neighbors in adj]
            if all(intersections) and {next(iter(s)) for s in intersections if len(s) == 1} == set(subset):
                result.add(k)
    return result

def classify(adj, d, sizes):
    n = len(adj)
    if n <= 4:
        assert sizes == {2}
        return "2"
    D = max(map(max, d))
    degrees = sorted(map(len, adj))
    if n == 5:
        assert D == 2
        if degrees == [2]*5:
            assert sizes == {3}
            return "C5"
        assert sizes == {2}
        return "2"
    if D == 3:
        assert degrees == [2]*6 and sizes == {4}
        return "C6"
    assert D == 2 and degrees == [4]*6 and sizes == {2}
    return "K222"

def verify(n):
    pairs = list(combinations(range(n), 2))
    assert len(pairs) == comb(n, 2) and len(set(pairs)) == len(pairs)
    connected, result = 0, Counter()
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for i, (v, w) in enumerate(pairs):
            if mask & (1 << i):
                adj[v].add(w)
                adj[w].add(v)
        d = [breadth_first(adj, v) for v in range(n)]
        e = floyd(adj)
        is_connected = -1 not in d[0]
        assert is_connected == (max(e[0]) < n)
        if not is_connected:
            continue
        connected += 1
        assert d == e
        if n * max(map(sum, d)) > 3 * sum(map(max, d)):
            continue
        sizes = minimal_sizes(adj)
        assert sizes == minimal_sizes_private(adj) and len(sizes) == 1, (n, mask, sizes)
        result[classify(adj, d, sizes)] += 1
    return connected, result

if __name__ == "__main__":
    for n in range(2, 7):
        print(n, *verify(n))
