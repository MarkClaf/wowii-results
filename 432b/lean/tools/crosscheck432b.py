#!/usr/bin/env python3
"""Exact finite cross-check of 432b and the matching bound, not a proof."""
from functools import lru_cache
from itertools import combinations

def run(n):
    allv=(1<<n)-1
    es=list(combinations(range(n),2))
    counts=[0,0,0,0]
    for mask in range(1<<len(es)):
        adj=[0]*n
        for j,(u,v) in enumerate(es):
            if mask>>j&1: adj[u]|=1<<v; adj[v]|=1<<u
        def distances(v):
            layers=[1<<v]; seen=layers[0]
            while seen!=allv:
                boundary=0
                for x in range(n):
                    if layers[-1]>>x&1: boundary|=adj[x]
                boundary&=~seen
                if not boundary:return []
                layers.append(boundary);seen|=boundary
            return layers
        layers=distances(0)
        if not layers:continue
        even=0
        for varying in layers[::2]:even|=varying
        is_bip=all(not adj[v] & (even if (even>>v)&1 else (allv^even)) for v in range(n))
        imbalance=min(sum((-1 if d&1 else 1)*layer.bit_count() for d,layer in enumerate(distances(v))) for v in range(n))
        support=0
        for a in adj:
            if a.bit_count()==1:support|=a
        residual=allv^support
        @lru_cache(None)
        def nu(U):
            if not U:return 0
            i=(U&-U).bit_length()-1
            R=U^(1<<i)
            return max([nu(R)]+[1+nu(R^(1<<j)) for j in range(n) if R&adj[i]&(1<<j)])
        imin=min(I.bit_count() for I in range(1,allv+1) if
                 all(not(adj[v]&I) if I>>v&1 else bool(adj[v]&I) for v in range(n)))
        orig=n-support.bit_count()+is_bip*imbalance
        strengthened=residual.bit_count()-nu(residual)
        assert imin<=orig and imin<=strengthened,(n,adj,imin,orig,strengthened)
        counts[0]+=1;counts[1]+=is_bip;counts[2]+=imin==orig;counts[3]+=imin==strengthened
    return counts

if __name__=='__main__':
    print("n, connected, bipartite, original equality, matching equality")
    for n in range(4,7): print(n,*run(n),sep=", ")
