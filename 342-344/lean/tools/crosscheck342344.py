#!/usr/bin/env python3
"""Exact exhaustive corroboration for small labeled trees, not a proof."""
def check(n):
    N=1<<n
    for j in range(n**(n-2)):
        seq=[]; rem=[1]*n; adj=[0]*n; code=j
        for _ in range(n-2):
            code,v=divmod(code,n); seq.append(v); rem[v]+=1
        for v in seq:
            u=rem.index(1);adj[u]|=1<<v;adj[v]|=1<<u;rem[u]-=1;rem[v]-=1
        u,v=(i for i in range(n) if rem[i]==1)
        adj[u]|=1<<v;adj[v]|=1<<u
        leaves=[v for v in range(n) if adj[v].bit_count()==1]
        S={adj[v].bit_length()-1 for v in leaves}
        sm=sum(1<<v for v in S)
        s0=sum(not adj[v]&sm for v in S)
        unvisited=S.copy(); c=0
        while unvisited:
            c+=1; stack=[unvisited.pop()]
            while stack:
                x=stack.pop(); ns={y for y in unvisited if adj[x]>>y&1}
                unvisited-=ns; stack.extend(ns)
        deg=sorted(n-1-a.bit_count() for a in adj)
        e=sum(deg)//2
        dsum=0; A=0
        for x in deg:
            dsum+=x
            if dsum>e: break
            A+=1
        g=min(b.bit_count() for b in range(1,N) if all(neighbors&b for neighbors in adj))
        assert 2*g<=n+s0
        assert g<=A+(s0+1)//2
        assert g<=A+c-1
    return n**(n-2)

if __name__=='__main__':
    print("Counts checked:", [check(n) for n in range(3,8)])
