#!/usr/bin/env python3
"""Exact corroboration of original and general support bound on small graphs."""
from itertools import combinations

def run(n):
    e=list(combinations(range(n),2))
    whole=(1<<n)-1
    orig=0
    for code in range(1<<len(e)):
        adj=[0]*n
        for i,(u,v) in enumerate(e):
            if code & (1<<i): adj[u]|=1<<v;adj[v]|=1<<u
        deg=[a.bit_count() for a in adj]
        leaves=sum(1<<v for v,d in enumerate(deg) if d==1)
        nd=[(a&leaves).bit_count() for a in adj]
        best=[0]*(n+1)
        for sub in range(1<<n):
            m=max(((adj[v]&sub).bit_count() for v in range(n) if sub>>v&1),default=0)
            best[m]=max(best[m],sub.bit_count())
        for m in range(1,n+1):best[m]=max(best[m],best[m-1])
        for k in range(2,n+2):
            assert best[k-1]<=n-sum(m>=k for m in nd),(n,adj,k)
        seen=1
        while True:
            nxt=seen
            for v in range(n):
                if seen>>v&1:nxt|=adj[v]
            if nxt==seen:break
            seen=nxt
        if n>3 and seen==whole:
            orig+=1
            A=sum(1<<v for v,d in enumerate(deg) if d==min(deg))
            assert best[1]<=sum((a&A).bit_count()==1 for a in adj)+n-sum(x>0 for x in nd),(n,adj)
            assert best[0]<=n-sum(x>0 for x in nd),(n,adj)
    return (1<<len(e)),orig

if __name__=='__main__':
    print("n, all labeled graphs, connected graphs in official scope")
    for n in range(1,7): print(n,*run(n),sep=", ")
