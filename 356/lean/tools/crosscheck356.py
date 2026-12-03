#!/usr/bin/env python3
"""Independent exact finite check only; it does not replace the proof."""
def check(n):
    eq = 0
    total_count = n**(n-2)
    for code in range(total_count):
        seq=[]; deg=[1]*n; graph=[0]*n
        for _ in range(n-2):
            code,v=divmod(code,n); seq.append(v); deg[v]+=1
        for v in seq:
            u=deg.index(1); graph[u]|=1<<v; graph[v]|=1<<u; deg[u]-=1;deg[v]-=1
        u,v=(i for i in range(n) if deg[i]==1)
        graph[u]|=1<<v; graph[v]|=1<<u
        leaves=sum(1<<i for i in range(n) if graph[i].bit_count()==1)
        nonleaf=n-leaves.bit_count(); sumdist=0
        for i in range(n):
            if leaves>>i&1: continue
            layer=1<<i; d=0
            while not layer&leaves:
                old=layer
                for j in range(n):
                    if old>>j&1: layer|=graph[j]
                d+=1
            sumdist+=d
        t=min(s.bit_count() for s in range(1,1<<n) if all(neigh&s for neigh in graph))
        assert t*nonleaf>=2*sumdist, (n,graph,t,nonleaf,sumdist)
        eq+=t*nonleaf==2*sumdist
    return n,total_count,eq

if __name__=='__main__':
    print("order, labeled trees, equality cases")
    for n in range(3,8): print(*check(n),sep=", ")
