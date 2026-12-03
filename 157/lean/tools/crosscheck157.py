from itertools import combinations
from math import comb, isqrt

def bfs(adj, v):
    todo=[v]; dist={v:0}; parent={}
    for u in todo:
        for w in adj[u]:
            if w not in dist:
                dist[w]=dist[u]+1; parent[w]=u; todo.append(w)
    return dist,parent

def graph(n,edges):
    g=[set() for _ in range(n)]
    for a,b in edges: g[a].add(b);g[b].add(a)
    return g

def invariant(g):
    rad = [max(bfs(g,v)[0].values()) for v in range(len(g))]
    radius=min(rad); m=0; choices=[]
    for r,e in enumerate(rad):
        if e!=radius: continue
        d,p=bfs(g,r); s={v for v in d if d[v]==e}; h=sum(v in s for u in s for v in g[u])//2
        m=max(m,h); choices.append((h,r,s,p))
    return sum(len(s)==1 for s in g),m,choices

def all_small():
    totals=[]
    for n in range(1,6):
        pairs=list(combinations(range(n),2)); c=0
        for mask in range(1<<len(pairs)):
            es=[p for j,p in enumerate(pairs) if mask>>j&1]
            G=graph(n,es)
            if len(bfs(G,0)[0])!=n: continue
            c+=1;f,m,choices=invariant(G)
            maxleaf=0
            for e in combinations(es,n-1):
                T=graph(n,e)
                if len(bfs(T,0)[0])==n:
                    maxleaf=max(maxleaf,sum(len(s)==1 for s in T))
            for me,r,s,p in choices:
                if me!=m: continue
                T=graph(n,p.items()); k=sum(len(t)==1 for t in T)-f
                assert k>=0 and me<=comb(k,2) and k+f<=maxleaf
                if n>1: assert all(len(T[v])==1 for v in s)
            assert m<=comb(maxleaf-f,2)
        totals.append(c)
    return totals

def family():
    count=0
    for m in range(1,81):
        k=(1+isqrt(1+8*m))//2
        if comb(k,2)<m:k+=1
        for t in range(6):
            G=graph(1+k+t,list(combinations(range(1,k),2))+[(k,i) for i in range(1,m-comb(k-1,2)+1)]+[(0,i) for i in range(1,k+t+1)])
            assert invariant(G)[:2]==(t,m)
            assert len(G[0])==k+t  # root-star saturates the universal n-1 leaf upper bound
            count+=1
    return count

if __name__=='__main__': print(all_small(), family())
