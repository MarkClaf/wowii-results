from collections import Counter
from itertools import combinations

def graph(n, edges):
    nb=[set() for _ in range(n)]
    for a,b in edges: nb[a].add(b); nb[b].add(a)
    seen={0}; st=[0]
    while st:
        for v in nb[st.pop()]-seen: seen.add(v);st.append(v)
    assert len(seen)==n and sum(map(len,nb))==2*(n-1)
    return nb

def user():
    edges=[(0,1),(1,2)]; p=9
    for i in range(3):
        y,z=3+2*i,4+2*i
        edges += [(i,y),(y,z)]
        for v,k in ((y,3),(z,4+(i==0))):
            edges += [(v,j) for j in range(p,p+k)];p+=k
    return graph(p,edges)

def reduced():
    T=user(); keep=[v for v in range(31) if v not in (11,16)]
    ren={v:i for i,v in enumerate(keep)}
    return graph(29,[(ren[a],ren[b]) for a in keep for b in T[a] if b>a and b in ren])

def prior():
    s=r'\hCGGC@?K?O?_?O?G?A??A??G??O??G??C??@???@???C???G???C???A????_???C???'
    # The raw network copy has no leading large-order prefix at n=29; here the first graph6 letter is U+005C.
    n=ord(s[0])-63
    assert n==29
    bits=''.join(f'{ord(c)-63:06b}' for c in s[1:])
    return graph(n,[(i,j) for (i,j),b in zip(((i,j) for j in range(n) for i in range(j)),bits) if b=='1'])

def report(nb):
    n=len(nb); degs=sorted(map(len,nb),reverse=True); freq=Counter(degs)
    modes=[d for d in freq if freq[d]==max(freq.values())]
    forced={next(iter(N)) for N in nb if len(N)==1}
    assert all(N&forced for N in nb)
    gamma=len(forced)
    seq=degs[:]; trace=[]
    while seq[-1]!=0:
        d=seq.pop(0)
        assert 0<=d<=len(seq)
        for i in range(d): seq[i]-=1
        seq.sort(reverse=True);trace.append(Counter(seq))
    rhs=len(modes)+(n%2)*len(trace)
    assert gamma<rhs
    print(n,gamma,freq,modes,len(trace),rhs)
    print('HH:',trace)
    print('supports:',sorted(forced))

if __name__=='__main__':
    for fn in (user,reduced,prior):report(fn())
