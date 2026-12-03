"""Degree-only certificate excluding every tree of order 3 through 28."""
from collections import Counter

def partitions(total, cap):
    if total == 0:
        yield ()
        return
    for d in range(min(total, cap), 0, -1):
        for tail in partitions(total-d, d):
            yield (d,)+tail

def first_zero(degrees):
    a=list(degrees)
    k=0
    while 0 not in a:
        d=a.pop(0)
        assert 1 <= d <= len(a)
        for j in range(d):
            assert a[j]>=1
            a[j]-=1
        a.sort(reverse=True)
        k+=1
    return k

counts=[1,1,2,3,5,7,11,15,22,30,42,56,77,101,135,176,231,297,385,490,627,792,1002,1255,1575,1958,2436]
survivors=[]
for n in range(3,29):
    num=0
    for excess in partitions(n-2,n-2):
        num+=1
        degrees=tuple(x+1 for x in excess)+(1,)*(n-len(excess))
        counts_by_degree=Counter(degrees)
        mode_count=sum(v==max(counts_by_degree.values()) for v in counts_by_degree.values())
        rhs=mode_count+(first_zero(degrees) if n%2 else 0)
        cap=rhs-1
        if cap<2:
            continue
        total=sum(degrees[:cap])
        if total < n:
            continue
        survivors.append((n,degrees,cap,total))
    assert num==counts[n-2]
    print(f"n={n:2}: {num} partitions")

# Positive degrees force |D|=cap whenever the cap degree sum is exactly n.
# Each vertex must then have precisely one neighbor in D; G[D] is a
# disjoint union of edges, so cap cannot be odd.
assert survivors==[
    (7,(3,2,2,2,1,1,1),3,7),
    (13,(3,3,3,2,2,2,2,2,1,1,1,1,1),5,13),
]
assert all(total==n and cap%2==1 for n,_,cap,total in survivors)
print("Only candidates before parity: n=7 with cap=3; n=13 with cap=5.")
print("Both excluded by even cardinality of a perfect matching.")
