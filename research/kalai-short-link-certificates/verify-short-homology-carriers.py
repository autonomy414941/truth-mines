#!/usr/bin/env python3
"""Canonical enumeration of induced cycles of four-sets, lengths 3..7."""
from itertools import combinations

def disk(tets):
    n = len(tets)
    table = {(i, i+1) for i in range(n-1)}
    for length in range(2, n):
        for i in range(n-length):
            j = i+length
            if any((i,k) in table and (k,j) in table and tets[i]&tets[k]&tets[j]
                   for k in range(i+1,j)):
                table.add((i,j))
    return (0,n-1) in table

def examine(n):
    counts = [0,0,0]
    cyclic_windows = {frozenset((i+j)%n for j in range(4)) for i in range(n)}
    def extend(tets,max_label):
        t = tets[-1]
        if len(tets) == n:
            counts[0] += 1
            if disk(tets):
                counts[1] += 1
            else:
                assert n == 7
                support = {v: frozenset(i for i,u in enumerate(tets) if v in u)
                           for v in frozenset.union(*tets)}
                assert len(support) == 7 and set(support.values()) == cyclic_windows
                counts[2] += 1
            return
        final = len(tets) == n-1
        for old in t:
            for new in range(max_label+2):
                if new in t:
                    continue
                u = (t-{old})|{new}
                if all(len(u&s)==3 if i==0 and final else len(u&s)<=2
                       for i,s in enumerate(tets[:-1])):
                    extend(tets+[u],max(max_label,new))
    extend([frozenset(range(4))],3)
    return tuple(counts)

def boundary_class_certificate():
    # Restriction to the seven-vertex core. An edge is lifted by its
    # unique step of length at most 3 on the seven-window cycle.
    def inc(a,b):
        return (b-a+3)%7-3
    def charge(a,b,c):
        return inc(a,b)+inc(b,c)+inc(c,a)
    all_four = tuple(combinations(range(7),4))
    child = {frozenset(t) for t in all_four
             if all(charge(*f)==0 for f in combinations(t,3))}
    windows = {frozenset((i+j)%7 for j in range(4)) for i in range(7)}
    assert child == windows
    assert all(charge(*abc) in (-7,0,7) for abc in combinations(range(7),3))

if __name__=='__main__':
    assert [examine(n) for n in range(3,8)] == [
        (16,16,0),(12,12,0),(36,36,0),(396,396,0),(2748,2724,24)]
    boundary_class_certificate()
    print('3..7 polygon disks, seven-window exceptions, and core four-sets verified')
