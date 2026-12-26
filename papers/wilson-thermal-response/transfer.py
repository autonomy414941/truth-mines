"""Exact cap, torus, and interpolation checks for conditional pool estimates."""
from fractions import Fraction as F
from math import factorial
from itertools import product
from collections import defaultdict
from functools import lru_cache

def cap():
    # Lower denominator after removal of g^{-3/2} and Gamma(3/2).
    d = 1-F(3,8*8)-F(15,128*8**2)-F(315,512*8**3)
    n = sum((-F(4,5))**k / (factorial(k)*F(2*k+3,2)) for k in range(5))
    assert n == F(548642,1299375)
    p = F(9,25)
    assert F(4,5)**3 * n*n*4 < F(314,100)*d*d*p*p
    assert 7*p**2 < 1
    assert p**45 * F(7**7,6**6)**16 < F(96,100)
    return n,d

def checkseams():
    for L in range(16,1025):
        levels = set()
        for j in range(16):
            seams = list(range(j, (L//16)*16, 16))
            assert len(seams)==L//16
            assert not levels.intersection(seams)
            levels.update(seams)
            for i, s in enumerate(seams):
                b = seams[i+1] if i+1 < len(seams) else seams[0]+L
                assert b-s-1<=30
    return 1009*16

def checklines():
    count = 0
    for L in range(2,15):
        for flags in product(range(2),repeat=L):
            faces = {i for i,e in enumerate(flags) if e}
            k = len(faces)-int(len(faces)==L)
            if len(faces)==L: faces.remove(0)
            removed=0
            while faces:
                x=next((x for x in faces if (x-1)%L not in faces),None)
                assert x is not None
                faces.remove(x)
                removed+=1
            assert removed==k
            count+=1
    return count

def layerconflicts(side):
    # For each link on the torus, generate conflicts via all six incident faces.
    shift=lambda x,j: tuple((a+(i==j))%side for i,a in enumerate(x))
    graph=defaultdict(set)
    for x in product(range(side),repeat=4):
        for a in range(4):
            for b in range(a):
                links=[(x,a),(x,b),(shift(x,a),b),(shift(x,b),a)]
                for i in links:
                    graph[i].update(j for j in links if j!=i)
    color={}
    for i in graph:
        assert len(graph[i])<=18
        used = {color[j] for j in graph[i] if j in color}
        color[i]=next(a for a in range(19) if a not in used)
    assert all(color[i]!=color[j] for i in graph for j in graph[i])
    return len(graph),1+max(color.values())

def pull():
    # Generalized power estimate y<=z^t ((1-t) a+t d f/z).
    # Take p=1/k, f=x^k and t=1/(1+k) to stay rational.
    count=0
    for k in range(1,9):
        t=F(1,k+1)
        for a,d,x,z in product(range(7),range(7),[F(i,6) for i in range(7)],
                               [F(1,9),F(5,11),F(2),F(1),F(1,2)]):
            y=min(d,a*x)
            assert y**(k+1) <= z*((1-t)*a+t*d*x**k/z)**(k+1)
            count+=1
    return count

if __name__ == '__main__':
    print('cap factors', *cap())
    print('seam systems', checkseams())
    print('line masks',checklines())
    print('links, colors', [layerconflicts(n) for n in (2,3,4,5)])
    print('conditional tests',pull())
