"""Exact massless Landau-gauge vacuum pole calculation, L=1,2, no third-party modules.
See vacuum_poles.md for the connection to finite infrared scale and normalization.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product, combinations
from math import factorial, prod

cache = lru_cache(None)
# Graph: T = three-vector, Q = four-vector, C = antighost, vector, ghost.
# Symmetric vector slots are unnumbered at graph generation.
def vector_edges(degrees, first=0):
    if sum(degrees) == 0:
        yield ()
        return
    if min(degrees) < 0 or 2*max(degrees) > sum(degrees):
        return
    i = next(k for k, d in enumerate(degrees) if d)
    for j in range(max(first, i+1), len(degrees)):
        if degrees[j]:
            ds = list(degrees)
            ds[i] -= 1
            ds[j] -= 1
            for part in vector_edges(ds, j if ds[i] else 0):
                yield ((i, j),) + part

def ghost_edges(C, ext):
    # Pair remaining ghost c at i with antighost at j.
    for tup in permutations(i for i in C if i != ext[0]):
        es = tuple(zip((i for i in C if i != ext[1]), tup))
        if all(i != j for i, j in es):
            yield es

def one_piece(n, edges):
    seen = {0}
    for _ in range(n-1):
        for i, j in edges:
            if i in seen or j in seen:
                seen.update((i, j))
    return len(seen) == n

def graphs(loops, chan):
    out = defaultdict(F)
    for nq in range(loops+1):
        for nc in range(2*loops-2*nq+1):
            nt = 2*loops - 2*nq - nc
            vs = 'T'*nt+'Q'*nq+'C'*nc
            n = len(vs)
            C = [i for i in range(n) if vs[i] == 'C']
            aut = [p for p in permutations(range(n)) if ''.join(vs[i] for i in p) == vs]
            for ext in permutations(C if chan == 'c' else range(n), 2):
                # External incoming p at ext[0], -p at ext[1].
                ds = [dict(T=3, Q=4, C=1)[x] - (chan == 'A' and i in ext)
                      for i, x in enumerate(vs)]
                for ghosts in ghost_edges(C, ext if chan == 'c' else (-1, -1)):
                    for vecs in vector_edges(ds):
                        es = vecs + ghosts
                        if not all(one_piece(n, es[:k]+es[k+1:]) for k in range(len(es))):
                            continue
                        def perm(p):
                            key = (p[ext[0]], p[ext[1]])
                            ve = tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in vecs))
                            ge = tuple(sorted((p[i], p[j]) for i, j in ghosts))
                            return vs, key, ve, ge
                        key = min(perm(p) for p in aut)
                        out[key] += F(1, len(aut)*prod(factorial(t) for t in Counter(vecs).values()))
    return out

def ghost_sign(ghosts, ext, chan):
    d, sign = dict(ghosts), 1
    if chan == 'c':
        a = ext[0]
        while a in d:
            a = d.pop(a)
        assert a == ext[1]
    while d:
        a = next(iter(d))
        sign *= -1
        while a in d:
            a = d.pop(a)
    return sign

# Vector basis p,k,l; p.p=1. Only five types of internal momentum are needed.
P, K, L = (1,0,0), (0,1,0), (0,0,1)
def add(x, y):
    return tuple(a+b for a,b in zip(x,y))

def neg(x):
    return tuple(-a for a in x)

def sub(x, y):
    return add(x, neg(y))

RAYS = (K, sub(K,P), L, sub(L,P), sub(K,L))
RAY = {q:j for j,x in enumerate(RAYS) for q in (x, neg(x))}

@cache
def routing(n, edges, ext, loops):
    # Try a spanning forest and both signs of the free loop variables.
    for free in combinations(range(len(edges)), loops):
        tree = [j for j in range(len(edges)) if j not in free]
        if not one_piece(n, [edges[j] for j in tree]):
            continue
        for assigned in product((K, neg(K), sub(K,P), sub(P,K)),
                                *(([L, neg(L), sub(L,P), sub(P,L)],) if loops == 2 else ())):
            momenta = dict(zip(free, assigned))
            net = [(0,0,0)]*n
            net[ext[0]], net[ext[1]] = P, neg(P)
            for j, q in momenta.items():
                x, y = edges[j]
                net[x], net[y] = add(net[x], q), sub(net[y], q)
            rem = tree[:]
            while rem:
                deg = Counter(i for j in rem for i in edges[j])
                leaf = next(i for i in deg if deg[i] == 1)
                j = next(j for j in rem if leaf in edges[j])
                x, y = edges[j]
                q = neg(net[x]) if leaf == x else net[y]
                momenta[j] = q
                net[x], net[y] = add(net[x], q), sub(net[y], q)
                rem.remove(j)
            assert not any(map(any,net))
            if all(t in RAY for t in momenta.values()):
                return tuple(momenta[j] for j in range(len(edges)))
    raise AssertionError((edges, ext))

# The external color line has label -1. Internal edge color labels are
# nonnegative. Each Q adds an internal f--f line.
def epsilon(a,b,c):
    return (b-a)*(c-a)*(c-b)//2

@cache
def color_su2(vs):
    n = max(max(v) for v in vs) + 1
    return sum(prod(epsilon(c[i],c[j],c[k]) for i,j,k in vs)
               for c0 in product(range(3), repeat=n)
               for c in [c0+(0,)])

def reorder(v, t):
    return epsilon(*(v.index(j) for j in t))

def color(vs):
    # Arbitrary simple Lie algebra, normalized by C_A^(number of loops).
    # Use double-edge contraction first, then the adjoint triangle identity.
    if any(len(set(v)) != 3 for v in vs):
        return F(0)
    if len(vs) == 2:
        assert set(vs[0]) == set(vs[1])
        return F(reorder(*vs))
    for i,j in combinations(range(len(vs)), 2):
        ij = sorted(set(vs[i]) & set(vs[j]) - {-1})
        if len(ij) == 2:
            left = next(a for a in vs[i] if a not in ij)
            right = next(a for a in vs[j] if a not in ij)
            sign = reorder(vs[i], ij+[left])*reorder(vs[j], ij+[right])
            rest = tuple(tuple(left if a == right else a for a in v)
                         for k,v in enumerate(vs) if k not in (i,j))
            return sign*color(rest)
    for tri in combinations(range(len(vs)), 3):
        sides = [(set(vs[tri[r]]) & set(vs[tri[(r+1)%3]])) - {-1} for r in range(3)]
        if not all(sides):
            continue
        sides = [next(iter(s)) for s in sides]
        sign, ends = 1, []
        for r,i in enumerate(tri):
            c = next(a for a in vs[i] if a not in sides)
            ends.append(c)
            # f_{a xy} f_{b yz} f_{c zx} = C_A/2 f_{abc}.
            sign *= reorder(vs[i], (c,sides[r-1],sides[r]))
        return F(sign,2)*color(tuple(v for k,v in enumerate(vs) if k not in tri)+(tuple(ends),))
    raise AssertionError(vs)

def vertices(vs, ext, es, hs, qs, chan):
    # Incidence triple: color, open index, incoming momentum.
    incidence = [[] for _ in vs]
    b, c = {}, {}
    for j, (u,v) in enumerate(es+hs):
        q = qs[j]
        if j < len(es):
            incidence[u].append((j,2*j,q))
            incidence[v].append((j,2*j+1,neg(q)))
        else:
            c[u], b[v] = (j,q), (j,neg(q))
    if chan == 'A':
        incidence[ext[0]].append((-1,-1,P))
        incidence[ext[1]].append((-1,-2,neg(P)))
    else:
        b[ext[0]], c[ext[1]] = (-1,P), (-1,neg(P))
    groups = []
    extra = len(qs)
    for i,kind in enumerate(vs):
        cl, idx, mom = zip(*incidence[i])
        if kind == 'C':
            assert len(idx) == 1
            groups.append([(((b[i][0],cl[0],c[i][0]),), -1, ((idx[0],b[i][1]),))])
        if kind == 'T':
            assert len(idx) == 3
            groups.append([((cl,),1,((idx[m],idx[n]), (idx[r],sub(mom[m],mom[n]))))
                           for m,n,r in ((0,1,2),(1,2,0),(2,0,1))])
        if kind == 'Q':
            assert len(idx) == 4
            group = []
            for j in (1,2,3):
                k,l = [t for t in (1,2,3) if t != j]
                col = ((cl[0],cl[j],extra),(cl[k],cl[l],extra))
                group.append((col,-1,((idx[0],idx[k]),(idx[j],idx[l]))))
                group.append((col,1,((idx[0],idx[l]),(idx[j],idx[k]))))
            extra += 1
            groups.append(group)
    for choice in product(*groups):
        tensors = sum((x[0] for x in choice), ())
        col = color(tensors)
        assert col*2**(len(tensors)//2) == color_su2(tensors)
        # The signs include ghost vertices and quartic vertices. Each T,C carries i.
        phase = (-1)**((vs.count('T')+vs.count('C'))//2)
        if col:
            yield col*phase*prod(x[1] for x in choice), sum((x[2] for x in choice), ())

# Lorentz delta wires and momentum endpoints. A closed wire counts D.
def contract(tensor):
    other, powers, dots = {}, 0, []
    for i,j in tensor:
        if i in other:
            k = other.pop(i)
            if isinstance(k, int):
                del other[k]
            i = k
        if isinstance(j, int) and j in other:
            k = other.pop(j)
            if isinstance(k,int):
                del other[k]
            j = k
        if isinstance(i,int) and i == j:
            powers += 1
        elif not isinstance(i,int) and not isinstance(j,int):
            dots.append(tuple(sorted((i,j))))
        else:
            if isinstance(i,int):
                other[i] = j
            if isinstance(j,int):
                other[j] = i
    assert not other
    return powers, tuple(sorted(dots))

@cache
def dot(x,y):
    # twice the dot product as coefficients of 1, k^2, (k-p)^2, l^2, (l-p)^2, (k-l)^2
    a,b,c = x
    u,v,w = y
    pk, pl, kl = a*v+b*u, a*w+c*u, b*w+c*v
    return (2*a*u+pk+pl, 2*b*v+pk+kl,-pk, 2*c*w+pl+kl,-pl,-kl)

@lru_cache(4096)
def dot_product(dots):
    # Sparse integral polynomial with denominator 2^len(dots).
    if not dots:
        return (((0,)*5,1),)
    ans = defaultdict(int)
    for j,num in enumerate(dot(*dots[0])):
        if num:
            for exp, val in dot_product(dots[1:]):
                out = list(exp)
                if j:
                    out[j-1] += 1
                ans[tuple(out)] += num*val
    return tuple((k,v) for k,v in ans.items() if v)

def integrand(graph, chan, loops, projection):
    vs, ext, es, hs = graph
    qs = routing(len(vs),es+hs,ext,loops)
    den = [0]*5
    for q in qs:
        den[RAY[q]] += 1
    # Projectors supply tensors, signs, and extra denominator powers.
    opts = []
    for j in range(len(es)):
        q = qs[j]
        opts.append([(1,((2*j,2*j+1),),()), (-1,((2*j,q),(2*j+1,q)),(RAY[q],))])
    if chan == 'A':
        long = ((-1,P),(-2,P))
        opts.append([(1,((-1,-2),),()),(-1,long,())] if projection == 'T' else [(1,long,())])
    grouped = defaultdict(F)
    for term in product(*opts):
        base = sum((t[1] for t in term), ())
        d = list(den)
        for j in sum((t[2] for t in term), ()):
            d[j] += 1
        sg = prod(t[0] for t in term)*ghost_sign(hs, ext, chan)
        for w, tensors in vertices(vs,ext,es,hs,qs,chan):
            ds, dots = contract(tensors+base)
            grouped[tuple(d),ds,dots] += sg*w
    raw = defaultdict(F)
    for (d, ds, dots), w in grouped.items():
        if not w:
            continue
        scale = w/2**len(dots)
        for t,u in dot_product(dots):
            idx = tuple(x-y for x,y in zip(d,t))
            assert sum(idx) >= 2*loops-1-(chan == 'A')
            raw[idx,ds] += scale*u
    return {k:v for k,v in raw.items() if v}

# D=4-2 epsilon. Each normalized one-loop tensor integral has at most a
# simple pole. Return its residue and its finite part in MS-bar units.
@cache
def bubble(a,b,n=0,r=0,s=0):
    # (k^2)^(a+s*epsilon), ((k-p)^2)^b; n numerator factors k.u,
    # r pairs among the n. Outside: (p^2)^(D/2-a-s*eps-b)
    # (p.u)^(n-2r) (p^2*u^2)^r.
    if b <= 0 or (a <= 0 and not s):
        return (F(0), F(0))
    assert 0 <= 2*r <= n and s in (0,1)
    args = ((a+b-2-r, 1+s, 1), (2-a+n-r, -1-s, 1),
            (2-b+r, -1, 1), (a,s,-1), (b,0,-1), (4-a-b+n,-2-s,-1))
    # Gamma(1+t*eps) = 1 - gamma_E*t*eps + O(eps^2).
    assert sum(t*sg for _,t,sg in args) == 1
    power = 0
    lead, slope = F(factorial(n), factorial(n-2*r)*4**r*factorial(r)), F(0)
    for m,t,sg in args:
        sign = sg if m >= 1 else -sg
        for j in (range(1,m) if m >= 1 else range(m,1)):
            if j:
                lead *= F(j)**sign
                slope += sign*F(t,j)
            else:
                assert t
                power += sign
                lead *= F(t)**sign
    assert power >= -1, (args,power)
    if power == -1:
        return (lead, lead*slope)
    return (F(0), lead if not power else F(0))

@cache
def multinomial(n):
    return tuple((i,j,n-i-j, factorial(n)//factorial(i)//factorial(j)//factorial(n-i-j))
                 for i in range(n+1) for j in range(n-i+1))

def tensor_product(a,b,c,d,degree,nested):
    # Integrate k, then l. Independent: (k-l)^(2*degree) numerator.
    # Nested: (k-p)^(2*degree) numerator, inner denominators k and k-l.
    if a <= 0 or b <= 0 or d <= 0 or (not nested and c <= 0):
        return F(0), F(0)
    double, single = F(0), F(0)
    for i,j,n,w in multinomial(degree):
        if a-i <= 0:
            continue
        for r in range(n//2+1):
            h,t = bubble(a-i,b,n,r)
            # Independent: j factors of l^2. Nested: j factors of p^2.
            outer = c+a-i+b-2-r if nested else c-j-r
            for m,u,v,q in multinomial(n-2*r):
                # 2 p.l = C + 1 - D, here D=(l-p)^2.
                sign = w*q*(-1)**(n+v)*4**r
                x,y = bubble(outer-m,d-v,s=int(nested))
                double += sign*h*x
                single += sign*(h*y+t*x)
    return double, single

@cache
def poles(a,b,c,d,e):
    if e <= 0:
        return tensor_product(a,b,c,d,-e,False)
    if min(a,b,c,d) <= 0:
        # Put a missing line in the second position.
        if min(a,b) > 0:
            return poles(c,d,a,b,e)
        if b > 0:
            return poles(b,a,d,c,e)
        return tensor_product(a,e,c,d,-b,True)
    if a == b == e == 1:
        if c == d == 1:
            # Off-shell five-line master converges. No singular coefficient
            # multiplies it in this reduction.
            return F(0), F(0)
        return poles(c,d,a,b,e)
    denom = 4 - a - b - 2*e
    assert denom < 0
    # Triangle IBP along k-l. Each generated integral decreases c+d+e.
    terms = ((a,poles(a+1,b,c,d,e-1)),(-a,poles(a+1,b,c-1,d,e)),
             (b,poles(a,b+1,c,d,e-1)),(-b,poles(a,b+1,c,d-1,e)))
    x = sum(t*v[0] for t,v in terms)/denom
    y = (sum(t*v[1] for t,v in terms)+2*x)/denom
    return x,y

@cache
def total(loop, chan, projection):
    raw = defaultdict(F)
    for g,weight in graphs(loop,chan).items():
        for t,w in integrand(g,chan,loop,projection).items():
            raw[t] += weight*w
    return raw

def coeff(loop, chan, projection='T', freeze=False):
    raw = total(loop, chan, projection)
    result = [F(0),F(0)]
    for (idx,d),w in raw.items():
        if not w:
            continue
        if loop == 1:
            assert idx[2:] == (0,0,0)
            h, k = bubble(*idx[:2])
        else:
            h, k = poles(*idx)
        pref = 4**d*w
        result[0] += pref*h
        result[1] += pref*(k if freeze else k-F(d,2)*h)
    if chan == 'A' and projection == 'T':
        result = [result[0]/3,result[1]/3+(0 if freeze else 2*result[0]/9)]
    return tuple(result)

def geometry():
    # Check the soft and ultraviolet power counting in vacuum_poles.md.
    for loop in (1,2):
        for ch in ('A','c'):
            data = graphs(loop,ch)
            assert len(data) == {(1,'A'):2,(1,'c'):1,(2,'A'):12,(2,'c'):5}[loop,ch]
            for (v,ext,es,hs) in data:
                qs = routing(len(v),es+hs,ext,loop)
                labels = Counter(RAY[q] for q in qs)
                rays = sorted(labels)
                assert max(labels.values()) <= 2
                if len(rays) != len(qs):
                    rep = next(j for j in rays if labels[j] == 2)
                    assert len(qs) == 5 and len(rays) == 4 and rep < 4
                    assert (rep^1) in rays and 4 in rays
                    # Repeated propagator pair straddles a two-edge insertion.
                    edges = es + hs
                    middle = [t for t in range(len(v)) if t not in ext]
                    assert len(middle) == 2
                    assert sum(set(t)==set(middle) for t in edges) == 2
                    assert all(len(set(e) & set(middle)) == 1 for e,q in zip(edges,qs) if RAY[q] == rep)
                # Start the analytic regularization at D=200.
                # Exponents below are totals per distinct affine ray.
                nu = 80 if len(rays) <= 3 else 58
                assert 2*nu < 200
                assert 2*nu*len(rays) >= 200*loop+32
                if loop == 2:
                    for x,y in [(0,1),(1,0),(1,1),(1,-1)]:
                        growing = sum(x*RAYS[j][1]+y*RAYS[j][2]!=0 for j in rays)
                        assert growing >= 2 and 2*nu*growing >= 232
                    for x,y in product(range(-1,3),repeat=2):
                        small = sum(RAYS[j][0]+x*RAYS[j][1]+y*RAYS[j][2]==0 for j in rays)
                        assert small <= 3 and 2*nu*small < 400

def renormalize(freeze=False):
    (a,af),(c,cf) = (coeff(1,e,freeze=freeze) for e in ('A','c'))
    (aa,ab),(cc,cb) = (coeff(2,e,freeze=freeze) for e in ('A','c'))
    b0 = a+2*c
    # Z_i(1 - a_R Z_g^2 sigma_1 - a_R^2 Z_g^4 sigma_2)
    A2,A1 = aa+(a-b0)*a,ab+(a-b0)*af
    C2,C1 = cc+(c-b0)*c,cb+(c-b0)*cf
    # Double poles and logarithms of the external scale must cancel.
    assert 2*aa+(a-b0)*a == 2*cc+(c-b0)*c == 0
    assert a*a-A2+2*a*c+3*c*c-2*C2 == b0*b0
    b1 = 2*(A1+2*C1)
    if not freeze:
        assert (a,af,c,cf) == (F(13,6),F(97,36),F(3,4),1)
        assert (aa,ab,cc,cb) == (F(13,8),F(371,48),F(35,32),F(125,32))
        assert (A2,A1,C2,C1) == (F(-13,8),F(59,16),F(-35,32),F(95,96))
        assert b0 == F(11,3) and b1 == F(34,3) and b1/(2*b0*b0) == F(51,121)
    return b0,b1

if __name__ == '__main__':
    geometry()
    b0,b1 = renormalize()
    for l in (1,2):
        assert coeff(l,'A','L') == (0,0)
    u,v = renormalize(freeze=True)
    assert u == b0 and v != b1
    print("OK: graph list, color tests, soft geometry, poles, longitudinal cancellation")
    print("b0 =", b0, "b1 =", b1, "in C_A/(16 pi^2) units, b1/(2 b0^2) =", b1/(2*b0*b0))
    print("Failure check: prematurely freezing metric traces and projector rank gives", u, v)
