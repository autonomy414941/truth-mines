"""The last multiplicity-eleven mixed scale allocation."""
from padic_lift import Ring
for k in (13,16):
    for typ in ('center','inner','outer-known','outer-sextic'):
        g=(-3,-3,1,1,1,1,1) if typ=='outer-sextic' else (0,1)
        R=Ring(5,11,g)
        D=R.d
        one=(1,)+(0,)*(D-1)
        E=(0,1,0,0,0,0) if typ=='outer-sextic' else one if typ=='outer-known' else (0,)*D
        H=R.fadd((14,)+(0,)*(D-1),R.fmul(E,E),7)
        Z=tuple(-x*pow(11 if k==13 else 8,-1,19)%19 for x in H)
        assert any(Z)
        nodes={10:None,11:1,12:0,13:1 if k==13 else None,
               15:None if typ=='center' else 1 if typ=='inner' else 0 if typ=='outer-known' else 2,
               16:1 if k==16 else None}
        roots=[one,Z];offsets=[7,9,11];weights=[1,2]
        if typ=='outer-sextic':
            roots.append(E);offsets.append(9);weights.append(1)
        pol=R.evaluation(111,nodes,[R.monomial(x,0) for x in roots],weights)
        pre=[[R.digit(x,j) for j in range(off+1)] for x,off in zip(pol,offsets)]
        assert all(not any(t) for i,v in enumerate(pre) for j,t in enumerate(v)
                   if (i,j)!=(2,11))
        expected=(7,0,7,0,16,0) if typ=='outer-sextic' else (11,) if typ=='outer-known' else (7,)
        assert pre[2][11]==expected
        print(k,typ,expected,flush=True)
print("PASS: all eight multiplicity-eleven mixed configurations")
