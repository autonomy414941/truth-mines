"""Exact QF_LRA necessary-order screen for an honest four-body side.
Uses system libz3 through its stable C interface. SAT is only a valuation
obstruction to this screening method, not a complex configuration.
"""
import ctypes as C
import gzip
from itertools import combinations
from pathlib import Path
import sys

lib=C.CDLL("libz3.so.4")
Ptr=C.c_void_p
def api(name,out,*args):
    fn=getattr(lib,name);fn.restype=out;fn.argtypes=args;return fn
cfg=api("Z3_mk_config",Ptr)()
proof_path=next((t.split('=',1)[1] for t in sys.argv if t.startswith('proof=')),None)
if proof_path:
    api("Z3_set_param_value",None,Ptr,C.c_char_p,C.c_char_p)(cfg,b"proof",b"true")
ctx=api("Z3_mk_context",Ptr,Ptr)(cfg)
if 'logic' in sys.argv:
    logic=api("Z3_mk_string_symbol",Ptr,Ptr,C.c_char_p)(ctx,b"QF_LRA")
    solver=api("Z3_mk_solver_for_logic",Ptr,Ptr,Ptr)(ctx,logic)
else:
    solver=api("Z3_mk_solver",Ptr,Ptr)(ctx)
api("Z3_solver_inc_ref",None,Ptr,Ptr)(ctx,solver)
read=api("Z3_solver_from_string",None,Ptr,Ptr,C.c_char_p)
check=api("Z3_solver_check",C.c_int,Ptr,Ptr)
get=api("Z3_solver_get_model",Ptr,Ptr,Ptr)
show=api("Z3_model_to_string",C.c_char_p,Ptr,Ptr)
why=api("Z3_solver_get_reason_unknown",C.c_char_p,Ptr,Ptr)

I=tuple(range(1,5))
P=tuple(combinations(I,2))
T=tuple(combinations(I,3))
a=lambda i:f'a{i}'
d=lambda i:f'd{i}'
p=lambda i,j:''.join(map(str,sorted((i,j))))
z=lambda i,j:'z'+p(i,j)
w=lambda i,j:'w'+p(i,j)
r=lambda i,j:'r'+p(i,j)
def op(o,*x):return f'({o} {" ".join(map(str,x))})'
eq=lambda a,b:op('=',a,b)
le=lambda a,b:op('<=',a,b)
ge=lambda a,b:op('>=',a,b)
lt=lambda a,b:op('<',a,b)
gt=lambda a,b:op('>',a,b)
plus=lambda *a:op('+',*a)
mul=lambda a,b:op('*',a,b)
neg=lambda a:op('-',a)
imp=lambda x,y:op('=>',x,y)
or_=lambda *x:op('or',*x)
and_=lambda *x:op('and',*x)
mini=lambda a,b:op('ite',le(a,b),a,b)
def balance(vs):
    # Each term has a distinct term no larger; hence minimal order repeats.
    return and_(*(or_(*(le(y,x) for j,y in enumerate(vs) if j!=i))
                  for i,x in enumerate(vs)))
ss=['(set-option :timeout 30000)','(set-logic QF_LRA)']
if 'arith2' in sys.argv:ss.append('(set-option :smt.arith.solver 2)')
if 'logic' in sys.argv:ss.append('(set-option :smt.random_seed 8701)')
def declare(s):ss.append(f'(declare-const {s} Real)')
def assert_(s):ss.append(f'(assert {s})')
for i in I:
    declare(d(i));declare(a(i))
for i,j in P:
    declare(z(i,j));declare(w(i,j));declare(r(i,j))
declare('tau')
assert_(eq(d(1),0))
assert_(eq(d(2),1))
assert_(le(d(2),d(3)))
assert_(le(d(3),d(4)))
assert_(gt(d(4),1))
opts=sys.argv[1:]
if 'separated' in opts:
    assert_(lt(d(2),d(3)));assert_(lt(d(3),d(4)))
if 'strictly-comparable' in opts:
    assert_(eq(d(4),1))

assert_(balance([plus(d(i),neg(a(i))) for i in I]))
for i,j in P:
    aa=plus(a(i),a(j))
    X=r(i,j)
    assert_(eq(X,plus(z(i,j),w(i,j))))
    assert_(imp(gt(aa,0),eq(mul(3,X),mul(2,aa))))
    assert_(imp(lt(aa,0),eq(X,0)))
    assert_(imp(eq(aa,0),le(X,0)))
assert_(balance(['0',*(plus(mul(2,d(i)),mul(2,d(j)),neg(r(i,j))) for i,j in P)]))
assert_(balance(['0',*(plus(d(i),d(j),r(i,j)) for i,j in P)]))
for i in I:
    assert_(balance(['tau',*(plus(d(j),neg(a(j)),r(i,j)) for j in I if j!=i)]))
if 'omitenergy' not in opts:
    for i in I:
        # U_rest = I_rest/M - m_i * alpha_i * T.
        rest=[(j,k) for j,k in P if i not in (j,k)]
        terms=[mul(2,plus(d(i),neg(a(i)),'tau'))]
        terms += [plus(mul(2,d(j)),mul(2,d(k)),neg(r(j,k))) for j,k in rest]
        terms += [mul(2,plus(d(j),d(k),r(j,k))) for j,k in rest]
        assert_(balance(terms))
    # M*T = sum of mass-weighted equality rows, expanded.
    assert_(balance(['tau',*(plus(d(i),d(j),neg(a(k)),r(i,j))
                      for i,j in P for k in (i,j))]))
if 'omitpartition' not in opts:
    for mask in range(1,15):
        S={i for i in I if mask>>(i-1)&1}
        rest=[(i,j) for i,j in P if len({i,j}&S)!=1]
        terms=[mul(2,plus(d(i),neg(a(i)),'tau')) for i in S]
        terms += [plus(mul(2,d(i)),mul(2,d(j)),neg(r(i,j))) for i,j in rest]
        terms += [mul(2,plus(d(i),d(j),r(i,j))) for i,j in rest]
        assert_(balance(terms))
for f in (z,w):
    for i,j,k in T:assert_(balance([f(i,j),f(i,k),f(j,k)]))
    # Translate body 1 to the origin for the weighted affine stress.
    assert_(balance([plus(d(i),neg(a(i)),f(1,i)) for i in I if i!=1]))
    if 'omitforce' not in opts:
        for i,j in P:
            terms=[mul(2,f(i,j)),plus(mul(2,mini(d(i),d(j))),mul(2,f(i,j)),mul(-3,r(i,j)))]
            for k in I:
                if k not in (i,j):
                    for q in (i,j):
                        terms.append(plus(mul(2,d(k)),mul(2,f(q,k)),mul(-3,r(q,k))))
            assert_(balance(terms))

for t in opts:
    if t.startswith('maxd='):assert_(le('d4',t.split('=',1)[1]))
    if t.startswith('notpole='):
        q=t.split('=',1)[1]
        assert_(ge('r'+q,0))
    if t.startswith('pole='):
        q=t.split('=',1)[1]
        assert_(lt('r'+q,0))
    if t.startswith('edges='):
        F=set(t.split('=',1)[1].split(','))
        for i,j in P:
            assert_((lt if p(i,j) in F else ge)(r(i,j),0))
        for mask in range(1,15):
            S={i for i in I if mask>>(i-1)&1}
            if all(len(set(map(int,e))&S)==1 for e in F):
                terms=['0',*(mul(2,plus(d(i),neg(a(i)),'tau')) for i in S)]
                terms += [plus(mul(2,d(i)),mul(2,d(j)),neg(r(i,j))) for i,j in P
                          if {i,j}&S and p(i,j) not in F]
                assert_(balance(terms))
    if t.startswith('require='):assert_(t.split('=',1)[1])
    if t.startswith('emit='):Path(t.split('=',1)[1]).write_text('\n'.join(ss)+'\n(check-sat)\n')

read(ctx,solver,('\n'.join(ss)).encode())
f=check(ctx,solver)
print({-1:'UNSAT',0:'UNKNOWN',1:'SAT'}[f])
if f>0: print(show(ctx,get(ctx,solver)).decode())
if not f: print(why(ctx,solver).decode())
if f<0 and proof_path:
    ast=api("Z3_solver_get_proof",Ptr,Ptr,Ptr)(ctx,solver)
    raw=api("Z3_ast_to_string",C.c_char_p,Ptr,Ptr)(ctx,ast)
    Path(proof_path).write_bytes(gzip.compress(raw,mtime=0))
