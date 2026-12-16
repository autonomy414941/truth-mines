"""Exact QF_LRA necessary-order screen for an arbitrarily unbalanced partial four-side.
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

I=tuple(range(0,4))
P=tuple(combinations(I,2))
T=tuple(combinations(I,3))
p=lambda i,j:''.join(map(str,sorted((i,j))))
y=lambda i,j:'y'+p(i,j)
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
    return and_(*(or_(*(le(y,x) for j,y in enumerate(vs) if j!=i))
                  for i,x in enumerate(vs)))
ss=['(set-option :timeout 30000)','(set-logic QF_LRA)']
if 'arith2' in sys.argv:ss.append('(set-option :smt.arith.solver 2)')
if 'logic' in sys.argv:ss.append('(set-option :smt.random_seed 8701)')
def declare(s):ss.append(f'(declare-const {s} Real)')
def assert_(s):ss.append(f'(assert {s})')

reg=sys.argv[1] if len(sys.argv)>1 else 'onefixed'
if reg not in ('onefixed','onelight','twolarge','twosmall'):
    raise SystemExit('choose onefixed, onelight, twolarge, twosmall')
opts=sys.argv[2:]
for i,j in P:declare(y(i,j))
if reg.startswith('one'):
    declare('dC');assert_(gt('dC',0))
    dk='dK' if reg=='onelight' else '0'
    if reg=='onelight':
        declare('dK');assert_(gt('dK',0))
    d=[dk,'0','1','dC']
    zz=[None,'0','(- 1)','(* 2 dC)']
    z=dict(zip(P, ['0','(- 1)','(* 2 dC)','(- 1)','0','(- 1)']))
    its=[y(1,2),plus(mul(3,'dC'),y(2,3))]
else:
    declare('dK');assert_(gt('dK',0))
    d=['dK','0','0','1']
    if reg=='twolarge':
        zz=[None,'0','0','(- 1)']
        z=dict(zip(P,['0','0','(- 1)','0','(- 1)','(- 1)']))
        its=[y(1,3),y(2,3)]
        # x_H m_H and x_Q m_Q have positive leading coefficients.
        assert_(op('not',and_(eq(y(1,3),y(2,3)),lt(y(1,3),0),gt(y(1,2),y(1,3)))))
    else:
        zz=[None,'0','0','2']
        z=dict(zip(P,['0','0','2','0','0','0']))
        its=[y(1,2),plus(3,y(2,3))]
def Z(i,j):return z[tuple(sorted((i,j)))]
for i,j,k in T:assert_(balance([y(i,j),y(i,k),y(j,k)]))

assert_(balance(['0',*(mul(2,x) for x in its)]))
assert_(balance(['0',*(plus(mul(2,d[i]),mul(2,d[j]),neg(Z(i,j)),neg(y(i,j))) for i,j in P)]))
for i in I:
    terms=[plus(mul(2,d[j]),neg(Z(i,j)),mul(-3,y(i,j))) for j in I if j!=i]
    if i:terms.append(mul(2,zz[i]))
    assert_(balance(terms))
for i,j in combinations((1,2,3),2):
    terms=[mul(2,y(i,j)),plus(mul(2,mini(d[i],d[j])),mul(-3,Z(i,j)),neg(y(i,j)))]
    terms += [plus(mul(2,d[k]),mul(-3,Z(q,k)),neg(y(q,k)))
              for k in I if k not in (i,j) for q in (i,j)]
    assert_(balance(terms))

if 'testsafe' in opts:
    h,b,c=y(0,1),y(0,2),y(0,3)
    u,v,w=y(1,2),y(1,3),y(2,3)
    if reg=='onefixed':
        # Only HK has limiting potential and its term alone
        # balances the heavy H position in the x row.
        safe=and_(eq(h,0),lt(b,3),lt(c,0),lt(u,1),
                  lt(mul(3,v),mul(2,'dC')),lt(w,plus(3,mul(2,'dC'))))
    elif reg=='twolarge':
        safe=and_(eq(u,0),or_(
          and_(gt(v,0),eq(w,0),lt(mul(3,b),mul(2,'dK'))),
          and_(gt(w,0),eq(v,0),lt(mul(3,h),mul(2,'dK')))))
    elif reg=='twosmall':
        safe=and_(eq(u,0),gt(w,-3),or_(
          and_(lt(mul(3,h),mul(2,'dK')),lt(mul(3,v),2)),
          and_(lt(mul(3,b),mul(2,'dK')),lt(mul(3,w),2))))
    else:safe='false'
    assert_(op('not',safe))
for t in opts:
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
