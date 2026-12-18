# pycryptosat-like adapter over CaDiCaL (pysat) with XOR constraints encoded as Tseitin chains
from pysat.solvers import Solver as PS
class CNFXorSolver:
    def __init__(self, newvar, name='cadical195'):
        self.s=PS(name=name); self.newvar=newvar; self.maxv=0
    def add_clause(self, cl):
        self.s.add_clause(cl); self.maxv=max(self.maxv,max(abs(l) for l in cl))
    def add_xor_clause(self, lits, rhs):
        lits=list(lits)
        if not lits:
            if rhs: self.add_clause([1]); self.add_clause([-1])
            return
        acc=lits[0]
        for x in lits[1:]:
            t=self.newvar()
            # t <-> acc xor x
            self.add_clause([-t,acc,x]); self.add_clause([-t,-acc,-x])
            self.add_clause([t,-acc,x]); self.add_clause([t,acc,-x])
            acc=t
        self.add_clause([acc] if rhs else [-acc])
    def solve(self, assumptions=()):
        ok=self.s.solve(assumptions=list(assumptions))
        if not ok: return False, None
        m=self.s.get_model(); sol=[None]*(len(m)+1)
        for l in m: sol[abs(l)]=(l>0)
        return True, sol
