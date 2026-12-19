"""Numerical check of V + 2E - 3C = tr(Z A Z^* B) + 4 tr(Z Z^* S B S) + (2/3) tr W^3,
Z = [A,B], S = A^{1/2}, W = [S,[S,B]].
"""
import numpy as np
rng=np.random.default_rng(3)
for d in [2,3,5]:
    X=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)); A=X@X.conj().T
    Y_=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)); B=Y_@Y_.conj().T
    w,U=np.linalg.eigh(A); S=(U*np.sqrt(w))@U.conj().T
    tr=lambda *M: np.trace(np.linalg.multi_dot(M)) if len(M)>1 else np.trace(M[0])
    V=tr(A@A@A,B@B@B).real; E=tr(A@A,B,A,B@B).real; C=tr(A,B,A,B,A,B).real
    Z=A@B-B@A; Y=S@B-B@S; W=S@Y-Y@S
    rhs=tr(Z,A,Z.conj().T,B)+4*tr(Z,Z.conj().T,S,B,S)+(2/3)*tr(W,W,W)
    print(d, V+2*E-3*C, rhs)
