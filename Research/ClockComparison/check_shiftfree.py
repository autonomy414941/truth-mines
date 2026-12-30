"""Compensation in the angular boundary form of shiftfree.tex."""
import sympy as s
from check_rayenergy import rat, sym


def check(n):
    eta = s.diag(-1, 1, 1, 1)
    J = s.Matrix([[0, -1], [1, 0]])
    for trial in range(n):
        H, K = sym(2), sym(2)
        xi = s.Matrix([rat(), rat()])
        h = (1+rat()**2)*2**((trial % 31)-16) if trial%31 >= 16 else (
            (1+rat()**2)/2**(16-(trial%31)))
        w = s.Matrix([rat(), rat()])*2**(trial%20)
        Q2 = 1+w.dot(w)
        k = Q2/(2*h)
        N = h*s.Matrix([1, 0, 0, 1])
        L = s.Matrix([k, *(w/h), k-1/h])
        e = s.Matrix.vstack(w.T, s.eye(2), w.T)
        D = L/k-N/h
        assert D[0] == 0 and D.dot(D) == 4/Q2
        Y = e*J*w
        assert Y[0] == 0 and Y.dot(Y) == Q2-1
        dlog, err1, err2, om = (s.zeros(2, 1) for _ in range(4))
        for i in range(2):
            A = s.Matrix(4, 4, lambda j, a: rat())
            M = eta*(A-A.T)
            dN = e*K[i, :].T+xi[i]*N+M*N
            dL = e*H[i, :].T-xi[i]*L+M*L
            dw = (N*H[i, :]+L*K[i, :]+M*e)[0, :]
            dlog[i] = dL[0]/k-dN[0]/h
            err1[i] = (M*D)[0]
            err2[i] = 2*(M*Y)[0]/Q2
            om[i] = (dw*J*w)[0]/Q2
        assert dlog == H*w/k-K*w/h-2*xi+err1
        assert 2*om == H*J*w/k+K*J*w/h+err2
        assert 2*om+J*dlog-H.trace()*J*w/k == (
            (K*J-J*K)*w/h-2*J*xi+err2+J*err1)
    print(n, "rational tilts and rotations, exact signed logarithmic identity passed")


if __name__ == "__main__":
    check(96)
