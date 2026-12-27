"""Independent tests for the rotating quaternion and phase in critical-line.md."""
from cmath import exp
from math import ceil, log, pi, sin, cos
import random
import numpy as np

rng = random.Random(0x4b26)
z = 1j
I = np.eye(2)
i = np.diag([z, -z])
j = np.array([[0,1],[-1,0]])
p = (I-z*i)/2
q = I-p
def quat():
    u = np.array([rng.gauss(0,1) for _ in range(4)])
    a,b,c,d = u/np.linalg.norm(u)
    return a*I+b*i+c*j+d*i@j
def rev(a):
    return a.conj().T
def pair(a,b):
    return np.trace(rev(a) @ b).real/2
def rot(v,t):
    return cos(v*t)*I + sin(v*t)*i
def dot(x,y):
    return np.sum(np.conj(x)*y)/2
def close(a,b):
    global worst
    err = np.max(np.abs(a-b))
    assert err < 2e-10, (err,a,b)
    worst = max(worst,err)

def check_joint(n):
    for _ in range(n):
        v = rng.uniform(.01,50)
        h = 2*pi/v
        x,ell = rng.uniform(-60,60),rng.uniform(-60,60)
        u,g = quat(),quat()
        # Exact Haar first moment for a conjugation average by the 4 quaternion units.
        C = sum(rev(w) @ g @ w for w in (I,i,j,i@j))/4
        close(pair(rot(v,x)@C,rot(v,x+ell)),pair(g,I)*cos(v*ell))
        # Quaternion linear coefficients: multiplying by a general translate and reversing.
        close(exp(-z*v*x)*rot(v,x),p+exp(-2*z*v*x)*q)
        close(rot(v,x+ell),rot(v,x)@rot(v,ell))
        # Integral over a period, sampled on a grid exact on frequencies 0,1,2.
        m = sum(exp(-z*v*(x+h*k/7))*rot(v,x+h*k/7)@u for k in range(7))/7
        close(m,p@u)
        a,b = quat(), quat()
        c,d = quat(), quat()
        X,Y = (a-z*b)/2,(c-z*d)/2
        close(np.mean([exp(-z*v*t)*(cos(v*t)*a+sin(v*t)*b)
                       for t in [x+h*k/7 for k in range(7)]],axis=0),X)
        # Remove a layer with incoming moment Y against a reversed outgoing wave X.
        acc = 0*X
        for k in range(7):
            t = x+h*k/7
            acc += (exp(-z*v*t)*rev(X)) @ (cos(v*t)*c+sin(v*t)*d)/7
        close(acc,rev(X)@Y)
        close(rev(p),p)
        close(p@p,p)
        close(dot(p,p),.5)
    print('Haar, lag, projector and ordered layer examples', n)

def phase(n):
    # m cycles in 2*log(A/N), no large allocations.
    bad, residual = 0,0
    for _ in range(n):
        v,A = rng.uniform(1,8),rng.uniform(.2,20)
        m = ceil(20*v/pi)
        N = ceil(A*np.exp(m*pi/v))
        phase = exp(-z*v*2*log(A/N))
        residual = max(residual,abs(phase-1))
        assert abs(phase-1) <= 2*v/(N-1)+1e-11
        # Adding one quarter of a cycle to the logarithm cannot be ignored.
        M = ceil(A*np.exp((m+.25)*pi/v))
        bad += abs(1-exp(-z*v*2*log(A/M)))>1
    assert bad==n
    print('phase subsequences and quarter-offset controls', n, residual)

def combs():
    # K(k) = 2*b*cos(v*k) for k != 0. Limiting normalized lag weight b at each of ±v.
    # v=pi would merge the two frequencies on this lattice, so exclude it.
    for b in [.5,.71,1.,2.,2.7,6.5]:
        for v in [0.44,0.79,1.5,2.7]:
            N=8192
            ell=np.arange(1,N)
            c=-2*b*np.cos(v*ell)
            D=-2*np.dot(c*np.cos(v*ell),N-ell)/N**2
            assert abs(D-b)<=2*b/N+2*b/(N*sin(v))**2
            # Opposite phases with no rotation cost twice as much if each atom is counted fully.
            assert abs(D-2*b)>.99*b
            if b%1:
                coeff=1
                for k in range(int(b)+2):
                    coeff*=b-k
                assert coeff<0
    print('comb tests', 24)
if __name__=='__main__':
    worst=0.
    check_joint(2000)
    phase(2000)
    combs()
    print('maximum algebra error',worst)
