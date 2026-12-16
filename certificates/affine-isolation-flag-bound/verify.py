#!/usr/bin/env python3
"""Certified two-moment relaxation for the binary affine-flag upper bound."""
from fractions import Fraction as F
from math import comb
import sys

SCALE=1<<52
GAM=F(2891,4000)
AMT=F(1,25)
SWITCH=160
GRID=512

def ceil_div(n,d):
    return -((-n)//d)

def hull(pts):
    h=[]
    for pt in pts:
        while len(h)>=2:
            x,y=h[-2]; z,w=h[-1]
            if (w-y)*(pt[0]-z)>(pt[1]-w)*(z-x): break
            h.pop()
        h.append(pt)
    return h

def lower_tail(k):
    return GAM-AMT/k

def certificate():
    # Grid entries store fixed-point upper approximations. A tail entry is
    # its actual rational value, rounded upward only for later hypotheses.
    vals=[0,SCALE]
    maxb=[F(0)]*5
    min_margin=None
    counts=0
    for k in range(2,GRID):
        z=vals+[0]   # Omit N=k; move its coefficient to the LHS.
        best=0
        for e in range(k+1):
            m=k-e
            if m==0:
                best=max(best,ceil_div(z[0]*(1<<k),(1<<k)-1))
                break
            if m>=4:
                hh=hull(((m-2*j)**2,z[j]+z[m-j]) for j in range(m//2,1,-1))
                # d is the affine dimension of the non-coloop core.
                for d in range((m-1).bit_length(),m-1):
                    H=1<<(d+1)
                    num=m*H-2*m*m
                    den=H-2
                    if num<hh[0][0]*den or num>hh[-1][0]*den: continue
                    l=0; r=len(hh)-1
                    while r>l+1:
                        i=(l+r)//2
                        if hh[i][0]*den<=num: l=i
                        else: r=i
                    if l==r:
                        no=hh[l][1]; de=1
                    else:
                        x,y=hh[l]; u,v=hh[r]
                        no=(u*den-num)*y+(num-x*den)*v
                        de=(u-x)*den
                    scaled=ceil_div((1<<e)*(2*(z[0]+z[m])*de+(H-2)*no),
                                     2*((H<<e)-1)*de)
                    best=max(best,scaled)
                    counts+=1
            z=[(z[i]+z[i+1]+1)//2 for i in range(m)]
        base=lower_tail(k)
        if k<SWITCH:
            v=best
            bump=max(F(0),F(v,SCALE)-base)
            bi=next(i for i,M in enumerate((8,32,64,110,SWITCH-1)) if k<=M)
            maxb[bi]=max(maxb[bi],bump)
        else:
            margin=base-F(best,SCALE)
            if margin<0: raise RuntimeError(('insufficient rational tail',k,str(margin)))
            min_margin=margin if min_margin is None else min(min_margin,margin)
            v=ceil_div(base.numerator*SCALE,base.denominator)
        vals.append(v)
        if '--verbose' in sys.argv and k%64==0: print('checked',k,flush=True)
    # Analytic large-k certificate. The pointwise penalty is bounded by
    # 13/(1000k); require exact checks of the displayed inequalities.
    y=1-GAM
    for e in range(21):
        c=max(F(0),y*e-GAM)
        if F(GRID,GRID-20)*c/2**(e+1)>F(13,1000): raise RuntimeError(e)
    for e in range(21,80):
        c=max(F(0),y*e-GAM)
        if (1+F(e,4))*c/2**(e+1)>F(13,1000): raise RuntimeError(e)
    # For e>=21 the last rational sequence is decreasing by termwise
    # comparison of (e+4)/(e+3) and c(e+1)/c(e) against 2.
    if F(26,25)*(1+y/(21*y-GAM))>=2: raise RuntimeError("monotonicity")
    if F(GRID*GRID,2**GRID)>=F(13,1000): raise RuntimeError("independent bound")
    # Scaled Chebyshev correction for the disjoint size groups.
    bpen=sum(h*F(GRID,GRID-2*M)**2 for h,M in zip(maxb,(8,32,64,110,SWITCH-1)))
    reserve=AMT*(2*(1-F(1,GRID))**2-1)-F(13,1000)-bpen
    if reserve<=0: raise RuntimeError("analytic tail reserve")
    print('moment-hull cases:',counts,'small-state patch:',SWITCH-2)
    print('tail patch cutoff:',GRID,'finite margin at least:',float(min_margin))
    print('bump maxima:',[float(v) for v in maxb])
    print('analytic margin coefficient at least:',float(reserve))
    print('C_2 <=',2*GAM)

if __name__=="__main__":
    if "--stress-tighter-bound" in sys.argv:
        GAM=F(7,10)
    certificate()
