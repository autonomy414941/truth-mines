#!/usr/bin/env python3
"""Verify exact joins of the certified central rectangles (not leaf replays)."""
from fractions import Fraction as Q

# Fraction(float) means the actual binary64 endpoint used by the
# replay. When an earlier verifier rounds outward the stored rectangle
# is a subset of the domain that the verifier tests.
panels = [
    ("middle height", -2, 2, 1.6, 6),
    ("central join east", 0, 2, .25, 1.6),
    ("central join west", -2, 0, .25, 1.6),
    ("positive low", .25, 2, 0, .25),
    ("origin square", -.25, .25, 0, .25),
    ("negative outer low", -2, -.5, 0, .25),
    ("negative join 1", -.5, -.4375, 0, .25),
    ("negative join 2", -.4375, -.40625, .008, .25),
    ("negative join 3", -.40625, -.25, 0, .25),
    ("negative join 4", -.4375, -.432, 0, .008),
    ("negative join 5", -.42, -.414224, 0, .008),
    ("negative join 6", -.414203, -.40625, 0, .008),
    ("negative join 7", -.414224, -.414203, .00001, .008),
    ("exact negative corner", -.414224, -.414203, 0, .00001),
    ("reciprocal high", -.432, -.42, .0001, .008),
    ("reciprocal left strip", -.432, -.430, 0, .0001),
    ("reciprocal right strip", -.423, -.420, 0, .0001),
    ("reciprocal seam left", -.43, -.42858843, 0, .0001),
    ("reciprocal seam right", -.42855443, -.423, 0, .0001),
    ("reciprocal seam above", -.42858843, -.42855443, .000017, .0001),
    ("exact reciprocal Cauchy disc inset", -.42858843, -.42855443, 0, .000017),
]
rects=[(name,*map(Q,ab)) for name,*ab in panels]
assert all(-2<=a<b<=2 and 0<=c<d<=6 for _,a,b,c,d in rects)
xs=sorted({a for _,a,b,c,d in rects}|{b for _,a,b,c,d in rects})
ys=sorted({c for _,a,b,c,d in rects}|{d for _,a,b,c,d in rects})
assert (xs[0],xs[-1],ys[0],ys[-1])==(-2,2,0,6)
n=0
for a,b in zip(xs,xs[1:]):
    for c,d in zip(ys,ys[1:]):
        assert any(l<=a<=b<=r and y<=c<=d<=z for _,l,r,y,z in rects),(a,b,c,d)
        n+=1
print("Exact central rectangle joins:",len(rects),"panels,",n,"elementary cells")
