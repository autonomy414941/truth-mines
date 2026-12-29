"""Bounds for positive-real-part faces, m=0.3195."""
from fractions import Fraction as Q
m=Q(3195,10000)
r=Q(102692,100000) # upper chord squared/sine squared
assert (2/r-1)**2<1-m*m and 2>r
b=4-2*m-3*r*r*m*m
k=8*b-16
u=k/3
print(float(b),float(k),float(u),float((8+u)/4))
assert b>Q(3038,1000) and k>Q(8304,1000) and u>Q(2768,1000)
assert (8+u)/4>Q(2692,1000)
