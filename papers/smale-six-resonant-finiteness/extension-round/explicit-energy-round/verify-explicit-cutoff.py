from fractions import Fraction as Q
e = Q(1,2**17); delta = Q(5,64); eps=Q(1,2048)
assert 3*delta<Q(1,4)
assert 8*4**2*Q(3,2)<6**3
assert e**2<eps**3
assert 32*(12*e+3*e/delta**2)<Q(1,6)
assert Q(3,2)**2<2**3
assert (Q(1,4))**2<Q(2,5)**3
assert max(144*4*e,8*e,3*eps,2*e+eps,eps)<Q(1,100)
assert max(Q(2,5)+432*e,Q(1,64)+432*e,Q(1,4)+8*e,2*eps+Q(1,4),Q(1,4)+e+eps,(1+e)*Q(2,5)+eps,Q(2,5))<Q(41,100)
assert 2*Q(41,100)+Q(1,100)<1
assert Q(9,4)+3*e<3<Q(3,2)**3
print('All explicit energy inequalities passed; eta =',e)
