"""Check tail arithmetic and implication of the finite gates with fractions."""
from fractions import Fraction as Q

c = Q(11, 250)
R2 = Q(8192, 9)
# c < (1-1/sqrt(3))^2/4, by moving the square-root term to the right
assert Q(4, 3) - 4*c > 0
assert (Q(4, 3) - 4*c)**2 > Q(4, 3)
# e < 2.72 follows from the same positive series with geometric tail.
term = s = Q(1)
for k in range(1, 11):
    term /= k
    s += term
assert s + term / 11 / (1-Q(1,12)) < Q(272,100)
assert 8*Q(272,100)/Q(3141,1000) < 7

x = c*R2
term = s = Q(1)
for k in range(1, 101):
    term *= x/k
    s += term
bound = Q(2*48*49*100,4)/(c*c)*(1+1/c)*(1+R2+1/c)/s
assert bound < Q(545,10**8)
tail = Q(2335,10**6)
assert tail**2 > bound
q = Q(33,100)**2/2
assert q/(1-q) < Q(58,1000)
assert Q(58,1000)**2 * Q(89,10) * Q(5,6) < Q(16,100)**2
assert Q(58,1000)**2 * Q(89,10) * Q(2,3) < Q(16,100)**2
err = tail + Q(16,100)
assert Q(67,100) < (1-err)**2
assert Q(14,10) < (Q(1414,1000)-err)**2
assert Q(1414,1000)**2 < 2
assert Q(89,10)+bound < 9
print("Exact tail and three threshold implications verified")
