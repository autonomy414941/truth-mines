from fractions import Fraction as F
def check(q):
    if not q:
        raise RuntimeError("test-chart inequality failed")
def above(s,u):
    # s^(-2/3) > u for positive s and u
    return s*s*u**3 < 1
def below(s,u):
    return s*s*u**3 > 1
x0,x1=F(4,5),F(17,20)
s1=lambda x:2-2*x
s2=lambda x:2+2*x
check(below(s1(x0),F(19,10)) and above(s2(x0),F(2,5)))
check(F(19,10)-F(2,5) < 2*x0)
check(above(s1(x1),F(11,5)) and below(s2(x1),F(9,20)))
check(F(11,5)-F(9,20) > 2*x1)
check(above(s2(x1),F(2,5)) and F(2,5)>(x1-F(1,2))**2)
check(above(F(2),F(1,4)))
print("nine-position boundary witness verified by rational comparisons")
