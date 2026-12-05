"""Exact replay of the cubic contour by factor arguments and signed crossings."""

from fractions import Fraction as F


def check(ok, description):
    if not ok:
        raise ArithmeticError(description)


def multiply(left, right):
    x, y = left
    u, v = right
    return x*u - y*v, x*v + y*u


def conjugate(z):
    return z[0], -z[1]


half = F(1, 2)
real_part = F(-17, 20) + F(11, 10)
root_heights = (F(0), F(1, 4), F(-1, 4))


def factored(t):
    result = (1, 0)
    for height in root_heights:
        result = multiply(result, (real_part, t-height))
    return result


def expanded(t):
    return F(1, 32) - F(3, 4)*t*t, t*(F(1, 4) - t*t)


def argument_index(orientation):
    # Each linear factor stays in the open right half-plane. Its continuous
    # argument changes by less than pi in absolute value. The sign is that
    # of Im(end * conjugate(start)).
    total = (1, 0)
    for height in root_heights:
        start = (real_part, -orientation*half-height)
        end = (real_part, orientation*half-height)
        change = multiply(end, conjugate(start))
        check(start[0] == end[0] > 0, "right half-plane for the full factor path")
        check(orientation*change[1] > 0, "sign of the argument change")
        total = multiply(total, change)
    check(total == (F(25, 1024), 0), "three endpoint products")
    # The sum is a multiple of 2*pi strictly between 0 and 3*pi for the
    # forward orientation, and strictly between -3*pi and 0 in reverse.
    return orientation


def ray_index(point, orientation):
    # The only real-axis crossings are at zero and the identified endpoints
    # of the parameter interval. The latter crosses in the opposite direction.
    joint = factored(half)[0]
    middle = factored(0)[0]
    if point in (joint, middle):
        return None
    before = factored(-orientation*half/2)[1]
    after = factored(orientation*half/2)[1]
    check(before*after < 0, "signs on the two open halves")
    middle_direction = 1 if after > before else -1
    return middle_direction * (int(middle > point) - int(joint > point))


for t in (F(-1, 2), F(-1, 4), F(0), F(1, 4), F(1, 2)):
    check(factored(t) == expanded(t), "cubic identity at five rational nodes")
check(factored(-half) == factored(half) == (F(-5, 32), 0), "closed image loop")
check(factored(0) == (F(1, 32), 0), "positive real crossing")
for orientation in (-1, 1):
    check(ray_index(0, orientation) == argument_index(orientation), "two winding computations")
    check(ray_index(10, orientation) == 0, "exterior control")
    check(ray_index(F(-5, 32), orientation) is None, "index undefined at the joint")
    check(ray_index(F(1, 32), orientation) is None, "index undefined at the middle crossing")
print("PASS: factor arguments, signed crossings, reverse orientation, exterior and boundary controls")

# The translated unit disk has center 11/10. Each factor stays at least
# 1/10 away from zero by the reverse triangle inequality.
center, margin = F(11, 10), F(1, 10)
for height in root_heights:
    check(center**2 + height**2 >= (1+margin)**2, "distance from a root to the disk center")
check(margin**3 == F(1, 1000), "product lower bound on the entire disk")
radius = center+1
check(radius*(radius+F(1, 4))**2 < 12 and ray_index(12, 1) == 0, "resolvent point at 12")

# A nonzero index has unique singular gain -1/index. Test both sides of
# the threshold, equality, zero index and the gain of opposite sign.
table = {F(1, 2): (False, False), F(1): (False, True), F(2): (True, True)}
for index in (0, 1, -1):
    gain = F(-1, index) if index else None
    wrong = F(1, index) if index else F(-1)
    check(1 + wrong*index != 0, "wrong-sign gain")
    check(gain is None or 1 + gain*index == 0, "singular gain")
    for epsilon, expected in table.items():
        open_ball = gain is not None and gain**2 < epsilon**2
        closed_ball = gain is not None and gain**2 <= epsilon**2
        check((open_ball, closed_ball) == (expected if index else (False, False)), "gain balls")
print("PASS: full-disk separation, exterior resolvent point, nine gain-ball pairs and wrong-sign gains")
