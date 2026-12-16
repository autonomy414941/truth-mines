#!/usr/bin/env python3
"""Exact signed stationary test for the mixed-phase double cancellation."""
import sympy as sp
z = sp.symbols("z")
omega = (-1 + sp.sqrt(3)*sp.I)/2
w = (sp.Integer(1), omega, z)
edges = [(0, 1), (0, 2), (1, 2)]
nums = [(w[i]+w[j])**2 for i,j in edges]
dens = [w[i]*w[j]*(w[i]-w[j])**4 for i,j in edges]
X = [nums[i]*sp.prod(dens[j] for j in range(3) if i != j) for i in range(3)]
a,b,c = X
F = sp.Poly(a*a+b*b+c*c-2*(a*b+a*c+b*c), z, extension=omega)
# At a nonzero unit z, conjugate F evaluated at z is represented by
# conjugating the coefficients and reversing them, up to a power of z.
reflected = sp.Poly.from_list([sp.conjugate(coef) for coef in reversed(F.all_coeffs())],
                              z, extension=omega)
G = F.gcd(reflected)
assert F.degree() == 20
assert G == sp.Poly(z-omega**2,z,extension=omega)
print("unit-circle gcd: z - omega^2")
