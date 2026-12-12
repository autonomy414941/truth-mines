---
status: obstructed
---

# Buchsbaum–Eisenbud–Horrocks rank conjecture

Checked on 2026-12-05. **GATE HOLD.** The investigation establishes an obstruction to comparing Betti numbers after reduction modulo 2. It leaves the individual and total rank conjectures unchanged.

## Current frontier

Let `R` be Noetherian local and `M` nonzero of finite length and finite projective dimension `c`. The intersection theorem and Auslander–Buchsbaum give `dim R <= c = depth R <= dim R`. The individual conjecture asks for `beta_i >= binom(c,i)`. The total rank conjecture asks for `sum beta_i >= 2^c`. [Iyengar–Ma–Walker, §2.4](https://arxiv.org/abs/2104.10140)

- Walker proves the total bound for complete intersections with 2 invertible and for local rings of odd positive characteristic. In particular, the complete intersection case covers regular local rings of mixed characteristic with odd residue characteristic, with or without ramification. [Walker, Theorems 2 and 2.4](https://doi.org/10.4007/annals.2017.186.2.6)
- VandeBogert and Walker prove the total bound for Noetherian algebras over a field, including characteristic 2. For local rings of residue characteristic 2 their Corollary 1.10 gives the bound `2^(c-1)`. In mixed characteristic (0,2), the general `2^c` bound remains open. [VandeBogert–Walker, Theorem 5.1 and Corollary 1.10](https://arxiv.org/abs/2305.09771)
- The individual bounds remain open in general. Boix and Lima-Pereira study a separate variant involving lengths of Tor. [Boix–Lima-Pereira](https://arxiv.org/abs/2607.26118)

## What transfers modulo 2

Let `R` be unramified regular local with regular parameters `2,x_1,...,x_(c-1)`, and put `S=R/(2)`. Write `P^R_M(t)=sum_i beta_i^R(M)t^i`. If `2M=0`, the Koszul complex on these parameters tensored with `M` splits into the Koszul complex for `S` and its shift, so `P^R_M=(1+t)P^S_M`. This transfers the total rank bound, and Pascal's identity transfers any individual bounds for the corresponding `S`-module.

The same factor holds for `M=L/2^a L` of finite length when `L` is finite over `R`, multiplication by 2 on `L` is injective, and `a>=1`. A minimal resolution of `L` descends to a minimal `S`-resolution of `L/2L` because the higher Tor groups with `S` vanish. The cone of multiplication by `2^a` is a minimal `R`-resolution of `M`. Thus `P^R_M=(1+t)P^S_(M/2M)` in this case as well.

## Unbounded gap for a fixed regular local ring

Already for `R=Z_2[[x,y]]` and `M=R/(x^2,y^2,xy-2)`, the three generators are a system of parameters, hence a regular sequence. The Betti vector over `R` is `(1,3,3,1)`. Over `R/(2)`, the reduction is the quotient by `(x,y)^2`, with Betti vector `(1,3,2)`.

For an unbounded gap, fix `k=algebraic closure of F_2`, `R=W(k)[[x,y,z]]`, and `S=k[[x,y,z]]`, where `W(k)` is the ring of Witt vectors. For every integer `s>=1` set `A=S/(x^(2s+1),y^(2s+1),z^(2s+1))`. There is a homogeneous `f` of degree `4s` in `A` such that

```text
M = R/(x^(2s+1), y^(2s+1), z^(2s+1), 2 - lift(f))
sum_i beta_i^R(M) = 16
beta_3^S(M/2M) >= 2s+3.
```

To construct `f`, let `T` extract the coefficient of `x^(2s)y^(2s)z^(2s)`. The bilinear pairing `T(ab)` on `A` is perfect, pairing each basis monomial with its complementary monomial. Choose `tau` in `k` of order greater than `s(s+1)`. Let `D=binom(s+2,2)` and define `lambda` on degree `2s` as the sum of evaluations at
`(tau^i,tau^((s+1)i),1)` for `0<=i<D`. Extend it by zero in the other degrees. All monomials of degree `2s` survive in `A`, so the evaluations on this homogeneous part are well-defined. Define `f` by `T(fa)=lambda(a)`. It has degree `4s`.

On `A_s` the pairing `lambda(ab)` has matrix `E^T E`, where the column of the evaluation matrix `E` for `x^a y^b z^(s-a-b)` has entries `(tau^(a+(s+1)b))^i`. The exponents `a+(s+1)b` are distinct and in `[0,s(s+1)]`. Hence `E` is a nonsingular Vandermonde matrix and `det(E^T E)=det(E)^2` is nonzero in characteristic 2.

Write `J=Ann_A(f)`. Nonsingularity gives `J_s=0`. If a nonzero homogeneous element of `J` had degree `j<s`, multiplication by `x^(s-j)` would give a nonzero element of `J_s`, since no monomials are truncated through degree `s`. Consequently every element of `J_(s+1)` survives in `J/(x,y,z)J`. Multiplication by `f` sends `A_(s+1)` to `A_(5s+1)`, and complementary monomials identify the dimension of the latter with `dim A_(s-1)`. Therefore
`dim_k J/(x,y,z)J >= binom(s+3,2)-binom(s+1,2)=2s+3`.

The perfect pairing identifies `J=(fA)^perp` with the `k`-dual of `A/(f)` as an `A`-module. The dual of `J/(x,y,z)J` is therefore the socle of `A/(f)`. This socle computes the third Betti number over `S` by the Koszul complex.

The first three generators of the defining ideal form a regular sequence. In its quotient, 2 is a nonzerodivisor and any positive-degree homogeneous lift of `f` is nilpotent. Multiplying `2-lift(f)` by the finite geometric sum for a sufficiently high power gives a power of 2, proving that `2-lift(f)` is also a nonzerodivisor. Thus `M` has finite length and a minimal Koszul resolution with Betti vector `(1,4,6,4,1)`. Its reduction is `A/(f)`.

For a finite check, take the field of order 256 with modulus `u^8+u^4+u^3+u+1` and generator `tau=u+1`. Counting monomials and reducing the multiplication matrices of `f` over this field gives quotient dimensions `dim (A/(f))_(5s-1) = 5, 7, 9, 11, 13, 15` and `dim (A/(f))_(5s) = 0` for `s=1,...,6`. Since the next degree vanishes, the whole degree `5s-1` slice lies in the socle. Replacing the evaluation points by copies of the first point breaks the check at `s=2`, where the dimensions become 10 and 6.

## Consequence for this route

There is no absolute constant bounding the total Betti number of `M/2M` over `S` by that of `M` over `R`, even for complete intersection modules over this one ring of dimension four. These modules attain equality in both rank conjectures over `R`. Derived reduction of a free resolution preserves its free ranks and has homology `M/2M` in degree 0 and `M[2]` in degree 1. The two homology modules have equal length, by the kernel and cokernel sequence for multiplication by 2. Using just the Betti numbers of the degree-zero homology and a fixed comparison factor cannot recover the original ranks.

## Which characteristic-two complexes lift?

In characteristic two, the Koszul cone on symplectic contraction in `2r` variables has homology `k` in degrees zero and one. Its minimal total rank is the sum of the kernel and cokernel dimensions of the contraction on the exterior algebra. The contraction squares to zero, so this sum equals the dimension of the exterior algebra plus the dimension of the contraction homology. Gow computes the latter as `2^r`. This gives `2^(2r) + 2^r`. Tensoring with the Koszul complex on one additional variable doubles the rank. [Iyengar–Walker, proof of Theorem 4.1, equation (4.3)](https://arxiv.org/pdf/1706.02156#page=8) · [Gow, *Contraction of Exterior Powers in Characteristic 2 and the Spin Module*](https://doi.org/10.1023/A:1004961421891)

These ranks bound what one can infer from the specified homology profile alone. Already for two variables the minimal ranks are `(1,2,2,1)`. If such a complex came from reducing a minimal resolution of a nonzero finite-length module over a three-dimensional regular local ring, the first rank would make the module cyclic, say `R/I`. Finite length forces `I` to have height three. The second rank would give two generators for `I`, contradicting Krull's height theorem. This example leaves open how much stronger a rank bound one can prove using liftability. [VandeBogert–Walker, Corollary 1.10](https://arxiv.org/pdf/2305.09771#page=5)
