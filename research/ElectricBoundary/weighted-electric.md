# A scalar curvature identity with electric drift and a weighted maximal lapse

w-8c2f. This replaces the unsuccessful scalar curvature test (12) of
linear-dilaton-current.md. It does not require any primitive for the
transformation periods. The local identities are unconditional. A
global weighted maximal section with the required ends is not assumed
to exist as a theorem here. There is also a distinct boundary problem
for rotating components with positive mean surface gravity.

## 1. The two squares

Use exactly (1)–(5) of linear-dilaton-current.md, including the sign
K=−∇ν of the second form. Write m=√(2R)=exp(−ℓ), g₀=1+z², so m in
this note is a positive function, not a Komar mass or a metric. Recall

    T=nν+B,    k=tr K,    A=G(T,·),    P=dA/2,    G=g/u−(u+1)α²,
    C+iD=(1+iz)(E+iU)/u,     E=P(ν,·),    U=(*_G P)(ν,·),     V=D+z C.

On any local G-spacelike hypersurface with n>0 set

    h̄=h/m²,      P₀=C−z V/g₀,        l=grad_h ℓ,       ℓ̇=νℓ=B·P₀,
    L=K+B⊗P₀+P₀⊗B−ℓ̇ h,             tr_h L=k−ℓ̇,
    e=m C−(m z V/2+B×V)/g₀ = (m C−2z U/m−B×V)/g₀.                       (1)

The last line is a **one-form** under identification by h. On the
left side of (2) raise it with h̄, not h. The identity is

    m⁻² (Scal(h̄)/2−|e|²_h̄−2 div_h̄ e)
       = (|L|²_h−(tr_h L)²)/2
         + (m²+8mn−8n²+4)|V|²_h/(4g₀²).                               (2)

In particular the sign of the divergence is specified. This is the
one-sided scalar curvature inequality used with a fixed electric sign.
It is not the charged dominant energy inequality with an absolute value
on the charge density. The field e need not be divergence free.

Here is a direct check. Use y=l+n C=(nz V+B×V)/g₀, w=η on the
hypersurface, p=(m−2n)z/g₀, and J=2y+pV, so e=m C−J/2. The conformal
scalar and divergence laws, Hamiltonian constraint, div C=0 and
div V=2l·V+4w·C show that the left side of (2) is exactly

    (|K|²−k²)/2 + ℓ̇²+|w|²+η̇² + R(|D|²−|C|²) + 2∇n·C
       + p(2l·V+4w·C) + ∇p·V + (l+m C)·J − |J|²/4.                       (3)

In particular the change of the electric square contributes m C·J.
Dropping this linear term gives a false test even close to Kerr. Use

    ∇p=−m z l/g₀−2z(E+KB)/g₀+2(m−2n)(1−z²)(w+zl)/g₀²,
    w=B×C+(nV−zB×V)/g₀,      η̇=−B·V/g₀,
    E=(R/2)((1−z²)C+z V),    ∇n=E+KB.

In (3) the additional K-linear terms after taking out (|K|²−k²)/2
are 2P₀·KB. The remaining terms reduce to
|B|²|P₀|²+(m²+8mn−8n²+4)|V|²/(4g₀²), using
|B|²=n²+1−m²g₀/4. These are exactly the terms in (2). This expansion
can also be checked as a polynomial with arbitrary K, C, V, B=(b,0,0)
and relation b²=n²+1−m²g₀/4. An independent symbolic check gave
zero residual. The Schwarzschild counterexample at the end of the
earlier note now gives precisely −(B·C)²/3 on the right when k=0,
and zero when the trace is changed to k=B·C with trace-free part fixed.

## 2. The correct maximal condition also gives the lapse bound

Use the weighted area density exp(ℓ) dvol_h. Its zero first variation
equation, equivalently maximality in exp(2ℓ/3)G, is

    k=ℓ̇.                                                                   (4)

On such a graph N=n/m satisfies the exact equation

    Δ_h N−l·∇N = N ( |K|² + ℓ̇² + 2|η|²_h + 2R|D|² ).                        (5)

Indeed vary (4) along the Killing field. Its tangential contribution
vanishes since k−ℓ̇=0. The normal variation by nν gives

    Δ_h n+l·∇n = (|K|²+Ric_G(ν,ν)−Hess_G ℓ(ν,ν)) n.

Here Hess_G ℓ(ν,ν)=Δ_h ℓ+kℓ̇−□_G ℓ. Substitute N=n exp(ℓ) and use
Ric_G(ν,ν)=R(|C|²+|D|²)+2(ℓ̇²+η̇²) and (5) of the earlier note.
The bad C and normal η terms cancel. This proves (5) without a
timelike convergence assumption on the conformally rescaled metric.

For a graph with N positive inside and limsup N≤1/2 on all its ends
and boundaries, with compact complement to the ends, the maximum
principle yields N≤1/2. This is the natural normalization since N→1/2
on the ordinary stationary rest end of G, and N→0 at a bifurcation
cut or an asymptotically cylindrical horizon on the usual slices. For
the end assertion take a rest slice with asymptotic shift o(m) in h.
Then n²=|B|²+u−1, m²=4u/g₀, u→∞, z→0. In this range
m²+8mn−8n²+4≥m²+4. Thus (2) is nonnegative everywhere and equality
forces L=0 and V=0. No smallness of the rotation was used.

For mass-one Kerr use the explicit section in (6) of the earlier note.
It has L=0, V=0, k=ℓ̇=0 and N=√Δ/(2R). The rescaled data are
h̄=dσ²+dΩ² and e=dσ where dσ=dR/√Δ. Both the divergence and the
curvature defect vanish.

Two checks on possible applications are important. If h̃=exp(2a) h̄
and ẽ=e−da then

    exp(2a)(Scal(h̃)/2−|ẽ|²_h̃−2 div_h̃ ẽ)
       = Scal(h̄)/2−|e|²_h̄−2 div_h̄ e.                                     (6)

This follows by the conformal transformation laws in three dimensions.
In contrast, reversing the m terms in e while keeping h̄ gives the
coefficient m²−8mn−8n²+4 on the right of (2). That coefficient is
negative for large m at N near 1/2. One cannot simply assign the two
electric signs to two copies of the same exterior in a gluing proof.

## 3. The horizon scalar in the boundary problem

The following definition makes sense on a cut, independently of any
choice of hypersurface. Use an oriented cut, with orientation agreeing
with the sphere at infinity. Define the scalar e_H by

    e_H dA = (m ℂ−2z P/m)/g₀ on the cut,       ℂ=−*F−d(ψ A)/2,             (7)

where F is the original vacuum Killing form. The area forms of G and
g agree on the cut. At a bifurcation cut with T tangent, in a limiting
graph with outward spatial unit normal s, the normal component of the
first two terms of e in (1) is (7). For the last term, if V has no
component in the cut then e(s)=e_H. This holds for the usual invariant
bifurcation data where E,U are normal. Equivalently one may use
l+n C=(nz V+B×V)/g₀ to see that in general
e(s)+l(s)=e_H at such a cut if n=0. Consequently
H_h̄/2+e(s_h̄)=m(H_h/2+e_H) with H the trace of the outward second
form computed by divergence. For a totally geodesic bifurcation
cut H_h=0. These combinations also transform simply under (6).

On a rotating cut with the constant-gravity normalization of
spectral-gauge-and-area.md, use Y=Ω∂φ, period 2π for φ, Ω>0.
Take the area variable t with i_Y dA=−dt. Thus dA=dt dφ/Ω
on the regular part. Write x=|Y|²_γ=−f, y=ψ, a=1+x, d=a²+y²,
where γ is the original section metric. On this sphere

    u=1/a,    z=y/a,    m=2√(a/d),
    e_H = dv/dt,       v=y/√(a d)=mz/2.                                     (8)

Indeed i_Y ℂ=−dz/2 and i_Y P=du/2 on the cut. This follows by
contraction with T and the vanishing generator contractions, or
directly from (2) of the earlier note and the pullback of A. Therefore
e_H dt=m dz/(2g₀)+z du/(m g₀)=d(mz/2). No absolute value can be
inserted inside the derivative. For Kerr the function v is linear in
t, with derivative 1/m up to the orientation convention, and
∫ e_H² dA=4π.

Here are two cases of the estimate

    ∫ e_H² dA ≤ 4π.                                                         (9)

* Nonrotating cuts, including positive κ. Then x=0, y=β constant,
  A pulls back to zero, ℂ=−*F=κ dA on the cut. Thus
  e_H=2κ/(1+β²)^(3/2). Use the area test of horizon-spectral-shift.md
  with the constant probe and the limiting profiles of
  stationary-penrose.md, as justified in spectral-gauge-and-area.md.
  This gives (4+8β²/3)κ² Area≤4π, which suffices. This case uses
  those global comparison results.
* Rotating cuts with zero mean surface gravity, which uses only the
  ordinary vacuum stability inequality after the change of cut.
  For completeness, write ∇_A V_H=ω(A)V_H on the nonexpanding
  horizon with V_H=T−Y. Then ∇_{V_H}T=∇_T V_H=(κ+ω(Y))V_H.
  The normal electric component of F is κ+ω(Y). Contract −*F with
  Y on the cut to obtain κ+ω(Y)=y'/2, primes denoting t derivatives.
  The sign convention here uses i_Y dA=−dt. At κ=0 only the square
  matters. The vacuum stability inequality for any rotation invariant
  test function F₀ is

      ∫ (|∇F₀|²+K_γ F₀²) dA ≥ ∫ F₀² y'²/(4x) dA.

  In fact dividing the stability equation by its positive invariant
  principal eigenfunction and completing the gradient square retains
  the orbit component of ω. The formula also follows directly from
  the cut identities in spectral-gauge-and-area.md, where j=−2ω.
  Nonnegative principal eigenvalue follows from first arrival and
  focusing. Alternatively when κ=0 the mixed trace vanishes by the
  normalized cut identities and periodicity, and the adjoint
  annihilates the constant.

  In a meridian gauge γ=dt²/x+(x/Ω²)dφ², hence K_γ=−x''/2.
  The endpoint derivatives are 2Ω and −2Ω by regularity. Set
  F₀=a^(−1/2), equal to one at the two poles, and integrate by parts.
  This gives

      4π ≥ ∫ [F₀² y'²/(4x) − x(F₀')² − x' F₀ F₀'] dA.

  The integrand dominates (v')² pointwise. Indeed the matrix of the
  difference in (x',y') is

      diag((x+2)/(4a³), 1/(4ax)) − dv⊗dv

  in (x,y) coordinates. Its determinant is exactly

      (x²+y²−1)² (x²+3x+y²+2)/(16 x a³ d³).

  Since the starting diagonal is positive and only a rank-one
  square was subtracted, this proves positive semidefiniteness
  throughout x>0. Pole integrals are justified by smooth invariant
  data, or by truncation before the two simple zeros. This proves
  (9). In case of equality x²+y²=1 wherever (x',y') is nonzero,
  hence everywhere by continuity and connectedness, since a constant
  interval abuts the set of variation and x is nonconstant.

The same argument with κ≠0 replaces y'²/(4x) by
(κ−y'/2)²/x+C_*κ² in the profile test. This does **not** suffice
for that pointwise comparison. At x=1, y=0, x'=0 the difference
for F₀ above becomes ((1+C_*)κ²−κ y')/2, which has both signs.
This is a test of a pointwise inequality, not a construction of
black-hole data with those jets.

## 4. Scope

The coefficient and trace in (2) are the reasons for using this
particular weighted area and this sign of the electric field. Equation
(5) supplies a global a priori lapse estimate when the indicated
boundary control is available. It does not construct a maximal section,
in particular in the presence of degenerate components. Nor does it
give (9) for the remaining rotating case. The use of (9) in a
positive mass argument would also require the actual spinor boundary
problem and control of the asymptotic term, not just the scalar sign.
No inference that the individual periods vanish is used or proved.
