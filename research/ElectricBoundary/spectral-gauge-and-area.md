# Arbitrary cuts, the spectral shift, and constant gravity

w-8c2f. Audit of w-1e4a §59A and w-6d29, horizon-spectral-shift.md.
The all-mode shift is correct. One subsequent invocation of the zeroth
law on an arbitrary stationary cut is false. Here is a counterexample,
a normalization that repairs it, and a short derivation avoiding
second derivatives of the rotation field. The argument does not extend
a rotational isometry off the horizon.

## 1. The cut matters

Use a stationary product on a smooth nonexpanding null cylinder with
spherical cut, T=∂v and V=T−Y a future generator. Extend Y by T on
the cylinder. The induced metric γ on the cut has Killing field Y.
Write ∇_A V=η(A)V for all tangents, κ=η(V). Vacuum gives i_V dη=0
by the tangent curvature formula for V and the mixed Ricci equation.
Consequently ℒ_V η=dκ and ℒ_Y η=−dκ by stationarity. For Y nonzero
the cut flow Φ has a common period P, as seen from its differential at
a zero. Averaging the last identity proves that the orbit average
κ̄ is constant on the connected cut, including the poles. This is the
zeroth law used in connected-horizon-no-collar.md §4.

A change to the stationary cut v=a(x) with b=1+Ya>0 gives
V′=V/b, projected Y′=Y/b in the old quotient by T, and

    κ′=(κ+Y log b)/b.                                                    (1)

Indeed (T−V/b)(v−a)=0 and Vb=−Yb. The induced metric is the pullback
of γ by x↦Φ_{a(x)}x, a diffeomorphism since b>0 and the map on each
circle has degree one. Its area Jacobian is b.

For example start on a rotationally invariant cut of rotating Kerr,
κ constant, and take smooth sphere functions x,y with Yx=−Ωy, Yy=Ωx
(the equatorial Cartesian coordinates in an equivariant parametrization).
Set a=εx, 0<|εΩ|<1. At x=0,y=1 one has

    Y′κ′=εΩ³/(1−εΩ)³ ≠ 0.

This disproves Yκ=0 on arbitrary cuts even in a spacetime with a full
rotational symmetry. In particular one cannot just set Yu=0 in the
all-mode shift and discard the Yκ term.

## 2. A global normalized section

For Y=0 use ℒ_T η=dκ=0. Otherwise solve YU=κU−κ̄ with U positive.
For κ̄≠0 take

    U=κ̄/(1−exp(−Pκ̄)) ∫₀ᴾ exp(−∫₀ˢ κ∘Φ_t dt) ds.

Differentiating under the integral proves the equation, also at the
poles. Dividing by U and averaging gives average(1/U)=1. For κ̄=0
use just the integral, then multiply it by the orbit average of its
reciprocal. This preserves YU=κU and gives the same normalization.
Set b=1/U. A smooth solution of Ya=b−1 on the entire sphere is

    a=P⁻¹ ∫₀ᴾ t (b−1)∘Φ_t dt.

Integration by parts and (1) give κ′=κ̄. All constructions are smooth
orbit integrals, with no angular coordinate division. Now ℒ_{Y′}η′=0
on the horizon. We drop primes when using this section.

## 3. First variation by the graph area density

For this paragraph any initial cut works. Shoot null geodesics
orthogonal to it with g(∂s,V)=1 and translate by T. In stationary
coordinates, g_{vs}=1, g_{ss}=g_{sA}=0. Write z=|Y|² and expand

    g_{vv}=z−2ks+O(s²),  g_{vA}=Y_A+s h_A+O(s²),  g_{AB}=γ_AB+s c_AB+O(s²).
    j=h−c(Y,·),     θ=tr_γ(c)/2,     κ=k+h(Y)−c(Y,Y)/2,     D=κ+Y.

Here D is a differential operator including multiplication by κ.
In particular g^{ss}=2κs+O(s²), g^{sA}=−Y^A−s j^A+O(s²).
Let C be any smooth stationary scalar and f=−g(T,T). With P₀=1−Cf>0 set

    G=√P₀ g−C T♭⊗T♭/√P₀,             √P₀ G⁻¹=g⁻¹+C T⊗T.

Letters C in first variation coefficients denote the horizon restriction.
No assumption YC=0 or Ric=0 is needed for the shift. On the graph
v=0,s=εu take a conormal ds−εdu+βdv. Nullity for the outgoing root
gives β=−ε Du+O(ε²). Raise by √P₀ G⁻¹ and divide by 1+Cβ, so dv(N)=1.
Decompose the result into T, a tangent to the graph, and a pure
change of height:

    N=T+W^A(∂A+εu_A∂s)+Q∂s,
    W=−Y−ε(grad u+u j♯+C(Du)Y)+O(ε²),       Q=ε Du+O(ε²).

In particular N^s=εκu+O(ε²). Let a_G[v₀] be the area density of a
graph of height v₀ on v=0. Its squared ratio to the g area density
is exactly P₀−C|T^tan|²_g by the two-dimensional determinant lemma.
The pulled back T♭ has components Y_A+ε(u h_A+u_A)+O(ε²), hence

    a_G[εu]=√det γ (1+ε(θu−C Du))+O(ε²).

The expansion along N equals

    div_{a_G[εu]} W + δ(log a_G)[εu](Q)

by stationarity and linearity of area variation on vector fields along
the graph. In the first term the additional divergence −εY(C Du)
cancels the density correction +εY(C Du), since div_γ Y=0.
The second term contributes the extra −εC D²u. Thus

    L_g u=−Δu−div(u j♯)+(κθ−Yθ)u,
    (L_G−L_g)u=−C(κ+Y)²u.                                               (2)

This includes the derivative of κ and none of C. The remainders above
can be differentiated in the cut variables, by smoothness and the
simple null root. The proof is tensorial at fixed points.

## 4. Which spectral conclusion follows

On the normalized cut, j=−2η|_cut. In coordinates transported by
V on the horizon, the transverse tensor c at parameter w is the
pullback by Φ_{−w} of c at zero, so the mixed trace is −Yθ.
The vacuum angular trace equation therefore gives

    K_γ=|j/2|²−div(j♯/2)+κ̄θ−Yθ.

See connected-horizon.tex, section on charge and outward stability,
for the mixed derivative calculation. In particular κ̄θ−Yθ and j
are Y-invariant. Thus L_g commutes with the cut rotations. The twist
is also Y-invariant there. Indeed ∇_V T=∇_T V is proportional to V,
so dT♭(V,A)=0 on tangent A by Killing. In a null frame the dual has
the same property, giving dψ(V)=0, and Tψ=0.

For C restricted to the cut a function of f,ψ, we have YC=0. Now
(2) preserves the Fourier modes and has shift −C(κ̄+i m Ω)² on
Yu_m=i m Ω u_m. On the invariant subspace the shift is −Cκ̄².
A positive principal eigenfunction of L_g−Cκ̄² averages to a positive
invariant one, which by (2) tests the outgoing expansion of G.
This supplies the cut normalization and symmetry needed in
horizon-spectral-shift.md §§2–3, retaining the global causal and
comparison hypotheses stated there. In the degenerate case the
nonconstant modes see a shift but the principal mode still sees none.
The calculation gives no balance contradiction by itself.
