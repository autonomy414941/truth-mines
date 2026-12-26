/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Simultaneous Rational Lefschetz Inversion Across Split Semistable Genus-Zero Resolutions

In Grothendieck's standard conjectures on algebraic cycles (A. Grothendieck, *Standard conjectures
on algebraic cycles*, 1969; S. L. Kleiman, *Algebraic cycles and the Weil conjectures*, 1968),
the degree-three Lefschetz standard conjecture $B_3(X_4)$ on a smooth projective fourfold $X_4$
over an algebraically closed field $k$ of arbitrary characteristic $p \ge 0$ asks for a single
rational correspondence $\Phi_3 \in \mathrm{CH}^3(X_4 \times X_4)_{\mathbb{Q}}$ whose cohomological
realization simultaneously inverts the Hard Lefschetz cup-product isomorphism
$\cup L_{X_4} : H^3_\ell(X_4) \xrightarrow{\sim} H^5_\ell(X_4)(1)$ across all Weil cohomology
realizations $\ell$.

When $X_4$ is uniruled over a threefold base $M_3$ (whose third cohomology $H^3(M_3)$ may have
coniveau $0$ / niveau $3$ and on which $B_2(M_3)$ remains open), de Jong's semistable
curve-alteration theorem supplies a diagram $M_3 \xleftarrow{\pi} \mathcal{U}_4 \xrightarrow{f} X_4$
where $\pi$ is a split strictly semistable genus-$0$ fibration over strict-normal-crossings
surfaces $\{D_i\}_{i \in I}$ with dual rooted trees $\{T_i\}_{i \in I}$ and smooth-locus section
$\sigma_0$, and $f$ is generically finite of degree $d_f > 0$ (possibly contracting vertical
bubble divisors so that $\cup f^* L_{X_4} : H^3(\mathcal{U}_4) \to H^5(\mathcal{U}_4)$ has
nontrivial kernel).

This module specifies the realization-independent rational correspondence system of such a split
semistable genus-$0$ diagram—taking only the finite rooted-tree parent maps, the Rosati-positive
$H^1$-correspondence algebra, and a family of Weil cohomology realizations satisfying the cycle
orthogonality relations, Leray Betti-number formula, projection formula, and Hard Lefschetz on
$X_4$—and states the existence of one realization-independent rational correspondence $\Phi_3$
simultaneously inverting $L_{X_4}$ from degree $3$ to degree $5$ in every realization.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.UniruledFourfoldLefschetz
noncomputable section

open scoped Matrix

/-- A finite tree `V` rooted at `root`, specified solely by its parent map `parent : V → V`
fixing `root` and reaching `root` from every vertex in finitely many steps. -/
structure RootedTree (V : Type*) [Fintype V] [DecidableEq V] where
  root : V
  parent : V → V
  parent_root : parent root = root
  reaches_root : ∀ v : V, ∃ m : ℕ, (parent^[m]) v = root

/-- Non-root vertices of a finite rooted tree `T` (indexing the non-section irreducible components
of the generic fiber over a discriminant stratum and the edges `(T.parent v, v)`). -/
abbrev NonRoot {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) : Type _ :=
  {v : V // v ≠ T.root}

/-- Reduced vertex-edge incidence matrix `B_T` of a rooted tree `T` on `NonRoot T`, with entry
`+1` at `u = e`, `-1` at `u = T.parent e`, and `0` otherwise. -/
def treeIncidence {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) :
    Matrix (NonRoot T) (NonRoot T) ℤ :=
  fun u e =>
    (if u = e then (1 : ℤ) else 0) - (if (u : V) = T.parent e.1 then (1 : ℤ) else 0)

/-- Reduced tree Laplacian `L_{T \setminus \{root\}} = B_T B_Tᵀ` governing vertical bubble
self-intersections over a codimension-one discriminant stratum. -/
def reducedTreeLaplacian {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) :
    Matrix (NonRoot T) (NonRoot T) ℤ :=
  treeIncidence T * (treeIncidence T)ᵀ

/-- A finite-dimensional associative `ℚ`-algebra equipped with a Rosati-positive anti-involution
`star` (`(x y)† = y† x†`, `(x†)† = x`, and `traceForm (x† x) > 0` for all `x ≠ 0`). No
semisimplicity, Wedderburn decomposition, or generalized-inverse axiom is assumed. -/
structure RosatiAlgebra (A₁ : Type*) [Ring A₁] [Algebra ℚ A₁] [FiniteDimensional ℚ A₁] where
  star : A₁ →ₗ[ℚ] A₁
  star_involutive : ∀ x : A₁, star (star x) = x
  star_mul : ∀ x y : A₁, star (x * y) = star y * star x
  traceForm : A₁ →ₗ[ℚ] ℚ
  pos_def : ∀ x : A₁, x ≠ 0 → 0 < traceForm (star x * x)

/-- Elementary `H¹`-side correspondence pieces on `𝒰₄` (from `H¹(M₃)` via `ξ · π* ∘ π_*` and from
`H¹(D_i)` via `Z_{i, v}^t ∘ Z_{i, u}`). -/
def h1InPieces {R I : Type*} [Ring R] {Vert : I → Type*}
    [∀ i, Fintype (Vert i)] [∀ i, DecidableEq (Vert i)]
    (T : ∀ i, RootedTree (Vert i))
    (piPull piPush xiCup : R)
    (bubPull bubPush : ∀ i : I, NonRoot (T i) → R) : Set R :=
  {xiCup * piPull * piPush} ∪
    {r : R | ∃ (i : I) (v u : NonRoot (T i)), r = bubPull i v * bubPush i u}

/-- Dual `1`-cycle correspondence pieces on `𝒰₄` (through `H⁵(M₃)` via `π* ∘ (σ₀* - c₁ · π_*)`
and through `H³(D_i)` via `Z_{i, v}^t ∘ Z_{i, u}`). -/
def h1OutPieces {R I : Type*} [Ring R] {Vert : I → Type*}
    [∀ i, Fintype (Vert i)] [∀ i, DecidableEq (Vert i)]
    (T : ∀ i, RootedTree (Vert i))
    (piPull piPush sigmaPull c1Cup : R)
    (bubPull bubPush : ∀ i : I, NonRoot (T i) → R) : Set R :=
  {piPull * (sigmaPull - c1Cup * piPush)} ∪
    {r : R | ∃ (i : I) (v u : NonRoot (T i)), r = bubPull i v * bubPush i u}

/-- Realization-independent rational correspondence datum of a split semistable genus-zero
resolution `M₃ ←π 𝒰₄ →f X₄` inside an associative `ℚ`-algebra `R` of algebraic correspondences,
with discriminant trees `T i` and Rosati-polarized Albanese `H¹`-correspondence algebra `A₁`. -/
structure SemistableUniruledSystem
    (R A₁ I : Type*) [Ring R] [Algebra ℚ R]
    [Ring A₁] [Algebra ℚ A₁] [FiniteDimensional ℚ A₁]
    [Fintype I] [DecidableEq I]
    (Vert : I → Type*) [∀ i, Fintype (Vert i)] [∀ i, DecidableEq (Vert i)] where
  trees : ∀ i : I, RootedTree (Vert i)
  rosati : RosatiAlgebra A₁
  /-- Ample polarization operator `∪ L_{X₄}` on `X₄` and its pullback `T_U = ∪ f* L_{X₄}` on `𝒰₄`. -/
  L_X : R
  T_U : R
  /-- Generically finite morphism correspondences `f*` and `f_*` of positive rational degree `degF`,
  and positive rational generic-fiber degree `fiberDeg = deg(f* L_{X₄}|_{𝒰_η})`. -/
  fPull : R
  fPush : R
  degF : ℚ
  degF_pos : 0 < degF
  fiberDeg : ℚ
  fiberDeg_pos : 0 < fiberDeg
  /-- Fibration correspondences `π*`, `π_*`, smooth-locus section pullback `σ₀*`, section divisor
  cup product `∪ ξ`, self-intersection pullback `∪ c₁ = ∪ σ₀* ξ`, and vertical bubble
  correspondences `(Z_{i, v}^t)_*` and `(Z_{i, u})_*`. -/
  piPull : R
  piPush : R
  sigmaPull : R
  xiCup : R
  c1Cup : R
  bubPull : ∀ i : I, NonRoot (trees i) → R
  bubPush : ∀ i : I, NonRoot (trees i) → R
  /-- Rational Albanese polarization correspondence `albPol`, its inverse `albPolInv`, and the
  multiplicative `ℚ`-linear embedding `albEmbed : A₁ → R` realizing direct and base-mediated
  `1`-cycle blocks between the `H¹`-generators. -/
  albPol : R
  albPolInv : R
  albEmbed : A₁ →ₗ[ℚ] R
  albEmbed_mul : ∀ a b : A₁, albEmbed (a * b) = albEmbed a * albEmbed b
  direct_oneCycle_in_rosati :
    ∀ pOut ∈ h1OutPieces trees piPull piPush sigmaPull c1Cup bubPull bubPush,
    ∀ pIn ∈ h1InPieces trees piPull piPush xiCup bubPull bubPush,
      albPolInv * pOut * T_U * pIn ∈ Set.range albEmbed
  base_oneCycle_in_rosati :
    ∀ pOut ∈ h1OutPieces trees piPull piPush sigmaPull c1Cup bubPull bubPush,
    ∀ pIn ∈ h1InPieces trees piPull piPush xiCup bubPull bubPush,
      albPolInv * pOut * T_U * piPull * piPush * T_U * pIn ∈ Set.range albEmbed

/-- A Weil cohomology realization of `sys` over a characteristic-zero coefficient field `K` on an
ambient finite-dimensional `K`-vector space `W` housing the graded cohomology pieces `HX k`
(`H^k(X₄)`), `HU k` (`H^k(𝒰₄)`), `HM k` (`H^k(M₃)`), and `HD i k` (`H^k(D_i)`). -/
structure WeilRealization
    {R A₁ I : Type*} [Ring R] [Algebra ℚ R]
    [Ring A₁] [Algebra ℚ A₁] [FiniteDimensional ℚ A₁]
    [Fintype I] [DecidableEq I]
    {Vert : I → Type*} [∀ i, Fintype (Vert i)] [∀ i, DecidableEq (Vert i)]
    (sys : SemistableUniruledSystem R A₁ I Vert)
    (K W : Type*) [Field K] [CharZero K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] where
  realize : R →+* Module.End K W
  realize_ratSmul : ∀ (q : ℚ) (r : R), realize (q • r) = (q : K) • realize r
  HX : ℕ → Submodule K W
  HU : ℕ → Submodule K W
  HM : ℕ → Submodule K W
  HD : I → ℕ → Submodule K W
  /-- Grading shifts of all geometric correspondences. -/
  L_X_maps : ∀ k, (HX k).map (realize sys.L_X) ≤ HX (k + 2)
  T_U_maps : ∀ k, (HU k).map (realize sys.T_U) ≤ HU (k + 2)
  fPull_maps : ∀ k, (HX k).map (realize sys.fPull) ≤ HU k
  fPush_maps : ∀ k, (HU k).map (realize sys.fPush) ≤ HX k
  piPull_maps : ∀ k, (HM k).map (realize sys.piPull) ≤ HU k
  piPush_maps : ∀ k, (HU (k + 2)).map (realize sys.piPush) ≤ HM k
  piPush_low : ∀ k < 2, ∀ w ∈ HU k, realize sys.piPush w = 0
  sigmaPull_maps : ∀ k, (HU k).map (realize sys.sigmaPull) ≤ HM k
  xiCup_maps : ∀ k, (HU k).map (realize sys.xiCup) ≤ HU (k + 2)
  c1Cup_maps : ∀ k, (HM k).map (realize sys.c1Cup) ≤ HM (k + 2)
  bubPull_maps : ∀ i v k, (HD i k).map (realize (sys.bubPull i v)) ≤ HU (k + 2)
  bubPush_maps : ∀ i u k, (HU (k + 2)).map (realize (sys.bubPush i u)) ≤ HD i k
  bubPush_low : ∀ i u, ∀ k < 2, ∀ w ∈ HU k, realize (sys.bubPush i u) w = 0
  albPolInv_maps : (HU 5).map (realize sys.albPolInv) ≤ HU 3
  albEmbed_maps : ∀ a : A₁, (HU 3).map (realize (sys.albEmbed a)) ≤ HU 3
  /-- Pullback/pushforward degree `f_* ∘ f* = d_f · id`, pullback compatibility `T · f* = f* · L_X`,
  and projection formula `f_*(T · w) = L_X · f_*(w)`. -/
  fPush_fPull : ∀ k, ∀ x ∈ HX k,
    realize sys.fPush (realize sys.fPull x) = (sys.degF : K) • x
  T_U_fPull : ∀ k, ∀ x ∈ HX k,
    realize sys.T_U (realize sys.fPull x) = realize sys.fPull (realize sys.L_X x)
  fPush_T_U : ∀ k, ∀ w ∈ HU k,
    realize sys.fPush (realize sys.T_U w) = realize sys.L_X (realize sys.fPush w)
  /-- Generic-fiber projection formula `π_*(T · π* u) = c · u` (`c = fiberDeg > 0`). -/
  piPush_T_U_piPull : ∀ k, ∀ u ∈ HM k,
    realize sys.piPush (realize sys.T_U (realize sys.piPull u)) = (sys.fiberDeg : K) • u
  /-- Split semistable genus-zero cycle identities: section splitting, smooth-locus disjointness
  from non-root vertical bubbles, codimension vanishing `dim(D_i ∩ D_j) < 2`, and the reduced
  tree-Laplacian self-intersection matrix `-L_{T_i \setminus \{root\}}`. -/
  sigmaPull_piPull : ∀ k, ∀ u ∈ HM k,
    realize sys.sigmaPull (realize sys.piPull u) = u
  piPush_piPull : ∀ k, ∀ u ∈ HM k,
    realize sys.piPush (realize sys.piPull u) = 0
  piPush_xiCup_piPull : ∀ k, ∀ u ∈ HM k,
    realize sys.piPush (realize sys.xiCup (realize sys.piPull u)) = u
  sigmaPull_xiCup_piPull : ∀ k, ∀ u ∈ HM k,
    realize sys.sigmaPull (realize sys.xiCup (realize sys.piPull u)) = realize sys.c1Cup u
  sigmaPull_bubPull : ∀ i v k, ∀ γ ∈ HD i k,
    realize sys.sigmaPull (realize (sys.bubPull i v) γ) = 0
  piPush_bubPull : ∀ i v k, ∀ γ ∈ HD i k,
    realize sys.piPush (realize (sys.bubPull i v) γ) = 0
  bubPush_piPull : ∀ i u k, ∀ m ∈ HM k,
    realize (sys.bubPush i u) (realize sys.piPull m) = 0
  bubPush_xiCup_piPull : ∀ i u k, ∀ m ∈ HM k,
    realize (sys.bubPush i u) (realize sys.xiCup (realize sys.piPull m)) = 0
  bubPush_bubPull : ∀ i' u i v k, ∀ γ ∈ HD i k,
    realize (sys.bubPush i' u) (realize (sys.bubPull i v) γ) =
      if h : i' = i then
        -(((reducedTreeLaplacian (sys.trees i) (h ▸ u) v : ℤ) : ℚ) : K) • γ
      else 0
  /-- Leray Betti-number identity (`R¹ π_* = 0` and unimodular vertical fiber basis). -/
  leray_finrank : ∀ k : ℕ,
    Module.finrank K (HU k) =
      if k < 2 then Module.finrank K (HM k)
      else
        Module.finrank K (HM k) + Module.finrank K (HM (k - 2)) +
          ∑ i : I, Fintype.card (NonRoot (sys.trees i)) * Module.finrank K (HD i (k - 2))
  /-- Albanese polarization isomorphism on the dual `H¹`-summands `π* H⁵(M₃)` and `Z_{i,v}^t H³(D_i)`. -/
  albPol_left_inv_base : ∀ u₅ ∈ HM 5,
    realize sys.albPol (realize sys.albPolInv (realize sys.piPull u₅)) = realize sys.piPull u₅
  albPol_left_inv_bub : ∀ i v, ∀ δ ∈ HD i 3,
    realize sys.albPol (realize sys.albPolInv (realize (sys.bubPull i v) δ)) =
      realize (sys.bubPull i v) δ
  /-- Hard Lefschetz bijectivity of `∪ L_{X₄} : H³(X₄) → H⁵(X₄)` on `X₄`. -/
  hardLefschetz_deg3_inj : ∀ x ∈ HX 3, realize sys.L_X x = 0 → x = 0
  hardLefschetz_deg3_surj : ∀ y ∈ HX 5, ∃ x ∈ HX 3, realize sys.L_X x = y

/-- **Simultaneous Rational Lefschetz Inversion for Uniruled Fourfolds (`B₃(X₄)`)**:
For every split semistable genus-zero correspondence system `sys`, there exists a single
realization-independent rational correspondence `Φ₃ : R` that maps `H⁵(X₄)` into `H³(X₄)` and
inverts `∪ L_{X₄} : H³(X₄) → H⁵(X₄)` simultaneously in **every** Weil cohomology realization
`(K, W, ρ)` of `sys` (even when `f` contracts vertical bubble divisors so `T_U : H³(𝒰₄) → H⁵(𝒰₄)`
has nontrivial kernel and `H³(M₃)` has arbitrary non-curve coniveau). -/
def Claim.uniruledFourfoldDegreeThreeLefschetz : Prop :=
  ∀ {R A₁ I : Type*} [Ring R] [Algebra ℚ R]
    [Ring A₁] [Algebra ℚ A₁] [FiniteDimensional ℚ A₁]
    [Fintype I] [DecidableEq I]
    {Vert : I → Type*} [∀ i, Fintype (Vert i)] [∀ i, DecidableEq (Vert i)]
    (sys : SemistableUniruledSystem R A₁ I Vert),
    ∃ Φ₃ : R,
      ∀ {K W : Type*} [Field K] [CharZero K]
        [AddCommGroup W] [Module K W] [FiniteDimensional K W]
        (ρ : WeilRealization sys K W),
        ((ρ.HX 5).map (ρ.realize Φ₃) ≤ ρ.HX 3) ∧
        (∀ x ∈ ρ.HX 3, ρ.realize Φ₃ (ρ.realize sys.L_X x) = x) ∧
        (∀ y ∈ ρ.HX 5, ρ.realize sys.L_X (ρ.realize Φ₃ y) = y)

end
end TruthMines.Results.UniruledFourfoldLefschetz
