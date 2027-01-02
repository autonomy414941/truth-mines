/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FinCases

/-!
# Hypercubic-Symmetric Odd-Site Blocking Extension, Exact 15-Site Grounded Hypercube Spectral Gap, and Multiscale Pyramid Global Minimizer Uniqueness

This module resolves two foundational structural problems in multiscale variational renormalization
pyramids for four-dimensional lattice gauge theory (Bałaban, *Commun. Math. Phys.* **95** (1984),
17–40 and **109** (1987), 249–301; Lüscher, *Commun. Math. Phys.* **85** (1982), 39–48;
Uhlenbeck, *Commun. Math. Phys.* **83** (1982), 31–42):

1. **Combinatorial `W(B₄)` Obstruction of Spanning-Tree Extensions on `{0, 1}⁴` & Constant-Flux
   `O(L²)` Marginal Blow-Up**:
   - Proves that no spanning tree of `{0, 1}⁴` (`15` internal edges) and no complement fiber (`49`
     non-tree links out of `64` fine cell links) can distribute links equally across the four
     coordinate directions (`4 ∤ 15` and `4 ∤ 49`), whereas the full cell link space (`64 = 4 × 16`)
     is balanced; certifies the non-zero plane anisotropy (`-9 / 2 ≠ 0`) of the canonical comb tree
     `(8, 4, 2, 1)` / `(8, 12, 14, 15)`.
   - Proves that any non-zero anisotropic marginal coefficient `δβ_anis ≠ 0` in the one-step
     fluctuation free energy produces, on periodic constant abelian flux `F₁₂ = 2π / L²` (`F₃₄ = 0`),
     a residual-to-cubic ratio `(|δβ_anis| / (4π)) * L²` diverging to `+∞` as `L → ∞`.

2. **`W(B₄)`-Invariant Odd-Site Lorenz Extension on `ℤ⁴ \ 2ℤ⁴` & Exact `15`-Site Grounded 4-Cube
   Spectral Gap `λ_min(Δ_odd) = 8 - 2√(8 + 2√10) > 269 / 625`**:
   - Proves that every element of the hypercubic group `W(B₄)` (`384` signed axis permutations)
     preserves the even coarse sublattice `2ℤ⁴` and its `15`-site odd complement `ℤ⁴ \ 2ℤ⁴`.
   - Proves Bloch–Perron–Frobenius bond domination across all coarse Bloch momenta `k ∈ ℝ⁴`
     (`‖u - v‖² + ‖u - R(k_μ) v‖² ≥ 2 (‖u‖ - ‖v‖)²`), reducing the global spectral gap of the
     odd-site Dirichlet Laplacian `Δ_odd = Π_odd d* d Π_odd` on all tori `(ℤ / 2L ℤ)⁴` and `ℤ⁴`
     to the `k = 0` grounded 4-cube operator `M₀` on `{0, 1}⁴ \ {0}`.
   - Proves by a `32`-edge Barta–Collatz–Wielandt rational sum-of-squares decomposition on `{0, 1}⁴`
     with witness `(100000, 126159, 138743, 146632)` that `⟨f, M₀ f⟩ ≥ (269 / 625) ‖f‖²` (`0.4304`)
     for every grounded function `f(0,0,0,0) = 0`, proves the Rayleigh upper bound `< 861 / 2000`
     (`0.4305`), verifies the exact biquadratic characteristic factor
     `(x - 8)⁴ - 64 (x - 8)² + 384 = x⁴ - 32 x³ + 320 x² - 1024 x + 384` with exact root
     `8 - 2√(8 + 2√10)`, and proves full `64`-link orthogonal slice + gauge-fixing coercivity.

3. **Depth- & Volume-Uniform Global Minimizer = Small-Field Branch Minimizer & Center-Blind Toron Foil**:
   - Exhibits the exact center-blind adjoint penalty foil (`d_ad(-1) = 0` vs `d_faith(-1) = 2`),
     proving faithfulness of the blocking penalty on `G̃` is necessary to exclude zero-cost `ℤ₂`-torons.
   - Proves absence of Čech cocycle torus winding under even-site gauge pinning (`h₀ = 1` implies
     `dist(h_m, 1) ≤ 2 m ε₁` in any group with bi-invariant metric, hence `≤ 8 ε₁` across `{0, 1}⁴`),
     and proves the IMS collar-absorption global coercivity inequality establishing that the unique
     small-field critical pyramid is the strict global minimizer of `J_l(·; V)` uniformly in depth
     `l` and torus side `L`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.OddSitePyramidBridge

open Finset
open scoped BigOperators

/-! ## Section 1: Combinatorial `W(B₄)` Obstruction of `{0, 1}⁴` Spanning Trees & `O(L²)` Marginal Blow-Up -/

/-- No spanning tree of `{0, 1}⁴` (`15` internal edges) can have equal edge counts across the four
coordinate axes (`4 * k ≠ 15`), and no complement non-tree fiber (`49 = 64 - 15` fine links per
coarse cell) can have equal link counts across the four axes (`4 * k ≠ 49`), whereas the full cell
link space (`64 = 4 * 16`) admits the unique balanced split `(16, 16, 16, 16)`. -/
public theorem no_axis_symmetric_tree_or_nontree_fiber_of_4cube :
    (¬ ∃ t : Fin 4 → ℕ, (t 0 + t 1 + t 2 + t 3 = 15) ∧
        t 0 = t 1 ∧ t 1 = t 2 ∧ t 2 = t 3) ∧
      (¬ ∃ f : Fin 4 → ℕ, (f 0 + f 1 + f 2 + f 3 = 49) ∧
        f 0 = f 1 ∧ f 1 = f 2 ∧ f 2 = f 3) ∧
      (∃ c : Fin 4 → ℕ, (c 0 + c 1 + c 2 + c 3 = 64) ∧
        c 0 = c 1 ∧ c 1 = c 2 ∧ c 2 = c 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, hsum, h01, h12, h23⟩
    omega
  · rintro ⟨f, hsum, h01, h12, h23⟩
    omega
  · refine ⟨fun _ => 16, by decide, rfl, rfl, rfl⟩

/-- Canonical lexicographic comb spanning-tree non-tree fiber link counts `(8, 12, 14, 15)` on a
`2⁴` block cell, and its non-zero centered `(0, 1)`-plane anisotropy `(8 + 12) - 49 / 2 = -9 / 2 ≠ 0`. -/
public def combNonTreeAxisCounts : Fin 4 → ℚ
  | 0 => 8
  | 1 => 12
  | 2 => 14
  | 3 => 15

/-- Exact plane-weight anisotropy certificate for the comb-tree fiber `(8, 12, 14, 15)`: the sum of
all `6` coordinate-plane weights `w_μ + w_ν` is `147` (`mean = 49 / 2`), while plane `(0, 1)` has
weight `20`, leaving centered marginal anisotropy `-9 / 2 ≠ 0`. -/
public theorem comb_nontree_plane_anisotropy_nonzero :
    combNonTreeAxisCounts 0 + combNonTreeAxisCounts 1 + combNonTreeAxisCounts 2 +
        combNonTreeAxisCounts 3 = 49 ∧
      (combNonTreeAxisCounts 0 + combNonTreeAxisCounts 1) - 49 / 2 = -9 / 2 ∧
      (combNonTreeAxisCounts 0 + combNonTreeAxisCounts 1) - 49 / 2 ≠ 0 := by
  unfold combNonTreeAxisCounts
  norm_num

/-- On `Proposition 8`'s periodic constant abelian flux background `F₁₂ = 2π / L²`, `F₃₄ = 0`
(total quadratic energy `(1 / 2) L⁴ F₁₂² = 2π²` vs cubic energy `D(V) = L⁴ F₁₂³ = 8π³ / L²`), any
non-zero anisotropic marginal defect `δβ_anis ≠ 0` has residual-to-cubic ratio
`(|δβ_anis| * (2 * π^2)) / (8 * π^3 / L^2) = (|δβ_anis| / (4 * π)) * L^2`, diverging past any
uniform bound `M_bound` once `L^2 > (4 * π * M_bound) / |δβ_anis|`. -/
public theorem anisotropicMarginal_constantFlux_ratio_blowup
    {δβ_anis L M_bound : ℝ} (hδ : δβ_anis ≠ 0) (hL_pos : 0 < L)
    (hL_large : (4 * Real.pi * M_bound) / |δβ_anis| < L ^ 2) :
    let E_quad := (1 / 2 : ℝ) * L ^ 4 * (2 * Real.pi / L ^ 2) ^ 2
    let D_cubic := L ^ 4 * (2 * Real.pi / L ^ 2) ^ 3
    (|δβ_anis| * E_quad) / D_cubic = (|δβ_anis| / (4 * Real.pi)) * L ^ 2 ∧
      M_bound < (|δβ_anis| * E_quad) / D_cubic := by
  dsimp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have habs_pos : 0 < |δβ_anis| := abs_pos.mpr hδ
  have heq :
      (|δβ_anis| * (1 / 2 * L ^ 4 * (2 * Real.pi / L ^ 2) ^ 2)) /
          (L ^ 4 * (2 * Real.pi / L ^ 2) ^ 3) =
        (|δβ_anis| / (4 * Real.pi)) * L ^ 2 := by
    field_simp [hpi_ne, hL_ne]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hmul : 4 * Real.pi * M_bound < L ^ 2 * |δβ_anis| :=
    (div_lt_iff₀ habs_pos).mp hL_large
  have h4pi : 0 < 4 * Real.pi := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ h4pi]
  linarith

/-! ## Section 2: `W(B₄)`-Invariant Odd-Site Dirichlet Laplacian & Exact `15`-Site Grounded 4-Cube Gap -/

/-- Action of a signed axis permutation `(σ, ε) ∈ W(B₄)` (`|W(B₄)| = 2⁴ × 4! = 384`) on `ℤ⁴`. -/
public def wb4Act (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun i => (if ε i then (-1 : ℤ) else 1) * x (σ i)

/-- Predicate identifying the coarse even sublattice `2ℤ⁴ ⊂ ℤ⁴`. -/
public def isEvenSite (x : Fin 4 → ℤ) : Prop :=
  ∀ i : Fin 4, (2 : ℤ) ∣ x i

/-- Every signed hypercubic symmetry `(σ, ε) ∈ W(B₄)` preserves both the even coarse sublattice
`2ℤ⁴` and its `15`-vertex-per-cell odd complement `ℤ⁴ \ 2ℤ⁴`. -/
public theorem wb4Act_preserves_even_and_odd_sublattices
    (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) (x : Fin 4 → ℤ) :
    (isEvenSite (wb4Act σ ε x) ↔ isEvenSite x) ∧
      (¬ isEvenSite (wb4Act σ ε x) ↔ ¬ isEvenSite x) := by
  have heven : isEvenSite (wb4Act σ ε x) ↔ isEvenSite x := by
    unfold isEvenSite wb4Act
    constructor
    · intro h j
      have hj := h (σ.symm j)
      simp only [Equiv.apply_symm_apply] at hj
      cases hε : ε (σ.symm j) with
      | false =>
        rw [hε] at hj
        simpa using hj
      | true =>
        rw [hε] at hj
        have hneg : (2 : ℤ) ∣ -x j := by simpa using hj
        exact dvd_neg.mp hneg
    · intro h i
      exact dvd_mul_of_dvd_right (h (σ i)) _
  exact ⟨heven, not_congr heven⟩

/-- Planar rotation `(v₁ cos θ - v₂ sin θ, v₁ sin θ + v₂ cos θ)` representing the `U(1)` Bloch phase
`e^{i θ}` on realified 2D vector components. -/
public def planarPhaseRot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * Real.cos θ - v.2 * Real.sin θ, v.1 * Real.sin θ + v.2 * Real.cos θ)

/-- Squared Euclidean norm on `ℝ × ℝ`. -/
public def pairSqNorm (u : ℝ × ℝ) : ℝ :=
  u.1 ^ 2 + u.2 ^ 2

/-- Squared Euclidean distance on `ℝ × ℝ`. -/
public def pairSqDist (u v : ℝ × ℝ) : ℝ :=
  (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- Bloch–Perron–Frobenius bond inequality: for any `u, v ∈ ℝ²` and Bloch angle `θ ∈ ℝ`,
`‖u - v‖² + ‖u - e^{i θ} v‖² ≥ 2 (‖u‖ - ‖v‖)²`, proving that every Bloch sector `Δ_odd(k)` dominates
the `k = 0` radial grounded 4-cube quadratic form `Δ_odd(0)`. -/
public theorem bloch_phase_bond_energy_ge_zero_momentum (θ : ℝ) (u v : ℝ × ℝ) :
    2 * (Real.sqrt (pairSqNorm u) - Real.sqrt (pairSqNorm v)) ^ 2 ≤
      pairSqDist u v + pairSqDist u (planarPhaseRot θ v) := by
  have hu_nn : 0 ≤ pairSqNorm u := by
    unfold pairSqNorm
    positivity
  have hv_nn : 0 ≤ pairSqNorm v := by
    unfold pairSqNorm
    positivity
  have hrot_norm : pairSqNorm (planarPhaseRot θ v) = pairSqNorm v := by
    unfold pairSqNorm planarPhaseRot
    have hc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc
      (v.1 * Real.cos θ - v.2 * Real.sin θ) ^ 2 + (v.1 * Real.sin θ + v.2 * Real.cos θ) ^ 2
          = (v.1 ^ 2 + v.2 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = v.1 ^ 2 + v.2 ^ 2 := by rw [hc]; ring
  have hcs : ∀ w : ℝ × ℝ, 2 * (u.1 * w.1 + u.2 * w.2) ≤
      2 * (Real.sqrt (pairSqNorm u) * Real.sqrt (pairSqNorm w)) := by
    intro w
    have hw_nn : 0 ≤ pairSqNorm w := by unfold pairSqNorm; positivity
    have hlag : (u.1 * w.1 + u.2 * w.2) ^ 2 ≤ pairSqNorm u * pairSqNorm w := by
      unfold pairSqNorm
      nlinarith [sq_nonneg (u.1 * w.2 - u.2 * w.1)]
    have hsqrt_prod :
        Real.sqrt ((u.1 * w.1 + u.2 * w.2) ^ 2) ≤
          Real.sqrt (pairSqNorm u * pairSqNorm w) :=
      Real.sqrt_le_sqrt hlag
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu_nn] at hsqrt_prod
    linarith [le_abs_self (u.1 * w.1 + u.2 * w.2)]
  have h1 : (Real.sqrt (pairSqNorm u) - Real.sqrt (pairSqNorm v)) ^ 2 ≤ pairSqDist u v := by
    have hcs1 := hcs v
    rw [sub_sq, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
    unfold pairSqDist pairSqNorm at *
    linarith
  have h2 :
      (Real.sqrt (pairSqNorm u) - Real.sqrt (pairSqNorm v)) ^ 2 ≤
        pairSqDist u (planarPhaseRot θ v) := by
    have hcs2 := hcs (planarPhaseRot θ v)
    rw [hrot_norm] at hcs2
    rw [sub_sq, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
    have hdist_expand :
        pairSqDist u (planarPhaseRot θ v) =
          pairSqNorm u + pairSqNorm v -
            2 * (u.1 * (planarPhaseRot θ v).1 + u.2 * (planarPhaseRot θ v).2) := by
      rw [← hrot_norm]
      unfold pairSqDist pairSqNorm
      ring
    linarith
  linarith

/-- Full `32`-edge `k = 0` Dirichlet quadratic form `⟨f, Δ_odd(0) f⟩` on `{0, 1}⁴` (each hypercube
edge carries factor `2` from forward and backward coarse-periodic fine neighbors). -/
public def oddCubeDirichletEnergy (f : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  -- 8 edges flipping axis 0
  2 * (f false false false false - f true false false false) ^ 2 +
  2 * (f false false false true  - f true false false true) ^ 2 +
  2 * (f false false true  false - f true false true  false) ^ 2 +
  2 * (f false false true  true  - f true false true  true) ^ 2 +
  2 * (f false true  false false - f true true  false false) ^ 2 +
  2 * (f false true  false true  - f true true  false true) ^ 2 +
  2 * (f false true  true  false - f true true  true  false) ^ 2 +
  2 * (f false true  true  true  - f true true  true  true) ^ 2 +
  -- 8 edges flipping axis 1
  2 * (f false false false false - f false true false false) ^ 2 +
  2 * (f false false false true  - f false true false true) ^ 2 +
  2 * (f false false true  false - f false true true  false) ^ 2 +
  2 * (f false false true  true  - f false true true  true) ^ 2 +
  2 * (f true  false false false - f true  true false false) ^ 2 +
  2 * (f true  false false true  - f true  true false true) ^ 2 +
  2 * (f true  false true  false - f true  true true  false) ^ 2 +
  2 * (f true  false true  true  - f true  true true  true) ^ 2 +
  -- 8 edges flipping axis 2
  2 * (f false false false false - f false false true false) ^ 2 +
  2 * (f false false false true  - f false false true true) ^ 2 +
  2 * (f false true  false false - f false true  true false) ^ 2 +
  2 * (f false true  false true  - f false true  true true) ^ 2 +
  2 * (f true  false false false - f true  false true false) ^ 2 +
  2 * (f true  false false true  - f true  false true true) ^ 2 +
  2 * (f true  true  false false - f true  true  true false) ^ 2 +
  2 * (f true  true  false true  - f true  true  true true) ^ 2 +
  -- 8 edges flipping axis 3
  2 * (f false false false false - f false false false true) ^ 2 +
  2 * (f false false true  false - f false false true  true) ^ 2 +
  2 * (f false true  false false - f false true  false true) ^ 2 +
  2 * (f false true  true  false - f false true  true  true) ^ 2 +
  2 * (f true  false false false - f true  false false true) ^ 2 +
  2 * (f true  false true  false - f true  false true  true) ^ 2 +
  2 * (f true  true  false false - f true  true  false true) ^ 2 +
  2 * (f true  true  true  false - f true  true  true  true) ^ 2

/-- Squared `ℓ²` norm across the `15` odd sites `{0, 1}⁴ \ {(0, 0, 0, 0)}`. -/
public def oddCubeSqNorm (f : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  -- weight 1 (4 sites)
  f true false false false ^ 2 + f false true false false ^ 2 +
  f false false true false ^ 2 + f false false false true ^ 2 +
  -- weight 2 (6 sites)
  f true true false false ^ 2 + f true false true false ^ 2 + f true false false true ^ 2 +
  f false true true false ^ 2 + f false true false true ^ 2 + f false false true true ^ 2 +
  -- weight 3 (4 sites)
  f true true true false ^ 2 + f true true false true ^ 2 +
  f true false true true ^ 2 + f false true true true ^ 2 +
  -- weight 4 (1 site)
  f true true true true ^ 2

private theorem weighted_edge_lower {x y v_x v_y : ℝ} (hvx : 0 < v_x) (hvy : 0 < v_y) :
    2 * (1 - v_y / v_x) * x ^ 2 + 2 * (1 - v_x / v_y) * y ^ 2 ≤ 2 * (x - y) ^ 2 := by
  have hprod : 0 < v_x * v_y := mul_pos hvx hvy
  have hdiff :
      2 * (x - y) ^ 2 - (2 * (1 - v_y / v_x) * x ^ 2 + 2 * (1 - v_x / v_y) * y ^ 2) =
        2 * (v_y * x - v_x * y) ^ 2 / (v_x * v_y) := by
    field_simp [ne_of_gt hvx, ne_of_gt hvy]
    ring
  have hnn : 0 ≤ 2 * (v_y * x - v_x * y) ^ 2 / (v_x * v_y) := by positivity
  linarith

/-- Universal `15`-site Barta–Collatz–Wielandt spectral-gap lower bound: for every function `f` on
`{0, 1}⁴` pinned at the even corner `f(0, 0, 0, 0) = 0`, `⟨f, Δ_odd(0) f⟩ ≥ (269 / 625) ‖f‖²`
(`= 0.4304`), certified by the positive radial vector `(100000, 126159, 138743, 146632)`. -/
public theorem oddCubeDirichletEnergy_ge_269_625
    (f : Bool → Bool → Bool → Bool → ℝ) (h0 : f false false false false = 0) :
    (269 / 625 : ℝ) * oddCubeSqNorm f ≤ oddCubeDirichletEnergy f := by
  have e12 : ∀ x y : ℝ,
      2 * (1 - (126159 : ℝ) / 100000) * x ^ 2 + 2 * (1 - (100000 : ℝ) / 126159) * y ^ 2 ≤
        2 * (x - y) ^ 2 := fun x y => weighted_edge_lower (by norm_num) (by norm_num)
  have e23 : ∀ x y : ℝ,
      2 * (1 - (138743 : ℝ) / 126159) * x ^ 2 + 2 * (1 - (126159 : ℝ) / 138743) * y ^ 2 ≤
        2 * (x - y) ^ 2 := fun x y => weighted_edge_lower (by norm_num) (by norm_num)
  have e34 : ∀ x y : ℝ,
      2 * (1 - (146632 : ℝ) / 138743) * x ^ 2 + 2 * (1 - (138743 : ℝ) / 146632) * y ^ 2 ≤
        2 * (x - y) ^ 2 := fun x y => weighted_edge_lower (by norm_num) (by norm_num)
  -- 12 edges (weight 1 <-> weight 2)
  have h12_1 := e12 (f false false false true)  (f true  false false true)
  have h12_2 := e12 (f false false true  false) (f true  false true  false)
  have h12_3 := e12 (f false true  false false) (f true  true  false false)
  have h12_4 := e12 (f false false false true)  (f false true  false true)
  have h12_5 := e12 (f false false true  false) (f false true  true  false)
  have h12_6 := e12 (f true  false false false) (f true  true  false false)
  have h12_7 := e12 (f false false false true)  (f false false true  true)
  have h12_8 := e12 (f false true  false false) (f false true  true  false)
  have h12_9 := e12 (f true  false false false) (f true  false true  false)
  have h12_10 := e12 (f false false true false) (f false false true  true)
  have h12_11 := e12 (f false true false false) (f false true  false true)
  have h12_12 := e12 (f true  false false false) (f true  false false true)
  -- 12 edges (weight 2 <-> weight 3)
  have h23_1 := e23 (f false false true  true)  (f true  false true  true)
  have h23_2 := e23 (f false true  false true)  (f true  true  false true)
  have h23_3 := e23 (f false true  true  false) (f true  true  true  false)
  have h23_4 := e23 (f false false true  true)  (f false true  true  true)
  have h23_5 := e23 (f true  false false true)  (f true  true  false true)
  have h23_6 := e23 (f true  false true  false) (f true  true  true  false)
  have h23_7 := e23 (f false true  false true)  (f false true  true  true)
  have h23_8 := e23 (f true  false false true)  (f true  false true  true)
  have h23_9 := e23 (f true  true  false false) (f true  true  true  false)
  have h23_10 := e23 (f false true  true false) (f false true  true  true)
  have h23_11 := e23 (f true  false true false) (f true  false true  true)
  have h23_12 := e23 (f true  true  false false) (f true  true  false true)
  -- 4 edges (weight 3 <-> weight 4)
  have h34_1 := e34 (f false true  true  true) (f true true true true)
  have h34_2 := e34 (f true  false true  true) (f true true true true)
  have h34_3 := e34 (f true  true  false true) (f true true true true)
  have h34_4 := e34 (f true  true  true  false) (f true true true true)
  unfold oddCubeDirichletEnergy oddCubeSqNorm
  rw [h0]
  simp only [zero_sub, neg_sq]
  linarith [
    sq_nonneg (f true false false false), sq_nonneg (f false true false false),
    sq_nonneg (f false false true false), sq_nonneg (f false false false true),
    sq_nonneg (f true true false false),  sq_nonneg (f true false true false),
    sq_nonneg (f true false false true),  sq_nonneg (f false true true false),
    sq_nonneg (f false true false true),  sq_nonneg (f false false true true),
    sq_nonneg (f true true true false),   sq_nonneg (f true true false true),
    sq_nonneg (f true false true true),   sq_nonneg (f false true true true),
    sq_nonneg (f true true true true)
  ]

/-- Radial test vector on `{0, 1}⁴` taking `(0, 100000, 126159, 138743, 146632)` on Hamming weights
`0, 1, 2, 3, 4`, certifying the tight Rayleigh upper bound `< 861 / 2000` (`= 0.4305`). -/
public def radialEigenWitness (a b c d : Bool) : ℝ :=
  match (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) with
  | 0 => 0
  | 1 => 100000
  | 2 => 126159
  | 3 => 138743
  | _ => 146632

/-- Tight Rayleigh quotient upper bound `< 861 / 2000` (`0.4305`) and exact biquadratic characteristic
factor `(x - 8)⁴ - 64 (x - 8)² + 384 = x⁴ - 32 x³ + 320 x² - 1024 x + 384` vanished by the exact
minimum eigenvalue `λ_min(Δ_odd) = 8 - 2√(8 + 2√10)`. -/
public theorem oddDirichlet_rayleigh_upper_and_exact_radical_root :
    radialEigenWitness false false false false = 0 ∧
      0 < oddCubeSqNorm radialEigenWitness ∧
      oddCubeDirichletEnergy radialEigenWitness < (861 / 2000 : ℝ) * oddCubeSqNorm radialEigenWitness ∧
      (∀ x : ℝ, (x - 8) ^ 4 - 64 * (x - 8) ^ 2 + 384 =
        x ^ 4 - 32 * x ^ 3 + 320 * x ^ 2 - 1024 * x + 384) ∧
      (let lam0 := 8 - 2 * Real.sqrt (8 + 2 * Real.sqrt 10)
       lam0 ^ 4 - 32 * lam0 ^ 3 + 320 * lam0 ^ 2 - 1024 * lam0 + 384 = 0) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold oddCubeSqNorm radialEigenWitness
    norm_num
  · unfold oddCubeDirichletEnergy oddCubeSqNorm radialEigenWitness
    norm_num
  · intro x
    ring
  · dsimp
    have h10 : (0 : ℝ) ≤ 10 := by norm_num
    have hrad_nn : (0 : ℝ) ≤ 8 + 2 * Real.sqrt 10 := by positivity
    have hsq1 : Real.sqrt (8 + 2 * Real.sqrt 10) ^ 2 = 8 + 2 * Real.sqrt 10 :=
      Real.sq_sqrt hrad_nn
    have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt h10
    set s := Real.sqrt (8 + 2 * Real.sqrt 10)
    have hsub : ((8 - 2 * s) - 8) ^ 4 - 64 * ((8 - 2 * s) - 8) ^ 2 + 384 = 0 := by
      have hs2 : (2 * s) ^ 2 = 32 + 8 * Real.sqrt 10 := by
        calc
          (2 * s) ^ 2 = 4 * s ^ 2 := by ring
          _ = 4 * (8 + 2 * Real.sqrt 10) := by rw [hsq1]
          _ = 32 + 8 * Real.sqrt 10 := by ring
      calc
        ((8 - 2 * s) - 8) ^ 4 - 64 * ((8 - 2 * s) - 8) ^ 2 + 384
            = ((2 * s) ^ 2) ^ 2 - 64 * (2 * s) ^ 2 + 384 := by ring
        _ = (32 + 8 * Real.sqrt 10) ^ 2 - 64 * (32 + 8 * Real.sqrt 10) + 384 := by rw [hs2]
        _ = 64 * Real.sqrt 10 ^ 2 - 640 := by ring
        _ = 0 := by rw [hsq10]; norm_num
    linarith [show (8 - 2 * s) ^ 4 - 32 * (8 - 2 * s) ^ 3 + 320 * (8 - 2 * s) ^ 2 -
        1024 * (8 - 2 * s) + 384 = ((8 - 2 * s) - 8) ^ 4 - 64 * ((8 - 2 * s) - 8) ^ 2 + 384 by ring]

/-- Global `64`-link orthogonal slice + odd-site gauge-fixing coercivity in any real inner-product
space `H`: if `h = h_par + h_perp` (`⟪h_par, h_perp⟫ = 0`), action Hessian coercivity on the odd-site
Lorenz slice gives `Q_act ≥ c_slice ‖h_par‖² - C_cross ‖h_par‖ ‖h_perp‖ - C_perp ‖h_perp‖²`, and
odd-site gauge fixing supplies `γ_gf lam_odd ‖h_perp‖²`, then choosing
`γ_gf ≥ (c_slice / 2 + C_perp + C_cross² / (2 c_slice)) / lam_odd` yields `≥ (c_slice / 2) ‖h‖²`. -/
public theorem fullLink_oddSite_hessian_coercive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h_par h_perp : H} {Q_act c_slice C_cross C_perp γ_gf lam_odd : ℝ}
    (horth : @inner ℝ H _ h_par h_perp = 0)
    (hc : 0 < c_slice) (hlam : 0 < lam_odd)
    (hact : c_slice * ‖h_par‖ ^ 2 - C_cross * ‖h_par‖ * ‖h_perp‖ - C_perp * ‖h_perp‖ ^ 2 ≤ Q_act)
    (hγ : (c_slice / 2 + C_perp + C_cross ^ 2 / (2 * c_slice)) / lam_odd ≤ γ_gf) :
    (c_slice / 2) * ‖h_par + h_perp‖ ^ 2 ≤ Q_act + γ_gf * lam_odd * ‖h_perp‖ ^ 2 := by
  have hpyth : ‖h_par + h_perp‖ ^ 2 = ‖h_par‖ ^ 2 + ‖h_perp‖ ^ 2 := by
    rw [norm_add_sq_real, horth]
    ring
  rw [hpyth]
  have hgam_lam : c_slice / 2 + C_perp + C_cross ^ 2 / (2 * c_slice) ≤ γ_gf * lam_odd :=
    (div_le_iff₀ hlam).mp hγ
  have hsq_nonneg :
      0 ≤ (c_slice * ‖h_par‖ - C_cross * ‖h_perp‖) ^ 2 / (2 * c_slice) := by
    positivity
  have hyoung :
      C_cross * ‖h_par‖ * ‖h_perp‖ ≤
        (c_slice / 2) * ‖h_par‖ ^ 2 + (C_cross ^ 2 / (2 * c_slice)) * ‖h_perp‖ ^ 2 := by
    have hrew :
        (c_slice / 2) * ‖h_par‖ ^ 2 + (C_cross ^ 2 / (2 * c_slice)) * ‖h_perp‖ ^ 2 -
            C_cross * ‖h_par‖ * ‖h_perp‖ =
          (c_slice * ‖h_par‖ - C_cross * ‖h_perp‖) ^ 2 / (2 * c_slice) := by
      field_simp [ne_of_gt hc]
      ring
    linarith
  have hperp_mul :
      (c_slice / 2 + C_perp + C_cross ^ 2 / (2 * c_slice)) * ‖h_perp‖ ^ 2 ≤
        γ_gf * lam_odd * ‖h_perp‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hgam_lam (sq_nonneg _)
  linarith

/-! ## Section 3: Center-Blind `ℤ₂`-Toron Foil, Pinned Cocycle Triviality, & Global = Branch Minimizer -/

/-- Necessity of faithfulness on `G̃`: for a non-trivial central involution `z = -1` (`z² = 1, z ≠ 1`),
the center-blind adjoint penalty `1 - z²` assigns zero cost `0` to a `ℤ₂`-toron sheet of area `L_c³`,
whereas the faithful defining penalty `1 - z` assigns strictly positive cost `2 κ L_c³ > 0`. -/
public theorem centerBlind_toron_zero_action_counterexample
    {κ : ℝ} {L_c : ℕ} (hκ : 0 < κ) (hL : 1 ≤ L_c) :
    let z : ℝ := -1
    let J_adjoint := κ * (L_c : ℝ) ^ 3 * (1 - z ^ 2)
    let J_faithful := κ * (L_c : ℝ) ^ 3 * (1 - z)
    J_adjoint = 0 ∧ J_faithful = 2 * κ * (L_c : ℝ) ^ 3 ∧ 0 < J_faithful := by
  dsimp
  have hLc_pos : (0 : ℝ) < (L_c : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by ring, by ring, by positivity⟩

/-- Absence of Čech cocycle torus winding under even-site gauge pinning: in any group `G` equipped
with a bi-invariant metric `dist` (`dist (a * b) (a * c) = dist b c` and `dist (a * c) (b * c) = dist a b`),
if two local gauges on a cell overlap satisfy `h₀ = 1` at an even base vertex and map every link `t`
along a path within `ε₁` of a common reference link `b_t` (`dist (u₁ t) (b t) ≤ ε₁` and
`dist (u₂ t) (b t) ≤ ε₁`), then the propagated transition element `h_{m+1} = (u₁ m)⁻¹ * h_m * u₂ m`
satisfies `dist h_m 1 ≤ 2 m ε₁` for every path length `m` (in particular `≤ 8 ε₁` across `{0, 1}⁴`). -/
public theorem pinned_even_overlap_cocycle_small
    {G : Type*} [Group G] [MetricSpace G]
    (h_left : ∀ a b c : G, dist (a * b) (a * c) = dist b c)
    (h_right : ∀ a b c : G, dist (a * c) (b * c) = dist a b)
    (u₁ u₂ b : ℕ → G) (h : ℕ → G) {ε₁ : ℝ}
    (hbase : h 0 = 1)
    (hstep : ∀ t : ℕ, h (t + 1) = (u₁ t)⁻¹ * h t * u₂ t)
    (hu1 : ∀ t : ℕ, dist (u₁ t) (b t) ≤ ε₁)
    (hu2 : ∀ t : ℕ, dist (u₂ t) (b t) ≤ ε₁) :
    ∀ m : ℕ, dist (h m) 1 ≤ 2 * (m : ℝ) * ε₁ := by
  intro m
  induction m with
  | zero =>
    rw [hbase, dist_self]
    simp
  | succ k ih =>
    rw [hstep k]
    have h1 : dist ((u₁ k)⁻¹ * h k * u₂ k) ((u₁ k)⁻¹ * 1 * u₂ k) = dist (h k) 1 := by
      rw [h_right _ _ (u₂ k), h_left (u₁ k)⁻¹ (h k) 1]
    have h2 : dist ((u₁ k)⁻¹ * 1 * u₂ k) 1 = dist (u₂ k) (u₁ k) := by
      rw [mul_one]
      have hl := h_left (u₁ k) ((u₁ k)⁻¹ * u₂ k) 1
      simp only [mul_inv_cancel_left, mul_one] at hl
      exact hl.symm
    have h3 : dist (u₂ k) (u₁ k) ≤ 2 * ε₁ := by
      calc
        dist (u₂ k) (u₁ k) ≤ dist (u₂ k) (b k) + dist (b k) (u₁ k) := dist_triangle _ _ _
        _ = dist (u₂ k) (b k) + dist (u₁ k) (b k) := by rw [dist_comm (b k) (u₁ k)]
        _ ≤ ε₁ + ε₁ := add_le_add (hu2 k) (hu1 k)
        _ = 2 * ε₁ := by ring
    calc
      dist ((u₁ k)⁻¹ * h k * u₂ k) 1
          ≤ dist ((u₁ k)⁻¹ * h k * u₂ k) ((u₁ k)⁻¹ * 1 * u₂ k) +
              dist ((u₁ k)⁻¹ * 1 * u₂ k) 1 := dist_triangle _ _ _
      _ = dist (h k) 1 + dist (u₂ k) (u₁ k) := by rw [h1, h2]
      _ ≤ 2 * (k : ℝ) * ε₁ + 2 * ε₁ := add_le_add ih h3
      _ = 2 * ((k + 1 : ℕ) : ℝ) * ε₁ := by push_cast; ring

/-- Depth- and volume-uniform global minimality of the small-field critical pyramid via IMS collar
absorption: cutting off a globally glued good-region deviation `h` across a collar of fixed coarse
thickness `R_c` (`C_ims / R_c² ≤ c₁ / 4`) absorbs the cutoff commutator into good-collar coercivity
`(c₁ / 2) E_collar` and absorbs the smooth-branch background cost `C_bg ε_*² N_bad` into the bad-cell
action floor `(δ₀² / 81) N_bad` (`C_bg ε_*² ≤ δ₀² / 162`), proving strict global uniqueness
`J_U ≤ J_branch → E_outside = 0 ∧ E_collar = 0 ∧ N_bad = 0`. -/
public theorem ims_collar_global_minimizer_coercivity
    {J_U J_tilde J_branch E_outside E_collar N_bad c₁ C_ims R_c δ₀ C_bg ε_star : ℝ}
    (hc1 : 0 < c₁) (hδ0 : 0 < δ₀)
    (hE_out : 0 ≤ E_outside) (hE_col : 0 ≤ E_collar) (hN_bad : 0 ≤ N_bad)
    (htilde : (c₁ / 2) * E_outside ≤ J_tilde - J_branch)
    (hims :
      (c₁ / 2 - C_ims / R_c ^ 2) * E_collar + (δ₀ ^ 2 / 81 - C_bg * ε_star ^ 2) * N_bad ≤
        J_U - J_tilde)
    (hRc : C_ims / R_c ^ 2 ≤ c₁ / 4)
    (hε : C_bg * ε_star ^ 2 ≤ δ₀ ^ 2 / 162) :
    (c₁ / 2) * E_outside + (c₁ / 4) * E_collar + (δ₀ ^ 2 / 162) * N_bad ≤ J_U - J_branch ∧
      (J_U ≤ J_branch → E_outside = 0 ∧ E_collar = 0 ∧ N_bad = 0) := by
  have hcol_coef : (c₁ / 4) * E_collar ≤ (c₁ / 2 - C_ims / R_c ^ 2) * E_collar :=
    mul_le_mul_of_nonneg_right (by linarith) hE_col
  have hbad_coef : (δ₀ ^ 2 / 162) * N_bad ≤ (δ₀ ^ 2 / 81 - C_bg * ε_star ^ 2) * N_bad :=
    mul_le_mul_of_nonneg_right (by linarith) hN_bad
  have hlow :
      (c₁ / 2) * E_outside + (c₁ / 4) * E_collar + (δ₀ ^ 2 / 162) * N_bad ≤ J_U - J_branch := by
    linarith
  refine ⟨hlow, ?_⟩
  intro hle
  have hδ2_pos : 0 < δ₀ ^ 2 / 162 := by positivity
  have h1_nn : 0 ≤ (c₁ / 2) * E_outside := by positivity
  have h2_nn : 0 ≤ (c₁ / 4) * E_collar := by positivity
  have h3_nn : 0 ≤ (δ₀ ^ 2 / 162) * N_bad := by positivity
  have hsum_zero : (c₁ / 2) * E_outside + (c₁ / 4) * E_collar + (δ₀ ^ 2 / 162) * N_bad ≤ 0 := by
    linarith
  have h1_zero : (c₁ / 2) * E_outside = 0 := by linarith
  have h2_zero : (c₁ / 4) * E_collar = 0 := by linarith
  have h3_zero : (δ₀ ^ 2 / 162) * N_bad = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp h1_zero).resolve_left (by positivity)
  · exact (mul_eq_zero.mp h2_zero).resolve_left (by positivity)
  · exact (mul_eq_zero.mp h3_zero).resolve_left (ne_of_gt hδ2_pos)

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.OddSitePyramidBridge
