/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import Mathlib.Topology.MetricSpace.Bounded
public import TruthMines.Core.Analysis.EllipticPDE.Operator

/-!
# Classical Weak Maximum Principle, Comparison, Uniqueness, and `C⁰` Estimate

This module formalizes the classical weak maximum principle, comparison principle, uniqueness for
the classical Dirichlet problem, and the global `C⁰` a priori estimate for second-order linear
uniformly elliptic operators in non-divergence form, following Gilbarg and Trudinger,
*Elliptic Partial Differential Equations of Second Order* (Chapter 3, Theorems 3.1, 3.3, 3.7, and
Corollary 3.2).

No smoothness is assumed on the coefficients `A, b, c`: only strict ellipticity on `Ω`, a pointwise
bound on `‖b‖`, and the sign condition `c = 0` or `c ≤ 0`.

## Main results

* `weak_maximum_principle_zero` (Gilbarg–Trudinger, Theorem 3.1, `c = 0`): if `L u ≥ 0` on a
  bounded open set `Ω` with `c = 0`, then `u ≤ M` on `frontier Ω` implies `u ≤ M` on `closure Ω`.
* `weak_maximum_principle_nonpos` (Gilbarg–Trudinger, Theorem 3.1 / Corollary 3.2, `c ≤ 0`):
  if `L u ≥ 0` on `Ω` with `c ≤ 0`, `0 ≤ M`, and `u ≤ M` on `frontier Ω`, then `u ≤ M` on
  `closure Ω`.
* `comparison_principle` & `dirichlet_uniqueness` (Gilbarg–Trudinger, Corollary 3.2 & Theorem 3.3):
  comparison and uniqueness for classical solutions of `L u = f` with prescribed boundary data.
* `global_c0_estimate` (Gilbarg–Trudinger, Theorem 3.7): explicit `C⁰` a priori bound
  `|u x| ≤ M + ((exp ((B / λ + 1) * diam Ω) - 1) / λ) * F`.
* Direct specializations to Mathlib's `InnerProductSpace.HarmonicOnNhd` and
  `InnerProductSpace.HarmonicContOnCl`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open InnerProductSpace Laplacian Metric Set
open scoped InnerProductSpace Topology

namespace TruthMines.Core.Analysis.EllipticPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Strict differential inequality principles (no ellipticity constant needed) -/

/-- If `L u > 0` strictly on a bounded open set `Ω` with `c = 0` and symmetric positive
semidefinite principal symbol `A`, then any upper bound on `frontier Ω` holds on `closure Ω`. -/
theorem weak_maximum_principle_strict_zero (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u : E → ℝ} {M : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hsym : ∀ x ∈ Ω, (L.A x).IsSymmetric)
    (hpsd : ∀ x ∈ Ω, ∀ ξ : E, 0 ≤ ⟪L.A x ξ, ξ⟫_ℝ)
    (hc : ∀ x ∈ Ω, L.c x = 0)
    (hLu : ∀ x ∈ Ω, 0 < L.apply u x)
    (hbdry : ∀ y ∈ frontier Ω, u y ≤ M) :
    ∀ x ∈ closure Ω, u x ≤ M := by
  intro x hx
  have hcomp : IsCompact (closure Ω) := hbd.isCompact_closure
  obtain ⟨xm, hxm_mem, hxm_max⟩ := hcomp.exists_isMaxOn ⟨x, hx⟩ hcont
  by_cases hxm_in : xm ∈ Ω
  · exfalso
    have hlocal : IsLocalMax u xm := by
      have hnhds : closure Ω ∈ 𝓝 xm := Filter.mem_of_superset (hΩ.mem_nhds hxm_in) subset_closure
      exact hxm_max.isLocalMax hnhds
    have hcd : ContDiffAt ℝ 2 u xm := hu.contDiffAt (hΩ.mem_nhds hxm_in)
    have hle := L.apply_le_zeroOrder_of_isLocalMax hcd hlocal (hsym xm hxm_in) (hpsd xm hxm_in)
    rw [hc xm hxm_in, zero_mul] at hle
    linarith [hLu xm hxm_in]
  · have hxm_fr : xm ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨hxm_mem, hxm_in⟩
    exact le_trans (hxm_max hx) (hbdry xm hxm_fr)

/-! ### Weak Maximum Principle with `c = 0` (Gilbarg–Trudinger, Theorem 3.1) -/

/-- **Weak Maximum Principle (`c = 0`, Gilbarg–Trudinger Theorem 3.1):**
Let `Ω ⊆ E` be a bounded open set in a nontrivial finite-dimensional real inner product space,
`u ∈ C²(Ω) ∩ C⁰(closure Ω)`, and `L` be strictly elliptic on `Ω` with bounded drift `‖b‖ ≤ B` and
`c = 0`. If `L u ≥ 0` on `Ω` and `u ≤ M` on `frontier Ω`, then `u ≤ M` on `closure Ω`. -/
theorem weak_maximum_principle_zero [Nontrivial E] (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u : E → ℝ} {lam B M : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x = 0)
    (hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x)
    (hbdry : ∀ y ∈ frontier Ω, u y ≤ M) :
    ∀ x ∈ closure Ω, u x ≤ M := by
  intro x hx
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : E := ‖v₀‖⁻¹ • v₀
  have he_norm : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  let B' : ℝ := max B 0
  have hB'_nonneg : 0 ≤ B' := le_max_right B 0
  have hlam : 0 < lam := hell.1
  let γ : ℝ := B' / lam + 1
  have hγ_pos : 0 < γ := by positivity
  let φ : E → ℝ := fun z => Real.exp (γ * ⟪e, z⟫_ℝ)
  have hφ_cd : ContDiff ℝ 2 φ := SecondOrderLinearOperator.contDiff_exp_inner γ e
  have hφ_pos : ∀ z : E, 0 < φ z := fun z => Real.exp_pos _
  have hLφ_pos : ∀ z ∈ Ω, 0 < L.apply φ z := by
    intro z hz
    rw [L.apply_exp_inner γ e z (hell.isSymmetric_at hz), hc z hz, add_zero]
    have hquad : lam ≤ ⟪L.A z e, e⟫_ℝ := by
      have h := (hell.2 z hz).2 e
      simpa [he_norm] using h
    have hdrift : -(B') ≤ ⟪e, L.b z⟫_ℝ := by
      have hcs : |⟪e, L.b z⟫_ℝ| ≤ B' := by
        calc
          |⟪e, L.b z⟫_ℝ| ≤ ‖e‖ * ‖L.b z‖ := abs_real_inner_le_norm e (L.b z)
          _ = ‖L.b z‖ := by rw [he_norm, one_mul]
          _ ≤ B := hb z hz
          _ ≤ B' := le_max_left B 0
      linarith [(abs_le.mp hcs).1]
    have hcoeff_pos : 0 < γ ^ 2 * ⟪L.A z e, e⟫_ℝ + γ * ⟪e, L.b z⟫_ℝ := by
      have h1 : γ ^ 2 * lam ≤ γ ^ 2 * ⟪L.A z e, e⟫_ℝ :=
        mul_le_mul_of_nonneg_left hquad (sq_nonneg γ)
      have h2 : -(γ * B') ≤ γ * ⟪e, L.b z⟫_ℝ := by
        nlinarith
      have h3 : γ ^ 2 * lam - γ * B' = γ * lam := by
        have hlam_ne : lam ≠ 0 := hlam.ne'
        dsimp only [γ]
        field_simp
        ring
      have h4 : 0 < γ * lam := mul_pos hγ_pos hlam
      linarith
    exact mul_pos (hφ_pos z) hcoeff_pos
  have hcomp : IsCompact (closure Ω) := hbd.isCompact_closure
  obtain ⟨xK, _, hxK_max⟩ := hcomp.exists_isMaxOn ⟨x, hx⟩ hφ_cd.continuous.continuousOn
  let K : ℝ := φ xK
  have hK_pos : 0 < K := hφ_pos xK
  have hφ_le_K : ∀ z ∈ closure Ω, φ z ≤ K := fun z hz => hxK_max hz
  have hbound : ∀ ε : ℝ, 0 < ε → u x ≤ M + ε * K := by
    intro ε hε
    let w : E → ℝ := u + ε • φ
    have hw_cont : ContinuousOn w (closure Ω) :=
      hcont.add (continuousOn_const.mul hφ_cd.continuous.continuousOn)
    have hw_cd : ContDiffOn ℝ 2 w Ω :=
      hu.add (contDiffOn_const.mul hφ_cd.contDiffOn)
    have hw_pos : ∀ z ∈ Ω, 0 < L.apply w z := by
      intro z hz
      have huz : ContDiffAt ℝ 2 u z := hu.contDiffAt (hΩ.mem_nhds hz)
      have hφz : ContDiffAt ℝ 2 φ z := hφ_cd.contDiffAt
      have hεφz : ContDiffAt ℝ 2 (ε • φ) z := hφz.const_smul ε
      rw [L.apply_add huz hεφz, L.apply_smul ε hφz]
      have h1 := hLu z hz
      have h2 := mul_pos hε (hLφ_pos z hz)
      linarith
    have hw_bdry : ∀ y ∈ frontier Ω, w y ≤ M + ε * K := by
      intro y hy
      have hy_cl : y ∈ closure Ω := frontier_subset_closure hy
      change u y + ε * φ y ≤ M + ε * K
      have h1 : u y ≤ M := hbdry y hy
      have h2 : ε * φ y ≤ ε * K := mul_le_mul_of_nonneg_left (hφ_le_K y hy_cl) hε.le
      linarith
    have hw_x := weak_maximum_principle_strict_zero L hΩ hbd hw_cont hw_cd
      (fun z hz => hell.isSymmetric_at hz) (fun z hz => hell.nonneg_quadratic hz)
      hc hw_pos hw_bdry x hx
    change u x + ε * φ x ≤ M + ε * K at hw_x
    have hεφ_pos : 0 < ε * φ x := mul_pos hε (hφ_pos x)
    linarith
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (u x - M) / (2 * K)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) (by linarith)
  have hux := hbound ε hε_pos
  have hεK : ε * K = (u x - M) / 2 := by
    dsimp only [ε]
    field_simp [hK_pos.ne']
  linarith

/-- Every nonempty bounded open set in a nontrivial finite-dimensional inner product space has a
nonempty frontier. -/
theorem frontier_nonempty_of_isOpen_isBounded [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨x, hx⟩ := hne
  have hle := weak_maximum_principle_zero (laplacianOperator E) (u := fun _ => (0 : ℝ))
    (lam := 1) (B := 0) (M := -1) hΩ hbd continuousOn_const contDiffOn_const
    (SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn Ω)
    (fun _ _ => by simp [laplacianOperator])
    (fun _ _ => rfl)
    (fun _ _ => by simp [laplacianOperator])
    (fun y hy => by simp [hemp] at hy)
    x (subset_closure hx)
  norm_num at hle

/-- Attained-on-frontier form of the Weak Maximum Principle (`c = 0`): on a nonempty bounded open
set `Ω`, the maximum of `u` over `closure Ω` is attained at a point of `frontier Ω`. -/
theorem weak_maximum_principle_zero_exists_frontier [Nontrivial E]
    (L : SecondOrderLinearOperator E) {Ω : Set E} {u : E → ℝ} {lam B : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x = 0)
    (hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x) :
    ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u x ≤ u y := by
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isOpen_isBounded hΩ hbd hne
  have hfr_comp : IsCompact (frontier Ω) :=
    hbd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hy_fr, hy_max⟩ :=
    hfr_comp.exists_isMaxOn hfr_ne (hcont.mono frontier_subset_closure)
  refine ⟨y, hy_fr, fun x hx => ?_⟩
  exact weak_maximum_principle_zero L hΩ hbd hcont hu hell hb hc hLu
    (fun z hz => hy_max hz) x hx

/-- Supremum form of the Weak Maximum Principle (`c = 0`, Gilbarg–Trudinger Theorem 3.1). -/
theorem weak_maximum_principle_zero_sSup [Nontrivial E] (L : SecondOrderLinearOperator E)
    {Ω : Set E} {u : E → ℝ} {lam B : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x = 0)
    (hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x) :
    ∀ x ∈ closure Ω, u x ≤ sSup (u '' frontier Ω) := by
  obtain ⟨y, hy_fr, hy_max⟩ :=
    weak_maximum_principle_zero_exists_frontier L hΩ hbd hne hcont hu hell hb hc hLu
  have hfr_comp : IsCompact (frontier Ω) :=
    hbd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdd : BddAbove (u '' frontier Ω) :=
    (hfr_comp.image_of_continuousOn (hcont.mono frontier_subset_closure)).bddAbove
  intro x hx
  exact le_trans (hy_max x hx) (le_csSup hbdd ⟨y, hy_fr, rfl⟩)

/-- **Weak Minimum Principle (`c = 0`):** if `L u ≤ 0` on `Ω` with `c = 0` and `M ≤ u` on
`frontier Ω`, then `M ≤ u` on `closure Ω`. -/
theorem weak_minimum_principle_zero [Nontrivial E] (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u : E → ℝ} {lam B M : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x = 0)
    (hLu : ∀ x ∈ Ω, L.apply u x ≤ 0)
    (hbdry : ∀ y ∈ frontier Ω, M ≤ u y) :
    ∀ x ∈ closure Ω, M ≤ u x := by
  intro x hx
  have h := weak_maximum_principle_zero L (u := -u) (M := -M) hΩ hbd hcont.neg hu.neg hell hb hc
    (fun z hz => by rw [L.apply_neg]; linarith [hLu z hz])
    (fun y hy => by simp only [Pi.neg_apply]; linarith [hbdry y hy])
    x hx
  simp only [Pi.neg_apply] at h
  linarith

/-! ### Weak Maximum Principle with `c ≤ 0` (Gilbarg–Trudinger, Theorem 3.1 / Corollary 3.2) -/

/-- **Weak Maximum Principle (`c ≤ 0`, Gilbarg–Trudinger Corollary 3.2):**
If `L u ≥ 0` on a bounded open set `Ω` with `c ≤ 0` (no lower bound on `c` required), `0 ≤ M`,
and `u ≤ M` on `frontier Ω`, then `u ≤ M` on `closure Ω`. -/
theorem weak_maximum_principle_nonpos [Nontrivial E] (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u : E → ℝ} {lam B M : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0)
    (hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x)
    (hM : 0 ≤ M)
    (hbdry : ∀ y ∈ frontier Ω, u y ≤ M) :
    ∀ x ∈ closure Ω, u x ≤ M := by
  let Ωp : Set E := {z ∈ Ω | M < u z}
  have hΩp_sub : Ωp ⊆ Ω := fun _ hz => hz.1
  have hΩp_open : IsOpen Ωp := by
    have hcont_Ω : ContinuousOn u Ω := hcont.mono subset_closure
    exact hcont_Ω.isOpen_inter_preimage hΩ isOpen_Ioi
  have hΩp_bd : Bornology.IsBounded Ωp := hbd.subset hΩp_sub
  let L0 : SecondOrderLinearOperator E := ⟨L.A, L.b, fun _ => 0⟩
  have hL0_ell : L0.IsUniformlyEllipticOn Ωp lam :=
    ⟨hell.1, fun z hz => hell.2 z (hΩp_sub hz)⟩
  have hL0_apply : ∀ z ∈ Ωp, 0 ≤ L0.apply u z := by
    intro z hz
    have hcu : L.c z * u z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hc z hz.1) (le_trans hM hz.2.le)
    have hdiff : L0.apply u z = L.apply u z - L.c z * u z := by
      simp [SecondOrderLinearOperator.apply, SecondOrderLinearOperator.principalPart, L0]
    linarith [hLu z hz.1]
  have hΩp_bdry : ∀ y ∈ frontier Ωp, u y ≤ M := by
    intro y hy
    rw [frontier, hΩp_open.interior_eq] at hy
    have hy_cl : y ∈ closure Ω := closure_mono hΩp_sub hy.1
    by_cases hy_in : y ∈ Ω
    · by_contra hgt
      push Not at hgt
      exact hy.2 ⟨hy_in, hgt⟩
    · have hy_fr : y ∈ frontier Ω := by
        rw [frontier, hΩ.interior_eq]
        exact ⟨hy_cl, hy_in⟩
      exact hbdry y hy_fr
  have hΩp_le : ∀ z ∈ closure Ωp, u z ≤ M :=
    weak_maximum_principle_zero L0 hΩp_open hΩp_bd
      (hcont.mono (closure_mono hΩp_sub)) (hu.mono hΩp_sub)
      hL0_ell (fun z hz => hb z (hΩp_sub hz)) (fun _ _ => rfl) hL0_apply hΩp_bdry
  intro x hx
  by_cases hx_in : x ∈ Ω
  · by_contra hgt
    push Not at hgt
    have hx_p : x ∈ Ωp := ⟨hx_in, hgt⟩
    linarith [hΩp_le x (subset_closure hx_p)]
  · have hx_fr : x ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨hx, hx_in⟩
    exact hbdry x hx_fr

/-- Supremum form of the Weak Maximum Principle (`c ≤ 0`, Gilbarg–Trudinger Corollary 3.2):
`u x ≤ max 0 (sSup (u '' frontier Ω))` for all `x ∈ closure Ω`. -/
theorem weak_maximum_principle_nonpos_sSup [Nontrivial E] (L : SecondOrderLinearOperator E)
    {Ω : Set E} {u : E → ℝ} {lam B : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0)
    (hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x) :
    ∀ x ∈ closure Ω, u x ≤ max 0 (sSup (u '' frontier Ω)) := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hbd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdd : BddAbove (u '' frontier Ω) :=
    (hfr_comp.image_of_continuousOn (hcont.mono frontier_subset_closure)).bddAbove
  refine weak_maximum_principle_nonpos L hΩ hbd hcont hu hell hb hc hLu (le_max_left _ _) ?_
  intro y hy
  exact le_trans (le_csSup hbdd ⟨y, hy, rfl⟩) (le_max_right _ _)

/-- **Weak Minimum Principle (`c ≤ 0`):** if `L u ≤ 0` on `Ω` with `c ≤ 0`, `M ≤ 0`, and `M ≤ u`
on `frontier Ω`, then `M ≤ u` on `closure Ω`. -/
theorem weak_minimum_principle_nonpos [Nontrivial E] (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u : E → ℝ} {lam B M : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0)
    (hLu : ∀ x ∈ Ω, L.apply u x ≤ 0)
    (hM : M ≤ 0)
    (hbdry : ∀ y ∈ frontier Ω, M ≤ u y) :
    ∀ x ∈ closure Ω, M ≤ u x := by
  intro x hx
  have h := weak_maximum_principle_nonpos L (u := -u) (M := -M) hΩ hbd hcont.neg hu.neg hell hb hc
    (fun z hz => by rw [L.apply_neg]; linarith [hLu z hz])
    (by linarith)
    (fun y hy => by simp only [Pi.neg_apply]; linarith [hbdry y hy])
    x hx
  simp only [Pi.neg_apply] at h
  linarith

/-! ### Comparison Principle and Classical Dirichlet Uniqueness (GT Cor. 3.2 & Thm. 3.3) -/

/-- **Comparison Principle (Gilbarg–Trudinger, Corollary 3.2):**
If `c ≤ 0`, `L v ≤ L u` on `Ω`, and `u ≤ v` on `frontier Ω`, then `u ≤ v` on `closure Ω`. -/
theorem comparison_principle [Nontrivial E] (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u v : E → ℝ} {lam B : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0)
    (hL : ∀ x ∈ Ω, L.apply v x ≤ L.apply u x)
    (hbdry : ∀ y ∈ frontier Ω, u y ≤ v y) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  intro x hx
  have h := weak_maximum_principle_nonpos L (u := u - v) (M := 0) hΩ hbd
    (hu_cont.sub hv_cont) (hu.sub hv) hell hb hc
    (fun z hz => by
      rw [L.apply_sub (hu.contDiffAt (hΩ.mem_nhds hz)) (hv.contDiffAt (hΩ.mem_nhds hz))]
      linarith [hL z hz])
    le_rfl
    (fun y hy => by simp only [Pi.sub_apply]; linarith [hbdry y hy])
    x hx
  simp only [Pi.sub_apply] at h
  linarith

/-- **Classical Dirichlet Uniqueness (Gilbarg–Trudinger, Theorem 3.3):**
If `c ≤ 0`, `L u = L v` on `Ω`, and `u = v` on `frontier Ω`, then `u = v` on `closure Ω`. -/
theorem dirichlet_uniqueness [Nontrivial E] (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u v : E → ℝ} {lam B : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0)
    (hL : ∀ x ∈ Ω, L.apply u x = L.apply v x)
    (hbdry : ∀ y ∈ frontier Ω, u y = v y) :
    ∀ x ∈ closure Ω, u x = v x := by
  intro x hx
  apply le_antisymm
  · exact comparison_principle L hΩ hbd hu_cont hv_cont hu hv hell hb hc
      (fun z hz => (hL z hz).ge) (fun y hy => (hbdry y hy).le) x hx
  · exact comparison_principle L hΩ hbd hv_cont hu_cont hv hu hell hb hc
      (fun z hz => (hL z hz).le) (fun y hy => (hbdry y hy).ge) x hx

/-! ### Global `C⁰` A Priori Estimate (Gilbarg–Trudinger, Theorem 3.7) -/

/-- **Global `C⁰` A Priori Estimate (Gilbarg–Trudinger, Theorem 3.7):**
For `c ≤ 0`, `‖b‖ ≤ B` (`0 ≤ B`), `|u| ≤ M` on `frontier Ω`, and `|L u| ≤ F` on `Ω`, every
`x ∈ closure Ω` satisfies
`|u x| ≤ M + ((exp ((B / lam + 1) * diam Ω) - 1) / lam) * F`. -/
theorem global_c0_estimate [Nontrivial E] (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u : E → ℝ} {lam B M F : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hB : 0 ≤ B) (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0)
    (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hbdry : ∀ y ∈ frontier Ω, |u y| ≤ M)
    (hLu : ∀ x ∈ Ω, |L.apply u x| ≤ F) :
    ∀ x ∈ closure Ω,
      |u x| ≤ M + ((Real.exp ((B / lam + 1) * Metric.diam Ω) - 1) / lam) * F := by
  intro x hx
  by_cases hne : Ω.Nonempty
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    let e : E := ‖v₀‖⁻¹ • v₀
    have he_norm : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    let d : ℝ := Metric.diam Ω
    have hd_nonneg : 0 ≤ d := Metric.diam_nonneg
    have hcomp : IsCompact (closure Ω) := hbd.isCompact_closure
    have hinner_cont : Continuous (fun z : E => ⟪e, z⟫_ℝ) := (innerSL ℝ e).continuous
    obtain ⟨xmin, hxmin_cl, hxmin_min⟩ :=
      hcomp.exists_isMinOn ⟨x, hx⟩ hinner_cont.continuousOn
    let m : ℝ := ⟪e, xmin⟫_ℝ
    have hproj_ge : ∀ z ∈ closure Ω, 0 ≤ ⟪e, z⟫_ℝ - m := fun z hz => sub_nonneg.mpr (hxmin_min hz)
    have hproj_le : ∀ z ∈ closure Ω, ⟪e, z⟫_ℝ - m ≤ d := by
      intro z hz
      have hdist : dist z xmin ≤ d := by
        calc
          dist z xmin ≤ Metric.diam (closure Ω) :=
            Metric.dist_le_diam_of_mem hbd.closure hz hxmin_cl
          _ = d := Metric.diam_closure Ω
      calc
        ⟪e, z⟫_ℝ - m = ⟪e, z - xmin⟫_ℝ := by rw [inner_sub_right]
        _ ≤ |⟪e, z - xmin⟫_ℝ| := le_abs_self _
        _ ≤ ‖e‖ * ‖z - xmin‖ := abs_real_inner_le_norm e (z - xmin)
        _ = dist z xmin := by rw [he_norm, one_mul, dist_eq_norm]
        _ ≤ d := hdist
    have hlam : 0 < lam := hell.1
    let β : ℝ := B / lam + 1
    have hβ_pos : 0 < β := by positivity
    let φ : E → ℝ := fun z => Real.exp (β * ⟪e, z⟫_ℝ)
    let C0 : ℝ := M + (F / lam) * Real.exp (β * d)
    let a0 : ℝ := (F / lam) * Real.exp (-(β * m))
    let w : E → ℝ := fun z => C0 - a0 * φ z
    have hw_eq : ∀ z : E, w z = M + (F / lam) * (Real.exp (β * d) - Real.exp (β * (⟪e, z⟫_ℝ - m))) := by
      intro z
      dsimp only [w, C0, a0, φ]
      have hexp : Real.exp (-(β * m)) * Real.exp (β * ⟪e, z⟫_ℝ) = Real.exp (β * (⟪e, z⟫_ℝ - m)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith [show a0 * φ z = (F / lam) * Real.exp (β * (⟪e, z⟫_ℝ - m)) by
        dsimp only [a0, φ]; rw [mul_assoc, hexp]]
    have hw_ge_M : ∀ z ∈ closure Ω, M ≤ w z := by
      intro z hz
      rw [hw_eq z]
      have h1 : Real.exp (β * (⟪e, z⟫_ℝ - m)) ≤ Real.exp (β * d) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hproj_le z hz) hβ_pos.le)
      have h2 : 0 ≤ (F / lam) * (Real.exp (β * d) - Real.exp (β * (⟪e, z⟫_ℝ - m))) :=
        mul_nonneg (div_nonneg hF hlam.le) (sub_nonneg.mpr h1)
      linarith
    have hw_le_bound : ∀ z ∈ closure Ω,
        w z ≤ M + ((Real.exp (β * d) - 1) / lam) * F := by
      intro z hz
      rw [hw_eq z]
      have h1 : (1 : ℝ) ≤ Real.exp (β * (⟪e, z⟫_ℝ - m)) :=
        Real.one_le_exp (mul_nonneg hβ_pos.le (hproj_ge z hz))
      have h2 : (F / lam) * (Real.exp (β * d) - Real.exp (β * (⟪e, z⟫_ℝ - m))) ≤
          (F / lam) * (Real.exp (β * d) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hF hlam.le)
      have h3 : (F / lam) * (Real.exp (β * d) - 1) = ((Real.exp (β * d) - 1) / lam) * F := by
        ring
      linarith
    have hφ_cd : ContDiff ℝ 2 φ := SecondOrderLinearOperator.contDiff_exp_inner β e
    have hw_cd : ContDiff ℝ 2 w := contDiff_const.sub (contDiff_const.mul hφ_cd)
    have hLw : ∀ z ∈ Ω, L.apply w z ≤ -F := by
      intro z hz
      have hcd_c : ContDiffAt ℝ 2 (fun _ : E => C0) z := contDiffAt_const
      have hcd_aφ : ContDiffAt ℝ 2 (a0 • φ) z := hφ_cd.contDiffAt.const_smul a0
      have hsub : w = (fun _ => C0) - a0 • φ := rfl
      rw [hsub, L.apply_sub hcd_c hcd_aφ, L.apply_const, L.apply_smul a0 hφ_cd.contDiffAt,
        L.apply_exp_inner β e z (hell.isSymmetric_at hz)]
      have hrearr :
          L.c z * C0 -
            a0 * (φ z * (β ^ 2 * ⟪L.A z e, e⟫_ℝ + β * ⟪e, L.b z⟫_ℝ + L.c z)) =
          L.c z * w z -
            (F / lam) * Real.exp (β * (⟪e, z⟫_ℝ - m)) *
              (β ^ 2 * ⟪L.A z e, e⟫_ℝ + β * ⟪e, L.b z⟫_ℝ) := by
        have hexp : a0 * φ z = (F / lam) * Real.exp (β * (⟪e, z⟫_ℝ - m)) := by
          dsimp only [a0, φ]
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        have hwz : w z = C0 - a0 * φ z := rfl
        rw [hwz]
        linear_combination -(β ^ 2 * ⟪L.A z e, e⟫_ℝ + β * ⟪e, L.b z⟫_ℝ) * hexp
      rw [hrearr]
      have hcw : L.c z * w z ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hc z hz) (le_trans hM (hw_ge_M z (subset_closure hz)))
      have hquad : lam ≤ ⟪L.A z e, e⟫_ℝ := by
        have h := (hell.2 z hz).2 e
        simpa [he_norm] using h
      have hdrift : -B ≤ ⟪e, L.b z⟫_ℝ := by
        have hcs : |⟪e, L.b z⟫_ℝ| ≤ B := by
          calc
            |⟪e, L.b z⟫_ℝ| ≤ ‖e‖ * ‖L.b z‖ := abs_real_inner_le_norm e (L.b z)
            _ = ‖L.b z‖ := by rw [he_norm, one_mul]
            _ ≤ B := hb z hz
        linarith [(abs_le.mp hcs).1]
      have hpoly : lam ≤ β ^ 2 * ⟪L.A z e, e⟫_ℝ + β * ⟪e, L.b z⟫_ℝ := by
        have h1 : β ^ 2 * lam ≤ β ^ 2 * ⟪L.A z e, e⟫_ℝ :=
          mul_le_mul_of_nonneg_left hquad (sq_nonneg β)
        have h2 : -(β * B) ≤ β * ⟪e, L.b z⟫_ℝ := by nlinarith
        have h3 : β ^ 2 * lam - β * B = B + lam := by
          have hlam_ne : lam ≠ 0 := hlam.ne'
          dsimp only [β]
          field_simp
          ring
        linarith
      have hexp_ge : (1 : ℝ) ≤ Real.exp (β * (⟪e, z⟫_ℝ - m)) :=
        Real.one_le_exp (mul_nonneg hβ_pos.le (hproj_ge z (subset_closure hz)))
      have hprod : F ≤ (F / lam) * Real.exp (β * (⟪e, z⟫_ℝ - m)) *
          (β ^ 2 * ⟪L.A z e, e⟫_ℝ + β * ⟪e, L.b z⟫_ℝ) := by
        have hstep1 : (F / lam) * lam ≤ (F / lam) * Real.exp (β * (⟪e, z⟫_ℝ - m)) *
            (β ^ 2 * ⟪L.A z e, e⟫_ℝ + β * ⟪e, L.b z⟫_ℝ) := by
          have hmul1 : lam ≤ Real.exp (β * (⟪e, z⟫_ℝ - m)) *
              (β ^ 2 * ⟪L.A z e, e⟫_ℝ + β * ⟪e, L.b z⟫_ℝ) := by
            nlinarith
          have hmul2 := mul_le_mul_of_nonneg_left hmul1 (div_nonneg hF hlam.le)
          linarith
        have hcancel : (F / lam) * lam = F := div_mul_cancel₀ F hlam.ne'
        linarith
      linarith
    have hu_le_w : u x ≤ w x :=
      comparison_principle L hΩ hbd hcont hw_cd.continuous.continuousOn hu hw_cd.contDiffOn
        hell hb hc
        (fun z hz => le_trans (hLw z hz) (by linarith [(abs_le.mp (hLu z hz)).1]))
        (fun y hy => le_trans (le_trans (le_abs_self (u y)) (hbdry y hy))
          (hw_ge_M y (frontier_subset_closure hy)))
        x hx
    have hnegu_le_w : -u x ≤ w x :=
      comparison_principle L hΩ hbd hcont.neg hw_cd.continuous.continuousOn hu.neg hw_cd.contDiffOn
        hell hb hc
        (fun z hz => by
          rw [L.apply_neg]
          exact le_trans (hLw z hz) (by linarith [(abs_le.mp (hLu z hz)).2]))
        (fun y hy => by
          simp only [Pi.neg_apply]
          exact le_trans (le_trans (neg_le_abs (u y)) (hbdry y hy))
            (hw_ge_M y (frontier_subset_closure hy)))
        x hx
    exact le_trans (abs_le.mpr ⟨by linarith, hu_le_w⟩) (hw_le_bound x hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hx

/-! ### Direct Specializations to Mathlib's `InnerProductSpace.HarmonicOnNhd` -/

/-- Weak Maximum Principle for harmonic functions (`InnerProductSpace.HarmonicOnNhd`). -/
theorem harmonicOnNhd_weak_maximum_principle [Nontrivial E] {Ω : Set E} {u : E → ℝ} {M : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    (hbdry : ∀ y ∈ frontier Ω, u y ≤ M) :
    ∀ x ∈ closure Ω, u x ≤ M :=
  weak_maximum_principle_zero (laplacianOperator E) (lam := 1) (B := 0) hΩ hbd hcont
    hu.contDiffOn (SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn Ω)
    (fun _ _ => by simp [laplacianOperator])
    (fun _ _ => rfl)
    (fun z hz => by
      rw [SecondOrderLinearOperator.laplacianOperator_apply, (hu z hz).2.self_of_nhds]
      simp)
    hbdry

/-- Weak Minimum Principle for harmonic functions (`InnerProductSpace.HarmonicOnNhd`). -/
theorem harmonicOnNhd_weak_minimum_principle [Nontrivial E] {Ω : Set E} {u : E → ℝ} {M : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    (hbdry : ∀ y ∈ frontier Ω, M ≤ u y) :
    ∀ x ∈ closure Ω, M ≤ u x :=
  weak_minimum_principle_zero (laplacianOperator E) (lam := 1) (B := 0) hΩ hbd hcont
    hu.contDiffOn (SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn Ω)
    (fun _ _ => by simp [laplacianOperator])
    (fun _ _ => rfl)
    (fun z hz => by
      rw [SecondOrderLinearOperator.laplacianOperator_apply, (hu z hz).2.self_of_nhds]
      simp)
    hbdry

/-- Weak Maximum Principle for `InnerProductSpace.HarmonicContOnCl`. -/
theorem harmonicContOnCl_weak_maximum_principle [Nontrivial E] {Ω : Set E} {u : E → ℝ} {M : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hu : HarmonicContOnCl u Ω) (hbdry : ∀ y ∈ frontier Ω, u y ≤ M) :
    ∀ x ∈ closure Ω, u x ≤ M :=
  harmonicOnNhd_weak_maximum_principle hΩ hbd hu.continuousOn hu.harmonicOnNhd hbdry

/-- Classical Dirichlet uniqueness for harmonic functions (`InnerProductSpace.HarmonicOnNhd`). -/
theorem harmonicOnNhd_dirichlet_uniqueness [Nontrivial E] {Ω : Set E} {u v : E → ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu : HarmonicOnNhd u Ω) (hv : HarmonicOnNhd v Ω)
    (hbdry : ∀ y ∈ frontier Ω, u y = v y) :
    ∀ x ∈ closure Ω, u x = v x :=
  dirichlet_uniqueness (laplacianOperator E) (lam := 1) (B := 0) hΩ hbd hu_cont hv_cont
    hu.contDiffOn hv.contDiffOn
    (SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn Ω)
    (fun _ _ => by simp [laplacianOperator])
    (fun _ _ => le_rfl)
    (fun z hz => by
      rw [SecondOrderLinearOperator.laplacianOperator_apply,
        SecondOrderLinearOperator.laplacianOperator_apply,
        (hu z hz).2.self_of_nhds, (hv z hz).2.self_of_nhds])
    hbdry

/-- Classical Dirichlet uniqueness for `InnerProductSpace.HarmonicContOnCl`. -/
theorem harmonicContOnCl_dirichlet_uniqueness [Nontrivial E] {Ω : Set E} {u v : E → ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hu : HarmonicContOnCl u Ω) (hv : HarmonicContOnCl v Ω)
    (hbdry : ∀ y ∈ frontier Ω, u y = v y) :
    ∀ x ∈ closure Ω, u x = v x :=
  harmonicOnNhd_dirichlet_uniqueness hΩ hbd hu.continuousOn hv.continuousOn
    hu.harmonicOnNhd hv.harmonicOnNhd hbdry

/-- Global `C⁰` a priori estimate for Poisson's equation `Δ u = f`:
`|u x| ≤ M + (exp (diam Ω) - 1) * F`. -/
theorem laplacian_global_c0_estimate [Nontrivial E] {Ω : Set E} {u : E → ℝ} {M F : ℝ}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hbdry : ∀ y ∈ frontier Ω, |u y| ≤ M)
    (hΔ : ∀ x ∈ Ω, |Δ u x| ≤ F) :
    ∀ x ∈ closure Ω, |u x| ≤ M + (Real.exp (Metric.diam Ω) - 1) * F := by
  intro x hx
  have h := global_c0_estimate (laplacianOperator E) (lam := 1) (B := 0) hΩ hbd hcont hu
    (SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn Ω)
    le_rfl (fun _ _ => by simp [laplacianOperator]) (fun _ _ => le_rfl)
    hM hF hbdry
    (fun z hz => by simpa [SecondOrderLinearOperator.laplacianOperator_apply] using hΔ z hz)
    x hx
  simpa using h

end TruthMines.Core.Analysis.EllipticPDE
