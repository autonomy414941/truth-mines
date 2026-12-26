/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.BrinkmannAndAxisymVacuum

/-!
# Universal Structural No-Go Theorem for Smooth and Polygonal V-Valley `T`-Invariant `C²` Carleman Sweeps

Establishes the compact contact-extremum obstruction for `T`-invariant (`∂₀ f_i = 0`),
azimuthally periodic `C²` Carleman weight families `{f_i}_{i ∈ s_idx}` along any quotient-periodic
zero-energy 4D null geodesic `γ : ℝ → Ω` (requiring **no** axisymmetry `∂₁ f_i = 0` on the weights),
together with automatic `t`-shift invariance and `ℤ`-azimuthal periodicity on `photonTorusDomain4`,
reducing **`Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus`** to the explicit
`n = 1` closed-form photon-torus null geodesic.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff Real

namespace TruthMines.Results.VacuumPhotonTorusCarlemanObstruction

/-! ### 1. Exact First and Second Derivatives of `f ∘ γ` Along a Zero-Energy 4D Null Geodesic -/

private lemma vec4_eq_sum_basisVec4 (v : Vec4) :
    v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
  ext ν
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply_ite]
  fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]

private lemma clm_apply_eq_sum_basisVec4 (L : Vec4 →L[ℝ] ℝ) (v : Vec4) :
    L v = ∑ μ : Fin 4, v μ * L (basisVec4 μ) := by
  conv_lhs => rw [vec4_eq_sum_basisVec4 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [L.map_smul, smul_eq_mul]

/-- First derivative `(f ∘ γ)'(s) = dirDeriv4 f (γ s) (deriv γ s)` along a smooth curve `γ : ℝ → Ω`. -/
lemma hasDerivAt_comp_zeroEnergyNullGeodesic4 {g : Sym2Field4} {Ω : Set Vec4} {γ : ℝ → Vec4}
    {f : Vec4 → ℝ} (hΩ : IsOpen Ω) (hγ : IsZeroEnergyNullGeodesic4 g stationaryVec4 Ω γ)
    (hf : ContDiffOn ℝ 2 f Ω) (s : ℝ) :
    HasDerivAt (fun u => f (γ u)) (dirDeriv4 f (γ s) (deriv γ s)) s := by
  have hγ_d : HasDerivAt γ (deriv γ s) s :=
    (hγ.smooth.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hf_d : DifferentiableAt ℝ f (γ s) :=
    ((hf.contDiffAt (hΩ.mem_nhds (hγ.mem_domain s))).of_le (by norm_num)).differentiableAt
      one_ne_zero
  have hc : HasDerivAt (fun u => f (γ u)) (fderiv ℝ f (γ s) (deriv γ s)) s :=
    hf_d.hasFDerivAt.comp_hasDerivAt s hγ_d
  have heq : fderiv ℝ f (γ s) (deriv γ s) = dirDeriv4 f (γ s) (deriv γ s) := by
    rw [clm_apply_eq_sum_basisVec4 (fderiv ℝ f (γ s)) (deriv γ s)]
    rfl
  rwa [heq] at hc

/-- Second derivative `(f ∘ γ)''(s) = covHessianQuad4 g f (γ s) (deriv γ s)` along any affine
geodesic `γ` satisfying `IsZeroEnergyNullGeodesic4 g stationaryVec4 Ω γ`. -/
lemma hasDerivAt_dirDeriv4_zeroEnergyNullGeodesic4 {g : Sym2Field4} {Ω : Set Vec4} {γ : ℝ → Vec4}
    {f : Vec4 → ℝ} (hΩ : IsOpen Ω) (hγ : IsZeroEnergyNullGeodesic4 g stationaryVec4 Ω γ)
    (hf : ContDiffOn ℝ 2 f Ω) (s : ℝ) :
    HasDerivAt (fun u => dirDeriv4 f (γ u) (deriv γ u))
      (covHessianQuad4 g f (γ s) (deriv γ s)) s := by
  have hγ_d : HasDerivAt γ (deriv γ s) s :=
    (hγ.smooth.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hf_c2 : ContDiffAt ℝ 2 f (γ s) :=
    hf.contDiffAt (hΩ.mem_nhds (hγ.mem_domain s))
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ f) (γ s) :=
    hf_c2.fderiv_right (m := 1) (by norm_num)
  have hpd_d : ∀ ν : Fin 4,
      HasDerivAt (fun u => pderiv4 ν f (γ u))
        (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 ν f) (γ s)) s := by
    intro ν
    have hdν : DifferentiableAt ℝ (pderiv4 ν f) (γ s) :=
      (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).contDiff.contDiffAt.comp (γ s)
        hfd_c1)).differentiableAt one_ne_zero
    have hc := hdν.hasFDerivAt.comp_hasDerivAt s hγ_d
    have heq : fderiv ℝ (pderiv4 ν f) (γ s) (deriv γ s) =
        ∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 ν f) (γ s) := by
      rw [clm_apply_eq_sum_basisVec4 (fderiv ℝ (pderiv4 ν f) (γ s)) (deriv γ s)]
      rfl
    rwa [heq] at hc
  have hterm : ∀ ν : Fin 4,
      HasDerivAt (fun u => deriv γ u ν * pderiv4 ν f (γ u))
        ((-∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (γ s) ν α β * deriv γ s α * deriv γ s β) * pderiv4 ν f (γ s) +
          deriv γ s ν * (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 ν f) (γ s))) s :=
    fun ν => (hγ.geodesic_ode s ν).mul (hpd_d ν)
  have hsum4 :
      HasDerivAt
        (fun u =>
          (deriv γ u 0 * pderiv4 0 f (γ u) + deriv γ u 1 * pderiv4 1 f (γ u)) +
            deriv γ u 2 * pderiv4 2 f (γ u) + deriv γ u 3 * pderiv4 3 f (γ u))
        ((((-∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (γ s) 0 α β * deriv γ s α * deriv γ s β) * pderiv4 0 f (γ s) +
            deriv γ s 0 * (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 0 f) (γ s))) +
          ((-∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (γ s) 1 α β * deriv γ s α * deriv γ s β) * pderiv4 1 f (γ s) +
            deriv γ s 1 * (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 1 f) (γ s)))) +
          ((-∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (γ s) 2 α β * deriv γ s α * deriv γ s β) * pderiv4 2 f (γ s) +
            deriv γ s 2 * (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 2 f) (γ s))) +
          ((-∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (γ s) 3 α β * deriv γ s α * deriv γ s β) * pderiv4 3 f (γ s) +
            deriv γ s 3 * (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 3 f) (γ s)))) s :=
    (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
  have hfn_eq :
      (fun u => dirDeriv4 f (γ u) (deriv γ u)) =
        fun u =>
          (deriv γ u 0 * pderiv4 0 f (γ u) + deriv γ u 1 * pderiv4 1 f (γ u)) +
            deriv γ u 2 * pderiv4 2 f (γ u) + deriv γ u 3 * pderiv4 3 f (γ u) := by
    funext u
    unfold dirDeriv4
    simp only [Fin.sum_univ_four, Fin.isValue]
  have hval_eq :
      ((((-∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (γ s) 0 α β * deriv γ s α * deriv γ s β) * pderiv4 0 f (γ s) +
          deriv γ s 0 * (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 0 f) (γ s))) +
        ((-∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (γ s) 1 α β * deriv γ s α * deriv γ s β) * pderiv4 1 f (γ s) +
          deriv γ s 1 * (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 1 f) (γ s)))) +
        ((-∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (γ s) 2 α β * deriv γ s α * deriv γ s β) * pderiv4 2 f (γ s) +
          deriv γ s 2 * (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 2 f) (γ s))) +
        ((-∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (γ s) 3 α β * deriv γ s α * deriv γ s β) * pderiv4 3 f (γ s) +
          deriv γ s 3 * (∑ μ : Fin 4, deriv γ s μ * pderiv4 μ (pderiv4 3 f) (γ s)))) =
      covHessianQuad4 g f (γ s) (deriv γ s) := by
    unfold covHessianQuad4
    simp only [Fin.sum_univ_four, Fin.isValue]
    ring
  rw [hfn_eq]
  rwa [hval_eq] at hsum4

/-! ### 2. Periodic Compact Maximum, Finite Envelope Attainment, and Second-Derivative Test -/

private lemma mean_value_via_rolle {a b : ℝ} {φ φ' : ℝ → ℝ}
    (hab : a < b) (hd : ∀ u : ℝ, HasDerivAt φ (φ' u) u) :
    ∃ ξ ∈ Ioo a b, φ' ξ = (φ b - φ a) / (b - a) := by
  let m : ℝ := (φ b - φ a) / (b - a)
  let ψ : ℝ → ℝ := fun u => φ u - φ a - m * (u - a)
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hd_ψ : ∀ u : ℝ, HasDerivAt ψ (φ' u - m) u := by
    intro u
    have h1 : HasDerivAt (fun v => φ v - φ a) (φ' u) u := (hd u).sub_const (φ a)
    have h2 : HasDerivAt (fun v => m * (v - a)) m u := by
      have hlin := ((hasDerivAt_id u).sub_const a).const_mul m
      rwa [mul_one] at hlin
    exact h1.sub h2
  have hcont_ψ : ContinuousOn ψ (Icc a b) :=
    fun u _ => (hd_ψ u).continuousAt.continuousWithinAt
  have heq_ψ : ψ a = ψ b := by
    dsimp only [ψ, m]
    field_simp [hba_ne]
    ring
  obtain ⟨ξ, hξ, hzero⟩ :=
    exists_hasDerivAt_eq_zero hab hcont_ψ heq_ψ (fun u _ => hd_ψ u)
  exact ⟨ξ, hξ, sub_eq_zero.mp hzero⟩

private lemma deriv_zero_and_second_deriv_nonpos_of_global_max
    {φ φ' : ℝ → ℝ} {φ'' s_star : ℝ}
    (hmax : ∀ s : ℝ, φ s ≤ φ s_star)
    (hd1 : ∀ s : ℝ, HasDerivAt φ (φ' s) s)
    (hd2 : HasDerivAt φ' φ'' s_star) :
    φ' s_star = 0 ∧ φ'' ≤ 0 := by
  have hloc : IsLocalMax φ s_star := Filter.Eventually.of_forall hmax
  have h0 : φ' s_star = 0 := hloc.hasDerivAt_eq_zero (hd1 s_star)
  refine ⟨h0, ?_⟩
  by_contra hpos_neg
  have hpos : 0 < φ'' := lt_of_not_ge hpos_neg
  have hfd2 : HasFDerivAt φ' (φ'' • ContinuousLinearMap.id ℝ ℝ) s_star := by
    refine hd2.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change v * φ'' = φ'' * v
    exact mul_comm v φ''
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.eventually_nhds_iff.mp (hfd2.isLittleO.bound (half_pos hpos))
  let b : ℝ := s_star + ε / 2
  have hab : s_star < b := by dsimp only [b]; linarith
  obtain ⟨ξ, hξ, hslope⟩ := mean_value_via_rolle hab hd1
  have hξ_pos : 0 < ξ - s_star := sub_pos.mpr hξ.1
  have hξ_lt : ξ - s_star < ε := by
    have hlt2 : ξ < s_star + ε / 2 := hξ.2
    linarith
  have hdist : dist ξ s_star < ε := by
    rw [Real.dist_eq, abs_of_pos hξ_pos]
    exact hξ_lt
  have hbnd := hε hdist
  change ‖φ' ξ - φ' s_star - φ'' * (ξ - s_star)‖ ≤ (φ'' / 2) * ‖ξ - s_star‖ at hbnd
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hξ_pos] at hbnd
  have hlow : -(φ'' / 2 * (ξ - s_star)) ≤ φ' ξ - φ'' * (ξ - s_star) := (abs_le.mp hbnd).1
  have hφ'_pos : 0 < φ' ξ := by nlinarith
  have hφ'_nonpos : φ' ξ ≤ 0 := by
    rw [hslope]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax b)) (sub_pos.mpr hab).le
  linarith

private lemma finset_sup'_continuous_and_attained {ι : Type} (s_idx : Finset ι)
    (hs : s_idx.Nonempty) (G : ι → ℝ → ℝ) (hG : ∀ i ∈ s_idx, Continuous (G i)) :
    Continuous (fun s : ℝ => s_idx.sup' hs (fun i => G i s)) ∧
    ∀ s : ℝ, ∃ i ∈ s_idx, s_idx.sup' hs (fun j => G j s) = G i s := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    exact ⟨hG a (Finset.mem_singleton_self a),
      fun s => ⟨a, Finset.mem_singleton_self a, rfl⟩⟩
  | cons a t hat ht ih =>
    have hGa : Continuous (G a) := hG a (Finset.mem_cons_self a t)
    have hGt : ∀ i ∈ t, Continuous (G i) :=
      fun i hi => hG i (Finset.mem_cons_of_mem hi)
    obtain ⟨hcont_t, hatt_t⟩ := ih hGt
    constructor
    · have hfn : (fun s : ℝ => (Finset.cons a t hat).sup' (Finset.cons_nonempty hat)
          (fun i => G i s)) =
          fun s : ℝ => max (G a s) (t.sup' ht (fun i => G i s)) := by
        funext s
        rw [Finset.sup'_cons ht]
      rw [hfn]
      exact hGa.max hcont_t
    · intro s
      rw [Finset.sup'_cons ht]
      rcases le_total (G a s) (t.sup' ht (fun i => G i s)) with hle | hle
      · obtain ⟨i, hi, hi_eq⟩ := hatt_t s
        refine ⟨i, Finset.mem_cons_of_mem hi, ?_⟩
        rw [sup_of_le_right hle, hi_eq]
      · refine ⟨a, Finset.mem_cons_self a t, ?_⟩
        exact sup_of_le_left hle

private lemma periodic_int_mul {F : ℝ → ℝ} {S : ℝ} (hper : ∀ s : ℝ, F (s + S) = F s) :
    ∀ (m : ℤ) (s : ℝ), F (s + (m : ℝ) * S) = F s := by
  intro m
  induction m using Int.induction_on with
  | zero =>
    intro s; rw [Int.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    intro s
    simp only [Int.cast_natCast] at ih
    have hstep : s + (((k : ℤ) + 1 : ℤ) : ℝ) * S = (s + (k : ℝ) * S) + S := by
      push_cast; ring
    rw [hstep, hper, ih]
  | pred k ih =>
    intro s
    simp only [Int.cast_neg, Int.cast_natCast] at ih
    have hstep : (s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * S) + S = s + -(k : ℝ) * S := by
      push_cast; ring
    rw [← hper (s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * S), hstep, ih]

private lemma exists_global_max_of_periodic {F : ℝ → ℝ} {S_per : ℝ}
    (hS : 0 < S_per) (hcont : Continuous F) (hper : ∀ s : ℝ, F (s + S_per) = F s) :
    ∃ s_star ∈ Icc (0 : ℝ) S_per, ∀ s : ℝ, F s ≤ F s_star := by
  obtain ⟨s_star, hs_mem, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS.le) hcont.continuousOn
  refine ⟨s_star, hs_mem, fun s => ?_⟩
  let m : ℤ := ⌊s / S_per⌋
  let u : ℝ := s - (m : ℝ) * S_per
  have hs_eq : s = u + (m : ℝ) * S_per := by dsimp only [u]; ring
  have hu0 : 0 ≤ u := by
    have hfl : (m : ℝ) ≤ s / S_per := Int.floor_le (s / S_per)
    have hmul : (m : ℝ) * S_per ≤ s := (le_div_iff₀ hS).mp hfl
    dsimp only [u]; linarith
  have huS : u ≤ S_per := by
    have hfl : s / S_per < (m : ℝ) + 1 := Int.lt_floor_add_one (s / S_per)
    have hmul : s < ((m : ℝ) + 1) * S_per := (div_lt_iff₀ hS).mp hfl
    dsimp only [u]; linarith
  rw [hs_eq, periodic_int_mul hper m u]
  exact hs_max ⟨hu0, huS⟩

/-! ### 3. General Stationary 4D Contact-Extremum Carleman Obstruction (Part 1 of Claim 4) -/

theorem general_contact_extremum_carleman_obstruction
    (g : Sym2Field4) (Ω : Set Vec4) (P S_per : ℝ) (γ : ℝ → Vec4)
    (hΩ : IsOpen Ω) (hS : 0 < S_per)
    (hγ : IsZeroEnergyNullGeodesic4 g stationaryVec4 Ω γ)
    (hclose : ∃ (Δt : ℝ) (k : ℤ), ∀ s : ℝ,
      γ (s + S_per) = γ s + Δt • basisVec4 0 + ((k : ℝ) * P) • basisVec4 1)
    {ι : Type} (s_idx : Finset ι) (hs : s_idx.Nonempty)
    (f : ι → Vec4 → ℝ)
    (hf_c2 : ∀ i ∈ s_idx, ContDiffOn ℝ 2 (f i) Ω)
    (_hf_p0 : ∀ i ∈ s_idx, ∀ x ∈ Ω, pderiv4 0 (f i) x = 0)
    (hf_az : ∀ i ∈ s_idx, ∀ x ∈ Ω, ∀ m : ℤ,
      azimuthalShift4 ((m : ℝ) * P) x ∈ Ω ∧
      f i (azimuthalShift4 ((m : ℝ) * P) x) = f i x)
    (hf_t : ∀ i ∈ s_idx, ∀ x ∈ Ω, ∀ t : ℝ,
      x + t • basisVec4 0 ∈ Ω ∧ f i (x + t • basisVec4 0) = f i x) :
    ∃ i_star ∈ s_idx, ∃ s_star ∈ Icc (0 : ℝ) S_per,
      let p_star := γ s_star
      let L_star := deriv γ s_star
      p_star ∈ Ω ∧
      L_star ≠ 0 ∧
      0 < dirDeriv4 temporalCoord4 p_star L_star ∧
      quadForm4 (g p_star) L_star = 0 ∧
      bilinForm4 (g p_star) (stationaryVec4 p_star) L_star = 0 ∧
      (∀ i ∈ s_idx, f i p_star ≤ f i_star p_star) ∧
      (∀ s : ℝ, ∀ i ∈ s_idx, f i (γ s) ≤ f i_star p_star) ∧
      dirDeriv4 (f i_star) p_star L_star = 0 ∧
      covHessianQuad4 g (f i_star) p_star L_star ≤ 0 := by
  obtain ⟨Δt, k, hγ_per⟩ := hclose
  have hfi_per : ∀ i ∈ s_idx, ∀ s : ℝ, f i (γ (s + S_per)) = f i (γ s) := by
    intro i hi s
    have hx : γ s ∈ Ω := hγ.mem_domain s
    obtain ⟨hx_t, hft⟩ := hf_t i hi (γ s) hx Δt
    have hshift_eq :
        γ s + Δt • basisVec4 0 + ((k : ℝ) * P) • basisVec4 1 =
          azimuthalShift4 ((k : ℝ) * P) (γ s + Δt • basisVec4 0) := rfl
    rw [hγ_per s, hshift_eq, (hf_az i hi (γ s + Δt • basisVec4 0) hx_t k).2, hft]
  have hfi_cont : ∀ i ∈ s_idx, Continuous (fun s : ℝ => f i (γ s)) := by
    intro i hi
    exact continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_comp_zeroEnergyNullGeodesic4 hΩ hγ (hf_c2 i hi) s).continuousAt
  obtain ⟨hF_cont, hF_att⟩ :=
    finset_sup'_continuous_and_attained s_idx hs (fun i s => f i (γ s)) hfi_cont
  have hF_per : ∀ s : ℝ,
      s_idx.sup' hs (fun i => f i (γ (s + S_per))) =
        s_idx.sup' hs (fun i => f i (γ s)) := by
    intro s
    exact Finset.sup'_congr hs rfl fun i hi => hfi_per i hi s
  obtain ⟨s_star, hs_mem, hF_max⟩ := exists_global_max_of_periodic hS hF_cont hF_per
  obtain ⟨i_star, hi_mem, hi_eq⟩ := hF_att s_star
  have h_env_all : ∀ s : ℝ, ∀ i ∈ s_idx, f i (γ s) ≤ f i_star (γ s_star) := by
    intro s i hi
    calc f i (γ s)
        ≤ s_idx.sup' hs (fun j => f j (γ s)) :=
          Finset.le_sup' (fun j => f j (γ s)) hi
      _ ≤ s_idx.sup' hs (fun j => f j (γ s_star)) := hF_max s
      _ = f i_star (γ s_star) := hi_eq
  obtain ⟨hdir0, hhess_nonpos⟩ :=
    deriv_zero_and_second_deriv_nonpos_of_global_max
      (φ := fun s => f i_star (γ s))
      (φ' := fun s => dirDeriv4 (f i_star) (γ s) (deriv γ s))
      (φ'' := covHessianQuad4 g (f i_star) (γ s_star) (deriv γ s_star))
      (s_star := s_star)
      (fun s => h_env_all s i_star hi_mem)
      (hasDerivAt_comp_zeroEnergyNullGeodesic4 hΩ hγ (hf_c2 i_star hi_mem))
      (hasDerivAt_dirDeriv4_zeroEnergyNullGeodesic4 hΩ hγ (hf_c2 i_star hi_mem) s_star)
  exact ⟨i_star, hi_mem, s_star, hs_mem,
    hγ.mem_domain s_star,
    hγ.deriv_ne_zero s_star,
    hγ.future_directed s_star,
    hγ.null_tangent s_star,
    hγ.zero_energy s_star,
    fun i hi => h_env_all s_star i hi,
    h_env_all,
    hdir0,
    hhess_nonpos⟩

/-! ### 4. Cylindrical Shift Invariance and Pure-Vacuum Photon-Torus Reduction (Part 2 of Claim 4) -/

lemma isOpen_unitDisk2 : IsOpen unitDisk2 :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

lemma isOpen_photonTorusDomain4 : IsOpen photonTorusDomain4 :=
  isOpen_planarCylinder4 isOpen_unitDisk2

lemma stationary_shift_invariant_of_pderiv4_zero_on_photonTorusDomain4
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ 2 f photonTorusDomain4)
    (hp0 : ∀ x ∈ photonTorusDomain4, pderiv4 0 f x = 0)
    {x : Vec4} (hx : x ∈ photonTorusDomain4) (t : ℝ) :
    x + t • basisVec4 0 ∈ photonTorusDomain4 ∧ f (x + t • basisVec4 0) = f x := by
  have hmem : ∀ u : ℝ, x + u • basisVec4 0 ∈ photonTorusDomain4 := by
    intro u
    change ((x + u • basisVec4 0) 2, (x + u • basisVec4 0) 3) ∈ unitDisk2
    have h2 : (x + u • basisVec4 0) 2 = x 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    have h3 : (x + u • basisVec4 0) 3 = x 3 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    rw [h2, h3]
    exact hx
  refine ⟨hmem t, ?_⟩
  let φ : ℝ → ℝ := fun u => f (x + u • basisVec4 0)
  have hd_φ : ∀ u : ℝ, HasDerivAt φ 0 u := by
    intro u
    have hline : HasDerivAt (fun v : ℝ => x + v • basisVec4 0) (basisVec4 0) u := by
      have h1 := ((hasDerivAt_id u).smul_const (basisVec4 0)).const_add x
      rwa [one_smul] at h1
    have hfd : DifferentiableAt ℝ f (x + u • basisVec4 0) :=
      ((hf.contDiffAt (isOpen_photonTorusDomain4.mem_nhds (hmem u))).of_le
        (by norm_num)).differentiableAt one_ne_zero
    have hc := hfd.hasFDerivAt.comp_hasDerivAt u hline
    change HasDerivAt φ (fderiv ℝ f (x + u • basisVec4 0) (basisVec4 0)) u at hc
    have hz : fderiv ℝ f (x + u • basisVec4 0) (basisVec4 0) = 0 :=
      hp0 (x + u • basisVec4 0) (hmem u)
    rwa [hz] at hc
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · obtain ⟨ξ, -, hslope⟩ := mean_value_via_rolle hlt hd_φ
    have hsub : φ 0 - φ t = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right
      (sub_ne_zero.mpr hlt.ne')
    have h0_eq : φ 0 = f x := by dsimp only [φ]; rw [zero_smul, add_zero]
    linarith
  · rw [zero_smul, add_zero]
  · obtain ⟨ξ, -, hslope⟩ := mean_value_via_rolle hgt hd_φ
    have hsub : φ t - φ 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right
      (sub_ne_zero.mpr hgt.ne')
    have h0_eq : φ 0 = f x := by dsimp only [φ]; rw [zero_smul, add_zero]
    linarith

lemma azimuthalShift4_int_periodic_on_photonTorusDomain4
    {P : ℝ} {f : Vec4 → ℝ} (hper : IsAzimuthallyPeriodicOn4 P photonTorusDomain4 f)
    {x : Vec4} (hx_mem : x ∈ photonTorusDomain4) (m : ℤ) :
    azimuthalShift4 ((m : ℝ) * P) x ∈ photonTorusDomain4 ∧
    f (azimuthalShift4 ((m : ℝ) * P) x) = f x := by
  have hmem_all : ∀ a : ℝ, azimuthalShift4 a x ∈ photonTorusDomain4 := by
    intro a
    change ((azimuthalShift4 a x) 2, (azimuthalShift4 a x) 3) ∈ unitDisk2
    have h2 : (azimuthalShift4 a x) 2 = x 2 := by
      simp only [azimuthalShift4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    have h3 : (azimuthalShift4 a x) 3 = x 3 := by
      simp only [azimuthalShift4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    rw [h2, h3]
    exact hx_mem
  refine ⟨hmem_all ((m : ℝ) * P), ?_⟩
  induction m using Int.induction_on with
  | zero =>
    have hz : azimuthalShift4 (((0 : ℤ) : ℝ) * P) x = x := by
      unfold azimuthalShift4; rw [Int.cast_zero, zero_mul, zero_smul, add_zero]
    rw [hz]
  | succ k ih =>
    simp only [Int.cast_natCast] at ih
    have hstep : azimuthalShift4 ((((k : ℤ) + 1 : ℤ) : ℝ) * P) x =
        azimuthalShift4 P (azimuthalShift4 ((k : ℝ) * P) x) := by
      unfold azimuthalShift4
      ext μ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hstep, hper _ (hmem_all ((k : ℝ) * P)), ih]
  | pred k ih =>
    simp only [Int.cast_neg, Int.cast_natCast] at ih
    have hstep : azimuthalShift4 P (azimuthalShift4 (((-(k : ℤ) - 1 : ℤ) : ℝ) * P) x) =
        azimuthalShift4 (-(k : ℝ) * P) x := by
      unfold azimuthalShift4
      ext μ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [← hper _ (hmem_all (((-(k : ℤ) - 1 : ℤ) : ℝ) * P)), hstep, ih]

/-- Reduces **`Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus`** to the explicit
`n = 1` closed-form zero-energy photon-torus null geodesic on `photonTorusDomain4`. -/
theorem no_t_invariant_carleman_sweep_across_vacuum_photon_torus_of_geodesic1
    (hγ1 : ∃ γ₁ : ℝ → Vec4,
      IsZeroEnergyNullGeodesic4 (photonTorusMetric4 1) stationaryVec4 photonTorusDomain4 γ₁ ∧
      (∀ s : ℝ, (γ₁ s 2) ^ 2 + (γ₁ s 3) ^ 2 = (1 / 2 : ℝ)) ∧
      (∀ s : ℝ, γ₁ (s + 6 * Real.pi) =
        γ₁ s + (8 * Real.pi) • basisVec4 0 + (((-1 : ℤ) : ℝ) * (2 * Real.pi)) • basisVec4 1)) :
    Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus := by
  refine ⟨general_contact_extremum_carleman_obstruction, ?_⟩
  intro ι s_idx hs f hf_c2 hf_p0 hf_az
  obtain ⟨γ₁, hγ₁_geo, hγ₁_rad, hγ₁_per⟩ := hγ1
  have hS : (0 : ℝ) < 6 * Real.pi := by positivity
  obtain ⟨i_star, hi_mem, s_star, -, hp_mem, hL_ne, hfut, hnull, hze, hmax_pt, -, hdir0, hhess⟩ :=
    general_contact_extremum_carleman_obstruction
      (photonTorusMetric4 1) photonTorusDomain4 (2 * Real.pi) (6 * Real.pi) γ₁
      isOpen_photonTorusDomain4 hS hγ₁_geo ⟨8 * Real.pi, -1, hγ₁_per⟩
      s_idx hs f hf_c2 hf_p0
      (fun i hi x hx m =>
        azimuthalShift4_int_periodic_on_photonTorusDomain4 (hf_az i hi) hx m)
      (fun i hi x hx t =>
        stationary_shift_invariant_of_pderiv4_zero_on_photonTorusDomain4
          (hf_c2 i hi) (hf_p0 i hi) hx t)
  refine ⟨i_star, hi_mem, γ₁ s_star, hp_mem, deriv γ₁ s_star,
    hγ₁_rad s_star, ?_, hL_ne, hfut, hnull, hze, hmax_pt, hdir0, hhess⟩
  linarith [hγ₁_rad s_star]

end TruthMines.Results.VacuumPhotonTorusCarlemanObstruction
