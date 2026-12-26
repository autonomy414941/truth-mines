/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Results.YangMills4DStationaryGap.Statement

/-!
# Basic Properties of Infinite-Volume 4D Wilson Plaquette Defects and Pure-Gauge Fields on `ℤ⁴`

Establishes:
1. Two-sided plaquette defect bounds `0 ≤ plaquetteDefectZ4 U p ≤ 2` and the zero-defect flatness
   criterion `plaquetteDefectZ4 U p = 0 ↔ plaquetteHolonomyZ4 U p = 1`;
2. Gauge covariance of `plaquetteHolonomyZ4` and gauge invariance of `plaquetteDefectZ4`;
3. Discrete 4D Poincaré trivialization on `ℤ⁴`: a link field `U : LinkField G` has trivial
   plaquette holonomy on every `p : PlaquetteZ4` if and only if `IsPureGaugeZ4 U`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

theorem shiftSiteZ4_comm (x : SiteZ4) (μ ν : Fin 4) :
    shiftSiteZ4 (shiftSiteZ4 x μ) ν = shiftSiteZ4 (shiftSiteZ4 x ν) μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · unfold shiftSiteZ4
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
    exact Function.update_comm h _ _ x

theorem plaquetteDefectZ4_nonneg {N : ℕ} (hN : 1 ≤ N) (U : LinkField (SUN N)) (p : PlaquetteZ4) :
    0 ≤ plaquetteDefectZ4 U p := by
  unfold plaquetteDefectZ4
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (plaquetteHolonomyZ4 U p).1.trace.re ≤ (N : ℝ) :=
    re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomyZ4 U p).2).1)
  have hdiv : (plaquetteHolonomyZ4 U p).1.trace.re / (N : ℝ) ≤ 1 := (div_le_one hNr).mpr hle
  linarith

theorem plaquetteDefectZ4_le_two {N : ℕ} (hN : 1 ≤ N) (U : LinkField (SUN N)) (p : PlaquetteZ4) :
    plaquetteDefectZ4 U p ≤ 2 := by
  unfold plaquetteDefectZ4
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |(plaquetteHolonomyZ4 U p).1.trace.re| ≤ (N : ℝ) :=
    abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomyZ4 U p).2).1)
  have hge : -(N : ℝ) ≤ (plaquetteHolonomyZ4 U p).1.trace.re := (abs_le.mp habs).1
  have hdiv : -1 ≤ (plaquetteHolonomyZ4 U p).1.trace.re / (N : ℝ) := by
    rw [le_div_iff₀ hNr]; linarith
  linarith

private theorem unitary_eq_one_of_re_trace_eq_dim {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (htr : W.trace.re = (N : ℝ)) : W = 1 := by
  have hsum : ∑ i : Fin N, (W i i).re = (N : ℝ) := by
    rw [← htr]
    change ∑ i : Fin N, Complex.reAddGroupHom (W i i) = Complex.reAddGroupHom (∑ i : Fin N, W i i)
    exact (map_sum Complex.reAddGroupHom _ _).symm
  have hbound : ∀ i : Fin N, (W i i).re ≤ 1 := fun i =>
    (Complex.re_le_norm (W i i)).trans (entry_norm_bound_of_unitary hW i i)
  have hdiag_re : ∀ i : Fin N, (W i i).re = 1 := by
    have hdiff : ∑ i : Fin N, (1 - (W i i).re) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    intro i
    have h0 : 1 - (W i i).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hbound j))).mp hdiff i
        (Finset.mem_univ i)
    linarith
  have hdiag_eq : ∀ i : Fin N, W i i = 1 := by
    intro i
    have hn : ‖W i i‖ ≤ 1 := entry_norm_bound_of_unitary hW i i
    have hnsq : (W i i).re ^ 2 + (W i i).im ^ 2 ≤ 1 := by
      have h1 : Complex.normSq (W i i) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (W i i)]
      simpa [Complex.normSq_apply, sq] using h1
    rw [hdiag_re i] at hnsq
    have him : (W i i).im = 0 := by nlinarith
    exact Complex.ext (by simp [hdiag_re i]) (by simp [him])
  have hrow : W * star W = 1 := (Matrix.mem_unitaryGroup_iff.mp hW)
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdiag_eq i]
  · have hrow_i : (W * star W) i i = 1 := by rw [hrow]; simp
    have hexp : ∑ k : Fin N, Complex.normSq (W i k) = 1 := by
      have hre_i := congrArg Complex.re hrow_i
      simp only [Matrix.mul_apply, Matrix.star_apply, Complex.one_re] at hre_i
      rw [show (∑ k : Fin N, W i k * star (W i k)).re =
          ∑ k : Fin N, (W i k * star (W i k)).re from map_sum Complex.reAddGroupHom _ _] at hre_i
      simpa [Complex.mul_conj] using hre_i
    have hsplit : Complex.normSq (W i i) +
        ∑ k ∈ Finset.univ.erase i, Complex.normSq (W i k) = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun k : Fin N => Complex.normSq (W i k)) (Finset.mem_univ i), hexp]
    rw [hdiag_eq i, Complex.normSq_one] at hsplit
    have herase0 : ∑ k ∈ Finset.univ.erase i, Complex.normSq (W i k) = 0 := by linarith
    have hj0 : Complex.normSq (W i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (W i k))).mp herase0 j
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    simp [Matrix.one_apply_ne hij, Complex.normSq_eq_zero.mp hj0]

theorem plaquetteDefectZ4_eq_zero_iff {N : ℕ} (hN : 1 ≤ N)
    (U : LinkField (SUN N)) (p : PlaquetteZ4) :
    plaquetteDefectZ4 U p = 0 ↔ plaquetteHolonomyZ4 U p = 1 := by
  constructor
  · intro h0
    unfold plaquetteDefectZ4 at h0
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (plaquetteHolonomyZ4 U p).1.trace.re / (N : ℝ) = 1 := by linarith
    have htr : (plaquetteHolonomyZ4 U p).1.trace.re = (N : ℝ) :=
      (div_eq_one_iff_eq hNr).mp hdiv
    ext : 1
    exact unitary_eq_one_of_re_trace_eq_dim
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomyZ4 U p).2).1) htr
  · intro h1
    unfold plaquetteDefectZ4
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h1]
    change 1 - (1 : Matrix (Fin N) (Fin N) ℂ).trace.re / (N : ℝ) = 0
    simp [Matrix.trace_one, div_self hNr]

theorem plaquetteHolonomyZ4_gaugeTransformZ4 {G : Type*} [Group G]
    (g : SiteZ4 → G) (U : LinkField G) (p : PlaquetteZ4) :
    plaquetteHolonomyZ4 (gaugeTransformZ4 g U) p =
      g p.1.1 * plaquetteHolonomyZ4 U p * (g p.1.1)⁻¹ := by
  unfold plaquetteHolonomyZ4 gaugeTransformZ4
  dsimp only
  rw [shiftSiteZ4_comm p.1.1 p.1.2.2 p.1.2.1]
  group

theorem plaquetteHolonomyZ4_eq_one_of_isPureGaugeZ4 {G : Type*} [Group G]
    {U : LinkField G} (hU : IsPureGaugeZ4 U) (p : PlaquetteZ4) :
    plaquetteHolonomyZ4 U p = 1 := by
  rcases hU with ⟨g, rfl⟩
  rw [plaquetteHolonomyZ4_gaugeTransformZ4]
  have h1 : plaquetteHolonomyZ4 (fun _ : LinkZ4 => (1 : G)) p = 1 := by
    simp [plaquetteHolonomyZ4]
  rw [h1]
  group

theorem plaquetteDefectZ4_eq_zero_of_isPureGaugeZ4 {N : ℕ} (hN : 1 ≤ N)
    {U : LinkField (SUN N)} (hU : IsPureGaugeZ4 U) (p : PlaquetteZ4) :
    plaquetteDefectZ4 U p = 0 :=
  (plaquetteDefectZ4_eq_zero_iff hN U p).mpr (plaquetteHolonomyZ4_eq_one_of_isPureGaugeZ4 hU p)

/-! ## Discrete 4D Poincaré Lemma on `ℤ⁴` -/

section DiscretePoincare

variable {G : Type*} [Group G]

private theorem comm_square_of_flat {U : LinkField G}
    (hflat : ∀ p : PlaquetteZ4, plaquetteHolonomyZ4 U p = 1)
    (x : SiteZ4) (μ ν : Fin 4) :
    U (x, μ) * U (shiftSiteZ4 x μ, ν) = U (x, ν) * U (shiftSiteZ4 x ν, μ) := by
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · have hp := hflat ⟨(x, μ, ν), hlt⟩
    unfold plaquetteHolonomyZ4 at hp
    dsimp only at hp
    have hmul : U (x, μ) * U (shiftSiteZ4 x μ, ν) *
        (U (shiftSiteZ4 x ν, μ))⁻¹ * (U (x, ν))⁻¹ *
        (U (x, ν) * U (shiftSiteZ4 x ν, μ)) =
        1 * (U (x, ν) * U (shiftSiteZ4 x ν, μ)) := congrArg (· * _) hp
    simpa [mul_assoc] using hmul
  · rfl
  · symm
    have hp := hflat ⟨(x, ν, μ), hgt⟩
    unfold plaquetteHolonomyZ4 at hp
    dsimp only at hp
    have hmul : U (x, ν) * U (shiftSiteZ4 x ν, μ) *
        (U (shiftSiteZ4 x μ, ν))⁻¹ * (U (x, μ))⁻¹ *
        (U (x, μ) * U (shiftSiteZ4 x μ, ν)) =
        1 * (U (x, μ) * U (shiftSiteZ4 x μ, ν)) := congrArg (· * _) hp
    simpa [mul_assoc] using hmul

private def natStepFwd (f : ℤ → G) : ℕ → G
  | 0 => 1
  | n + 1 => natStepFwd f n * f (n : ℤ)

private def natStepBwd (f : ℤ → G) : ℕ → G
  | 0 => 1
  | n + 1 => natStepBwd f n * (f (-(n + 1 : ℤ)))⁻¹

private def intTransport (f : ℤ → G) : ℤ → G
  | Int.ofNat n => natStepFwd f n
  | Int.negSucc n => natStepBwd f (n + 1)

private theorem intTransport_zero (f : ℤ → G) : intTransport f 0 = 1 := rfl

private theorem intTransport_add_one (f : ℤ → G) (k : ℤ) :
    intTransport f (k + 1) = intTransport f k * f k := by
  cases k with
  | ofNat n =>
      change natStepFwd f (n + 1) = natStepFwd f n * f (n : ℤ)
      rfl
  | negSucc n =>
      cases n with
      | zero =>
          change (1 : G) = (1 * (f (-(0 + 1 : ℤ)))⁻¹) * f (Int.negSucc 0)
          have heq : (-(0 + 1 : ℤ)) = Int.negSucc 0 := rfl
          rw [heq]; group
      | succ m =>
          have hadd : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
          rw [hadd]
          change natStepBwd f (m + 1) =
            (natStepBwd f (m + 1) * (f (-(m + 1 + 1 : ℤ)))⁻¹) * f (Int.negSucc (m + 1))
          have heq : (-(m + 1 + 1 : ℤ)) = Int.negSucc (m + 1) := by omega
          rw [heq]; group

private def axisTransport (U : LinkField G) (μ : Fin 4) (base : SiteZ4) (k : ℤ) : G :=
  intTransport (fun j : ℤ => U (Function.update base μ j, μ)) k

private theorem axisTransport_add_one (U : LinkField G) (μ : Fin 4) (base : SiteZ4) (k : ℤ) :
    axisTransport U μ base (k + 1) =
      axisTransport U μ base k * U (Function.update base μ k, μ) :=
  intTransport_add_one _ k

private theorem axisTransport_slide {U : LinkField G}
    (hflat : ∀ p : PlaquetteZ4, plaquetteHolonomyZ4 U p = 1)
    {μ ν : Fin 4} (hμν : μ ≠ ν) (base : SiteZ4) (k : ℤ) :
    U (Function.update base μ 0, ν) * axisTransport U μ (shiftSiteZ4 base ν) k =
      axisTransport U μ base k * U (Function.update base μ k, ν) := by
  have hstep : ∀ j : ℤ,
      U (Function.update base μ j, ν) * U (Function.update (shiftSiteZ4 base ν) μ j, μ) =
        U (Function.update base μ j, μ) * U (Function.update base μ (j + 1), ν) := by
    intro j
    have hc := comm_square_of_flat hflat (Function.update base μ j) ν μ
    have h1 : shiftSiteZ4 (Function.update base μ j) ν =
        Function.update (shiftSiteZ4 base ν) μ j := by
      unfold shiftSiteZ4
      rw [Function.update_of_ne (Ne.symm hμν)]
      exact Function.update_comm hμν j (base ν + 1) base
    have h2 : shiftSiteZ4 (Function.update base μ j) μ =
        Function.update base μ (j + 1) := by
      unfold shiftSiteZ4; simp
    rw [h1, h2] at hc
    exact hc
  cases k with
  | ofNat n =>
      induction n with
      | zero =>
          change U (Function.update base μ 0, ν) * 1 = 1 * U (Function.update base μ 0, ν)
          group
      | succ m ih =>
          change U (Function.update base μ 0, ν) *
              (axisTransport U μ (shiftSiteZ4 base ν) (m : ℤ) *
                U (Function.update (shiftSiteZ4 base ν) μ (m : ℤ), μ)) =
            (axisTransport U μ base (m : ℤ) * U (Function.update base μ (m : ℤ), μ)) *
              U (Function.update base μ ((m + 1 : ℕ) : ℤ), ν)
          have ih' : U (Function.update base μ 0, ν) * axisTransport U μ (shiftSiteZ4 base ν) (m : ℤ) = axisTransport U μ base (m : ℤ) * U (Function.update base μ (m : ℤ), ν) := ih
          rw [← mul_assoc, ih', mul_assoc, hstep (m : ℤ)]
          push_cast; rw [mul_assoc]
  | negSucc n =>
      induction n with
      | zero =>
          change U (Function.update base μ 0, ν) *
              (1 * (U (Function.update (shiftSiteZ4 base ν) μ (-1), μ))⁻¹) =
            (1 * (U (Function.update base μ (-1), μ))⁻¹) * U (Function.update base μ (-1), ν)
          have hs := hstep (-1)
          norm_num at hs
          have hinv : U (Function.update base μ 0, ν) *
              (U (Function.update (shiftSiteZ4 base ν) μ (-1), μ))⁻¹ =
              (U (Function.update base μ (-1), μ))⁻¹ * U (Function.update base μ (-1), ν) := by
            calc U (Function.update base μ 0, ν) *
                  (U (Function.update (shiftSiteZ4 base ν) μ (-1), μ))⁻¹
                = (U (Function.update base μ (-1), μ))⁻¹ *
                    (U (Function.update base μ (-1), μ) * U (Function.update base μ 0, ν)) *
                    (U (Function.update (shiftSiteZ4 base ν) μ (-1), μ))⁻¹ := by group
              _ = (U (Function.update base μ (-1), μ))⁻¹ *
                    (U (Function.update base μ (-1), ν) *
                      U (Function.update (shiftSiteZ4 base ν) μ (-1), μ)) *
                    (U (Function.update (shiftSiteZ4 base ν) μ (-1), μ))⁻¹ := by rw [hs]
              _ = (U (Function.update base μ (-1), μ))⁻¹ * U (Function.update base μ (-1), ν) := by
                    group
          simpa using hinv
      | succ m ih =>
          have hprev : Int.negSucc m = (-(m + 1 : ℤ)) := by omega
          have hcurr : Int.negSucc (m + 1) = (-(m + 1 + 1 : ℤ)) := by omega
          change U (Function.update base μ 0, ν) *
              (axisTransport U μ (shiftSiteZ4 base ν) (Int.negSucc m) *
                (U (Function.update (shiftSiteZ4 base ν) μ (-(m + 1 + 1 : ℤ)), μ))⁻¹) =
            (axisTransport U μ base (Int.negSucc m) *
              (U (Function.update base μ (-(m + 1 + 1 : ℤ)), μ))⁻¹) *
              U (Function.update base μ (Int.negSucc (m + 1)), ν)
          rw [← mul_assoc, ih]
          have hs := hstep (-(m + 1 + 1 : ℤ))
          have hadd1 : (-(m + 1 + 1 : ℤ)) + 1 = Int.negSucc m := by omega
          rw [hadd1, ← hcurr] at hs
          rw [← hcurr]
          calc (axisTransport U μ base (Int.negSucc m) *
                  U (Function.update base μ (Int.negSucc m), ν)) *
                (U (Function.update (shiftSiteZ4 base ν) μ (Int.negSucc (m + 1)), μ))⁻¹
              = axisTransport U μ base (Int.negSucc m) *
                  ((U (Function.update base μ (Int.negSucc (m + 1)), μ))⁻¹ *
                    (U (Function.update base μ (Int.negSucc (m + 1)), μ) *
                      U (Function.update base μ (Int.negSucc m), ν)) *
                    (U (Function.update (shiftSiteZ4 base ν) μ (Int.negSucc (m + 1)), μ))⁻¹) := by
                  group
            _ = axisTransport U μ base (Int.negSucc m) *
                  ((U (Function.update base μ (Int.negSucc (m + 1)), μ))⁻¹ *
                    (U (Function.update base μ (Int.negSucc (m + 1)), ν) *
                      U (Function.update (shiftSiteZ4 base ν) μ (Int.negSucc (m + 1)), μ)) *
                    (U (Function.update (shiftSiteZ4 base ν) μ (Int.negSucc (m + 1)), μ))⁻¹) := by
                  rw [hs]
            _ = (axisTransport U μ base (Int.negSucc m) *
                  (U (Function.update base μ (Int.negSucc (m + 1)), μ))⁻¹) *
                  U (Function.update base μ (Int.negSucc (m + 1)), ν) := by
                  group

private def proj0 : SiteZ4 := fun _ => 0
private def proj1 (x : SiteZ4) : SiteZ4 := Function.update proj0 0 (x 0)
private def proj2 (x : SiteZ4) : SiteZ4 := Function.update (proj1 x) 1 (x 1)
private def proj3 (x : SiteZ4) : SiteZ4 := Function.update (proj2 x) 2 (x 2)

private theorem update_proj3_eq_self (x : SiteZ4) :
    Function.update (proj3 x) 3 (x 3) = x := by
  ext i
  fin_cases i <;> simp [proj3, proj2, proj1]

private def pathFromOrigin (U : LinkField G) (x : SiteZ4) : G :=
  axisTransport U 0 proj0 (x 0) *
    axisTransport U 1 (proj1 x) (x 1) *
    axisTransport U 2 (proj2 x) (x 2) *
    axisTransport U 3 (proj3 x) (x 3)

private theorem pathFromOrigin_shift {U : LinkField G}
    (hflat : ∀ p : PlaquetteZ4, plaquetteHolonomyZ4 U p = 1)
    (x : SiteZ4) (ν : Fin 4) :
    pathFromOrigin U (shiftSiteZ4 x ν) = pathFromOrigin U x * U (x, ν) := by
  fin_cases ν
  · -- ν = 0
    change pathFromOrigin U (shiftSiteZ4 x 0) = pathFromOrigin U x * U (x, 0)
    have hp1 : proj1 (shiftSiteZ4 x 0) = shiftSiteZ4 (proj1 x) 0 := by
      ext i; fin_cases i <;> simp [proj1, proj0, shiftSiteZ4]
    have hp2 : proj2 (shiftSiteZ4 x 0) = shiftSiteZ4 (proj2 x) 0 := by
      ext i; fin_cases i <;> simp [proj2, proj1, proj0, shiftSiteZ4]
    have hp3 : proj3 (shiftSiteZ4 x 0) = shiftSiteZ4 (proj3 x) 0 := by
      ext i; fin_cases i <;> simp [proj3, proj2, proj1, proj0, shiftSiteZ4]
    have hx : (shiftSiteZ4 x 0) 0 = x 0 + 1 := by simp [shiftSiteZ4]
    have hx1 : (shiftSiteZ4 x 0) 1 = x 1 := by simp [shiftSiteZ4]
    have hx2 : (shiftSiteZ4 x 0) 2 = x 2 := by simp [shiftSiteZ4]
    have hx3 : (shiftSiteZ4 x 0) 3 = x 3 := by simp [shiftSiteZ4]
    unfold pathFromOrigin
    rw [hx, hx1, hx2, hx3, hp1, hp2, hp3, axisTransport_add_one]
    have hu0 : Function.update proj0 0 (x 0) = Function.update (proj1 x) 1 0 := by
      ext i; fin_cases i <;> simp [proj1, proj0]
    have hu1 : Function.update (proj1 x) 1 (x 1) = Function.update (proj2 x) 2 0 := by
      ext i; fin_cases i <;> simp [proj2, proj1, proj0]
    have hu2 : Function.update (proj2 x) 2 (x 2) = Function.update (proj3 x) 3 0 := by
      ext i; fin_cases i <;> simp [proj3, proj2, proj1, proj0]
    rw [hu0]
    have s1 := axisTransport_slide hflat (by decide : (1 : Fin 4) ≠ 0) (proj1 x) (x 1)
    have s2 := axisTransport_slide hflat (by decide : (2 : Fin 4) ≠ 0) (proj2 x) (x 2)
    have s3 := axisTransport_slide hflat (by decide : (3 : Fin 4) ≠ 0) (proj3 x) (x 3)
    rw [update_proj3_eq_self] at s3
    calc (axisTransport U 0 proj0 (x 0) * U (Function.update (proj1 x) 1 0, 0)) *
            axisTransport U 1 (shiftSiteZ4 (proj1 x) 0) (x 1) *
            axisTransport U 2 (shiftSiteZ4 (proj2 x) 0) (x 2) *
            axisTransport U 3 (shiftSiteZ4 (proj3 x) 0) (x 3)
        = axisTransport U 0 proj0 (x 0) *
            (U (Function.update (proj1 x) 1 0, 0) *
              axisTransport U 1 (shiftSiteZ4 (proj1 x) 0) (x 1)) *
            axisTransport U 2 (shiftSiteZ4 (proj2 x) 0) (x 2) *
            axisTransport U 3 (shiftSiteZ4 (proj3 x) 0) (x 3) := by group
      _ = axisTransport U 0 proj0 (x 0) * axisTransport U 1 (proj1 x) (x 1) *
            (U (Function.update (proj2 x) 2 0, 0) *
              axisTransport U 2 (shiftSiteZ4 (proj2 x) 0) (x 2)) *
            axisTransport U 3 (shiftSiteZ4 (proj3 x) 0) (x 3) := by rw [s1, hu1]; group
      _ = axisTransport U 0 proj0 (x 0) * axisTransport U 1 (proj1 x) (x 1) *
            axisTransport U 2 (proj2 x) (x 2) *
            (U (Function.update (proj3 x) 3 0, 0) *
              axisTransport U 3 (shiftSiteZ4 (proj3 x) 0) (x 3)) := by rw [s2, hu2]; group
      _ = axisTransport U 0 proj0 (x 0) * axisTransport U 1 (proj1 x) (x 1) *
            axisTransport U 2 (proj2 x) (x 2) *
            axisTransport U 3 (proj3 x) (x 3) * U (x, 0) := by rw [s3]; group
  · -- ν = 1
    change pathFromOrigin U (shiftSiteZ4 x 1) = pathFromOrigin U x * U (x, 1)
    have hp1 : proj1 (shiftSiteZ4 x 1) = proj1 x := by
      ext i; fin_cases i <;> simp [proj1, proj0, shiftSiteZ4]
    have hp2 : proj2 (shiftSiteZ4 x 1) = shiftSiteZ4 (proj2 x) 1 := by
      ext i; fin_cases i <;> simp [proj2, proj1, proj0, shiftSiteZ4]
    have hp3 : proj3 (shiftSiteZ4 x 1) = shiftSiteZ4 (proj3 x) 1 := by
      ext i; fin_cases i <;> simp [proj3, proj2, proj1, proj0, shiftSiteZ4]
    have hx0 : (shiftSiteZ4 x 1) 0 = x 0 := by simp [shiftSiteZ4]
    have hx1 : (shiftSiteZ4 x 1) 1 = x 1 + 1 := by simp [shiftSiteZ4]
    have hx2 : (shiftSiteZ4 x 1) 2 = x 2 := by simp [shiftSiteZ4]
    have hx3 : (shiftSiteZ4 x 1) 3 = x 3 := by simp [shiftSiteZ4]
    unfold pathFromOrigin
    rw [hx0, hx1, hx2, hx3, hp1, hp2, hp3, axisTransport_add_one]
    have hu1 : Function.update (proj1 x) 1 (x 1) = Function.update (proj2 x) 2 0 := by
      ext i; fin_cases i <;> simp [proj2, proj1, proj0]
    have hu2 : Function.update (proj2 x) 2 (x 2) = Function.update (proj3 x) 3 0 := by
      ext i; fin_cases i <;> simp [proj3, proj2, proj1, proj0]
    rw [hu1]
    have s2 := axisTransport_slide hflat (by decide : (2 : Fin 4) ≠ 1) (proj2 x) (x 2)
    have s3 := axisTransport_slide hflat (by decide : (3 : Fin 4) ≠ 1) (proj3 x) (x 3)
    rw [update_proj3_eq_self] at s3
    calc axisTransport U 0 proj0 (x 0) *
            (axisTransport U 1 (proj1 x) (x 1) * U (Function.update (proj2 x) 2 0, 1)) *
            axisTransport U 2 (shiftSiteZ4 (proj2 x) 1) (x 2) *
            axisTransport U 3 (shiftSiteZ4 (proj3 x) 1) (x 3)
        = axisTransport U 0 proj0 (x 0) * axisTransport U 1 (proj1 x) (x 1) *
            (U (Function.update (proj2 x) 2 0, 1) *
              axisTransport U 2 (shiftSiteZ4 (proj2 x) 1) (x 2)) *
            axisTransport U 3 (shiftSiteZ4 (proj3 x) 1) (x 3) := by group
      _ = axisTransport U 0 proj0 (x 0) * axisTransport U 1 (proj1 x) (x 1) *
            axisTransport U 2 (proj2 x) (x 2) *
            (U (Function.update (proj3 x) 3 0, 1) *
              axisTransport U 3 (shiftSiteZ4 (proj3 x) 1) (x 3)) := by rw [s2, hu2]; group
      _ = axisTransport U 0 proj0 (x 0) * axisTransport U 1 (proj1 x) (x 1) *
            axisTransport U 2 (proj2 x) (x 2) *
            axisTransport U 3 (proj3 x) (x 3) * U (x, 1) := by rw [s3]; group
  · -- ν = 2
    change pathFromOrigin U (shiftSiteZ4 x 2) = pathFromOrigin U x * U (x, 2)
    have hp1 : proj1 (shiftSiteZ4 x 2) = proj1 x := by
      ext i; fin_cases i <;> simp [proj1, proj0, shiftSiteZ4]
    have hp2 : proj2 (shiftSiteZ4 x 2) = proj2 x := by
      ext i; fin_cases i <;> simp [proj2, proj1, proj0, shiftSiteZ4]
    have hp3 : proj3 (shiftSiteZ4 x 2) = shiftSiteZ4 (proj3 x) 2 := by
      ext i; fin_cases i <;> simp [proj3, proj2, proj1, proj0, shiftSiteZ4]
    have hx0 : (shiftSiteZ4 x 2) 0 = x 0 := by simp [shiftSiteZ4]
    have hx1 : (shiftSiteZ4 x 2) 1 = x 1 := by simp [shiftSiteZ4]
    have hx2 : (shiftSiteZ4 x 2) 2 = x 2 + 1 := by simp [shiftSiteZ4]
    have hx3 : (shiftSiteZ4 x 2) 3 = x 3 := by simp [shiftSiteZ4]
    unfold pathFromOrigin
    rw [hx0, hx1, hx2, hx3, hp1, hp2, hp3, axisTransport_add_one]
    have hu2 : Function.update (proj2 x) 2 (x 2) = Function.update (proj3 x) 3 0 := by
      ext i; fin_cases i <;> simp [proj3, proj2, proj1, proj0]
    rw [hu2]
    have s3 := axisTransport_slide hflat (by decide : (3 : Fin 4) ≠ 2) (proj3 x) (x 3)
    rw [update_proj3_eq_self] at s3
    calc axisTransport U 0 proj0 (x 0) * axisTransport U 1 (proj1 x) (x 1) *
            (axisTransport U 2 (proj2 x) (x 2) * U (Function.update (proj3 x) 3 0, 2)) *
            axisTransport U 3 (shiftSiteZ4 (proj3 x) 2) (x 3)
        = axisTransport U 0 proj0 (x 0) * axisTransport U 1 (proj1 x) (x 1) *
            axisTransport U 2 (proj2 x) (x 2) *
            (U (Function.update (proj3 x) 3 0, 2) *
              axisTransport U 3 (shiftSiteZ4 (proj3 x) 2) (x 3)) := by group
      _ = axisTransport U 0 proj0 (x 0) * axisTransport U 1 (proj1 x) (x 1) *
            axisTransport U 2 (proj2 x) (x 2) *
            axisTransport U 3 (proj3 x) (x 3) * U (x, 2) := by rw [s3]; group
  · -- ν = 3
    change pathFromOrigin U (shiftSiteZ4 x 3) = pathFromOrigin U x * U (x, 3)
    have hp1 : proj1 (shiftSiteZ4 x 3) = proj1 x := by
      ext i; fin_cases i <;> simp [proj1, proj0, shiftSiteZ4]
    have hp2 : proj2 (shiftSiteZ4 x 3) = proj2 x := by
      ext i; fin_cases i <;> simp [proj2, proj1, proj0, shiftSiteZ4]
    have hp3 : proj3 (shiftSiteZ4 x 3) = proj3 x := by
      ext i; fin_cases i <;> simp [proj3, proj2, proj1, proj0, shiftSiteZ4]
    have hx0 : (shiftSiteZ4 x 3) 0 = x 0 := by simp [shiftSiteZ4]
    have hx1 : (shiftSiteZ4 x 3) 1 = x 1 := by simp [shiftSiteZ4]
    have hx2 : (shiftSiteZ4 x 3) 2 = x 2 := by simp [shiftSiteZ4]
    have hx3 : (shiftSiteZ4 x 3) 3 = x 3 + 1 := by simp [shiftSiteZ4]
    unfold pathFromOrigin
    rw [hx0, hx1, hx2, hx3, hp1, hp2, hp3, axisTransport_add_one, update_proj3_eq_self]
    group

theorem isPureGaugeZ4_of_plaquetteHolonomyZ4_eq_one {U : LinkField G}
    (hflat : ∀ p : PlaquetteZ4, plaquetteHolonomyZ4 U p = 1) :
    IsPureGaugeZ4 U := by
  refine ⟨fun x => (pathFromOrigin U x)⁻¹, ?_⟩
  funext e
  rcases e with ⟨x, ν⟩
  unfold gaugeTransformZ4
  dsimp only
  rw [pathFromOrigin_shift hflat x ν]
  group

end DiscretePoincare

theorem isPureGaugeZ4_iff_plaquetteDefectZ4_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (U : LinkField (SUN N)) :
    IsPureGaugeZ4 U ↔ ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p = 0 := by
  constructor
  · exact plaquetteDefectZ4_eq_zero_of_isPureGaugeZ4 hN
  · intro h0
    exact isPureGaugeZ4_of_plaquetteHolonomyZ4_eq_one fun p =>
      (plaquetteDefectZ4_eq_zero_iff hN U p).mp (h0 p)

end TruthMines.Results.YangMills4DStationaryGap
