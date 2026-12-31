module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import TruthMines.Results.VacuumBlackLensNonexistence.CollarInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented Degenerate Gaussian-Null Collar Construction

Reorients a `DegenerateCollarData` (from `c1.degCollar hκ`) in two decoupled steps:
1. **Meridian orientation** (`orientMeridian`, governed by `c2.horizon_poles`): reverses
   `s ↦ L - s` (flipping `hs` and `C`) iff `hm.γ L_H` approaches `End.right.germ 0`, otherwise
   keeps `s` unchanged, so `s = 0` always corresponds to the `+x` pole and `s = L` to the `-x` pole.
2. **Angular basis alignment** (`applyBasis`, governed by `c2.basis_std_or_swap`): keeps `(φ₁, φ₂)`
   when `c2.basis = 1`, and swaps `φ₁ ↔ φ₂` when `c2.basis = Bridges.angularSwapMat`.

Also proves the algebraic identity `lapseSq_of_stationaryGram` expressing `Weyl.lapseSq` directly
as the radial lapse factor `L` of `stationaryGram Ω L q f`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge

open Filter Matrix Set Topology
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## Section 1: Algebraic Gram, Swap, and Lapse Identities -/

/-- The `3 × 3` corotating Gram matrix equals `ghat` when `f` is symmetric. -/
theorem corotatingGram_eq_ghat (q : Fin 2 → ℝ) (L : ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ)
    (hf : f 1 0 = f 0 1) :
    corotatingGram q L f = ghat L q f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [corotatingGram, ghat, Nmat, blockDiag3, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
      hf] <;>
    ring

/-- Recovering `stationaryGram` from the corotating Gram identity `B_Ωᵀ * G * B_Ω = corotatingGram`. -/
theorem eq_stationaryGram_of_corotating (Ω : Fin 2 → ℝ) (G : Mat) (q : Fin 2 → ℝ) (L : ℝ)
    (f : Matrix (Fin 2) (Fin 2) ℝ) (hf : f 1 0 = f 0 1)
    (h : (corotBasis Ω)ᵀ * G * corotBasis Ω = corotatingGram q L f) :
    G = stationaryGram Ω L q f := by
  have hmul : corotBasis Ω * corotBasisInv Ω = 1 := corotBasis_mul_inv Ω
  have hmulT : (corotBasisInv Ω)ᵀ * (corotBasis Ω)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
  calc G = 1 * G * 1 := by simp
    _ = ((corotBasisInv Ω)ᵀ * (corotBasis Ω)ᵀ) * G * (corotBasis Ω * corotBasisInv Ω) := by
          rw [hmulT, hmul]
    _ = (corotBasisInv Ω)ᵀ * ((corotBasis Ω)ᵀ * G * corotBasis Ω) * corotBasisInv Ω := by
          simp only [Matrix.mul_assoc]
    _ = (corotBasisInv Ω)ᵀ * ghat L q f * corotBasisInv Ω := by
          rw [h, corotatingGram_eq_ghat q L f hf]
    _ = stationaryGram Ω L q f := rfl

/-- Conjugating a symmetric `2 × 2` matrix by the swap matrix exchanges indices `0 ↔ 1`. -/
def swapSym2 (f : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f 1 1, f 1 0; f 0 1, f 0 0]

lemma swapSym2_det (f : Matrix (Fin 2) (Fin 2) ℝ) : (swapSym2 f).det = f.det := by
  simp only [swapSym2, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

lemma swapSym2_symm {f : Matrix (Fin 2) (Fin 2) ℝ} (hf : f 1 0 = f 0 1) :
    swapSym2 f 1 0 = swapSym2 f 0 1 := by
  simpa [swapSym2] using hf.symm

/-- Conjugating `stationaryGram` by `killingBasisMatrix 1 angularSwapMat` swaps the angular slots
in `Ω`, `q`, and `f`. -/
theorem killingBasisMatrix_swap_stationaryGram (Ω q : Fin 2 → ℝ) (L : ℝ)
    (f : Matrix (Fin 2) (Fin 2) ℝ) (hf : f 1 0 = f 0 1) :
    (killingBasisMatrix 1 Bridges.angularSwapMat)ᵀ *
        stationaryGram Ω L q f * killingBasisMatrix 1 Bridges.angularSwapMat =
      stationaryGram ![Ω 1, Ω 0] L ![q 1, q 0] (swapSym2 f) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [killingBasisMatrix, Bridges.angularSwapMat, stationaryGram, ghat, Nmat, blockDiag3,
      corotBasisInv, swapSym2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Int.cast_zero,
      Int.cast_one, hf] <;>
    ring

/-- Explicit `(0, 0)` entry of `(stationaryGram Ω L q f)⁻¹` is `-L⁻¹` whenever `L ≠ 0` and
`f.det ≠ 0`. -/
theorem stationaryGram_inv_zero_zero (Ω q : Fin 2 → ℝ) {L : ℝ} (hL : L ≠ 0)
    {f : Matrix (Fin 2) (Fin 2) ℝ} (hf_symm : f 1 0 = f 0 1) (hf_det : f.det ≠ 0) :
    (stationaryGram Ω L q f)⁻¹ 0 0 = -L⁻¹ := by
  let invM : Mat :=
    corotBasis Ω * (NmatInv q)ᵀ * blockDiag3 (-L⁻¹) f⁻¹ * NmatInv q * (corotBasis Ω)ᵀ
  have hB : corotBasisInv Ω * corotBasis Ω = 1 := corotBasisInv_mul Ω
  have hN : Nmat q * NmatInv q = 1 := Nmat_mul_inv q
  have hN_left : NmatInv q * Nmat q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Nmat, NmatInv, Matrix.mul_apply, Fin.sum_univ_three]
  have hNT_right : (Nmat q)ᵀ * (NmatInv q)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hN_left, Matrix.transpose_one]
  have hf_mul : f * f⁻¹ = 1 := Matrix.mul_nonsing_inv f (isUnit_iff_ne_zero.mpr hf_det)
  have hdiag : blockDiag3 (-L) f * blockDiag3 (-L⁻¹) f⁻¹ = 1 := by
    have h00 : f 0 0 * f⁻¹ 0 0 + f 0 1 * f⁻¹ 1 0 = 1 := by
      have := congrFun (congrFun hf_mul 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : f 0 0 * f⁻¹ 0 1 + f 0 1 * f⁻¹ 1 1 = 0 := by
      have := congrFun (congrFun hf_mul 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : f 1 0 * f⁻¹ 0 0 + f 1 1 * f⁻¹ 1 0 = 0 := by
      have := congrFun (congrFun hf_mul 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : f 1 0 * f⁻¹ 0 1 + f 1 1 * f⁻¹ 1 1 = 1 := by
      have := congrFun (congrFun hf_mul 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockDiag3, Matrix.mul_apply, Fin.sum_univ_three]
    · field_simp [hL]
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hprod : stationaryGram Ω L q f * invM = 1 := by
    unfold stationaryGram ghat invM
    calc ((corotBasisInv Ω)ᵀ * (Nmat q * blockDiag3 (-L) f * (Nmat q)ᵀ) * corotBasisInv Ω) *
          (corotBasis Ω * (NmatInv q)ᵀ * blockDiag3 (-L⁻¹) f⁻¹ * NmatInv q * (corotBasis Ω)ᵀ)
        = (corotBasisInv Ω)ᵀ * Nmat q * blockDiag3 (-L) f * (Nmat q)ᵀ *
          (corotBasisInv Ω * corotBasis Ω) * (NmatInv q)ᵀ * blockDiag3 (-L⁻¹) f⁻¹ * NmatInv q *
          (corotBasis Ω)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (corotBasisInv Ω)ᵀ * Nmat q * blockDiag3 (-L) f *
          ((Nmat q)ᵀ * (NmatInv q)ᵀ) * blockDiag3 (-L⁻¹) f⁻¹ * NmatInv q * (corotBasis Ω)ᵀ := by
          rw [hB]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = (corotBasisInv Ω)ᵀ * Nmat q * (blockDiag3 (-L) f * blockDiag3 (-L⁻¹) f⁻¹) *
          NmatInv q * (corotBasis Ω)ᵀ := by
          rw [hNT_right]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = (corotBasisInv Ω)ᵀ * (Nmat q * NmatInv q) * (corotBasis Ω)ᵀ := by
          rw [hdiag]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = (corotBasisInv Ω)ᵀ * (corotBasis Ω)ᵀ := by rw [hN, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.transpose_mul, corotBasis_mul_inv Ω, Matrix.transpose_one]
  have hinv_eq : (stationaryGram Ω L q f)⁻¹ = invM :=
    Matrix.inv_eq_right_inv hprod
  rw [hinv_eq]
  have _ := hf_symm
  simp only [invM, corotBasis, NmatInv, blockDiag3, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

/-- Squared lapse `w.lapseSq p` equals `L` whenever `w.g p = stationaryGram Ω L q f` with
`L ≠ 0` and `f.det ≠ 0`. -/
theorem lapseSq_of_stationaryGram {w : Weyl} {p : Plane} {Ω q : Fin 2 → ℝ} {L : ℝ}
    (hL : L ≠ 0) {f : Matrix (Fin 2) (Fin 2) ℝ} (hf_symm : f 1 0 = f 0 1) (hf_det : f.det ≠ 0)
    (hg : w.g p = stationaryGram Ω L q f) :
    w.lapseSq p = L := by
  unfold Weyl.lapseSq Weyl.inverseGram
  rw [hg, stationaryGram_inv_zero_zero Ω q hL hf_symm hf_det]
  simp

/-! ## Section 2: `SmoothGaussianNullCollar` Reorientation and Angular Swap -/

/-- Involution on `Slot5 = Fin 5` swapping the two axial slots `3 ↔ 4`. -/
def swapSlot5 : Slot5 ≃ Slot5 where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 4
    | 4 => 3
  invFun
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 4
    | 4 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

lemma swapSlot5_involutive (i : Slot5) : swapSlot5 (swapSlot5 i) = i :=
  swapSlot5.left_inv i

lemma rate5_swapSlot5 (a : Slot5) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    rate5 (swapSlot5 a) f p = rate5 a f p := by
  fin_cases a <;> rfl

/-- Permuting indices `(3 ↔ 4)` of a 5D circular metric preserves `ricci5` entrywise. -/
theorem ricci5_swap34 (g : ℝ × ℝ → Matrix Slot5 Slot5 ℝ) (p : ℝ × ℝ) (i j : Slot5) :
    ricci5 (fun q => Matrix.of fun a b => g q (swapSlot5 a) (swapSlot5 b)) p i j =
      ricci5 g p (swapSlot5 i) (swapSlot5 j) := by
  let gS : ℝ × ℝ → Matrix Slot5 Slot5 ℝ :=
    fun q => Matrix.of fun a b => g q (swapSlot5 a) (swapSlot5 b)
  let P : Matrix Slot5 Slot5 ℝ := Matrix.of fun a b => if swapSlot5 a = b then 1 else 0
  have hP_sq : P * P = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [P, swapSlot5, Matrix.mul_apply, Fin.sum_univ_five]
  have hswap_eq : ∀ q, gS q = P * g q * P := by
    intro q; ext a b; fin_cases a <;> fin_cases b <;>
      simp [gS, P, swapSlot5, Matrix.mul_apply, Fin.sum_univ_five]
  have hinv_eq : ∀ q a b, (gS q)⁻¹ a b = (g q)⁻¹ (swapSlot5 a) (swapSlot5 b) := by
    intro q a b
    have hinv_mat : (P * g q * P)⁻¹ = P * (g q)⁻¹ * P := by
      have hP_det : IsUnit P.det := by
        have h1 : P.det * P.det = 1 := by rw [← Matrix.det_mul, hP_sq, Matrix.det_one]
        refine isUnit_iff_ne_zero.mpr fun h0 => ?_
        rw [h0, zero_mul] at h1
        norm_num at h1
      by_cases hg : IsUnit (g q).det
      · apply Matrix.inv_eq_right_inv
        calc (P * g q * P) * (P * (g q)⁻¹ * P)
            = P * g q * (P * P) * (g q)⁻¹ * P := by simp only [Matrix.mul_assoc]
          _ = P * (g q * (g q)⁻¹) * P := by
                rw [hP_sq]; simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = P * P := by rw [Matrix.mul_nonsing_inv _ hg, Matrix.mul_one]
          _ = 1 := hP_sq
      · have hng : ¬ IsUnit (P * g q * P).det := by
          intro h
          apply hg
          rw [Matrix.det_mul, Matrix.det_mul] at h
          exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
        rw [Matrix.nonsing_inv_apply_not_isUnit _ hng,
          Matrix.nonsing_inv_apply_not_isUnit _ hg, Matrix.mul_zero, Matrix.zero_mul]
    rw [hswap_eq q, hinv_mat]
    fin_cases a <;> fin_cases b <;>
      simp [P, swapSlot5, Matrix.mul_apply, Fin.sum_univ_five]
  have hΓ : ∀ q a u v,
      Coordinate.christoffel rate5 gS q a u v =
        Coordinate.christoffel rate5 g q (swapSlot5 a) (swapSlot5 u) (swapSlot5 v) := by
    intro q a u v
    unfold Coordinate.christoffel
    congr 1
    rw [← Equiv.sum_comp swapSlot5]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hinv_eq q a (swapSlot5 k), swapSlot5_involutive k,
      rate5_swapSlot5 u, rate5_swapSlot5 v, rate5_swapSlot5 k]
    have h1 : (fun y => gS y v (swapSlot5 k)) = fun y => g y (swapSlot5 v) k :=
      funext fun y => by simp [gS, swapSlot5_involutive]
    have h2 : (fun y => gS y u (swapSlot5 k)) = fun y => g y (swapSlot5 u) k :=
      funext fun y => by simp [gS, swapSlot5_involutive]
    have h3 : (fun y => gS y u v) = fun y => g y (swapSlot5 u) (swapSlot5 v) :=
      funext fun y => by simp [gS]
    rw [h1, h2, h3]
  change ricci5 gS p i j = ricci5 g p (swapSlot5 i) (swapSlot5 j)
  unfold ricci5 Coordinate.ricci Coordinate.riemann
  rw [← Equiv.sum_comp swapSlot5]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (fun w => Coordinate.christoffel rate5 gS w (swapSlot5 a) j i) =
      fun w => Coordinate.christoffel rate5 g w a (swapSlot5 j) (swapSlot5 i) :=
    funext fun w => by rw [hΓ w (swapSlot5 a) j i, swapSlot5_involutive]
  have h2 : (fun w => Coordinate.christoffel rate5 gS w (swapSlot5 a) (swapSlot5 a) i) =
      fun w => Coordinate.christoffel rate5 g w a a (swapSlot5 i) :=
    funext fun w => by rw [hΓ w (swapSlot5 a) (swapSlot5 a) i, swapSlot5_involutive]
  rw [h1, h2, rate5_swapSlot5 a, rate5_swapSlot5 j]
  congr 1
  rw [← Equiv.sum_comp swapSlot5]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hΓ p (swapSlot5 a) (swapSlot5 a) (swapSlot5 k), hΓ p (swapSlot5 k) j i,
    hΓ p (swapSlot5 a) j (swapSlot5 k), hΓ p (swapSlot5 k) (swapSlot5 a) i,
    swapSlot5_involutive, swapSlot5_involutive]

/-- Reverse the meridian coordinate `s ↦ gn.L - s` of a `SmoothGaussianNullCollar`, flipping the
signs of `hs` and `C`, given a nontrivial collapsing vector at `s = gn.L`. -/
def reverseCollar (gn : SmoothGaussianNullCollar)
    (hcoll : ∃ v₁ v₂ : ℝ, (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧
      gn.f 0 gn.L 0 0 * v₁ ^ 2 + 2 * gn.f 0 gn.L 0 1 * v₁ * v₂ + gn.f 0 gn.L 1 1 * v₂ ^ 2 = 0) :
    SmoothGaussianNullCollar where
  l₀ := gn.l₀
  L := gn.L
  l₀_pos := gn.l₀_pos
  L_pos := gn.L_pos
  F := fun l s => gn.F l (gn.L - s)
  hs := fun l s => -gn.hs l (gn.L - s)
  a := fun l s => gn.a l (gn.L - s)
  β := fun l s => gn.β l (gn.L - s)
  C := fun l s i => -gn.C l (gn.L - s) i
  f := fun l s => gn.f l (gn.L - s)
  f_symm := fun l s => gn.f_symm l (gn.L - s)
  C_horizon := fun s hs => by
    have h0 := gn.C_horizon (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    funext i; simp [congrFun h0 i]
  β_pos := fun l hl s hs => gn.β_pos l hl (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  f00_pos := fun s hs => gn.f00_pos (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  detf_pos_open := fun l hl s hs =>
    gn.detf_pos_open l hl (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  detf_axis_left := fun l hl => by simpa using gn.detf_axis_right l hl
  detf_axis_right := fun l hl => by simpa using gn.detf_axis_left l hl
  collapsing_pole := by simpa using hcoll
  F_cont := by
    have hrev : Continuous (fun p : ℝ × ℝ => (p.1, gn.L - p.2)) :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    exact gn.F_cont.comp hrev.continuousOn
      (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩)
  hs_cont := by
    have hrev : Continuous (fun p : ℝ × ℝ => (p.1, gn.L - p.2)) :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    exact (gn.hs_cont.comp hrev.continuousOn
      (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩)).neg
  a_cont := fun i => by
    have hrev : Continuous (fun p : ℝ × ℝ => (p.1, gn.L - p.2)) :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    exact (gn.a_cont i).comp hrev.continuousOn
      (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩)
  β_cont := by
    have hrev : Continuous (fun p : ℝ × ℝ => (p.1, gn.L - p.2)) :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    exact gn.β_cont.comp hrev.continuousOn
      (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩)
  C_cont := fun i => by
    have hrev : Continuous (fun p : ℝ × ℝ => (p.1, gn.L - p.2)) :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    exact ((gn.C_cont i).comp hrev.continuousOn
      (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩)).neg
  f_cont := by
    have hrev : Continuous (fun p : ℝ × ℝ => (p.1, gn.L - p.2)) :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    exact gn.f_cont.comp hrev.continuousOn
      (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩)
  F_c2 := fun l hl s hs =>
    (gn.F_c2 l hl (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp (l, s)
      (contDiffAt_fst.prodMk (contDiffAt_const.sub contDiffAt_snd))
  hs_c2 := fun l hl s hs =>
    ((gn.hs_c2 l hl (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp (l, s)
      (contDiffAt_fst.prodMk (contDiffAt_const.sub contDiffAt_snd))).neg
  a_c2 := fun i l hl s hs =>
    (gn.a_c2 i l hl (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp (l, s)
      (contDiffAt_fst.prodMk (contDiffAt_const.sub contDiffAt_snd))
  β_c2 := fun l hl s hs =>
    (gn.β_c2 l hl (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp (l, s)
      (contDiffAt_fst.prodMk (contDiffAt_const.sub contDiffAt_snd))
  C_c2 := fun i l hl s hs =>
    ((gn.C_c2 i l hl (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp (l, s)
      (contDiffAt_fst.prodMk (contDiffAt_const.sub contDiffAt_snd))).neg
  f_c2 := fun i j l hl s hs =>
    (gn.f_c2 i j l hl (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp (l, s)
      (contDiffAt_fst.prodMk (contDiffAt_const.sub contDiffAt_snd))
  hs0_left := by simp [gn.hs0_right]
  hs0_right := by simp [gn.hs0_left]
  hs0' := fun s => gn.hs0' (gn.L - s)
  hs0_deriv := fun s hs => by
    have h1 := gn.hs0_deriv (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : HasDerivWithinAt (fun t : ℝ => gn.L - t) (-1) (Icc 0 gn.L) s :=
      ((hasDerivAt_const s gn.L).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv (by ring)
    have h3 : HasDerivWithinAt (fun t : ℝ => -gn.hs 0 (gn.L - t))
        (-(gn.hs0' (gn.L - s) * (-1))) (Icc 0 gn.L) s :=
      (h1.comp s h2 (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg
    exact h3.congr_deriv (by ring)
  hs0'_cont := by
    have hrev : Continuous (fun t : ℝ => gn.L - t) := continuous_const.sub continuous_id
    exact gn.hs0'_cont.comp hrev.continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  β0' := fun s => -gn.β0' (gn.L - s)
  β0_deriv := fun s hs => by
    have h1 := gn.β0_deriv (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : HasDerivWithinAt (fun t : ℝ => gn.L - t) (-1) (Icc 0 gn.L) s :=
      ((hasDerivAt_const s gn.L).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv (by ring)
    have h3 : HasDerivWithinAt (fun t : ℝ => gn.β 0 (gn.L - t))
        (gn.β0' (gn.L - s) * (-1)) (Icc 0 gn.L) s :=
      h1.comp s h2 (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    exact h3.congr_deriv (by ring)
  β0'_cont := by
    have hrev : Continuous (fun t : ℝ => gn.L - t) := continuous_const.sub continuous_id
    exact (gn.β0'_cont.comp hrev.continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg
  f0' := fun i j s => -gn.f0' i j (gn.L - s)
  f0'' := fun i j s => gn.f0'' i j (gn.L - s)
  f0_deriv := fun i j s hs => by
    have h1 := gn.f0_deriv i j (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : HasDerivWithinAt (fun t : ℝ => gn.L - t) (-1) (Icc 0 gn.L) s :=
      ((hasDerivAt_const s gn.L).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv (by ring)
    have h3 : HasDerivWithinAt (fun t : ℝ => gn.f 0 (gn.L - t) i j)
        (gn.f0' i j (gn.L - s) * (-1)) (Icc 0 gn.L) s :=
      h1.comp s h2 (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    exact h3.congr_deriv (by ring)
  f0'_deriv := fun i j s hs => by
    have h1 := gn.f0'_deriv i j (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : HasDerivWithinAt (fun t : ℝ => gn.L - t) (-1) (Icc 0 gn.L) s :=
      ((hasDerivAt_const s gn.L).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv (by ring)
    have h3 : HasDerivWithinAt (fun t : ℝ => -gn.f0' i j (gn.L - t))
        (-(gn.f0'' i j (gn.L - s) * (-1))) (Icc 0 gn.L) s :=
      (h1.comp s h2 (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg
    exact h3.congr_deriv (by ring)
  f0'_cont := fun i j => by
    have hrev : Continuous (fun t : ℝ => gn.L - t) := continuous_const.sub continuous_id
    exact ((gn.f0'_cont i j).comp hrev.continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg
  f0''_cont := fun i j => by
    have hrev : Continuous (fun t : ℝ => gn.L - t) := continuous_const.sub continuous_id
    exact (gn.f0''_cont i j).comp hrev.continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  f0'_left := fun i j => by simp [gn.f0'_right i j]
  f0'_right := fun i j => by simp [gn.f0'_left i j]
  sqrtDetf0' := fun s => -gn.sqrtDetf0' (gn.L - s)
  sqrtDetf0_deriv := fun s hs => by
    have h1 := gn.sqrtDetf0_deriv (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : HasDerivWithinAt (fun t : ℝ => gn.L - t) (-1) (Icc 0 gn.L) s :=
      ((hasDerivAt_const s gn.L).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv (by ring)
    have h3 : HasDerivWithinAt (fun t : ℝ => Real.sqrt (gn.f 0 (gn.L - t)).det)
        (gn.sqrtDetf0' (gn.L - s) * (-1)) (Icc 0 gn.L) s :=
      h1.comp s h2 (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    exact h3.congr_deriv (by ring)
  sqrtDetf0'_cont := by
    have hrev : Continuous (fun t : ℝ => gn.L - t) := continuous_const.sub continuous_id
    exact (gn.sqrtDetf0'_cont.comp hrev.continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg
  sqrtDetf0'_left_pos := by simpa using neg_pos.mpr gn.sqrtDetf0'_right_neg
  sqrtDetf0'_right_neg := by simpa using neg_neg_of_pos gn.sqrtDetf0'_left_pos
  vacuum := fun l hl s hs i j => by
    let U₂ : Set (ℝ × ℝ) := Ioo 0 gn.l₀ ×ˢ Ioo 0 gn.L
    have hU₂ : IsOpen U₂ := isOpen_Ioo.prod isOpen_Ioo
    let φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, gn.L - q.2)
    have hφ_c3 : ContDiffOn ℝ 3 φ U₂ :=
      (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
    have hmaps : MapsTo φ U₂ U₂ := fun q hq =>
      ⟨hq.1, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩⟩
    have hG_c2 : ∀ a b : Slot5, ContDiffOn ℝ 2 (fun y => gn.metricGN y a b) U₂ := by
      intro a b y hy
      have hFc := gn.F_c2 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have hhsc := gn.hs_c2 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have ha0 := gn.a_c2 0 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have ha1 := gn.a_c2 1 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have hβc := gn.β_c2 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have hC0 := gn.C_c2 0 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have hC1 := gn.C_c2 1 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have hf00 := gn.f_c2 0 0 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have hf01 := gn.f_c2 0 1 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have hf10 := gn.f_c2 1 0 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have hf11 := gn.f_c2 1 1 y.1 ⟨hy.1.1.le, hy.1.2⟩ y.2 hy.2
      have hfa0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
          gn.f p.1 p.2 0 0 * gn.a p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.a p.1 p.2 1) y :=
        (hf00.mul ha0).add (hf01.mul ha1)
      have hfa1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
          gn.f p.1 p.2 1 0 * gn.a p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.a p.1 p.2 1) y :=
        (hf10.mul ha0).add (hf11.mul ha1)
      have hfC0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
          gn.f p.1 p.2 0 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.C p.1 p.2 1) y :=
        (hf00.mul hC0).add (hf01.mul hC1)
      have hfC1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
          gn.f p.1 p.2 1 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.C p.1 p.2 1) y :=
        (hf10.mul hC0).add (hf11.mul hC1)
      have hgss : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
          gn.β p.1 p.2 + gn.C p.1 p.2 0 * (gn.f p.1 p.2 0 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 0 1 * gn.C p.1 p.2 1) +
            gn.C p.1 p.2 1 * (gn.f p.1 p.2 1 0 * gn.C p.1 p.2 0 + gn.f p.1 p.2 1 1 * gn.C p.1 p.2 1)) y :=
        (hβc.add (hC0.mul hfC0)).add (hC1.mul hfC1)
      have hat : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => gn.metricGN p a b) y := by
        fin_cases a <;> fin_cases b <;>
          simp only [SmoothGaussianNullCollar.metricGN, Matrix.of_apply, Fin.reduceFinMk,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        all_goals first
          | exact contDiffAt_const
          | exact (contDiffAt_fst.pow 2).mul hFc
          | exact contDiffAt_fst.mul hhsc
          | exact contDiffAt_fst.mul hfa0
          | exact contDiffAt_fst.mul hfa1
          | exact hgss
          | exact hfC0
          | exact hfC1
          | exact hf00
          | exact hf01
          | exact hf10
          | exact hf11
      exact hat.contDiffWithinAt
    let gRev : ℝ × ℝ → Matrix Slot5 Slot5 ℝ := fun p =>
      let fa0 := gn.f p.1 (gn.L - p.2) 0 0 * gn.a p.1 (gn.L - p.2) 0 +
        gn.f p.1 (gn.L - p.2) 0 1 * gn.a p.1 (gn.L - p.2) 1
      let fa1 := gn.f p.1 (gn.L - p.2) 1 0 * gn.a p.1 (gn.L - p.2) 0 +
        gn.f p.1 (gn.L - p.2) 1 1 * gn.a p.1 (gn.L - p.2) 1
      let fC0 := gn.f p.1 (gn.L - p.2) 0 0 * (-gn.C p.1 (gn.L - p.2) 0) +
        gn.f p.1 (gn.L - p.2) 0 1 * (-gn.C p.1 (gn.L - p.2) 1)
      let fC1 := gn.f p.1 (gn.L - p.2) 1 0 * (-gn.C p.1 (gn.L - p.2) 0) +
        gn.f p.1 (gn.L - p.2) 1 1 * (-gn.C p.1 (gn.L - p.2) 1)
      let gss := gn.β p.1 (gn.L - p.2) + (-gn.C p.1 (gn.L - p.2) 0) * fC0 +
        (-gn.C p.1 (gn.L - p.2) 1) * fC1
      !![p.1 ^ 2 * gn.F p.1 (gn.L - p.2), 1, p.1 * (-gn.hs p.1 (gn.L - p.2)), p.1 * fa0, p.1 * fa1;
         1, 0, 0, 0, 0;
         p.1 * (-gn.hs p.1 (gn.L - p.2)), 0, gss, fC0, fC1;
         p.1 * fa0, 0, fC0, gn.f p.1 (gn.L - p.2) 0 0, gn.f p.1 (gn.L - p.2) 0 1;
         p.1 * fa1, 0, fC1, gn.f p.1 (gn.L - p.2) 1 0, gn.f p.1 (gn.L - p.2) 1 1]
    let d : Slot5 → ℝ := ![1, 1, -1, 1, 1]
    have hjac : ∀ q : ℝ × ℝ, circularJac φ q = Matrix.diagonal d := by
      intro q
      have hfd1 : fderiv ℝ (fun z : ℝ × ℝ => z.1) q = ContinuousLinearMap.fst ℝ ℝ ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
      have hfd2 : fderiv ℝ (fun z : ℝ × ℝ => gn.L - z.2) q = -(ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        have hd : HasFDerivAt (fun z : ℝ × ℝ => gn.L - z.2)
            (0 - ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
          (hasFDerivAt_const gn.L q).sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        rw [zero_sub] at hd
        exact hd.fderiv
      have h11 : rate5 1 (fun z : ℝ × ℝ => z.1) q = 1 := by simp [rate5, hfd1]
      have h12 : rate5 2 (fun z : ℝ × ℝ => z.1) q = 0 := by simp [rate5, hfd1]
      have h21 : rate5 1 (fun z : ℝ × ℝ => gn.L - z.2) q = 0 := by simp [rate5, hfd2]
      have h22 : rate5 2 (fun z : ℝ × ℝ => gn.L - z.2) q = -1 := by simp [rate5, hfd2]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [circularJac, φ, h11, h12, h21, h22, d]
    have hpb : ∀ q ∈ U₂, gRev q = (circularJac φ q)ᵀ * gn.metricGN (φ q) * circularJac φ q := by
      intro q _
      rw [hjac q, Matrix.diagonal_transpose]
      ext a b
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases a <;> fin_cases b <;>
        simp [gRev, SmoothGaussianNullCollar.metricGN, φ, d] <;>
        ring
    have hgRev_c2 : ∀ a b : Slot5, ContDiffOn ℝ 2 (fun q => gRev q a b) U₂ := by
      intro a b
      have hcd : ContDiffOn ℝ 2
          (fun q => d a * gn.metricGN (φ q) a b * d b) U₂ :=
        (contDiffOn_const.mul ((hG_c2 a b).comp (hφ_c3.of_le (by norm_num)) hmaps)).mul
          contDiffOn_const
      refine hcd.congr fun q hq => ?_
      have hq' := congrFun (congrFun (hpb q hq) a) b
      rw [hjac q, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul] at hq'
      simpa [mul_assoc] using hq'
    have hdet_G : (gn.metricGN (φ (l, s))).det ≠ 0 := by
      rw [gn.metricGN_det]
      have hβ := gn.β_pos l (Ioo_subset_Icc_self hl) (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hf := gn.detf_pos_open l (Ioo_subset_Icc_self hl) (gn.L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      nlinarith
    have hdet_g : (gRev (l, s)).det ≠ 0 := by
      rw [hpb (l, s) ⟨hl, hs⟩, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hjac (l, s),
        Matrix.det_diagonal]
      have hdprod : (∏ k : Slot5, d k) = -1 := by
        simp [d, Fin.prod_univ_five]
      rw [hdprod]
      simpa using hdet_G
    exact ricci5_pullback_circular hU₂ hU₂ hφ_c3 hmaps hG_c2
      (fun y _ => gn.metricGN_symm y) (fun y hy a b => gn.vacuum y.1 hy.1 y.2 hy.2 a b)
      hgRev_c2 hpb ⟨hl, hs⟩ hdet_g hdet_G i j

/-- Swap the two angular coordinates `φ₁ ↔ φ₂` of a `SmoothGaussianNullCollar`. -/
def swapCollar (gn : SmoothGaussianNullCollar) : SmoothGaussianNullCollar where
  l₀ := gn.l₀
  L := gn.L
  l₀_pos := gn.l₀_pos
  L_pos := gn.L_pos
  F := gn.F
  hs := gn.hs
  a := fun l s => ![gn.a l s 1, gn.a l s 0]
  β := gn.β
  C := fun l s => ![gn.C l s 1, gn.C l s 0]
  f := fun l s => swapSym2 (gn.f l s)
  f_symm := fun l s => swapSym2_symm (gn.f_symm l s)
  C_horizon := fun s hs => by
    have h0 := gn.C_horizon s hs
    funext i; fin_cases i <;> simp [congrFun h0 0, congrFun h0 1]
  β_pos := gn.β_pos
  f00_pos := fun s hs => by
    have h00 := gn.f00_pos s hs
    have hdet := gn.detf_pos_open 0 ⟨le_rfl, gn.l₀_pos.le⟩ s hs
    rw [Matrix.det_fin_two, gn.f_symm 0 s] at hdet
    change 0 < gn.f 0 s 1 1
    nlinarith [sq_nonneg (gn.f 0 s 0 1)]
  detf_pos_open := fun l hl s hs => by
    rw [swapSym2_det]; exact gn.detf_pos_open l hl s hs
  detf_axis_left := fun l hl => by rw [swapSym2_det]; exact gn.detf_axis_left l hl
  detf_axis_right := fun l hl => by rw [swapSym2_det]; exact gn.detf_axis_right l hl
  collapsing_pole := by
    obtain ⟨v₁, v₂, hne, hq⟩ := gn.collapsing_pole
    refine ⟨v₂, v₁, hne.symm, ?_⟩
    have hf := gn.f_symm 0 0
    simp only [swapSym2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf]
    linarith
  F_cont := gn.F_cont
  hs_cont := gn.hs_cont
  a_cont := fun i => by fin_cases i; exact gn.a_cont 1; exact gn.a_cont 0
  β_cont := gn.β_cont
  C_cont := fun i => by fin_cases i; exact gn.C_cont 1; exact gn.C_cont 0
  f_cont := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hfe : ∀ a b : Fin 2, ContinuousOn (fun p : ℝ × ℝ => gn.f p.1 p.2 a b)
        (Icc 0 gn.l₀ ×ˢ Icc 0 gn.L) := fun a b =>
      continuousOn_pi.mp (continuousOn_pi.mp gn.f_cont a) b
    fin_cases i <;> fin_cases j <;> simpa [swapSym2] using hfe _ _
  F_c2 := gn.F_c2
  hs_c2 := gn.hs_c2
  a_c2 := fun i => by fin_cases i; exact gn.a_c2 1; exact gn.a_c2 0
  β_c2 := gn.β_c2
  C_c2 := fun i => by fin_cases i; exact gn.C_c2 1; exact gn.C_c2 0
  f_c2 := fun i j => by
    fin_cases i <;> fin_cases j <;> simpa [swapSym2] using gn.f_c2 _ _
  hs0_left := gn.hs0_left
  hs0_right := gn.hs0_right
  hs0' := gn.hs0'
  hs0_deriv := gn.hs0_deriv
  hs0'_cont := gn.hs0'_cont
  β0' := gn.β0'
  β0_deriv := gn.β0_deriv
  β0'_cont := gn.β0'_cont
  f0' := fun i j s =>
    match i, j with
    | 0, 0 => gn.f0' 1 1 s
    | 0, 1 => gn.f0' 1 0 s
    | 1, 0 => gn.f0' 0 1 s
    | 1, 1 => gn.f0' 0 0 s
  f0'' := fun i j s =>
    match i, j with
    | 0, 0 => gn.f0'' 1 1 s
    | 0, 1 => gn.f0'' 1 0 s
    | 1, 0 => gn.f0'' 0 1 s
    | 1, 1 => gn.f0'' 0 0 s
  f0_deriv := fun i j => by fin_cases i <;> fin_cases j <;> simpa [swapSym2] using gn.f0_deriv _ _
  f0'_deriv := fun i j => by fin_cases i <;> fin_cases j <;> exact gn.f0'_deriv _ _
  f0'_cont := fun i j => by fin_cases i <;> fin_cases j <;> exact gn.f0'_cont _ _
  f0''_cont := fun i j => by fin_cases i <;> fin_cases j <;> exact gn.f0''_cont _ _
  f0'_left := fun i j => by fin_cases i <;> fin_cases j <;> exact gn.f0'_left _ _
  f0'_right := fun i j => by fin_cases i <;> fin_cases j <;> exact gn.f0'_right _ _
  sqrtDetf0' := gn.sqrtDetf0'
  sqrtDetf0_deriv := fun s hs => by
    simpa [swapSym2_det] using gn.sqrtDetf0_deriv s hs
  sqrtDetf0'_cont := gn.sqrtDetf0'_cont
  sqrtDetf0'_left_pos := gn.sqrtDetf0'_left_pos
  sqrtDetf0'_right_neg := gn.sqrtDetf0'_right_neg
  vacuum := fun l hl s hs i j => by
    have hEq : (fun p : ℝ × ℝ =>
        let fa0 := swapSym2 (gn.f p.1 p.2) 0 0 * ![gn.a p.1 p.2 1, gn.a p.1 p.2 0] 0 +
          swapSym2 (gn.f p.1 p.2) 0 1 * ![gn.a p.1 p.2 1, gn.a p.1 p.2 0] 1
        let fa1 := swapSym2 (gn.f p.1 p.2) 1 0 * ![gn.a p.1 p.2 1, gn.a p.1 p.2 0] 0 +
          swapSym2 (gn.f p.1 p.2) 1 1 * ![gn.a p.1 p.2 1, gn.a p.1 p.2 0] 1
        let fC0 := swapSym2 (gn.f p.1 p.2) 0 0 * ![gn.C p.1 p.2 1, gn.C p.1 p.2 0] 0 +
          swapSym2 (gn.f p.1 p.2) 0 1 * ![gn.C p.1 p.2 1, gn.C p.1 p.2 0] 1
        let fC1 := swapSym2 (gn.f p.1 p.2) 1 0 * ![gn.C p.1 p.2 1, gn.C p.1 p.2 0] 0 +
          swapSym2 (gn.f p.1 p.2) 1 1 * ![gn.C p.1 p.2 1, gn.C p.1 p.2 0] 1
        let gss := gn.β p.1 p.2 + ![gn.C p.1 p.2 1, gn.C p.1 p.2 0] 0 * fC0 +
          ![gn.C p.1 p.2 1, gn.C p.1 p.2 0] 1 * fC1
        (!![p.1 ^ 2 * gn.F p.1 p.2, 1, p.1 * gn.hs p.1 p.2, p.1 * fa0, p.1 * fa1;
           1, 0, 0, 0, 0;
           p.1 * gn.hs p.1 p.2, 0, gss, fC0, fC1;
           p.1 * fa0, 0, fC0, swapSym2 (gn.f p.1 p.2) 0 0, swapSym2 (gn.f p.1 p.2) 0 1;
           p.1 * fa1, 0, fC1, swapSym2 (gn.f p.1 p.2) 1 0, swapSym2 (gn.f p.1 p.2) 1 1] :
          Matrix Slot5 Slot5 ℝ)) =
        fun p => Matrix.of fun a b => gn.metricGN p (swapSlot5 a) (swapSlot5 b) := by
      funext p; ext a b
      fin_cases a <;> fin_cases b <;>
        simp [swapSym2, SmoothGaussianNullCollar.metricGN, swapSlot5,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
        ring
    change ricci5 _ (l, s) i j = 0
    rw [hEq, ricci5_swap34]
    exact gn.vacuum l hl s hs (swapSlot5 i) (swapSlot5 j)

/-! ## Section 3: Unified Oriented Degenerate Collar Structure -/

/-- Unified oriented 5D degenerate Gaussian-null collar matching the `+x` (at `s = 0`) and
`-x` (at `s = L`) pole conventions of `WeylConjugate` and `CollarInversion`, together with the
basis-adjusted `Ω`, `GMap`, Gram pullback, and horizon-limit/pole-side properties. -/
structure OrientedDegenerateCollar (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) where
  gn : SmoothGaussianNullCollar
  gn_L : gn.L = c1.horizonMeridian.L_H
  Ω : Fin 2 → ℝ
  generator_eq : c2.e.generator = horizonGenerator Ω
  v0 : ℤ × ℤ
  vL : ℤ × ℤ
  v0_prim : PrimitiveLatticeVec v0
  vL_prim : PrimitiveLatticeVec vL
  f_kernel_zero : ∀ l ∈ Icc 0 gn.l₀, gn.f l 0 *ᵥ ![(v0.1 : ℝ), (v0.2 : ℝ)] = 0
  f_kernel_L : ∀ l ∈ Icc 0 gn.l₀, gn.f l gn.L *ᵥ ![(vL.1 : ℝ), (vL.2 : ℝ)] = 0
  ε_l : ℝ
  ε_l_pos : 0 < ε_l
  ε_s : ℝ
  ε_s_pos : 0 < ε_s
  F_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.F p.1 p.2)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  hs_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.hs p.1 p.2)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  a_smooth : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.a p.1 p.2 i)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  β_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.β p.1 p.2)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  C_smooth : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.C p.1 p.2 i)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  f_smooth : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.f p.1 p.2 i j)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  gn_parity_zero : ∀ l ∈ Ioo (-ε_l) (gn.l₀ + ε_l), ∀ t, |t| < ε_s →
    gn.F l (-t) = gn.F l t ∧
    gn.hs l (-t) = -gn.hs l t ∧
    gn.a l (-t) = gn.a l t ∧
    gn.β l (-t) = gn.β l t ∧
    gn.C l (-t) = -gn.C l t ∧
    gn.f l (-t) = gn.f l t
  gn_parity_L : ∀ l ∈ Ioo (-ε_l) (gn.l₀ + ε_l), ∀ t, |t| < ε_s →
    gn.F l (gn.L + t) = gn.F l (gn.L - t) ∧
    gn.hs l (gn.L + t) = -gn.hs l (gn.L - t) ∧
    gn.a l (gn.L + t) = gn.a l (gn.L - t) ∧
    gn.β l (gn.L + t) = gn.β l (gn.L - t) ∧
    gn.C l (gn.L + t) = -gn.C l (gn.L - t) ∧
    gn.f l (gn.L + t) = gn.f l (gn.L - t)
  collarSec : ℝ → ℝ → S.M
  collarSec_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ∞
    (fun p : ℝ × ℝ => collarSec p.1 p.2)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  collarSec_mem_exterior : ∀ l ∈ Ioc 0 gn.l₀, ∀ s ∈ Icc 0 gn.L,
    collarSec l s ∈ S.exterior
  collarSec_regular_iff : ∀ l ∈ Ioc 0 gn.l₀, ∀ s ∈ Icc 0 gn.L,
    collarSec l s ∈ regularExterior S ↔ s ∈ Ioo 0 gn.L
  GMap : Coord5 → S.M
  GMap_smooth : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ GMap
    {x : Coord5 | x 1 ∈ Ioo (-ε_l) (gn.l₀ + ε_l) ∧ x 2 ∈ Ioo (-ε_s) (gn.L + ε_s)}
  GMap_base : ∀ l s : ℝ, GMap ![0, l, s, 0, 0] = collarSec l s
  GMap_orbit : ∀ x : Coord5,
    ∃ t θ₁ θ₂ : ℝ, S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec (x 1) (x 2))) = GMap x
  GMap_metric : ∀ l ∈ Ioo (-ε_l) (gn.l₀ + ε_l), ∀ s ∈ Ioo (-ε_s) (gn.L + ε_s),
    ∀ (v φ₁ φ₂ : ℝ) (i j : Slot5),
      let x : Coord5 := ![v, l, s, φ₁, φ₂]
      S.g.form (GMap x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) GMap x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) GMap x (Pi.single j 1)) =
      gn.metricGN (l, s) i j
  gram_eq : ∀ l ∈ Ioc 0 gn.l₀, ∀ s ∈ Icc 0 gn.L,
    c2.w.g (c2.orbitMap (collarSec l s)) =
      stationaryGram Ω (l ^ 2 * gn.D l s) (fun i => l * gn.a l s i) (gn.f l s)
  killingGram_det : ∀ l ∈ Icc 0 gn.l₀, ∀ s ∈ Icc 0 gn.L,
    (S.killingGram (collarSec l s)).det = -(l ^ 2 * gn.D l s) * (gn.f l s).det
  horizon_tendsto : ∀ s ∈ Icc 0 gn.L,
    Tendsto (fun l => c2.orbitMap (collarSec l s)) (𝓝[>] 0) (𝓝 (0, 0))
  pole_zero_pos_x : ∀ δ_l : ℝ, 0 < δ_l →
    ∃ l ∈ Ioo 0 (min δ_l gn.l₀), 0 < (c2.orbitMap (collarSec l 0)).2

/-- Intermediate collar structure already meridian-oriented (`s = 0` → `+x`, `s = L` → `-x`)
in `S`'s native `(Φ₁, Φ₂)` angular basis, prior to aligning with `c2.basis`. -/
structure NativeOrientedCollar (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) where
  gn : SmoothGaussianNullCollar
  gn_L : gn.L = c1.horizonMeridian.L_H
  v0 : ℤ × ℤ
  vL : ℤ × ℤ
  v0_prim : PrimitiveLatticeVec v0
  vL_prim : PrimitiveLatticeVec vL
  f_kernel_zero : ∀ l ∈ Icc 0 gn.l₀, gn.f l 0 *ᵥ ![(v0.1 : ℝ), (v0.2 : ℝ)] = 0
  f_kernel_L : ∀ l ∈ Icc 0 gn.l₀, gn.f l gn.L *ᵥ ![(vL.1 : ℝ), (vL.2 : ℝ)] = 0
  ε_l : ℝ
  ε_l_pos : 0 < ε_l
  ε_s : ℝ
  ε_s_pos : 0 < ε_s
  F_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.F p.1 p.2)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  hs_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.hs p.1 p.2)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  a_smooth : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.a p.1 p.2 i)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  β_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.β p.1 p.2)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  C_smooth : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.C p.1 p.2 i)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  f_smooth : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.f p.1 p.2 i j)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  gn_parity_zero : ∀ l ∈ Ioo (-ε_l) (gn.l₀ + ε_l), ∀ t, |t| < ε_s →
    gn.F l (-t) = gn.F l t ∧
    gn.hs l (-t) = -gn.hs l t ∧
    gn.a l (-t) = gn.a l t ∧
    gn.β l (-t) = gn.β l t ∧
    gn.C l (-t) = -gn.C l t ∧
    gn.f l (-t) = gn.f l t
  gn_parity_L : ∀ l ∈ Ioo (-ε_l) (gn.l₀ + ε_l), ∀ t, |t| < ε_s →
    gn.F l (gn.L + t) = gn.F l (gn.L - t) ∧
    gn.hs l (gn.L + t) = -gn.hs l (gn.L - t) ∧
    gn.a l (gn.L + t) = gn.a l (gn.L - t) ∧
    gn.β l (gn.L + t) = gn.β l (gn.L - t) ∧
    gn.C l (gn.L + t) = -gn.C l (gn.L - t) ∧
    gn.f l (gn.L + t) = gn.f l (gn.L - t)
  collarSec : ℝ → ℝ → S.M
  collarSec_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ∞
    (fun p : ℝ × ℝ => collarSec p.1 p.2)
    (Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Ioo (-ε_s) (gn.L + ε_s))
  collarSec_mem_exterior : ∀ l ∈ Ioc 0 gn.l₀, ∀ s ∈ Icc 0 gn.L,
    collarSec l s ∈ S.exterior
  collarSec_regular_iff : ∀ l ∈ Ioc 0 gn.l₀, ∀ s ∈ Icc 0 gn.L,
    collarSec l s ∈ regularExterior S ↔ s ∈ Ioo 0 gn.L
  GMap : Coord5 → S.M
  GMap_smooth : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ GMap
    {x : Coord5 | x 1 ∈ Ioo (-ε_l) (gn.l₀ + ε_l) ∧ x 2 ∈ Ioo (-ε_s) (gn.L + ε_s)}
  GMap_base : ∀ l s : ℝ, GMap ![0, l, s, 0, 0] = collarSec l s
  GMap_orbit : ∀ x : Coord5,
    ∃ t θ₁ θ₂ : ℝ, S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec (x 1) (x 2))) = GMap x
  GMap_metric : ∀ l ∈ Ioo (-ε_l) (gn.l₀ + ε_l), ∀ s ∈ Ioo (-ε_s) (gn.L + ε_s),
    ∀ (v φ₁ φ₂ : ℝ) (i j : Slot5),
      let x : Coord5 := ![v, l, s, φ₁, φ₂]
      S.g.form (GMap x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) GMap x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) GMap x (Pi.single j 1)) =
      gn.metricGN (l, s) i j
  native_gram : ∀ l ∈ Icc 0 gn.l₀, ∀ s ∈ Icc 0 gn.L,
    S.killingGram (collarSec l s) =
      stationaryGram ![S.Ω₁, S.Ω₂] (l ^ 2 * gn.D l s) (fun i => l * gn.a l s i) (gn.f l s)
  killingGram_det : ∀ l ∈ Icc 0 gn.l₀, ∀ s ∈ Icc 0 gn.L,
    (S.killingGram (collarSec l s)).det = -(l ^ 2 * gn.D l s) * (gn.f l s).det
  horizon_tendsto : ∀ s ∈ Icc 0 gn.L,
    Tendsto (fun l => c2.orbitMap (collarSec l s)) (𝓝[>] 0) (𝓝 (0, 0))
  pole_zero_pos_x : ∀ δ_l : ℝ, 0 < δ_l →
    ∃ l ∈ Ioo 0 (min δ_l gn.l₀), 0 < (c2.orbitMap (collarSec l 0)).2

lemma gaussianNullMap_smooth {S : SmoothVacuumBlackHoleExterior}
    {vL vR : ℤ × ℤ} {hm : HorizonMeridianData S vL vR}
    (dc : DegenerateCollarData S vL vR hm) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (gaussianNullMap S dc.collarSec)
      {x : Coord5 | x 1 ∈ Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) ∧
        x 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)} := by
  let U : Set Coord5 :=
    {x : Coord5 | x 1 ∈ Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) ∧ x 2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε)}
  let pr (k : Fin 5) : Coord5 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  have h12 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : Coord5 => (x 1, x 2)) U :=
    ((pr 1).contDiff.prodMk (pr 2).contDiff).contMDiff.contMDiffOn
  have hsec : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
      (fun x : Coord5 => dc.collarSec (x 1) (x 2)) U :=
    dc.collarSec_smooth.comp h12 (fun x hx => hx)
  have h0 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0) U :=
    (pr 0).contDiff.contMDiff.contMDiffOn
  have hφ1 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => S.Ω₁ * x 0 + x 3) U :=
    ((contDiff_const.mul (pr 0).contDiff).add (pr 3).contDiff).contMDiff.contMDiffOn
  have hφ2 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => S.Ω₂ * x 0 + x 4) U :=
    ((contDiff_const.mul (pr 0).contDiff).add (pr 4).contDiff).contMDiff.contMDiffOn
  have hax : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
      (fun x : Coord5 => S.axialFlow (S.Ω₁ * x 0 + x 3) (S.Ω₂ * x 0 + x 4) (dc.collarSec (x 1) (x 2))) U := by
    have hprod : ContMDiffOn 𝓘(ℝ, Coord5) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ∞
        (fun x : Coord5 => ((S.Ω₁ * x 0 + x 3, S.Ω₂ * x 0 + x 4), dc.collarSec (x 1) (x 2))) U :=
      (hφ1.prodMk hφ2).prodMk hsec
    exact S.axial_smooth.comp_contMDiffOn hprod
  exact S.station_smooth.comp_contMDiffOn (h0.prodMk hax)

/-- Step 1: Orient the meridian coordinate (`s ↦ L - s` vs `s ↦ s`) using `c2.horizon_poles`. -/
def orientMeridian (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : S.κ = 0) :
    NativeOrientedCollar S c1 c2 := by
  let dc : DegenerateCollarData S c1.vL_hor c1.vR_hor c1.horizonMeridian :=
    Classical.choice (c1.degCollar hκ)
  have hh0 : c2.e.h = 0 := c2.degenerate_iff.mpr hκ
  have hgnL : dc.gn.L = c1.horizonMeridian.L_H := dc.gn_L
  have hhor_lim : ∀ q : S.H,
      Tendsto c2.orbitMap (𝓝[S.exterior] (S.horizonEmb q)) (𝓝 (0, 0)) := by
    intro q
    obtain ⟨x_H, hx_H, hlim⟩ := c2.horizon_limit q
    rw [hh0] at hx_H
    have hx0 : x_H = 0 := le_antisymm hx_H.2 hx_H.1
    rwa [hx0] at hlim
  have hBΩ_det : ((!![1, 0, 0; S.Ω₁, 1, 0; S.Ω₂, 0, 1] : Mat)).det = 1 := by
    rw [Matrix.det_fin_three]; simp
  have hG_smooth_raw := gaussianNullMap_smooth dc
  by_cases hside0 :
      Tendsto (fun ρ => (c2.orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0))).2)
        (𝓝[>] 0) (End.right.germ 0)
  · -- Direct orientation: `s = 0` already approaches `+x` (`End.right.germ 0`).
    refine
      { gn := dc.gn
        gn_L := hgnL
        v0 := c1.vL_hor
        vL := c1.vR_hor
        v0_prim := c1.vL_hor_prim
        vL_prim := c1.vR_hor_prim
        f_kernel_zero := dc.f_kernel_left
        f_kernel_L := fun l hl => by rw [hgnL]; exact dc.f_kernel_right l hl
        ε_l := dc.ε_l
        ε_l_pos := dc.ε_l_pos
        ε_s := c1.horizonMeridian.ε
        ε_s_pos := c1.horizonMeridian.ε_pos
        F_smooth := by rw [hgnL]; exact dc.F_smooth
        hs_smooth := by rw [hgnL]; exact dc.hs_smooth
        a_smooth := fun i => by rw [hgnL]; exact dc.a_smooth i
        β_smooth := by rw [hgnL]; exact dc.β_smooth
        C_smooth := fun i => by rw [hgnL]; exact dc.C_smooth i
        f_smooth := fun i j => by rw [hgnL]; exact dc.f_smooth i j
        gn_parity_zero := dc.gn_parity_left
        gn_parity_L := fun l hl t ht => by rw [hgnL]; exact dc.gn_parity_right l hl t ht
        collarSec := dc.collarSec
        collarSec_smooth := by rw [hgnL]; exact dc.collarSec_smooth
        collarSec_mem_exterior := fun l hl s hs => by
          rw [hgnL] at hs; exact dc.collarSec_mem_exterior l hl s hs
        collarSec_regular_iff := fun l hl s hs => by
          rw [hgnL] at hs ⊢; exact dc.collarSec_regular_iff l hl s hs
        GMap := gaussianNullMap S dc.collarSec
        GMap_smooth := by rw [hgnL]; exact hG_smooth_raw
        GMap_base := fun l s => by simp [gaussianNullMap, S.axial_zero, S.station_zero]
        GMap_orbit := fun x => ⟨x 0, S.Ω₁ * x 0 + x 3, S.Ω₂ * x 0 + x 4, rfl⟩
        GMap_metric := fun l hl s hs v φ₁ φ₂ i j => by
          rw [hgnL] at hs; exact dc.collar_metric l hl s hs v φ₁ φ₂ i j
        native_gram := fun l hl s hs => by
          rw [hgnL] at hs
          exact eq_stationaryGram_of_corotating ![S.Ω₁, S.Ω₂] _ _ _ _
            (dc.gn.f_symm l s) (dc.collar_gram l hl s hs)
        killingGram_det := fun l hl s hs => by
          rw [hgnL] at hs
          have hdet := congrArg Matrix.det (dc.collar_gram l hl s hs)
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hBΩ_det, one_mul, mul_one,
            corotatingGram_det _ _ _ (dc.gn.f_symm l s)] at hdet
          exact hdet
        horizon_tendsto := fun s hs => by
          have hs' : s ∈ Ioo (-c1.horizonMeridian.ε) (c1.horizonMeridian.L_H + c1.horizonMeridian.ε) :=
            ⟨by linarith [hs.1, c1.horizonMeridian.ε_pos],
             by linarith [hs.2, hgnL, c1.horizonMeridian.ε_pos]⟩
          have h0 : dc.collarSec 0 s = S.horizonEmb (c1.horizonMeridian.γ s) :=
            dc.collarSec_horizon s hs'
          have hcont : ContinuousAt (fun l => dc.collarSec l s) 0 := by
            have hopen : IsOpen (Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) ×ˢ
                Ioo (-c1.horizonMeridian.ε) (c1.horizonMeridian.L_H + c1.horizonMeridian.ε)) :=
              isOpen_Ioo.prod isOpen_Ioo
            have hc : ContinuousAt (fun p : ℝ × ℝ => dc.collarSec p.1 p.2) (0, s) :=
              dc.collarSec_smooth.continuousOn.continuousAt
                (hopen.mem_nhds ⟨⟨neg_lt_zero.mpr dc.ε_l_pos, by linarith [dc.gn.l₀_pos, dc.ε_l_pos]⟩, hs'⟩)
            have hline : ContinuousAt (fun l : ℝ => (l, s)) 0 :=
              (continuous_id.prodMk continuous_const).continuousAt
            exact hc.comp (f := fun l : ℝ => (l, s)) hline
          have htend : Tendsto (fun l => dc.collarSec l s) (𝓝[>] 0)
              (𝓝[S.exterior] (S.horizonEmb (c1.horizonMeridian.γ s))) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by rw [← h0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
            filter_upwards [Ioo_mem_nhdsGT dc.gn.l₀_pos] with l hl
            exact dc.collarSec_mem_exterior l ⟨hl.1, hl.2.le⟩ s (by rw [← hgnL]; exact hs)
          exact (hhor_lim (c1.horizonMeridian.γ s)).comp htend
        pole_zero_pos_x := fun δ_l hδ_l => by
          obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := dc.sliceCollar_pole_left δ_l hδ_l
          have hev_pos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
              0 < (c2.orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0))).2 :=
            hside0.eventually self_mem_nhdsWithin
          obtain ⟨ρ, hpos, hρ_mem⟩ := (hev_pos.and (Ioo_mem_nhdsGT hρ₀_pos)).exists
          obtain ⟨l, hl, t, θ₁, θ₂, horb⟩ := hρ₀ ρ hρ_mem
          have hl_ext : dc.collarSec l 0 ∈ S.exterior :=
            dc.collarSec_mem_exterior l ⟨hl.1, hl.2.le.trans (min_le_right _ _)⟩
              0 ⟨le_rfl, c1.horizonMeridian.L_H_pos.le⟩
          have hsc_ext : S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0) ∈ S.exterior :=
            S.sliceCollar_pos_mem_exterior ρ _ hρ_mem.1
          have heq_om : c2.orbitMap (dc.collarSec l 0) =
              c2.orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0)) :=
            (c2.orbitMap_fiber_eq _ hl_ext _ hsc_ext).mpr ⟨t, θ₁, θ₂, horb⟩
          exact ⟨l, hl, by rw [heq_om]; exact hpos⟩ }
  · -- Reversed orientation: `hm.γ L_H` approaches `+x` (`End.right.germ 0`); reverse `s ↦ L - s`.
    have hsideL :
        Tendsto (fun ρ => (c2.orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H))).2)
          (𝓝[>] 0) (End.right.germ 0) := by
      rcases c2.horizon_poles with ⟨_, _, _, hR⟩ | ⟨_, _, hR0, _⟩
      · rwa [hh0] at hR
      · rw [hh0] at hR0; exact absurd hR0 hside0
    have hcoll : ∃ v₁ v₂ : ℝ, (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧
        dc.gn.f 0 dc.gn.L 0 0 * v₁ ^ 2 + 2 * dc.gn.f 0 dc.gn.L 0 1 * v₁ * v₂ +
          dc.gn.f 0 dc.gn.L 1 1 * v₂ ^ 2 = 0 := by
      refine ⟨(c1.vR_hor.1 : ℝ), (c1.vR_hor.2 : ℝ), ?_, ?_⟩
      · by_contra h
        rcases not_or.mp h with ⟨h1', h2'⟩
        have h1 : c1.vR_hor.1 = 0 := Int.cast_eq_zero.mp (not_not.mp h1')
        have h2 : c1.vR_hor.2 = 0 := Int.cast_eq_zero.mp (not_not.mp h2')
        have hprim := c1.vR_hor_prim
        unfold PrimitiveLatticeVec at hprim
        rw [h1, h2] at hprim
        norm_num at hprim
      · have hker := dc.f_kernel_right 0 ⟨le_rfl, dc.gn.l₀_pos.le⟩
        rw [← hgnL] at hker
        have h0 := congrFun hker 0
        have h1 := congrFun hker 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.zero_apply] at h0 h1
        have hsym := dc.gn.f_symm 0 dc.gn.L
        linear_combination (c1.vR_hor.1 : ℝ) * h0 + (c1.vR_hor.2 : ℝ) * h1 -
          (c1.vR_hor.1 : ℝ) * (c1.vR_hor.2 : ℝ) * hsym
    let gn' : SmoothGaussianNullCollar := reverseCollar dc.gn hcoll
    have hgn'L : gn'.L = c1.horizonMeridian.L_H := hgnL
    have hrev_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, dc.gn.L - p.2)) :=
      contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
    let T_A : Coord5 → Coord5 := fun x => ![x 0, x 1, gn'.L - x 2, x 3, x 4]
    have hTA_smooth : ContDiff ℝ ∞ T_A := by
      let pr (k : Fin 5) : Coord5 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
      refine contDiff_pi.mpr fun k => ?_
      fin_cases k
      · exact (pr 0).contDiff
      · exact (pr 1).contDiff
      · exact contDiff_const.sub (pr 2).contDiff
      · exact (pr 3).contDiff
      · exact (pr 4).contDiff
    have hTA_fderiv : ∀ x : Coord5, ∀ i : Slot5,
        fderiv ℝ T_A x (Pi.single i 1) = (if i = 2 then (-1 : ℝ) else 1) • Pi.single i 1 := by
      intro x i
      let L_A : Coord5 →L[ℝ] Coord5 :=
        ContinuousLinearMap.pi fun k =>
          match k with
          | 0 => ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5)
          | 1 => ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)
          | 2 => -(ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5))
          | 3 => ContinuousLinearMap.proj (R := ℝ) (3 : Fin 5)
          | 4 => ContinuousLinearMap.proj (R := ℝ) (4 : Fin 5)
      have hhas : HasFDerivAt T_A L_A x := by
        have heq : T_A = fun y => L_A y + ![0, 0, gn'.L, 0, 0] := by
          funext y; ext k; fin_cases k <;> simp [T_A, L_A, sub_eq_neg_add]
        rw [heq]
        exact L_A.hasFDerivAt.add_const _
      rw [hhas.fderiv]
      ext k; fin_cases i <;> fin_cases k <;> simp [L_A]
    refine
      { gn := gn'
        gn_L := hgnL
        v0 := c1.vR_hor
        vL := c1.vL_hor
        v0_prim := c1.vR_hor_prim
        vL_prim := c1.vL_hor_prim
        f_kernel_zero := fun l hl => by
          change dc.gn.f l (dc.gn.L - 0) *ᵥ _ = 0
          rw [sub_zero, hgnL]; exact dc.f_kernel_right l hl
        f_kernel_L := fun l hl => by
          change dc.gn.f l (dc.gn.L - dc.gn.L) *ᵥ _ = 0
          rw [sub_self]; exact dc.f_kernel_left l hl
        ε_l := dc.ε_l
        ε_l_pos := dc.ε_l_pos
        ε_s := c1.horizonMeridian.ε
        ε_s_pos := c1.horizonMeridian.ε_pos
        F_smooth := dc.F_smooth.comp hrev_cd.contDiffOn
          (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2, hgnL], by linarith [hp.2.1, hgnL]⟩⟩)
        hs_smooth := (dc.hs_smooth.comp hrev_cd.contDiffOn
          (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2, hgnL], by linarith [hp.2.1, hgnL]⟩⟩)).neg
        a_smooth := fun i => (dc.a_smooth i).comp hrev_cd.contDiffOn
          (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2, hgnL], by linarith [hp.2.1, hgnL]⟩⟩)
        β_smooth := dc.β_smooth.comp hrev_cd.contDiffOn
          (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2, hgnL], by linarith [hp.2.1, hgnL]⟩⟩)
        C_smooth := fun i => ((dc.C_smooth i).comp hrev_cd.contDiffOn
          (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2, hgnL], by linarith [hp.2.1, hgnL]⟩⟩)).neg
        f_smooth := fun i j => (dc.f_smooth i j).comp hrev_cd.contDiffOn
          (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2, hgnL], by linarith [hp.2.1, hgnL]⟩⟩)
        gn_parity_zero := fun l hl t ht => by
          have h := dc.gn_parity_right l hl t ht
          have hsub : dc.gn.L - -t = c1.horizonMeridian.L_H + t := by rw [hgnL]; ring
          have hsub' : dc.gn.L - t = c1.horizonMeridian.L_H - t := by rw [hgnL]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · change dc.gn.F l (dc.gn.L - -t) = dc.gn.F l (dc.gn.L - t)
            rw [hsub, hsub']; exact h.1
          · change -dc.gn.hs l (dc.gn.L - -t) = -(-dc.gn.hs l (dc.gn.L - t))
            rw [hsub, hsub', h.2.1]
          · change dc.gn.a l (dc.gn.L - -t) = dc.gn.a l (dc.gn.L - t)
            rw [hsub, hsub']; exact h.2.2.1
          · change dc.gn.β l (dc.gn.L - -t) = dc.gn.β l (dc.gn.L - t)
            rw [hsub, hsub']; exact h.2.2.2.1
          · funext i
            change -dc.gn.C l (dc.gn.L - -t) i = -(-dc.gn.C l (dc.gn.L - t) i)
            rw [hsub, hsub', congrFun h.2.2.2.2.1 i]
            simp
          · change dc.gn.f l (dc.gn.L - -t) = dc.gn.f l (dc.gn.L - t)
            rw [hsub, hsub']; exact h.2.2.2.2.2
        gn_parity_L := fun l hl t ht => by
          have h := dc.gn_parity_left l hl t ht
          have hsub : dc.gn.L - (dc.gn.L + t) = -t := by ring
          have hsub' : dc.gn.L - (dc.gn.L - t) = t := by ring
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · change dc.gn.F l (dc.gn.L - (dc.gn.L + t)) = dc.gn.F l (dc.gn.L - (dc.gn.L - t))
            rw [hsub, hsub']; exact h.1
          · change -dc.gn.hs l (dc.gn.L - (dc.gn.L + t)) = -(-dc.gn.hs l (dc.gn.L - (dc.gn.L - t)))
            rw [hsub, hsub', h.2.1]
          · change dc.gn.a l (dc.gn.L - (dc.gn.L + t)) = dc.gn.a l (dc.gn.L - (dc.gn.L - t))
            rw [hsub, hsub']; exact h.2.2.1
          · change dc.gn.β l (dc.gn.L - (dc.gn.L + t)) = dc.gn.β l (dc.gn.L - (dc.gn.L - t))
            rw [hsub, hsub']; exact h.2.2.2.1
          · funext i
            change -dc.gn.C l (dc.gn.L - (dc.gn.L + t)) i = -(-dc.gn.C l (dc.gn.L - (dc.gn.L - t)) i)
            rw [hsub, hsub', congrFun h.2.2.2.2.1 i]
            simp
          · change dc.gn.f l (dc.gn.L - (dc.gn.L + t)) = dc.gn.f l (dc.gn.L - (dc.gn.L - t))
            rw [hsub, hsub']; exact h.2.2.2.2.2
        collarSec := fun l s => dc.collarSec l (dc.gn.L - s)
        collarSec_smooth := dc.collarSec_smooth.comp hrev_cd.contMDiff.contMDiffOn
          (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2, hgnL], by linarith [hp.2.1, hgnL]⟩⟩)
        collarSec_mem_exterior := fun l hl s hs =>
          dc.collarSec_mem_exterior l hl (dc.gn.L - s) ⟨by linarith [hs.2, hgnL], by linarith [hs.1, hgnL]⟩
        collarSec_regular_iff := fun l hl s hs => by
          have h := dc.collarSec_regular_iff l hl (dc.gn.L - s)
            ⟨by linarith [hs.2, hgnL], by linarith [hs.1, hgnL]⟩
          rw [h]
          constructor <;> intro h' <;> exact ⟨by linarith [h'.2, hgnL], by linarith [h'.1, hgnL]⟩
        GMap := fun x => gaussianNullMap S dc.collarSec (T_A x)
        GMap_smooth := hG_smooth_raw.comp hTA_smooth.contMDiff.contMDiffOn
          (fun x hx => ⟨hx.1, ⟨by simp [T_A]; linarith [hx.2.2, hgn'L],
            by simp [T_A]; linarith [hx.2.1, hgn'L]⟩⟩)
        GMap_base := fun l s => by
          simp [gaussianNullMap, T_A, S.axial_zero, S.station_zero]
          rfl
        GMap_orbit := fun x => ⟨x 0, S.Ω₁ * x 0 + x 3, S.Ω₂ * x 0 + x 4, rfl⟩
        GMap_metric := fun l hl s hs v φ₁ φ₂ i j => by
          dsimp only
          set x : Coord5 := ![v, l, s, φ₁, φ₂]
          have hTA_mem : T_A x ∈
              {y : Coord5 | y 1 ∈ Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) ∧
                y 2 ∈ Ioo (-c1.horizonMeridian.ε) (c1.horizonMeridian.L_H + c1.horizonMeridian.ε)} :=
            ⟨hl, ⟨by simp [T_A, x]; linarith [hs.2, hgn'L], by simp [T_A, x]; linarith [hs.1, hgn'L]⟩⟩
          have hopen : IsOpen {y : Coord5 | y 1 ∈ Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) ∧
              y 2 ∈ Ioo (-c1.horizonMeridian.ε) (c1.horizonMeridian.L_H + c1.horizonMeridian.ε)} :=
            (isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2))
          have hmd1 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) (T_A x) :=
            (hG_smooth_raw.contMDiffAt (hopen.mem_nhds hTA_mem)).mdifferentiableAt (by simp)
          have hmd2 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_A x :=
            hTA_smooth.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
          have hchain : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
              (fun y => gaussianNullMap S dc.collarSec (T_A y)) x =
              (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) (T_A x)).comp
                (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_A x) :=
            mfderiv_comp x hmd1 hmd2
          have hmfTA : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_A x = fderiv ℝ T_A x :=
            mfderiv_eq_fderiv
          have hpush : ∀ k : Slot5,
              mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y => gaussianNullMap S dc.collarSec (T_A y)) x
                (Pi.single k 1) =
              (if k = 2 then (-1 : ℝ) else 1) •
                mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) (T_A x)
                  (Pi.single k 1) := fun k => by
            have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y => gaussianNullMap S dc.collarSec (T_A y)) x
                (Pi.single k 1) =
                mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) (T_A x)
                  (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_A x (Pi.single k 1)) := by
              rw [hchain]; rfl
            have hTA_k : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_A x (Pi.single k 1) =
                (if k = 2 then (-1 : ℝ) else 1) • (Pi.single k 1 : Coord5) :=
              (congrArg (fun L : Coord5 →L[ℝ] Coord5 => L (Pi.single k 1)) hmfTA).trans
                (hTA_fderiv x k)
            rw [h1, hTA_k]
            exact map_smul _ _ _
          rw [hpush i, hpush j]
          set vi := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) (T_A x) (Pi.single i 1)
          set vj := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S dc.collarSec) (T_A x) (Pi.single j 1)
          have hbilin :
              S.g.form (gaussianNullMap S dc.collarSec (T_A x))
                ((if i = 2 then (-1 : ℝ) else 1) • vi) ((if j = 2 then (-1 : ℝ) else 1) • vj) =
              (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) *
                S.g.form (gaussianNullMap S dc.collarSec (T_A x)) vi vj := by
            rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
            ring
          rw [hbilin]
          have hTAx_eq : T_A x = ![v, l, dc.gn.L - s, φ₁, φ₂] := by
            ext k; fin_cases k <;> rfl
          have hmet := dc.collar_metric l hl (dc.gn.L - s)
            ⟨by linarith [hs.2, hgnL], by linarith [hs.1, hgnL]⟩ v φ₁ φ₂ i j
          rw [← hTAx_eq] at hmet
          change (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) *
            S.g.form (gaussianNullMap S dc.collarSec (T_A x)) vi vj = _
          rw [hmet]
          fin_cases i <;> fin_cases j <;>
            simp [gn', reverseCollar, SmoothGaussianNullCollar.metricGN,
              -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
            ring
        native_gram := fun l hl s hs => by
          have hs' : dc.gn.L - s ∈ Icc 0 c1.horizonMeridian.L_H :=
            ⟨by linarith [hs.2, hgnL], by linarith [hs.1, hgnL]⟩
          exact eq_stationaryGram_of_corotating ![S.Ω₁, S.Ω₂] _ _ _ _
            (dc.gn.f_symm l (dc.gn.L - s)) (dc.collar_gram l hl (dc.gn.L - s) hs')
        killingGram_det := fun l hl s hs => by
          have hs' : dc.gn.L - s ∈ Icc 0 c1.horizonMeridian.L_H :=
            ⟨by linarith [hs.2, hgnL], by linarith [hs.1, hgnL]⟩
          have hdet := congrArg Matrix.det (dc.collar_gram l hl (dc.gn.L - s) hs')
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hBΩ_det, one_mul, mul_one,
            corotatingGram_det _ _ _ (dc.gn.f_symm l (dc.gn.L - s))] at hdet
          exact hdet
        horizon_tendsto := fun s hs => by
          have hs' : dc.gn.L - s ∈ Ioo (-c1.horizonMeridian.ε) (c1.horizonMeridian.L_H + c1.horizonMeridian.ε) :=
            ⟨by linarith [hs.2, hgnL, c1.horizonMeridian.ε_pos],
             by linarith [hs.1, hgnL, c1.horizonMeridian.ε_pos]⟩
          have h0 : dc.collarSec 0 (dc.gn.L - s) = S.horizonEmb (c1.horizonMeridian.γ (dc.gn.L - s)) :=
            dc.collarSec_horizon (dc.gn.L - s) hs'
          have hcont : ContinuousAt (fun l => dc.collarSec l (dc.gn.L - s)) 0 := by
            have hopen : IsOpen (Ioo (-dc.ε_l) (dc.gn.l₀ + dc.ε_l) ×ˢ
                Ioo (-c1.horizonMeridian.ε) (c1.horizonMeridian.L_H + c1.horizonMeridian.ε)) :=
              isOpen_Ioo.prod isOpen_Ioo
            have hc : ContinuousAt (fun p : ℝ × ℝ => dc.collarSec p.1 p.2) (0, dc.gn.L - s) :=
              dc.collarSec_smooth.continuousOn.continuousAt
                (hopen.mem_nhds ⟨⟨neg_lt_zero.mpr dc.ε_l_pos, by linarith [dc.gn.l₀_pos, dc.ε_l_pos]⟩, hs'⟩)
            have hline : ContinuousAt (fun l : ℝ => (l, dc.gn.L - s)) 0 :=
              (continuous_id.prodMk continuous_const).continuousAt
            exact hc.comp (f := fun l : ℝ => (l, dc.gn.L - s)) hline
          have htend : Tendsto (fun l => dc.collarSec l (dc.gn.L - s)) (𝓝[>] 0)
              (𝓝[S.exterior] (S.horizonEmb (c1.horizonMeridian.γ (dc.gn.L - s)))) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by rw [← h0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
            filter_upwards [Ioo_mem_nhdsGT dc.gn.l₀_pos] with l hl
            exact dc.collarSec_mem_exterior l ⟨hl.1, hl.2.le⟩ (dc.gn.L - s)
              ⟨by linarith [hs.2, hgnL], by linarith [hs.1, hgnL]⟩
          exact (hhor_lim (c1.horizonMeridian.γ (dc.gn.L - s))).comp htend
        pole_zero_pos_x := fun δ_l hδ_l => by
          obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := dc.sliceCollar_pole_right δ_l hδ_l
          have hev_pos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
              0 < (c2.orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H))).2 :=
            hsideL.eventually self_mem_nhdsWithin
          obtain ⟨ρ, hpos, hρ_mem⟩ := (hev_pos.and (Ioo_mem_nhdsGT hρ₀_pos)).exists
          obtain ⟨l, hl, t, θ₁, θ₂, horb⟩ := hρ₀ ρ hρ_mem
          have hl_ext : dc.collarSec l c1.horizonMeridian.L_H ∈ S.exterior :=
            dc.collarSec_mem_exterior l ⟨hl.1, hl.2.le.trans (min_le_right _ _)⟩
              c1.horizonMeridian.L_H ⟨c1.horizonMeridian.L_H_pos.le, le_rfl⟩
          have hsc_ext : S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H) ∈ S.exterior :=
            S.sliceCollar_pos_mem_exterior ρ _ hρ_mem.1
          have heq_om : c2.orbitMap (dc.collarSec l c1.horizonMeridian.L_H) =
              c2.orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H)) :=
            (c2.orbitMap_fiber_eq _ hl_ext _ hsc_ext).mpr ⟨t, θ₁, θ₂, horb⟩
          refine ⟨l, hl, ?_⟩
          rw [sub_zero, hgnL, heq_om]
          exact hpos }

/-- Step 2: Align the angular coordinates `(φ₁, φ₂)` with `c2.basis` (`1` vs `angularSwapMat`). -/
def applyBasis {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (noc : NativeOrientedCollar S c1 c2) :
    OrientedDegenerateCollar S c1 c2 := by
  by_cases hbasis : c2.basis = 1
  · -- Standard angular basis: keep `noc` directly.
    refine
      { gn := noc.gn
        gn_L := noc.gn_L
        Ω := ![S.Ω₁, S.Ω₂]
        generator_eq := by
          have hgen := c2.generator_eq
          rw [hbasis] at hgen
          have hK1 : killingBasisMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [killingBasisMatrix]
          rw [hK1, Matrix.one_mulVec] at hgen
          exact hgen
        v0 := noc.v0
        vL := noc.vL
        v0_prim := noc.v0_prim
        vL_prim := noc.vL_prim
        f_kernel_zero := noc.f_kernel_zero
        f_kernel_L := noc.f_kernel_L
        ε_l := noc.ε_l
        ε_l_pos := noc.ε_l_pos
        ε_s := noc.ε_s
        ε_s_pos := noc.ε_s_pos
        F_smooth := noc.F_smooth
        hs_smooth := noc.hs_smooth
        a_smooth := noc.a_smooth
        β_smooth := noc.β_smooth
        C_smooth := noc.C_smooth
        f_smooth := noc.f_smooth
        gn_parity_zero := noc.gn_parity_zero
        gn_parity_L := noc.gn_parity_L
        collarSec := noc.collarSec
        collarSec_smooth := noc.collarSec_smooth
        collarSec_mem_exterior := noc.collarSec_mem_exterior
        collarSec_regular_iff := noc.collarSec_regular_iff
        GMap := noc.GMap
        GMap_smooth := noc.GMap_smooth
        GMap_base := noc.GMap_base
        GMap_orbit := noc.GMap_orbit
        GMap_metric := noc.GMap_metric
        gram_eq := fun l hl s hs => by
          have hpb := c2.gram_pullback (noc.collarSec l s) (noc.collarSec_mem_exterior l hl s hs)
          rw [hbasis] at hpb
          have hK1 : killingBasisMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [killingBasisMatrix]
          rw [hK1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hpb
          rw [hpb, noc.native_gram l (Ioc_subset_Icc_self hl) s hs]
        killingGram_det := noc.killingGram_det
        horizon_tendsto := noc.horizon_tendsto
        pole_zero_pos_x := noc.pole_zero_pos_x }
  · -- Swapped angular basis: apply `swapCollar` and permute `(φ₁, φ₂)` in `GMap`.
    have hswap : c2.basis = Bridges.angularSwapMat :=
      c2.basis_std_or_swap.resolve_left hbasis
    let gn' : SmoothGaussianNullCollar := swapCollar noc.gn
    let T_B : Coord5 → Coord5 := fun x => ![x 0, x 1, x 2, x 4, x 3]
    have hTB_smooth : ContDiff ℝ ∞ T_B := by
      let pr (k : Fin 5) : Coord5 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
      refine contDiff_pi.mpr fun k => ?_
      fin_cases k
      · exact (pr 0).contDiff
      · exact (pr 1).contDiff
      · exact (pr 2).contDiff
      · exact (pr 4).contDiff
      · exact (pr 3).contDiff
    have hTB_fderiv : ∀ x : Coord5, ∀ i : Slot5,
        fderiv ℝ T_B x (Pi.single i 1) = Pi.single (swapSlot5 i) 1 := by
      intro x i
      let L_B : Coord5 →L[ℝ] Coord5 :=
        ContinuousLinearMap.pi fun k =>
          match k with
          | 0 => ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5)
          | 1 => ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)
          | 2 => ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5)
          | 3 => ContinuousLinearMap.proj (R := ℝ) (4 : Fin 5)
          | 4 => ContinuousLinearMap.proj (R := ℝ) (3 : Fin 5)
      have hhas : HasFDerivAt T_B L_B x := by
        have heq : T_B = fun y => L_B y := by
          funext y; ext k; fin_cases k <;> rfl
        rw [heq]; exact L_B.hasFDerivAt
      rw [hhas.fderiv]
      ext k; fin_cases i <;> fin_cases k <;> simp [L_B, swapSlot5]
    refine
      { gn := gn'
        gn_L := noc.gn_L
        Ω := ![S.Ω₂, S.Ω₁]
        generator_eq := by
          have hgen := c2.generator_eq
          rw [hswap] at hgen
          ext i
          have h0 := congrFun hgen 0
          have h1 := congrFun hgen 1
          have h2 := congrFun hgen 2
          simp only [killingBasisMatrix, Bridges.angularSwapMat, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Int.cast_zero,
            Int.cast_one, zero_mul, one_mul, zero_add, add_zero] at h0 h1 h2
          fin_cases i <;> simp [horizonGenerator, h0, h1, h2]
        v0 := (noc.v0.2, noc.v0.1)
        vL := (noc.vL.2, noc.vL.1)
        v0_prim := by
          unfold PrimitiveLatticeVec
          rw [Int.gcd_comm]
          exact noc.v0_prim
        vL_prim := by
          unfold PrimitiveLatticeVec
          rw [Int.gcd_comm]
          exact noc.vL_prim
        f_kernel_zero := fun l hl => by
          have hker := noc.f_kernel_zero l hl
          have h0 := congrFun hker 0
          have h1 := congrFun hker 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply] at h0 h1
          ext i; fin_cases i <;>
            simp [gn', swapCollar, swapSym2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
            linarith
        f_kernel_L := fun l hl => by
          have hker := noc.f_kernel_L l hl
          have h0 := congrFun hker 0
          have h1 := congrFun hker 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply] at h0 h1
          ext i; fin_cases i <;>
            simp [gn', swapCollar, swapSym2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
            linarith
        ε_l := noc.ε_l
        ε_l_pos := noc.ε_l_pos
        ε_s := noc.ε_s
        ε_s_pos := noc.ε_s_pos
        F_smooth := noc.F_smooth
        hs_smooth := noc.hs_smooth
        a_smooth := fun i => by
          fin_cases i
          · exact noc.a_smooth 1
          · exact noc.a_smooth 0
        β_smooth := noc.β_smooth
        C_smooth := fun i => by
          fin_cases i
          · exact noc.C_smooth 1
          · exact noc.C_smooth 0
        f_smooth := fun i j => by
          fin_cases i <;> fin_cases j <;> simpa [gn', swapCollar, swapSym2] using noc.f_smooth _ _
        gn_parity_zero := fun l hl t ht => by
          have h := noc.gn_parity_zero l hl t ht
          refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, ?_, ?_⟩
          · funext i; fin_cases i <;> simp [gn', swapCollar, congrFun h.2.2.1 0, congrFun h.2.2.1 1]
          · funext i; fin_cases i <;> simp [gn', swapCollar, congrFun h.2.2.2.2.1 0, congrFun h.2.2.2.2.1 1]
          · ext i j; fin_cases i <;> fin_cases j <;> simp [gn', swapCollar, swapSym2, h.2.2.2.2.2]
        gn_parity_L := fun l hl t ht => by
          have h := noc.gn_parity_L l hl t ht
          refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, ?_, ?_⟩
          · funext i; fin_cases i <;> simp [gn', swapCollar, congrFun h.2.2.1 0, congrFun h.2.2.1 1]
          · funext i; fin_cases i <;> simp [gn', swapCollar, congrFun h.2.2.2.2.1 0, congrFun h.2.2.2.2.1 1]
          · ext i j; fin_cases i <;> fin_cases j <;> simp [gn', swapCollar, swapSym2, h.2.2.2.2.2]
        collarSec := noc.collarSec
        collarSec_smooth := noc.collarSec_smooth
        collarSec_mem_exterior := noc.collarSec_mem_exterior
        collarSec_regular_iff := noc.collarSec_regular_iff
        GMap := fun x => noc.GMap (T_B x)
        GMap_smooth := noc.GMap_smooth.comp hTB_smooth.contMDiff.contMDiffOn
          (fun x hx => ⟨hx.1, hx.2⟩)
        GMap_base := fun l s => by
          have hT0 : T_B ![0, l, s, 0, 0] = ![0, l, s, 0, 0] := by ext k; fin_cases k <;> rfl
          rw [hT0]; exact noc.GMap_base l s
        GMap_orbit := fun x => by
          have h1 : (T_B x) 1 = x 1 := rfl
          have h2 : (T_B x) 2 = x 2 := rfl
          simpa [h1, h2] using noc.GMap_orbit (T_B x)
        GMap_metric := fun l hl s hs v φ₁ φ₂ i j => by
          dsimp only
          set x : Coord5 := ![v, l, s, φ₁, φ₂]
          have hTB_mem : T_B x ∈
              {y : Coord5 | y 1 ∈ Ioo (-noc.ε_l) (noc.gn.l₀ + noc.ε_l) ∧
                y 2 ∈ Ioo (-noc.ε_s) (noc.gn.L + noc.ε_s)} := ⟨hl, hs⟩
          have hopen : IsOpen {y : Coord5 | y 1 ∈ Ioo (-noc.ε_l) (noc.gn.l₀ + noc.ε_l) ∧
              y 2 ∈ Ioo (-noc.ε_s) (noc.gn.L + noc.ε_s)} :=
            (isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2))
          have hmd1 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) noc.GMap (T_B x) :=
            (noc.GMap_smooth.contMDiffAt (hopen.mem_nhds hTB_mem)).mdifferentiableAt (by simp)
          have hmd2 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_B x :=
            hTB_smooth.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
          have hchain : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y => noc.GMap (T_B y)) x =
              (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) noc.GMap (T_B x)).comp
                (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_B x) :=
            mfderiv_comp x hmd1 hmd2
          have hmfTB : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_B x = fderiv ℝ T_B x :=
            mfderiv_eq_fderiv
          have hpush : ∀ k : Slot5,
              mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y => noc.GMap (T_B y)) x (Pi.single k 1) =
              mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) noc.GMap (T_B x) (Pi.single (swapSlot5 k) 1) := fun k => by
            have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y => noc.GMap (T_B y)) x (Pi.single k 1) =
                mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) noc.GMap (T_B x)
                  (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_B x (Pi.single k 1)) := by
              rw [hchain]; rfl
            have hTB_k : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) T_B x (Pi.single k 1) =
                (Pi.single (swapSlot5 k) 1 : Coord5) :=
              (congrArg (fun L : Coord5 →L[ℝ] Coord5 => L (Pi.single k 1)) hmfTB).trans
                (hTB_fderiv x k)
            rw [h1, hTB_k]
          rw [hpush i, hpush j]
          have hTBx_eq : T_B x = ![v, l, s, φ₂, φ₁] := by ext k; fin_cases k <;> rfl
          have hmet := noc.GMap_metric l hl s hs v φ₂ φ₁ (swapSlot5 i) (swapSlot5 j)
          rw [← hTBx_eq] at hmet
          rw [hmet]
          fin_cases i <;> fin_cases j <;>
            simp [gn', swapCollar, swapSym2, SmoothGaussianNullCollar.metricGN, swapSlot5,
              -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
            ring
        gram_eq := fun l hl s hs => by
          have hpb := c2.gram_pullback (noc.collarSec l s) (noc.collarSec_mem_exterior l hl s hs)
          rw [hswap] at hpb
          rw [hpb, noc.native_gram l (Ioc_subset_Icc_self hl) s hs,
            killingBasisMatrix_swap_stationaryGram _ _ _ _ (noc.gn.f_symm l s)]
          have hD : gn'.D l s = noc.gn.D l s := by
            simp only [gn', swapCollar, SmoothGaussianNullCollar.D, swapSym2, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
          have hq : (fun i => l * gn'.a l s i) = ![l * noc.gn.a l s 1, l * noc.gn.a l s 0] := by
            funext i; fin_cases i <;> simp [gn', swapCollar]
          rw [hD, hq]
          rfl
        killingGram_det := fun l hl s hs => by
          have hdet := noc.killingGram_det l hl s hs
          have hD : gn'.D l s = noc.gn.D l s := by
            simp only [gn', swapCollar, SmoothGaussianNullCollar.D, swapSym2, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
          have hfdet : (gn'.f l s).det = (noc.gn.f l s).det := swapSym2_det _
          rw [hD, hfdet]
          exact hdet
        horizon_tendsto := noc.horizon_tendsto
        pole_zero_pos_x := noc.pole_zero_pos_x }

/-- Build an `OrientedDegenerateCollar` from `(S, c1, c2, hκ)` by first orienting the meridian
coordinate via `c2.horizon_poles` and then aligning the angular basis via `c2.basis`. -/
def buildOrientedCollar (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : S.κ = 0) :
    OrientedDegenerateCollar S c1 c2 :=
  applyBasis (orientMeridian S c1 c2 hκ)

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge
