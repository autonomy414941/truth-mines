module

public import TruthMines.Results.HybridDensity.CharacterDisc
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! # Small powers for the inverse of an imprimitive Dirichlet function -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open Complex Metric DirichletCharacter HybridDensity
open TruthMines.Core.NumberTheory.Analytic
open scoped Classical

variable {q : ℕ} [NeZero q]

def invChar (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (if χ = 1 then s-1 else 1) / poleFreeLFunction χ s

theorem invChar_eq (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    invChar χ s = (LFunction χ s)⁻¹ := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [invChar, poleFreeLFunction, ite_true, LFunctionTrivChar₁,
      Function.update_of_ne hs, LFunctionTrivChar]
    rw [div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hs), mul_one]
  · simp [invChar, poleFreeLFunction, hχ]

theorem invChar_diff (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hn : poleFreeLFunction χ s ≠ 0) : DifferentiableAt ℂ (invChar χ) s := by
  unfold invChar
  apply DifferentiableAt.div _ (differentiable_poleFreeLFunction χ s) hn
  by_cases hχ : χ = 1
  · simp only [ite_eq_left hχ]; fun_prop
  · simp only [ite_eq_right hχ]; fun_prop

private theorem invChar_majorant (χ : DirichletCharacter ℂ q) {s c : ℂ} (hc : c.re = 2)
    (hs : ‖s-c‖ ≤ 5/4) {B Z : ℝ} (hB : 1 ≤ B)
    (hl : 1 ≤ ‖LFunction χ c‖ * B)
    (hz : ‖poleFreeLFunction χ c‖ ≤ ‖poleFreeLFunction χ s‖ * Z) :
    ‖invChar χ s‖ ≤ 3 * B * Z := by
  have h0 : 0 < B := by linarith
  have hc' : c ≠ 1 := by intro h; rw [h,one_re] at hc; linarith
  have hcs : 1 ≤ ‖c-1‖ := by
    have ht := Complex.re_le_norm (c-1)
    rw [sub_re,hc,one_re] at ht
    linarith
  have hp : 0 ≤ poleScale χ c := by unfold poleScale; split <;> positivity
  have ht : ‖if χ = 1 then s-1 else (1:ℂ)‖ ≤ 3 * poleScale χ c := by
    unfold poleScale
    split
    · have hi := norm_sub_le_norm_sub_add_norm_sub s c 1
      linarith
    · norm_num
  have hn : 0 < ‖poleFreeLFunction χ s‖ := by
    by_contra! h
    have he := le_antisymm h (norm_nonneg _)
    rw [he, zero_mul] at hz
    linarith [half_le_norm_poleFreeLFunction χ hc]
  rw [invChar, norm_div, div_le_iff₀ hn]
  calc
    _ ≤ 3 * (poleScale χ c * (‖LFunction χ c‖ * B)) :=
      ht.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp hl) (by norm_num))
    _ = 3 * (‖poleFreeLFunction χ c‖ * B) := by rw [scaledNorm χ hc']; ring
    _ ≤ 3 * (‖poleFreeLFunction χ s‖ * Z * B) := by gcongr
    _ = _ := by ring

theorem invChar_bound {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      (∀ w : ℂ, 1 / 2 < w.re → poleFreeLFunction χ w ≠ 0) →
      ∀ (T V : ℝ), 2 ≤ T → 1 ≤ V → (N : ℝ) ≤ T ^ 2 →
      ∀ s : ℂ, 3 / 4 ≤ s.re → |s.im| ≤ 3 * T * V →
        ‖invChar χ s‖ ≤ K * T ^ ε * V := by
  obtain ⟨A,hA,hi⟩ := innerCharacterBound
  obtain ⟨B,hB,hl⟩ := uniformL
  obtain ⟨D,hD,hd⟩ := subpower_comparison (r := 5/4) (by norm_num) (by norm_num) hA
    (show 0 < ε/4 by positivity)
  have hb : 0 < B := by linarith
  refine ⟨max B (3 * B * D * 10^ε),lt_of_lt_of_le hb (le_max_left _ _),?_⟩
  intro N _ χ hne T V hT hV hN s hs ht
  have hU : 2 ≤ T * V := hT.trans (le_mul_of_one_le_right (by linarith) hV)
  have hp : 0 < T := by linarith
  have hv : 0 < V := by linarith
  have hpow : 1 ≤ T^ε := Real.one_le_rpow (by linarith) hε.le
  by_cases hs' : 3 / 2 ≤ s.re
  · have h1 : s ≠ 1 := by intro he; rw [he,one_re] at hs'; linarith
    have hz := (hl _ χ s hs').2
    have hn : 0 < ‖LFunction χ s‖ := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hz) hb.le
    rw [invChar_eq _ h1,norm_inv]
    have hi : ‖LFunction χ s‖⁻¹ ≤ B := (inv_le_iff_one_le_mul₀ hn).mpr (by rwa [mul_comm])
    exact ((hi.trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right (le_trans hb.le (le_max_left _ _)) hpow)).trans
        (le_mul_of_one_le_right (by positivity) hV)
  let c : ℂ := 2 + (s.im : ℂ)*I
  have hc : c.re = 2 := by simp [c]
  have hNU : (N : ℝ) ≤ (T * V) ^ 2 := hN.trans (by
    gcongr; exact le_mul_of_one_le_right hp.le hV)
  have hcn : ‖c‖ ≤ 4 * (T * V) := by
    have h : ‖c‖ ≤ 2 + |s.im| := (norm_add_le _ _).trans (by simp)
    linarith
  have hz : ‖s-c‖ ≤ 5/4 := by
    have he : s-c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [he, norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  have hfree (w : ℂ) (hw : w ∈ ball c (3 / 2)) : poleFreeLFunction χ w ≠ 0 := by
    have h := (abs_re_le_norm (w-c)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [sub_re,hc,abs_lt] at h
    exact hne w (by linarith)
  have hzo : 1 < ((10:ℝ)*(T*V))^4 := one_lt_pow₀ (by linarith) (by decide)
  have hcomp := (hd (poleFreeLFunction χ) c _ hzo
    (differentiable_poleFreeLFunction χ).differentiableOn hfree (hi _ χ c hc)
    (outerCharacterBound χ hc hU hNU hcn) s hz).2
  have he : ((10 * (T * V)) ^ (4 : ℕ)) ^ (ε / 4) = (10 : ℝ) ^ ε * (T ^ ε * V ^ ε) := by
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(4:ℕ) : ℝ) * (ε / 4) = ε by push_cast; ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hp.le hv.le]
  have hve : V ^ ε ≤ V := by simpa using Real.rpow_le_rpow_of_exponent_le hV hε'
  refine (invChar_majorant χ hc hz hB (hl _ χ c (by linarith)).2 hcomp).trans ?_
  rw [he]
  calc
    _ = 3 * B * D * 10^ε * T^ε * V^ε := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end TruthMines.Results.HybridDensity.LogFree
