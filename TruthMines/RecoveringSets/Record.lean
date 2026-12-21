module

public import TruthMines.RecoveringSets.Complement
public import TruthMines.RecoveringSets.Definition

/-!
# A rate bound of 0.4037 for Boolean recovering sets

Both complementary projections of a fixed member are used.
They split the cost of the exposures over the n coordinates.
The cases of at most three members require separate treatment
because of the four-member quantifier in the definition.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic
open TruthMines.Core.InformationTheory

variable {I : Type} [Fintype I] {C : Finset (Finset I)}

private theorem large (h : Recovering C) (hc : 4 ≤ C.card) :
    2 * log C.card ≤ log 3 + 0.8074 * Fintype.card I * log 2 := by
  let X : ↥C → Finset I := Subtype.val
  have hn : 4 ≤ Fintype.card ↥C := by simpa using hc
  have hi : Function.Injective X := Subtype.val_injective
  have hu : UniquePairs (unions X) :=
    h.1.unique hn (fun a b ↦ union_comm ..)
  have hm : UniquePairs (meets X) :=
    h.2.unique hn (fun a b ↦ inter_comm ..)
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < C.card)
  let x : ↥C := ⟨a,ha⟩
  let _ : Nonempty ↥C := ⟨x⟩
  have hm₁ := project X hi hu hm (X x)
  have hm₂ := project X hi hu hm (X x)ᶜ
  have hv := complementary (Law.uniform ↥C) X hi hu hm x
  rw [Law.entropy_uniform] at hv
  have he : ((X x).card : ℝ) + ((X x)ᶜ.card : ℝ) = Fintype.card I := by
    exact_mod_cast card_add_card_compl (X x)
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)
  have hn' : 0 ≤ (Fintype.card I : ℝ) := by positivity
  rw [← Fintype.card_coe]
  linarith only [hm₁,hm₂,hv,he,hl,hn',mul_le_mul_of_nonneg_left log_two_gt_d9.le hn']

private theorem small (hc : C.card < 4) :
    2 * log C.card ≤ log 3 + 0.8074 * Fintype.card I * log 2 := by
  have h₃ : 1 ≤ log 3 := by
    have hh := Grid.log_lower (n := 3) (d := 1) (x := 1000000000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at hh
    exact hh
  have hu : log 3 ≤ 1.1 := by
    have hh := Grid.log_upper (n := 3) (d := 1) (x := 1100000000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at hh
    linarith only [hh]
  have hw := card_le_univ C
  rw [Fintype.card_finset] at hw
  have h₂ : 0 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hn : 0 ≤ (Fintype.card I : ℝ) := by positivity
  have hp := mul_nonneg hn h₂
  have ht : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
  rcases ht with ht|ht|ht|ht <;> rw [ht]
  · norm_num
    linarith only [h₃,hp]
  · norm_num
    linarith only [h₃,hp]
  · have hh : 1 ≤ Fintype.card I := by
      by_contra! h
      rw [show Fintype.card I = 0 by omega,pow_zero] at hw
      omega
    have hh' : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hh
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hh' h₂,h₃,log_two_lt_d9]
  · have hh : 2 ≤ Fintype.card I := by
      by_contra! h
      have hs : Fintype.card I = 0 ∨ Fintype.card I = 1 := by omega
      rcases hs with he|he <;> rw [he] at hw <;> norm_num at hw <;> omega
    have hh' : 2 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hh
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hh' h₂,hu,log_two_gt_d9]

theorem log_bound (h : Recovering C) :
    2 * log C.card ≤ log 3 + 0.8074 * Fintype.card I * log 2 :=
  (lt_or_ge C.card 4).elim small (large h)

/-- Every recovering set on the n-dimensional Boolean lattice has
at most √3 · 2^(0.4037 n) members, with powers cleared. -/
theorem recovering_bound {n : ℕ} {R : Finset (Finset (Fin n))} (h : Recovering R) :
    R.card ^ 10000 ≤ 3 ^ 5000 * 2 ^ (4037 * n) := by
  rcases Nat.eq_zero_or_pos R.card with hz | hp
  · rw [hz,zero_pow (by decide)]
    exact Nat.zero_le _
  have hh := log_bound h
  rw [Fintype.card_fin] at hh
  have hr : 0 < (R.card : ℝ) := by exact_mod_cast hp
  suffices (R.card : ℝ)^10000 ≤ 3^5000 * 2^(4037*n) by exact_mod_cast this
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  linarith only [hh]


end TruthMines.RecoveringSets
