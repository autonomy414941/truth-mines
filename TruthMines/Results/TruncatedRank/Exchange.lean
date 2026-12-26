module

public import TruthMines.Core.Combinatorics.UniformIntegerCoupling.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Optimal allocation of integer widths and the cost of transferring one unit. -/

@[expose] public section


open Finset Module TruthMines.Core.Combinatorics.UniformIntegerCoupling

namespace TruthMines.Results.TruncatedRank
noncomputable section

variable {I : Type} [Fintype I]

variable {D : ℕ}

private theorem optimizer (hm : 2 ≤ Fintype.card I) (C : I → ℝ) (D : ℕ) :
    ∃ h : I → ℕ, Widths D h ∧ ∀ g, Widths D g → objective C h ≤ objective C g := by
  classical
  let eval (x : I → Fin (D+1)) := fun i => (x i).val
  let S := univ.filter fun x => Widths D (eval x)
  have he (h : I → ℕ) (hw : Widths D h) : ∃ x ∈ S, eval x = h :=
    ⟨fun i => ⟨h i,Nat.lt_succ_of_le (hw.1 i)⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  obtain ⟨h,hh⟩ := widths_exist hm D
  obtain ⟨x,hx,_⟩ := he h hh
  obtain ⟨y,hy,hy'⟩ := exists_min_image S (fun z => objective C (eval z)) ⟨x,hx⟩
  refine ⟨eval y,(mem_filter.mp hy).2,fun g hg => ?_⟩
  obtain ⟨z,hz,rfl⟩ := he g hg
  exact hy' z hz

private def gain (c : ℝ) (q : ℕ) := c / ((q + 1 : ℝ)*(q + 2 : ℝ))

private theorem gain_change (c : ℝ) (q : ℕ) :
    c / (q+2 : ℝ) + gain c q = c / (q+1 : ℝ) := by
  unfold gain
  field_simp
  ring

private theorem exchange {C : I → ℝ} (hc : ∀ i, 0 ≤ C i) {h : I → ℕ} (hw : Widths D h)
    (ho : ∀ g, Widths D g → objective C h ≤ objective C g)
    (i j : I) (hi : h i < D) (hj : 0 < h j) :
    gain (C i) (h i) ≤ gain (C j) (h j-1) := by
  classical
  by_cases hij : i = j
  · subst i
    apply div_le_div_of_nonneg_left (hc j) (by positivity)
    rw [Nat.cast_sub hj,Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) (h j)]
  let g (k : I) := if k = i then h i + 1 else if k = j then h j - 1 else h k
  have he (k : I) : g k + (if k = j then 1 else 0) = h k + if k = i then 1 else 0 := by
    by_cases hki : k = i
    · simp [g,hki,hij]
    by_cases hkj : k = j
    · simp [g,hkj,Ne.symm hij,Nat.sub_add_cancel hj]
    simp [g,hki,hkj]
  have hg : Widths D g := by
    constructor
    · intro k
      dsimp [g]
      split_ifs
      · exact hi
      · exact (Nat.sub_le _ _).trans (hw.1 _)
      · exact hw.1 _
    · have ht := sum_congr (s₁ := univ) rfl fun k _ => he k
      simpa [sum_add_distrib,hw.2] using ht
  have hd (k : I) : C k / (g k + 1 : ℝ) + (if k = i then gain (C i) (h i) else 0) =
      C k / (h k + 1 : ℝ) + if k = j then gain (C j) (h j-1) else 0 := by
    by_cases hki : k = i
    · subst k
      simpa [g,hij,add_assoc,one_add_one_eq_two] using gain_change (C i) (h i)
    by_cases hkj : k = j
    · subst k
      have hb := gain_change (C j) (h j-1)
      have hr : ((h j - 1 : ℕ) : ℝ) + 2 = (h j : ℝ) + 1 := by
        rw [Nat.cast_sub hj,Nat.cast_one]
        ring
      rw [hr] at hb
      simpa only [g,ite_eq_right (Ne.symm hij),ite_true,add_zero] using hb.symm
    simp [g,hki,hkj]
  have hu := sum_congr (s₁ := univ) rfl fun k _ => hd k
  simp [sum_add_distrib] at hu
  have hmin := ho g hg
  unfold objective at hmin
  linarith only [hu,hmin]

theorem priced_widths (hm : 2 ≤ Fintype.card I) {C : I → ℝ} (hc : ∀ i, 0 ≤ C i) (D : ℕ) :
    ∃ (h : I → ℕ) (p : ℝ), Widths D h ∧ 0 ≤ p ∧
      (∀ i, p * h i * (h i+1 : ℝ) ≤ C i) ∧
      (∀ i, h i < D → C i ≤ p * (h i+1 : ℝ) * (h i+2 : ℝ)) := by
  classical
  obtain ⟨h,hw,ho⟩ := optimizer hm C D
  let f (i : I) := if h i < D then gain (C i) (h i) else 0
  obtain ⟨j,_,hj⟩ := exists_max_image univ f (card_pos.mp (by rw [card_univ]; omega))
  refine ⟨h,f j,hw,?_,?_,?_⟩
  · dsimp [f,gain]
    split
    · exact div_nonneg (hc j) (by positivity)
    · exact le_rfl
  · intro i
    by_cases hi : h i = 0
    · simpa [hi] using hc i
    have hex : f j ≤ gain (C i) (h i - 1) := by
      dsimp [f]
      split
      · exact exchange hc hw ho j i (by assumption) (Nat.pos_of_ne_zero hi)
      · exact div_nonneg (hc i) (by positivity)
    have ht := (le_div_iff₀ (by positivity)).mp hex
    rw [Nat.cast_sub (Nat.pos_of_ne_zero hi),Nat.cast_one] at ht
    convert ht using 1
    ring
  · intro i hi
    have ha := hj i (mem_univ i)
    rw [show f i = gain (C i) (h i) from ite_eq_left hi] at ha
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp ha

end
end TruthMines.Results.TruncatedRank
