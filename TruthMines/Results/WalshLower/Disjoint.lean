module

public import TruthMines.Results.WalshLower.Expansion

/-!
# Disjoint live sets in the cycle
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

variable {r : ℕ} [NeZero r]

theorem abs_block (J : Word r) (x : Site r → Bool) : |block J x| ≤ 1 := by
  unfold block
  rw [Finset.abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  unfold edge
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (abs_add_le _ _).trans
  norm_num [abs_mul]

private theorem align {a b p : ℝ} (ha : |a| = 1) (hb : |b| = 1) (hp : |p| = 1)
    (h : (a + p*b)/2 ≠ 0) : a*b = p := by
  have ha' : a^2 = 1 := by rw [← sq_abs, ha]; norm_num
  have hb' : b^2 = 1 := by rw [← sq_abs, hb]; norm_num
  have hp' : p^2 = 1 := by rw [← sq_abs, hp]; norm_num
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a+p*b)/2*(a*b-p) = 0 by
    linear_combination b/2 * ha' + a*p/2 * hb' - b/2 * hp')).resolve_left h

private theorem signs {J : Word r} {x : Site r → Bool} (h : block J x ≠ 0) (i : Fin r) :
    tip J x i false * tip J x i true = polarity J i := by
  apply align (abs_tip _ _ _ _) (abs_tip _ _ _ _) (abs_polarity _ _)
  exact fun he => h (prod_eq_zero (mem_univ i) he)

private theorem next_eq {J K : Word r} {x : Site r → Bool}
    (h : block J x ≠ 0) (k : block K x ≠ 0) (i : Fin r) (hi : J i = K i) :
    J (finRotate r i) = K (finRotate r i) := by
  have he : polarity J i = polarity K i := by
    rw [← signs h, ← signs k]
    simp only [tip, hi]
  have hn : twist i ≠ 0 := by unfold twist; split <;> norm_num
  have hh := sgn_inj (mul_left_cancel₀ hn he)
  simpa using hh

private theorem opposite {J K : Word r} {x : Site r → Bool}
    (h : block J x ≠ 0) (k : block K x ≠ 0) (hne : ∀ i, J i ≠ K i) (i : Fin r) :
    sgn (x (i, .inl ())) * sgn (x ((finRotate r).symm i, .inl ())) =
      twist i * (sgn (J i) * sgn (J (finRotate r i))) := by
  have hn := hne i
  have hm := hne (finRotate r i)
  cases hu : J i with
  | true =>
    have he := signs h i
    simp only [tip, polarity, hu, ↓reduceIte, Bool.false_eq_true] at he
    rw [he]
    cases J (finRotate r i) <;> norm_num [sgn]
  | false =>
    have hv : K i = true := by cases hv : K i <;> simp_all
    have he := signs k i
    simp only [tip, polarity, hv, ↓reduceIte, Bool.false_eq_true] at he
    rw [he]
    cases ha : J (finRotate r i) <;> cases hb : K (finRotate r i) <;>
      simp [-finRotate_apply, ha, hb, sgn] at hm ⊢

theorem block_unique {J K : Word r} {x : Site r → Bool}
    (h : block J x ≠ 0) (k : block K x ≠ 0) : J = K := by
  by_contra hn
  have hne (i : Fin r) : J i ≠ K i := fun hi =>
    hn (funext (around (fun j => J j = K j) (next_eq h k) hi))
  let z (i : Fin r) := sgn (x (i, .inl ()))
  have he : (∏ i, z i * z ((finRotate r).symm i)) =
      ∏ i, twist i * (sgn (J i) * sgn (J (finRotate r i))) :=
    prod_congr rfl fun i _ => opposite h k hne i
  have ht : ∏ i : Fin r, twist i = -1 := Fintype.prod_ite_eq 0 (fun _ => (-1:ℝ))
  have hs (u : Fin r → Bool) : (∏ i, sgn (u i))^2 = 1 := by
    rw [← prod_pow]; simp
  rw [prod_mul_distrib, Equiv.prod_comp, ← sq,
    prod_mul_distrib (f := twist), ht, prod_mul_distrib,
    Equiv.prod_comp (finRotate r) (fun i => sgn (J i)), ← sq, hs J] at he
  unfold z at he
  rw [hs (fun i => x (i, .inl ()))] at he
  norm_num at he

theorem cycleSum_bounded (x : Site r → Bool) : |cycleSum r x| ≤ 1 := by
  unfold cycleSum
  by_cases hh : ∃ J ∈ proper r, block J x ≠ 0
  · obtain ⟨J,hJ,h⟩ := hh
    rw [sum_eq_single_of_mem J hJ (fun K _ hne => by
      by_contra hk
      exact hne (block_unique hk h))]
    exact abs_block _ _
  · push Not at hh
    rw [sum_eq_zero hh]
    norm_num

end TruthMines.Results.WalshLower
