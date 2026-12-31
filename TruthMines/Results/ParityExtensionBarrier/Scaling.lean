module
public import TruthMines.Results.ParityExtensionBarrier.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Approximate balancing by decreasing the weight of a single heavy column. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

variable {I : Type} [Fintype I]

omit [Fintype I] in
private theorem prod_lower (s : Finset I) (f g : I → ℝ) (hf : ∀ i, 0 < f i)
    (h : ∀ i, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact mul_le_mul (h i) ih (prod_pos (fun j _ => hf j)).le ((hf i).le.trans (h i))

omit [Fintype I] in
private theorem descent (s : Finset I) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, x i ≤ 1) : (∏ i ∈ s, (1-x i)) * (1+∑ i ∈ s, x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have he : (1-x i)*(1+(x i + ∑ j ∈ s, x j)) ≤ 1+∑ j ∈ s, x j := by
      nlinarith only [sq_nonneg (x i), mul_nonneg (hx i) (sum_nonneg (s:=s) (fun j _ => hx j))]
    rw [mul_comm (1-x i), mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (prod_nonneg fun j _ => sub_nonneg.mpr (hy j))).trans ih

private def weight (M : I → I → ℝ) (c : I → ℝ) (i : I) := ∑ j, M i j * c j

private def cap (M : I → I → ℝ) (c : I → ℝ) := ∏ i, weight M c i / c i

private theorem lower (M : I → I → ℝ) (hm : ∀ i j, 0 ≤ M i j)
    (hc : I → ℝ) (hp : ∀ i, 0 < hc i) (i j : I) : M i j * hc j ≤ weight M hc i :=
  single_le_sum (f := fun j => M i j * hc j) (fun t _ => mul_nonneg (hm i t) (hp t).le)
    (mem_univ j)

private theorem near (M : I → I → ℝ) (hm : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 < M i i) (q : ℝ) (hq : 1 < q) :
    ∃ c : I → ℝ, (∀ i, 0 < c i) ∧
      ∀ d : I → ℝ, (∀ i, 0 < d i) → cap M c < cap M d * q := by
  let R := cap M '' {c | ∀ i, 0 < c i}
  have hn : R.Nonempty := ⟨_,fun _ => 1,fun _ => one_pos,rfl⟩
  have hb : ∀ u ∈ R, (∏ i, M i i) ≤ u := by
    rintro _ ⟨c,hc,rfl⟩
    exact prod_lower _ _ _ hd fun i => (le_div_iff₀ (hc i)).mpr (lower M hm c hc i i)
  have hi := (prod_pos (s := univ) fun i _ => hd i).trans_le (le_csInf hn hb)
  obtain ⟨_,⟨c,hc,rfl⟩,hu⟩ := exists_lt_of_csInf_lt hn (lt_mul_of_one_lt_right hi hq)
  exact ⟨c,hc,fun d h => hu.trans_le (mul_le_mul_of_nonneg_right
    (csInf_le ⟨_,hb⟩ (show cap M d ∈ R from ⟨d,h,rfl⟩)) (by linarith))⟩

private theorem drop_column (M : I → I → ℝ) (hm : ∀ i j, 0 ≤ M i j)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < weight M c i)
    (j : I) (h : ℝ) (hh : 0 < h) (hh' : h < 1) :
    ∃ d : I → ℝ, (∀ i, 0 < d i) ∧
      cap M d * ((1-h) * (1+h * ∑ i, (weight M c i)⁻¹ * M i j * c j)) ≤ cap M c := by
  classical
  let u := fun i : I => if j = i then 1-h else 1
  let d := fun i => c i * u i
  have hu : ∀ i, 0 < u i := by intro i; unfold u; split <;> linarith
  have hd : ∀ i, 0 < d i := fun i => mul_pos (hc i) (hu i)
  let x := fun i => h * ((weight M c i)⁻¹ * M i j * c j)
  have hx (i) : 0 ≤ x i := by
    have h1 := hm i j
    have h2 := hw i
    have h3 := hc j
    unfold x
    positivity
  have he (i) : weight M d i = weight M c i * (1-x i) := by
    calc
      _ = ∑ t, (M i t * c t - if j = t then h * (M i t * c t) else 0) := by
        refine sum_congr rfl fun t _ => ?_
        unfold d u
        split <;> ring
      _ = weight M c i - h * (M i j * c j) := by rw [sum_sub_distrib,Fintype.sum_ite_eq]; rfl
      _ = _ := by
        have hi := (hw i).ne'
        unfold x
        field_simp
  have hy (i) : x i ≤ 1 := by
    have hz : 0 ≤ weight M c i * (1-x i) := by
      rw [← he]; exact sum_nonneg fun t _ => mul_nonneg (hm i t) (hd t).le
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz (hw i))
  have hp : cap M d * (1-h) = cap M c * ∏ i, (1-x i) := by
    have hprod : ∏ i, u i = 1-h := Fintype.prod_ite_eq j (fun _ => 1-h)
    rw [← hprod,cap,cap,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [he]
    have h1 := (hc i).ne'
    have h2 := (hu i).ne'
    unfold d
    field_simp
  refine ⟨d,hd,?_⟩
  rw [← mul_assoc,hp,mul_assoc,mul_sum]
  have hpos : 0 ≤ cap M c := prod_nonneg fun i _ => (div_pos (hw i) (hc i)).le
  exact (mul_le_mul_of_nonneg_left (descent univ x hx hy) hpos).trans_eq (mul_one _)

public theorem scaling_verified : Claim.scaling := by
  intro I _ M hm ht a ha
  let h := (a-1)/(2*a)
  have hap : 0 < a := by linarith
  have hh : 0 < h := div_pos (by linarith) (by positivity)
  have hl : h < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hq : 1 < (1-h)*(1+h*a) := by
    have he : h * (2*a) = a-1 := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_pos hh (show 0 < a-1-h*a by linarith)]
  obtain ⟨c,hc,hn⟩ := near M hm ht _ hq
  have hw (i) : 0 < weight M c i := (mul_pos (ht i) (hc i)).trans_le (lower M hm c hc i i)
  refine ⟨fun i => (weight M c i)⁻¹,c,fun i => inv_pos.mpr (hw i),hc,?_,?_⟩
  · intro i
    simp only [mul_assoc,← mul_sum]
    exact inv_mul_cancel₀ (hw i).ne'
  · intro j
    obtain ⟨d,hd,he⟩ := drop_column M hm c hc hw j h hh hl
    by_contra! hbad
    have hp : 0 ≤ cap M d := prod_nonneg fun i _ =>
      div_nonneg (sum_nonneg fun t _ => mul_nonneg (hm i t) (hd t).le) (hd i).le
    apply (hn d hd).not_ge
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hbad.le hh.le) 1)
      (sub_nonneg.mpr hl.le)) hp).trans he

end
end TruthMines.Results.ParityExtensionBarrier
