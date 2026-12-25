module

public import TruthMines.Results.BellRealignment.Effects

/-!
# Exact reconstruction by four phases and two sign vectors

The phase average isolates one oriented cross term in a rank-one effect.
Averaging against the two sign bits then selects a single matrix unit, including
the diagonal units. The unweighted measurement average is scalar.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.BellRealignment
open Finset Matrix
open scoped BigOperators ComplexConjugate

variable {A : Type} [Fintype A] [DecidableEq A]

lemma sign_orthogonal (i j : A) :
    (𝔼 x : Signs A, (bit (x i) : ℂ) * (bit (x j) : ℂ)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ← Fintype.expect_const (ι := Signs A) (1:ℂ)]
    refine expect_congr rfl fun x _ => ?_
    cases hi : x i <;> simp [bit]
  rw [ite_eq_right h]
  let e : Signs A ≃ Signs A :=
    Equiv.piCongrRight (fun k => if k = i then Equiv.swap true false else Equiv.refl Bool)
  let f := fun x : Signs A => (bit (x i) : ℂ) * (bit (x j) : ℂ)
  have he : (𝔼 x, f x) = 𝔼 x, -f x := by
    refine Fintype.expect_equiv e _ _ fun x => ?_
    have hi : e x i = Equiv.swap true false (x i) := by
      simp [e, Equiv.piCongrRight_apply, Pi.map]
    have hj : e x j = x j := by simp [e, Equiv.piCongrRight_apply, Pi.map, Ne.symm h]
    unfold f
    rw [hi, hj]
    cases hx : x i <;> simp [bit]
  rw [expect_neg_distrib] at he
  change (𝔼 x, f x) = 0
  linear_combination (norm := ring) he / 2

omit [Fintype A] [DecidableEq A] in
private lemma phase_mean (x y : Signs A) (a b : A) :
    (𝔼 w : Phase, raw (w,x,y) b a) =
      (bit (x a) : ℂ) * bit (x b) + (bit (y a) : ℂ) * bit (y b) := by
  norm_num [raw, vecMulVec, vector, phase, Fintype.expect_eq_sum_div_card,
    Fintype.sum_prod_type, Fintype.card_prod, bit, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

omit [Fintype A] [DecidableEq A] in
private lemma phase_entry (x y : Signs A) (a b : A) :
    (𝔼 w : Phase, phase w * raw (w,x,y) b a) = (bit (x a) : ℂ) * bit (y b) := by
  norm_num [raw, vecMulVec, vector, phase, Fintype.expect_eq_sum_div_card,
    Fintype.sum_prod_type, Fintype.card_prod, bit, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma question_avg (f : Question A → ℂ) :
    (𝔼 q, f q) = 𝔼 x, 𝔼 y, 𝔼 w, f (w,x,y) := by
  rw [avg_pair, expect_comm, avg_pair]

lemma mean_raw (a b : A) :
    (𝔼 q : Question A, raw q b a) = if a = b then 2 else 0 := by
  rw [question_avg]
  simp only [phase_mean, expect_add_distrib, Fintype.expect_const, sign_orthogonal]
  split <;> norm_num

lemma entry_raw (i : A × A) (a b : A) :
    (𝔼 q : Question A, chi q i * raw q b a) = if i = (a,b) then 1 else 0 := by
  rw [question_avg]
  have hw (x y : Signs A) :
      (𝔼 w : Phase, chi (w,x,y) i * raw (w,x,y) b a) =
        ((bit (x i.1) : ℂ) * bit (x a)) * ((bit (y i.2) : ℂ) * bit (y b)) := by
    calc
      _ = ((bit (x i.1) : ℂ) * bit (y i.2)) * (𝔼 w, phase w * raw (w,x,y) b a) := by
        rw [mul_expect]
        refine expect_congr rfl fun w _ => ?_
        simp [chi, mul_assoc, mul_comm]
      _ = _ := by rw [phase_entry]; ring
  simp only [hw, ← Fintype.expect_mul_expect, sign_orthogonal]
  simp [Prod.ext_iff, ite_and]
  split_ifs <;> rfl

lemma mean_probe (a b : A) :
    (𝔼 q : Question A, probe q b a) = if a = b then (weight A : ℂ) * 2 else 0 := by
  simp only [probe, Matrix.smul_apply, smul_eq_mul, ← mul_expect, mean_raw]
  split <;> simp

lemma entry_probe (i : A × A) (a b : A) :
    (𝔼 q : Question A, chi q i * probe q b a) =
    if i = (a,b) then (weight A : ℂ) else 0 := by
  simp only [probe, Matrix.smul_apply, smul_eq_mul, mul_left_comm (chi _ _) (weight A : ℂ),
    ← mul_expect, entry_raw]
  split <;> simp

end TruthMines.Results.BellRealignment
