module

public import TruthMines.Results.UserGap.Quadratic
public import TruthMines.Results.UserGap.Codes

/-!
# Bias and constant-column probabilities inside a product distribution
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

variable {h n : ℕ} {R : Fin h → Type} [∀ i, Fintype (R i)]

def Separates (w : Messages R → ℝ) : Prop :=
  ∃ (c : ℝ) (u : ∀ i, R i → ℝ), ∀ z, w z = c * ∏ i, u i (z i)

variable (p : Law (Messages R))

private theorem factor (hp : Separates p.w) (g : ∀ i, R i → ℝ) :
    p.mean (fun z ↦ ∏ i, g i (z i)) = ∏ i, p.mean (fun z ↦ g i (z i)) := by
  obtain ⟨c,u,hu⟩ := hp
  let a (i) := ∑ m, u i m
  let b (i) := ∑ m, u i m * g i m
  have he : c * (∏ i, a i) = 1 := by
    unfold a
    rw [Fintype.prod_sum, mul_sum]
    simpa only [hu] using p.total
  have hm (i : Fin h) : p.mean (fun z ↦ g i (z i)) * a i = b i := by
    let l (j : Fin h) (m : R j) := u j m * if j=i then g j m else 1
    have ht (z : Messages R) :
        p.w z * g i (z i) = c * ∏ j, l j (z j) := by
      simp only [hu,l,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,mul_assoc]
    have hs (j : Fin h) : ∑ m, l j m = if j=i then b j else a j := by
      by_cases hj : j=i
      · subst j; simp [l,b]
      simp [l,hj,a]
    rw [Law.mean,sum_congr rfl fun z _ ↦ ht z, ← mul_sum, ← Fintype.prod_sum l,
      ← mul_prod_erase _ _ (mem_univ i), hs,ite_eq_left rfl]
    have hr : ∏ j ∈ univ.erase i, ∑ m, l j m = ∏ j ∈ univ.erase i, a j :=
      prod_congr rfl fun j hj ↦ by rw [hs,ite_eq_right (mem_erase.mp hj).1]
    rw [hr]
    rw [← mul_prod_erase _ _ (mem_univ i)] at he
    linear_combination b i * he
  have hf : p.mean (fun z ↦ ∏ i, g i (z i)) = c * ∏ i, b i := by
    unfold b
    rw [Fintype.prod_sum (fun i m ↦ u i m * g i m),mul_sum,Law.mean]
    exact sum_congr rfl fun z _ ↦ by rw [hu,prod_mul_distrib,mul_assoc]
  rw [hf]
  simp_rw [← hm]
  rw [prod_mul_distrib,mul_left_comm,he,mul_one]

variable (X : Books R n) (j : Fin n)

def bias := means p (fun z ↦ column X z j)

private theorem flat_mass (hp : Separates p.w) (b : Bool) :
    p.mean (fun z ↦ if column X z j = flat h b then 1 else 0) =
      (∏ i, (1+spin b * bias p X j i)) * (2^h : ℝ)⁻¹ := by
  let g (i : Fin h) (a : R i) : ℝ := if X i a j = b then 1 else 0
  have he (z : Messages R) : (if column X z j = flat h b then (1:ℝ) else 0) =
      ∏ i, g i (z i) := by
    by_cases hz : column X z j = flat h b
    · rw [ite_eq_left hz]
      exact (prod_eq_one fun i _ ↦ ite_eq_left (congrFun hz i)).symm
    rw [ite_eq_right hz]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  have hm (i : Fin h) :
      p.mean (fun z ↦ g i (z i)) = (1+spin b*bias p X j i)*2⁻¹ := by
    unfold bias means
    rw [← p.mul,← p.const 1,← p.add,← p.rmul]
    exact p.congr fun z _ ↦ by
      simp only [g,column]
      cases b <;> cases X i (z i) j <;> norm_num [spin]
  simp only [he,factor p hp g,hm,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,inv_pow]

theorem constant_mass (hp : Separates p.w) :
    p.mean (fun z ↦ flag (column X z j)) = q h * flatRatio (bias p X j) := by
  simp only [flag,p.add,flat_mass p X j hp,spin, Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_one_mul,← sub_eq_add_neg,flatRatio,q]
  ring

theorem independent_score (hh : 3 ≤ h) (hp : Separates p.w) :
    -benchmark h+slope h*(q h-p.mean (fun z ↦ flag (column X z j))) ≤
      (U h).mean (fun s ↦ p.mean (fun z ↦ biasScore (parameter p (fun u ↦ column X u j) s)
        (readout (orient X s) z j))) := by
  simp only [readout,column_orient]
  rw [mean_bias_score p (fun z ↦ column X z j) hh, constant_mass p X j hp]
  exact add_le_add le_rfl (energy_bound hh _ (means_le p (fun z ↦ column X z j)))

end TruthMines.Results.UserGap
