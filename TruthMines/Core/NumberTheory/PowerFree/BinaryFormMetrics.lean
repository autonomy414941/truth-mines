module

public import TruthMines.Core.NumberTheory.PowerFree.BinaryForms
public import TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Binary-form height and integer squares

The sup-norm height of primitive integral coordinates, compact unit-sphere
comparison for homogeneous values, and the finite integer square counts.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.PowerFree.BinaryForms

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
open scoped Classical Topology

def ht (p : Point) := max |(p.1 : ℝ)| |(p.2 : ℝ)|

def realPt (p : Point) : ℝ × ℝ := ((p.1 : ℝ),(p.2 : ℝ))

lemma ht_eq (p : Point) : ht p = ‖realPt p‖ := by
  simp [ht,realPt,Prod.norm_def]

lemma ht_nonneg (p : Point) : 0 ≤ ht p := (abs_nonneg _).trans (le_max_left ..)

lemma ht_one {p : Point} (hp : prim p) : 1 ≤ ht p := by
  have hb : (1:ℝ) ≤ p.2 := by exact_mod_cast (show (1:ℤ) ≤ p.2 from hp.1)
  exact (hb.trans (le_abs_self _)).trans (le_max_right ..)

lemma unit_pt {p : Point} (hp : 0 < ht p) :
    (ht p)⁻¹ • realPt p ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),← ht_eq,inv_mul_cancel₀ hp.ne']

def poly (F : ℤ[X]) (n : ℕ) (u : ℝ × ℝ) := bin F n u.1 u.2

lemma continuous_poly (F : ℤ[X]) (n : ℕ) : Continuous (poly F n) := by
  unfold poly
  simp only [bin_eq_sum]
  fun_prop

lemma poly_scale (F : ℤ[X]) (n : ℕ) (t : ℝ) (u : ℝ × ℝ) :
    poly F n (t • u) = t^n * poly F n u := bin_scale F n ..

lemma poly_real (F : ℤ[X]) (n : ℕ) (p : Point) :
    poly F n (realPt p) = (form F n p : ℝ) := (cast_form F n p ℝ).symm

lemma vert : ((0,1) : ℝ × ℝ) ∈ Metric.sphere 0 1 := by
  simp [Prod.norm_def]

theorem form_upper (F : ℤ[X]) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, 0 < ht p → |(form F n p : ℝ)| ≤ C * ht p^n := by
  obtain ⟨u,_,hu⟩ := (isCompact_sphere _ _).exists_isMaxOn ⟨_,vert⟩
    (continuous_poly F n).abs.continuousOn
  refine ⟨|poly F n u|+1,by positivity,?_⟩
  intro p hp
  have he : |poly F n ((ht p)⁻¹ • realPt p)| ≤ |poly F n u| := hu (unit_pt hp)
  rw [poly_scale,poly_real,abs_mul,abs_pow,abs_inv,abs_of_pos hp,inv_pow,
    inv_mul_le_iff₀ (by positivity)] at he
  rw [mul_comm _ (ht p^n)]
  exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))

theorem form_lower {F : ℤ[X]} (hn : 0 < F.natDegree) {D : ℤ} (hd : D ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, 0 < ht p →
      ht p^F.natDegree ≤ C * max |(form F F.natDegree p : ℝ)| |(D : ℝ) * (p.2 : ℝ)^F.natDegree| := by
  let f (z : ℝ × ℝ) := max |poly F F.natDegree z| |(D : ℝ) * z.2^F.natDegree|
  have hc : Continuous f :=
    (continuous_poly F _).abs.max (by fun_prop)
  obtain ⟨u,hu,he⟩ := (isCompact_sphere _ _).exists_isMinOn ⟨_,vert⟩ hc.continuousOn
  have hu' : 0 < f u := by
    by_cases hz : u.2 = 0
    · have h₁ : u.1 ≠ 0 := by
        intro h
        have h₀ : u = 0 := Prod.ext h hz
        simp [h₀] at hu
      have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
      apply lt_of_lt_of_le _ (le_max_left ..)
      rw [poly,hz,bin_zero,coeff_natDegree]
      exact abs_pos.mpr (mul_ne_zero (by exact_mod_cast hl) (pow_ne_zero _ h₁))
    · exact lt_of_lt_of_le (abs_pos.mpr (mul_ne_zero (by exact_mod_cast hd : (D : ℝ) ≠ 0)
        (pow_ne_zero F.natDegree hz))) (le_max_right ..)
  refine ⟨(f u)⁻¹,by positivity,?_⟩
  intro p hp
  have h : f u ≤ f ((ht p)⁻¹ • realPt p) := he (unit_pt hp)
  have heq : f ((ht p)⁻¹ • realPt p) = (ht p^F.natDegree)⁻¹ * f (realPt p) := by
    unfold f
    rw [poly_scale,Prod.smul_snd,smul_eq_mul,mul_pow,abs_mul,abs_pow,abs_inv,abs_of_pos hp,
      inv_pow,mul_left_comm (D : ℝ),abs_mul ((ht p^F.natDegree)⁻¹),abs_of_pos (by positivity : 0 < (ht p^F.natDegree)⁻¹),
      mul_max_of_nonneg _ _ (by positivity)]
  rw [heq,le_inv_mul_iff₀ (by positivity),mul_comm] at h
  rw [le_inv_mul_iff₀ hu']
  unfold f at h ⊢
  rw [poly_real] at h
  exact h

def square (H : ℝ) := box H ×ˢ box H

lemma mem_square {H : ℝ} {p : Point} : p ∈ square H ↔ ht p ≤ H := by
  rw [square,mem_product,mem_box,mem_box,ht,max_le_iff]

lemma box_bound {H : ℝ} (h : 1 ≤ H) : (#(box H) : ℝ) ≤ 3*H := by
  linarith [card_box (by linarith : 0 ≤ H)]

lemma square_bound {H : ℝ} (h : 1 ≤ H) : (#(square H) : ℝ) ≤ 9 * H^2 := by
  rw [square,card_product,Nat.cast_mul]
  have hb := box_bound h
  exact (mul_le_mul hb hb (by positivity) (by linarith)).trans_eq (by ring)

end TruthMines.Core.NumberTheory.PowerFree.BinaryForms
