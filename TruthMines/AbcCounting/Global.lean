import TruthMines.AbcCounting.Mean
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
import TruthMines.Core.NumberTheory.Vojta.Unbounded.RadicalProperties
import TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

/-!
# Comparing the global linear forms loss to the sum of abc defects

Select a frame independently at each place. The gain at infinity is
repeated for all satellites. After summation the joint radical appears
on **both** sides, leaving only the ordinary individual radicals.
-/

open Real TruthMines.Core.NumberTheory ABC.Effective Transcendence.Arith
open Transcendence.Arith.Gauge hiding height
open Vojta.Unbounded Vojta.Unbounded.LinearForms Finset

noncomputable section

namespace AbcCounting

variable {ι : Type} [Fintype ι]

private lemma select_frame {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (ho : ∀ i, (y i).1 ≤ (y i).2.1)
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2)
    (v : Place ℚ) :
    ∃ b, score (frac ∘ y) v (endpoints (frac ∘ y) v) + arch v (Fintype.card ι * L) +
      localRad (values (frac ∘ y)) v ≤
        score (frac ∘ y) v b + ∑ i, bill (y i) v := by
  cases v with
  | inf w =>
    refine ⟨none, ?_⟩
    simp only [arch_eq (by simp [Place.IsInf] : IsArch (Place.inf w)), localRad_inf,
      bill_inf, sum_const_zero, add_zero]
    exact score_inf w (fun i => frac_pos (hy i))
      (fun i => frac_le_complement (hy i) (ho i)) hd hL h
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf]), add_zero]
    exact score_fin hy hd w _ ((localRad_le _ w.place).trans_eq
      (Vojta.Geometry.ArithmeticJacobian.step_eq_log w))
        (fun hu => localRad_eq_zero fun j k => (hu j).trans (hu k).symm)

omit [Fintype ι] in
lemma nonzero {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) :
    ∀ j, values (frac ∘ y) j ≠ 0 :=
  values_ne (fun i => (frac_pos (hy i)).ne') (fun i => (frac_lt (hy i)).ne) hd

/-- Each satellite earns the precision of the cluster. The cost is additive
in the individual logarithmic defects, including that of the centre. -/
theorem cluster_loss {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (ho : ∀ i, (y i).1 ≤ (y i).2.1)
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2)
    {A : ℝ}
    (hbound : ∀ sel : Place ℚ → Choice ι,
      mean (fun v => ∑ j : Axis ι, lam (values (frac ∘ y)) v (index (sel v) j)) ≤
      Fintype.card (Axis ι) * projectiveHeight (values (frac ∘ y)) +
        radical (values (frac ∘ y)) + A) :
    Fintype.card ι * L ≤ ∑ i, defect (y i) + Fintype.card (Option ι) * log 2 + A := by
  let x := frac ∘ y
  let a := values x
  choose sel hsel using select_frame hy ho hd hL h
  have hm : HasMean (localRad a) (radical a) :=
    ⟨localRad_fin (nonzero hy hd), (radical_eq_mean a).symm⟩
  have h₁ := (ABC.hasMean_projectiveHeight (Set.finite_range a)).const_mul
    (Fintype.card (Axis ι) : ℝ)
  have h₂ := ((score_mean x).add (hasMean_arch (Fintype.card ι * L))).add hm
  have h₃ := (light_sum_lam a (fun v => index (sel v))).hasMean
  have h₄ := hasMean_sum (s := univ) (fun i _ => bill_mean (y i))
  have hs := (h₁.add h₂).le (h₃.add h₄) (by
    intro v
    dsimp only [a, x]
    rw [loss_eq]
    conv_rhs => rw [add_assoc]
    exact add_le_add le_rfl (hsel v))
  have hl := sum_le_sum (s := univ) (fun i _ => log_sum_le (hy i))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hl
  simp only [defect, sum_sub_distrib]
  dsimp only [a, x, Function.comp_apply] at hs
  have hu := hbound sel
  linarith only [hs, hu, hl]

end AbcCounting
