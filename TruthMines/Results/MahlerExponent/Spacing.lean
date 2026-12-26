module

public import TruthMines.Core.NumberTheory.MahlerMeasure.RootFilter
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The integral resultant controls total logarithmic spacing
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


open Real

variable {d : ℕ} {T : ℝ} {p : Polynomial ℤ}

def spacing (z : Fin d → ℂ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, log ‖z i - z j‖

theorem ordered_eval {q : Polynomial ℂ} {z : Fin d → ℂ}
    (hz : univ.val.map z = q.roots) (i : Fin d) :
    Polynomial.eval (z i) (Polynomial.derivative q) =
      q.leadingCoeff * ∏ j ∈ univ.erase i, (z i - z j) := by
  have he := (IsAlgClosed.splits q).eq_prod_roots
  rw [← hz, Multiset.map_map] at he
  change q = Polynomial.C q.leadingCoeff *
    ∏ j, (Polynomial.X - Polynomial.C (z j)) at he
  rw [← prod_erase_mul _ _ (mem_univ i), ← mul_assoc] at he
  conv_lhs => rw [he]
  simp [Polynomial.derivative_mul, Polynomial.eval_prod]

theorem resultant_identity (P : RootData d T p) (hz : univ.val.map P.z = (overC p).roots) :
    (p.resultant (Polynomial.derivative p) d d : ℂ) =
      (p.leadingCoeff:ℂ)^d * (p.leadingCoeff:ℂ)^d *
        (∏ i, ∏ j ∈ univ.erase i, (P.z i - P.z j)) := by
  have hd := (overC_degree p).trans P.degree
  have hg := (Polynomial.natDegree_derivative_le (overC p)).trans
    ((Nat.sub_le _ _).trans hd.le)
  have he := Polynomial.resultant_eq_prod_eval (overC p) _ d hg (IsAlgClosed.splits _)
  rw [hd, ← hz, Multiset.map_map] at he
  change (overC p).resultant _ d d = _ ^ d *
    ∏ i, Polynomial.eval (P.z i) (Polynomial.derivative (overC p)) at he
  simp_rw [ordered_eval hz] at he
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc,
    overC_lead, overC, Polynomial.derivative_map, Polynomial.resultant_map_map] at he
  exact he

theorem spacing_lower (P : RootData d T p) (hz : univ.val.map P.z = (overC p).roots)
    (hi : Function.Injective P.z) :
    -(2*d:ℝ) * log T ≤ spacing P.z := by
  have hn : (p.leadingCoeff:ℂ) ≠ 0 := by exact_mod_cast P.lead
  have hh (i : Fin d) (j : Fin d) (hj : j ∈ univ.erase i) : P.z i - P.z j ≠ 0 :=
    sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1.symm)
  have hne (i : Fin d) : (∏ j ∈ univ.erase i, (P.z i - P.z j)) ≠ 0 :=
    prod_ne_zero_iff.mpr (hh i)
  have hall := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) => hne i)
  have he := resultant_identity P hz
  have hr : p.resultant (Polynomial.derivative p) d d ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at he
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn)) hall he.symm
  have hm : 1 ≤ ‖(p.resultant (Polynomial.derivative p) d d : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hr
  have hpos := norm_pos_iff.mpr hn
  have hl := log_nonneg hm
  rw [he, norm_mul, norm_mul, norm_pow,
    log_mul (mul_ne_zero (pow_ne_zero _ hpos.ne') (pow_ne_zero _ hpos.ne'))
      (norm_ne_zero_iff.mpr hall),
    log_mul (pow_ne_zero _ hpos.ne') (pow_ne_zero _ hpos.ne'), log_pow, norm_prod,
    log_prod (fun i _ => norm_ne_zero_iff.mpr (hne i))] at hl
  have hlog (i : Fin d) : log ‖∏ j ∈ univ.erase i, (P.z i - P.z j)‖ =
      ∑ j ∈ univ.erase i, log ‖P.z i - P.z j‖ := by
    rw [norm_prod, log_prod (fun j hj => norm_ne_zero_iff.mpr (hh i j hj))]
  simp_rw [hlog] at hl
  unfold spacing
  linarith only [hl, mul_le_mul_of_nonneg_left (log_le_log hpos P.bounded)
    (Nat.cast_nonneg (α := ℝ) d)]

end TruthMines.Results.MahlerExponent
