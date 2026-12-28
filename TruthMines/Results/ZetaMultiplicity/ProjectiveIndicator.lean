module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveSquare
public import TruthMines.Results.ZetaMultiplicity.ProjectiveSums
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The exceptional trace fiber in the Frobenius–Schur indicator

Removing the fiber of trace −2 from SL₂ subtracts one central element
and q² − 1 elements with the value at a nonidentity translation.
The resulting square-sum formula bounds the codimension of the
translations' fixed space by q − 1.
-/

@[expose] public noncomputable section

open Finset Matrix TruthMines.Core.NumberTheory Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] [Fintype F]

private theorem trace_minus_two :
    (∑ a : SL(2,F), if a.val.trace = -2 then (1:ℝ) else 0) = (Fintype.card F:ℝ)^2 := by
  have he (u : Fˣ) : (upper u 0).val.trace = -2 ↔ u = -1 := by
    constructor
    · intro h
      simp only [upper,trace_fin_two, Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h
      apply Units.ext
      change (u:F) = -1
      apply eq_neg_of_add_eq_zero_left
      apply sq_eq_zero_iff.mp
      have hh := Units.mul_inv u
      linear_combination (u:F)*h - hh
    · rintro rfl
      rw [upper_neg_one]
      simp
  rw [trace_sum (fun t : F => if t = -2 then (1:ℝ) else 0),
    ← Equiv.sum_comp torusEquiv]
  have hu (a : Fˣ) : (torusEquiv a).val.val.trace = -2 ↔ a = -1 := he a
  simp only [hu,sum_ite_eq',ite_eq_left (mem_univ _)]
  ring

variable [Fintype PGL(2,F)]

theorem square_average (h₂ : (2:F) ≠ 0) (v : PGL(2,F) → ℝ)
    (hv : ∀ ⦃x y⦄, IsConj x y → v x = v y) :
    ∑ g : PGL(2,F), v (g*g) =
      Nat.card SL(2,F) * classMean v (project F).range +
        ((Fintype.card F:ℝ)^2 - 1) * (v 1 - v (embed F (tr 1))) := by
  have hw : project F (upper 1 1) ≠ 1 := by
    change embed F (tr 1) ≠ 1
    rw [← map_one (embed F),embed_injective.ne_iff,← tr_zero]
    exact tr_injective.ne one_ne_zero
  have hc (a : SL(2,F)) (ha : a.val.trace = -2) (hn : a ≠ -1) :
      v (project F a) = v (embed F (tr 1)) := by
    have hex : project F a ≠ 1 := by
      intro he
      rcases project_eq_one.mp he with he | he
      · rw [he] at ha
        simp at ha
        apply mul_ne_zero h₂ h₂
        linear_combination ha
      · exact hn he
    exact hv (project_conj hex (by rw [project_neg]; exact hw)
      (by change a.val.trace = (-(upper 1 1 : SL(2,F)).val).trace
          simp [ha,trace_fin_two,upper]; ring) |>.trans
        (by rw [project_neg]; exact IsConj.refl _))
  let u := v (embed F (tr 1)) - v 1
  have he (a : SL(2,F)) :
      (if a.val.trace = -2 then v (project F a) - v 1 else 0) =
        (if a.val.trace = -2 then (1:ℝ) else 0) * u - (if a = -1 then u else 0) := by
    by_cases hn : a = -1
    · simp [hn]
    by_cases ha : a.val.trace = -2
    · rw [ite_eq_left ha,ite_eq_left ha,ite_eq_right hn,one_mul,sub_zero,hc a ha hn]
    · simp [ha,hn]
  have hs := projective_square_sum v
  have hf := sum_filter_add_sum_filter_not (univ : Finset SL(2,F))
    (fun a => a.val.trace = -2) (fun a => v (project F a) - v 1)
  rw [show (∑ a : SL(2,F) with ¬a.val.trace = -2, (v (project F a) - v 1)) = _ from hs,
    sum_filter,sum_congr rfl (fun a _ => he a),sum_sub_distrib,
    ← sum_mul,trace_minus_two,sum_ite_eq',ite_eq_left (mem_univ _),sum_sub_distrib,
    sum_sub_distrib,sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card (α := PGL(2,F)),
    ← Nat.card_eq_fintype_card (α := SL(2,F)),card_PGL₂,sum_hom_range] at hf
  unfold u at hf
  linear_combination hf

variable [TopologicalSpace PGL(2,F)] [DiscreteTopology PGL(2,F)]

theorem codimension_le (h₂ : (2:F) ≠ 0) (i : Irr ℂ PGL(2,F)) :
    i.rep.dim ≤ Fintype.card F - 1 + (cosetRep (additive F)).mult i := by
  let v (g : PGL(2,F)) := (i.rep.character g).re
  have hv : ∀ ⦃x y⦄, IsConj x y → v x = v y := by
    intro x y he
    obtain ⟨g,hg⟩ := isConj_iff.mp he
    unfold v
    rw [← hg,i.rep.character_conj]
  have hc (H : Subgroup PGL(2,F)) : classMean v H = (cosetRep H).mult i := by
    rw [classMean,coset_average,mul_div_cancel_left₀ _
      (by exact_mod_cast (Nat.card_pos (α := H)).ne')]
  have h₁ : v 1 = i.rep.dim := by unfold v; rw [character_one,Complex.natCast_re]
  have hu := additive_value v hv
  rw [hc,h₁] at hu
  have hi := Indicator.le_one i.rep i.irred
  rw [Complex.re_sum, card_PGL₂] at hi
  change ∑ g, v (g*g) ≤ _ at hi
  rw [square_average h₂ v hv,hc,h₁] at hi
  have hh := (le_add_of_nonneg_left (show 0 ≤ (Nat.card SL(2,F):ℝ) *
    (cosetRep (project F).range).mult i by positivity)).trans hi
  have hq : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  suffices (i.rep.dim:ℝ) ≤ ((Fintype.card F - 1 : ℕ):ℝ) + (cosetRep (additive F)).mult i by
    exact_mod_cast this
  rw [card_SL₂,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_sub Fintype.card_pos,
    Nat.cast_one] at hh
  rw [Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card F * ((Fintype.card F:ℝ)+1) by positivity)
  linear_combination hh - ((Fintype.card F:ℝ)+1)*hu

end TruthMines.ZetaMultiplicity.Odd
