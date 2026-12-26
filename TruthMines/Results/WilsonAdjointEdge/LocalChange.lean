module
public import TruthMines.Results.WilsonAdjointEdge.Net
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Changing finitely many links costs at most twelve times the coupling per link. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Gibbs


open WilsonGradient

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def touch (s : Finset (Link4D L)) : Finset (Plaquette4D L) :=
  s.biUnion fun e => (incidentSlots e).image Prod.fst

theorem touch_le (s : Finset (Link4D L)) : (touch s).card ≤ 6 * s.card := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (g := fun _ => 6) fun e _ =>
    Finset.card_image_le.trans (incidentSlots_card_le_six e)).trans
  simp [mul_comm]

theorem touch_mem {s : Finset (Link4D L)} (p : Plaquette4D L) (i : Fin 4)
    (h : plaquetteEdge p i ∈ s) : p ∈ touch s := by
  apply Finset.mem_biUnion.mpr
  exact ⟨_,h, Finset.mem_image.mpr ⟨(p,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,rfl⟩⟩

theorem holonomy_eq {s : Finset (Link4D L)} {U V : GaugeConfig 2 L}
    (h : ∀ e, e ∉ s → U e = V e) {p : Plaquette4D L} (hp : p ∉ touch s) :
    plaquetteHolonomy U p = plaquetteHolonomy V p := by
  have he (i : Fin 4) := h (plaquetteEdge p i) (fun hh => hp (touch_mem p i hh))
  change U (plaquetteEdge p 0) * U (plaquetteEdge p 1) * (U (plaquetteEdge p 2))⁻¹ *
      (U (plaquetteEdge p 3))⁻¹ = _
  rw [he, he, he, he]
  rfl

def term (U : GaugeConfig 2 L) (p : Plaquette4D L) :=
  1 - ((plaquetteHolonomy U p).1.trace.re)/(2:ℕ)

omit [∀ i, NeZero (L i)] in
theorem term_bounds (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    0 ≤ term U p ∧ term U p ≤ 2 := by
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
  unfold term
  norm_num at h ⊢
  rw [abs_le] at h
  constructor <;> linarith

theorem action_diff {s : Finset (Link4D L)} {U V : GaugeConfig 2 L}
    (h : ∀ e, e ∉ s → U e = V e) {β B : ℝ} (hb : β ∈ Icc 0 B) :
    wilsonAction β U - wilsonAction β V ≤ 12 * B * s.card := by
  have hs : ∑ p ∈ touch s, (term U p - term V p) =
      ∑ p, (term U p - term V p) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    rw [term, term, holonomy_eq h hp, sub_self]
  have ht : (∑ p ∈ touch s, (term U p - term V p)) ≤ 6 * (s.card : ℝ) * 2 := by
    apply (Finset.sum_le_sum (g := fun _ => (2:ℝ)) (s := touch s)
      (f := fun p => term U p - term V p) fun p _ =>
        (sub_le_self _ (term_bounds V p).1).trans (term_bounds U p).2).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast touch_le s) (by norm_num)
  rw [hs, Finset.sum_sub_distrib] at ht
  unfold wilsonAction
  rw [← mul_sub]
  change β * ((∑ p, term U p) - ∑ p, term V p) ≤ _
  apply (mul_le_mul_of_nonneg_left ht hb.1).trans
  nlinarith [mul_le_mul_of_nonneg_right hb.2 (Nat.cast_nonneg (α := ℝ) s.card)]

theorem density_diff {s : Finset (Link4D L)} {U V : GaugeConfig 2 L}
    (h : ∀ e, e ∉ s → U e = V e) {β B : ℝ} (hb : β ∈ Icc 0 B) :
    wilsonDensityENN 2 L β U ≤
      ENNReal.ofReal (Real.exp (12*B*s.card)) * wilsonDensityENN 2 L β V := by
  rw [wilsonDensityENN, wilsonDensityENN, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (partitionFunction_pos _ _ _).le
  rw [boltzmannWeight, boltzmannWeight, ← Real.exp_add, Real.exp_le_exp]
  linarith [action_diff (s := s) (fun e he => (h e he).symm) hb]

end Gibbs

end
end
end TruthMines.Results.WilsonAdjointEdge
