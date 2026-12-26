module
public import TruthMines.Results.WilsonAdjointEdge.Translates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A sum-of-squares localization inequality with controlled energy loss. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid}

theorem ims_edge {ι : Type} [Fintype ι] (a b : ι → ℝ) (u v : Spin)
    (ha : ∑ j, a j ^ 2 = 1) (hb : ∑ j, b j ^ 2 = 1) {C : ℝ}
    (hc : (∑ j, (b j-a j)^2) ≤ C) :
    (∑ j, dist (a j • u) (b j • v)^2) ≤
      dist u v ^ 2 + (‖u‖^2 + ‖v‖^2) / 2 * C := by
  have he : (∑ j, dist (a j • u) (b j • v)^2) =
      dist u v ^ 2 + ⟪u,v⟫ * ∑ j, (b j-a j)^2 := by
    have h (j : ι) : dist (a j • u) (b j • v)^2 =
        a j ^ 2 * (‖u‖^2-⟪u,v⟫) + b j ^ 2 * (‖v‖^2-⟪u,v⟫) + ⟪u,v⟫ * (b j-a j)^2 := by
      rw [factor_sq]
      ring
    simp only [h,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum, ha,hb]
    rw [dist_eq_norm,norm_sub_sq_real]
    ring
  rw [he]
  have hh : ⟪u,v⟫ ≤ (‖u‖^2+‖v‖^2)/2 := by
    linarith [sq_nonneg ‖u-v‖,norm_sub_sq_real u v]
  exact add_le_add_right (mul_le_mul hh hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)) _

def localized (o : Vertex L) (s : Finset Grid) (b : Grid → ℝ) (v : Field L) :=
  weightField (extend o s b) (spin v)

theorem local_support (o : Vertex L) (s : Finset Grid) (b : Grid → ℝ) (v : Field L) :
    Supported (window o s) (localized o s b v) :=
  weight_support (fun _ hx => extend_zero hx b) _

theorem local_zero {o : Vertex L} {b : Grid → ℝ} {v : Field L}
    (h : ∀ x ∈ window o s, v x = 0) : localized o s b v = 0 := by
  funext x
  by_cases hx : x ∈ window o s
  · have ht : spin v x = 0 := by unfold spin; rw [h x hx]; rfl
    simp [localized,weightField,ht]
  exact local_support _ _ _ _ x hx

namespace Fits

theorem mass_sum (h : Fits L s) {b : Grid → ℝ} (hm : sizeSq s b = 1) (v : Field L) :
    ∑ o, mass (localized o s b v) = mass v := by
  simp only [localized,weighted_mass]
  rw [Finset.sum_comm,spin_mass]
  simp only [← Finset.sum_mul,h.partition hm,one_mul]

theorem bond_sum (h : Fits L s) {b : Grid → ℝ} (hb : Outside s b) (hm : sizeSq s b = 1)
    (U : Config L) (v : Field L) (e : Bond L) :
    (∑ o, bondCost U (localized o s b v) e) ≤
      bondCost U v e + (‖spin v e.1‖^2+‖spin v (tip e)‖^2)/2 * free s b := by
  simp only [bondCost,localized,spin_weight,rot_smul]
  have hh := ims_edge _ _ (spin v e.1) (rot (U e) (spin v (tip e)))
    (h.partition hm e.1) (h.partition hm (tip e)) (h.gradient hb e.1 e.2)
  rw [rot_norm] at hh
  exact hh

theorem energy_sum (h : Fits L s) {b : Grid → ℝ} (hb : Outside s b) (hm : sizeSq s b = 1)
    (U : Config L) (v : Field L) :
    (∑ o, energy U (localized o s b v)) ≤ energy U v + 4*mass v * free s b := by
  simp_rw [energy_by_site]
  rw [Finset.sum_comm]
  apply le_trans _ (le_of_eq (show
    (∑ i, ∑ x, (bondCost U v (x,i) +
      (‖spin v x‖^2 + ‖spin v (shiftSite x i)‖^2)/2 * free s b)) = _ by
    simp only [Finset.sum_add_distrib,sum_correction (free s b) (fun x => ‖spin v x‖),spin_mass]))
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ => h.bond_sum hb hm U v (x,i)

end Fits

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
