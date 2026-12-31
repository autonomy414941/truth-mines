module

public import TruthMines.Results.FourierTransport.Threshold

/-!
# One coupling for all distance thresholds
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.Core.Analysis.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold


open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d : ℕ} [NeZero d] {p q M D B : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def constant (d : ℕ) (p q B : ℝ) :=
  let s := Scaling.point p (loss d) q
  globalConstant^s * lossFactor s * cost d p B ^ Scaling.weight (loss d) q

omit [NeZero d] in
lemma constant_pos (A : Scaling p (loss d) q) (hB : 0 < B) : 0 < constant d p q B := by
  have := zero_lt_one.trans_le global_ge
  have := zero_lt_one.trans_le (loss_ge (A.one.trans_lt A.point_gt))
  have := cost_pos d p hB
  unfold constant
  dsimp only
  positivity

theorem coupling (A : Scaling p (loss d) q) (h : Angular μ ν p D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ)
    (hμ : Tails μ q M) (hν : Tails ν q M) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Weak η (fun z => dist z.1 z.2) (Scaling.point p (loss d) q)
        (Scaling.weakCost (loss d) q (constant d p q B) M D) := by
  rcases (Weak.nonneg hμ).eq_or_lt with hM|hM
  · subst M
    have hu := hμ.point.trans hν.point.symm
    rw [hu,Scaling.weakCost,Real.zero_rpow (sub_pos.mpr A.weight_lt).ne',mul_zero,zero_mul]
    exact diagonal ν _
  rcases h.nn.eq_or_lt with hD|hD
  · subst D
    rw [h.eq_zero,Scaling.weakCost,Real.zero_rpow A.weight_pos.ne',mul_zero]
    exact diagonal ν _
  have hc := cost_pos d p hB
  let L := (M/(cost d p B * D))^(q-p)⁻¹
  have hL : 0 < L := by unfold L; positivity
  have hs := A.one.trans_lt A.point_gt
  obtain ⟨γ,hγ,hl,hr,he⟩ :=
    (at_scales A h hB hK hμ hν hL (balance_radius A.lt hc hM hD)).weak hs hs
      (div_le_self (by linarith) (by linarith))
  refine ⟨_,lift_prob ..,lift_left μ ν L γ hl,lift_right μ ν L γ hr,?_⟩
  have hd := lift_weak hs hs A.point_lt hμ hν hL hl hr he
  rw [mul_assoc _ M,show L = (M/(cost d p B * D))^(q-p)⁻¹ from rfl, optimize_radius A.lt hc hM hD A.tail] at hd
  simpa only [constant,Scaling.weakCost,mul_assoc] using hd

end TruthMines.FourierTransport
