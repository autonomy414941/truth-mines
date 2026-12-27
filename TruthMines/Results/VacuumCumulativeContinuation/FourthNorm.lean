module

public import TruthMines.Results.VacuumCumulativeContinuation.CubicTrace
public import TruthMines.Results.VacuumCumulativeContinuation.MagneticGradient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two cubic boundary integrals have a common first-derivative scale -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

namespace CompactIntegral
variable {α : Type} [TopologicalSpace α] [MeasurableSpace α] [T2Space α]
  [OpensMeasurableSpace α] {D : CompactIntegral α} {f k : α → ℝ}

theorem ltwo_control {a c : ℝ} (hf : ContinuousOn f D.carrier)
    (hk : ContinuousOn k D.carrier) (ha : D.ltwo k ≤ a)
    (hc : 0 ≤ c) (h : ∀ x ∈ D.carrier, |f x| ≤ c * |k x|) :
    D.ltwo f ≤ c * a := by
  have hn := (D.ltwo_nn _).trans ha
  apply Upper.root _ (mul_nonneg hc hn)
  have he := (Upper.square hk ha).scale_by (sq_nonneg c)
  rw [mul_pow]
  refine he.compare (hf.pow 2) fun x hx => ?_
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
  rwa [sq_abs,mul_pow,sq_abs] at hs

theorem ltwo_linear {a b c d : ℝ} (hf : ContinuousOn f D.carrier)
    (hk : ContinuousOn k D.carrier) (ha : D.ltwo f ≤ a) (hb : D.ltwo k ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    D.ltwo (fun x => c * (f x + d * k x)) ≤ c * (a + d*b) := by
  let F (x : α) := c * (f x + d * k x)
  have hu : ContinuousOn F D.carrier := (hf.add (hk.const_mul _)).const_mul _
  have hm := ((Upper.product hf hu ha le_rfl).add
    ((Upper.product hk hu hb le_rfl).scale_by hd)).scale_by hc
  have hs : D.ltwo F ^ 2 ≤ c * (a*D.ltwo F + d*(b*D.ltwo F)) := by
    rw [D.ltwo_sq]
    refine (hm.compare (hu.pow 2) fun x _ => ?_).bound
    change F x ^ 2 ≤ c * (f x * F x + d*(k x*F x))
    unfold F
    exact le_of_eq (by ring)
  have hx := (D.ltwo_nn _).trans ha
  have hy := (D.ltwo_nn _).trans hb
  rcases (D.ltwo_nn F).eq_or_lt with hh | hh
  · change D.ltwo F ≤ _
    rw [← hh];positivity
  · apply le_of_mul_le_mul_right _ hh
    change D.ltwo F * D.ltwo F ≤ _
    linarith only [hs]

end CompactIntegral

def gradientScale (Λ H A X : ℝ) := 576 * Λ^2 * (X + H*A)

theorem gradient_ltwo (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {A X : ℝ}
    (ha : (body t).ltwo (curv (dev.pullbackMetric Φ) 0 t) ≤ A)
    (hx : (body t).ltwo (curv (dev.pullbackMetric Φ) 1 t) ≤ X) :
    let g := dev.pullbackMetric Φ
    (body t).ltwo (gradientData Λ g t) ≤ gradientScale Λ (high g t) A X :=
  CompactIntegral.ltwo_linear (curv_cont W ht 1) (curv_cont W ht 0) hx ha
    (by positivity : 0 ≤ 576*Λ^2) (high_nn W ht)

theorem ltwo_magnetic (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {A : ℝ}
    (ha : (body t).ltwo (curv (dev.pullbackMetric Φ) 0 t) ≤ A) :
    (body t).ltwo (fieldB (dev.pullbackMetric Φ) t) ≤ 3*A := by
  refine CompactIntegral.ltwo_control (fieldB_cont W ht) (curv_cont W ht 0) ha (by norm_num)
    (fun x hx => ?_)
  rw [abs_of_nonneg (fieldB_nn _ _ _),abs_of_nonneg (curv_nn _ _ _ _)]
  exact (window_region dev W).magnetic_le (slice_sub W ht hx)

theorem quartic_magnetic (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    quarticB g t ≤ 9 * quartic g t := by
  intro g
  refine CompactIntegral.ltwo_control (f := fun x => fieldB g t x ^ 2)
    (k := fun x => curv g 0 t x ^ 2) ((fieldB_cont W ht).pow 2)
    ((curv_cont W ht 0).pow 2) le_rfl (by norm_num) (fun x hx => ?_)
  rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
  have hz : fieldB g t x ≤ 3*curv g 0 t x :=
    (window_region dev W).magnetic_le (slice_sub W ht hx)
  exact (pow_le_pow_left₀ (fieldB_nn _ _ _) hz 2).trans_eq (by ring)

end TruthMines.Results.VacuumCumulativeContinuation
