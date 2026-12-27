module

public import TruthMines.Results.VacuumCumulativeContinuation.GeometricAverages
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Time-dependent dual testing of the averaged tensor estimate -/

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

def PastCap (g : Sym2Field4) (R t : ℝ) (j : ℕ) (a : ℝ) :=
  ∀ s ∈ Icc (-R) t, (body s).ltwo (curv g j s) ≤ a

def pairing (g : Sym2Field4) (j k : ℕ) (t s : ℝ) :=
  ∫ x in ballAt t, curv g j t x ^ 3 * gather g k t s x

variable {r K a s : ℝ}

theorem PastCap.at_delay (hr : Reach R t r) {j : ℕ} (ha : PastCap g R t j a)
    (hs : s ∈ Icc 0 r) :
    (body (t-s)).ltwo (curv g j (t-s)) ≤ a :=
  ha _ ⟨(hr.time hs).1,sub_le_self _ hs.1⟩

theorem PastCap.nonneg (ht : t ∈ times R) {j : ℕ} (ha : PastCap g R t j a) :
    0 ≤ a := ((body _).ltwo_nn _).trans (ha _ (right_mem_Icc.mpr ht.1))

theorem pairing_joint (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hr : Reach R t r) (j k : ℕ) :
    let g := dev.pullbackMetric Φ
    ContinuousOn (fun z : Vec3 × ℝ => curv g j t z.1 ^ 3 * gather g k t z.2 z.1)
      (ballAt t ×ˢ Icc 0 r) :=
  (((curv_cont W hr.present j).pow 3).comp continuousOn_fst
    (fun _ h => h.1)).mul (gather_cont W hr k)

theorem pairing_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hr : Reach R t r) (j k : ℕ) :
    ContinuousOn (pairing (dev.pullbackMetric Φ) j k t) (Icc 0 r) := by
  let g := dev.pullbackMetric Φ
  refine continuousOn_setIntegral_closedBall
    (F := fun z => curv g j t z.2 ^ 3 * gather g k t z.1 z.2) isCompact_Icc 0 (-t) ?_
  exact (pairing_joint W hr j k).comp (f := Prod.swap)
    (by fun_prop) (fun _ h => ⟨h.2,h.1⟩)

theorem pairing_le (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hr : Reach R t r) (j k : ℕ)
    (ha : PastCap (dev.pullbackMetric Φ) R t k a) (hs : s ∈ Ioc 0 r) :
    let g := dev.pullbackMetric Φ
    let Y := fourth t (curv g j t)
    pairing g j k t s ≤ Y * Real.sqrt Y * (averageCost*a) * s ^ (-3/4:ℝ) := by
  intro g Y
  have hc := curv_cont W (hr.time (Ioc_subset_Icc_self hs)) k
  have hi := ha.at_delay hr (Ioc_subset_Icc_self hs)
  have he := sample_fourth hs.1 hc (fun x _ => curv_nn _ _ _ x) hi
  have h₁ := cost_pos
  have h₂ := ha.nonneg hr.present
  have h₃ := hs.1
  rw [mul_assoc (Y * Real.sqrt Y)]
  exact dual_fourth (by positivity) (curv_cont W hr.present j) (sample_cont hs.1.le hc) he

theorem pair_descent (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hr : Reach R t r) (j : ℕ) (hk : rateFactor Λ j ≤ K) :
    let g := dev.pullbackMetric Φ
    let B := growth g R K t
    let Y := fourth t (curv g j t)
    diskVol * Y^2 ≤ B * pairing g j j t r +
      B*K * ∫ s in (0:ℝ)..r, pairing g j (j+1) t s := by
  intro g B Y
  have hf := curv_cont W hr.present j
  have hh : ContinuousOn (gather g j t r) (ballAt t) :=
    sample_cont hr.radius.le (curv_cont W (hr.time (right_mem_Icc.mpr hr.radius.le)) j)
  unfold Y fourth
  rw [(body t).ltwo_sq,body_eq,← integral_const_mul]
  refine integrate_segment
    (F := fun x s => curv g j t x ^ 3 * gather g (j+1) t s x)
    (f := fun x => curv g j t x ^ 3 * gather g j t r x) hr.radius
    (((hf.pow 2).pow 2).const_mul _) ((hf.pow 3).mul hh) (pairing_joint W hr j (j+1)) ?_
  intro x hx
  rw [intervalIntegral.integral_const_mul]
  have hi := gather_once hΛ W hr j hk hx
  have hn := pow_nonneg (curv_nn g j t x) 3
  exact (show diskVol * (curv g j t x ^ 2)^2 = curv g j t x ^ 3 * (diskVol*curv g j t x)
    by ring).trans_le ((mul_le_mul_of_nonneg_left hi hn).trans_eq (by ring))

end TruthMines.Results.VacuumCumulativeContinuation
