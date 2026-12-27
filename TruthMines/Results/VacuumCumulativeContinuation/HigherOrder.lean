module

public import TruthMines.Results.VacuumCumulativeContinuation.MaximumOrder
public import TruthMines.Results.VacuumCumulativeContinuation.TrialContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Triangular control of the vacuum commutator products through order four -/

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

def products (g : Sym2Field4) (j : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range j, sliceQuadCurvL24 g i (j-1-i) t

variable {K : ℝ} {j : ℕ}

theorem products_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ) (ht : t ∈ times R) :
    ContinuousOn (products (dev.pullbackMetric Φ) j) (Icc (-R) t) := by
  apply continuousOn_finsetSum
  intro i _
  have h := continuousOn_sliceQuadCurvL24 dev W i (j-1-i) (neg_pos.mpr ht.2) (neg_le.mpr ht.1)
  rwa [neg_neg] at h

theorem growth_order (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hs : slow (dev.pullbackMetric Φ) R K) {B : ℝ} (hb : B ≤ K) :
    OrderBound R (-1/100) (growth (dev.pullbackMetric Φ) R B) :=
  OrderBound.le hs (fun _ ht =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (spent_nn W ht)))

theorem order_step (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hs : slow (dev.pullbackMetric Φ) R K) (hj : j ≤ 4)
    (hp : Relative R (energy (dev.pullbackMetric Φ) j) (-229/200)
      (products (dev.pullbackMetric Φ) j)) :
    OrderBound R (-1/2) (energy (dev.pullbackMetric Φ) j) := by
  let g := dev.pullbackMetric Φ
  obtain ⟨C,hC,hg⟩ := sliceCurvEnergy4_gronwall_le j
  have hl : 0 < Λ := by linarith
  have hb : 2*Λ*(8*(j:ℝ)+18) ≤ K := by
    have hj' : (j:ℝ) ≤ 4 := by exact_mod_cast hj
    linarith only [hl,mul_le_mul_of_nonneg_left hj' hl.le,(drive_bounds hΛ hk).1]
  have h₀ := ((order_const R (energy g j (-R))).weaken (by norm_num : (-29:ℝ)/200 ≤ 0)).relative
    (energy g j)
  have h₁ := (hp.integrate hR (fun _ ht => products_cont W j ht)).scale
    (show 0 ≤ 2*Λ*C by positivity)
  have hi := (h₀.add h₁).mul (growth_order W hs hb) (fun _ _ => (growth_pos _ _ _ _).le)
  refine Relative.contract hR (by norm_num : (-1:ℝ)/2 < -29/200 + -1/100)
    (hi.le ?_) (fun _ ht => energy_cont hΛ W ht j)
  intro t ht
  rw [mul_comm]
  exact hg dev hR hΛ W le_rfl ht.1 ht.2

theorem product_order (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hs : slow (dev.pullbackMetric Φ) R K) (hj : 2 ≤ j) (hj' : j ≤ 4)
    (ih : ∀ i : ℕ, 2 ≤ i → i < j → OrderBound R (-1/2) (energy (dev.pullbackMetric Φ) i)) :
    let g := dev.pullbackMetric Φ
    Relative R (energy g j) (-229/200) (products g j) := by
  intro g
  refine relative_sum (g := fun i => sliceQuadCurvL24 g i (j-1-i)) ?_
  intro i hi
  rw [Finset.mem_range] at hi
  let a := min i (j-1-i)
  let b := max i (j-1-i)
  have ha : a ≤ 2 := by unfold a;omega
  have hb : 1 ≤ b := by unfold b;omega
  have haux : Relative R (energy g j) (-1/2) (energy g (a+2)) := by
    rcases lt_or_eq_of_le (show a+2 ≤ j by unfold a;omega) with he|he
    · exact (ih _ (by omega) he).relative _
    rw [he]
    exact relative_self _ _
  have hv := maximum_order hR hΛ hk W hs ha haux
  have he : OrderBound R (-101/100) (energy g b) := by
    rcases hb.eq_or_lt with h|h
    · rw [← h]; exact energy_one_order hR hΛ hk W hs
    exact (ih b (by omega) (by unfold b;omega)).weaken (by norm_num)
  rw [show (-229:ℝ)/200 = -27/200 + -101/100 by norm_num]
  exact (hv.mul he (fun _ _ => energy_nn _ _ _)).le
    (fun t ht => sliceQuadCurvL24_le_min_max dev W i (j-1-i) ht)

theorem higher_order (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hs : slow (dev.pullbackMetric Φ) R K) (hj : 2 ≤ j) (hj' : j ≤ 4) :
    OrderBound R (-1/2) (energy (dev.pullbackMetric Φ) j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    refine order_step hR hΛ hk W hs hj' (product_order hR hΛ hk W hs hj hj' ?_)
    exact fun i hi hij => ih i hij hi (hij.le.trans hj')

end TruthMines.Results.VacuumCumulativeContinuation
