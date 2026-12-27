module

public import TruthMines.Results.VacuumCurvatureContinuation.RootEnergy
public import TruthMines.Results.VacuumCurvatureContinuation.ProductionCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strip-dependent energies with endpoint-independent constants -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Energy

/-- The observer, hence q, may depend on the stopping time. -/
def Evolution (r : ℝ) (W Y : ℝ → ℝ) : Prop :=
  ∃ (a : ℝ → ℝ) (c K : ℝ), Time.Budget r a ∧ 0 < c ∧ 0 < K ∧
    ∀ b ∈ Time.span r, ∃ q : ℝ → ℝ, ∀ t ∈ Icc (-r) b,
      0 ≤ q t ∧ W t ≤ c*q t ∧ q t ≤ c*(1+W t) ∧
      ∃ d, HasDerivAt q d t ∧ d ≤ K * (a t * q t + Y t)

variable {g : Tensor} {E : Tetrad} {u : V → Col} {R r Λ b : ℝ}

theorem usable_strip (h : Context g E R Λ) {X : ℝ → ℝ} (hb : b ∈ Time.span r)
    (hr : r ≤ R) {w : V → Col} (hd : ContDiff ℝ 1 w)
    (hw : ∀ p ∈ strip r b, Average.corrected (gauge g E) w X p)
    (t : ℝ) (ht : t ∈ Icc (-r) b) : usable g E (observer g E w) t (130 * X t) := by
  intro x hx
  have hp : event t x ∈ cone r := cone_pt (Time.earlier hb ht) hx
  obtain ⟨hc,he⟩ := hw (event t x) ⟨hp,ht.2⟩
  have f := h.toData.fit (cone_subset hr hp) hd.contDiffAt hc
  exact ⟨f.smooth,f.unit,f.tilt,f.value,
    fun i => (f.deriv i).trans (mul_le_mul_of_nonneg_left he (by norm_num))⟩

theorem Context.evolutions (h : Context g E R Λ) (hf : finiteCurvature g E R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ j : ℕ, Evolution r (normTwo g E j) (mixing g E j) := by
  obtain ⟨s,hs,hs',X,hx,hb⟩ := h.toData.correct hf
  refine ⟨s,hs,hs',?_⟩
  intro j
  obtain ⟨K,hk,hr⟩ := slice_rate h j
  have hc := zero_lt_one.trans_le (constant_ge (ratio Λ j))
  refine ⟨_,_,_,hx.mul (show (0:ℝ) ≤ 130 by norm_num),hc,mul_pos hk (sq_pos_of_pos hc),?_⟩
  intro b ht
  obtain ⟨w,hd,hw⟩ := hb b ht
  refine ⟨lifted (stored g (observer g E w) j),?_⟩
  intro t hu
  have hv := Time.earlier ht hu
  have hu' := Time.restrict hs' hv
  have f := usable_strip h ht hs' hd hw t hu
  have hm := f.compare h hu' j
  have hn := normTwo_nn g E j t
  obtain ⟨ha,hq⟩ := root_compare hm hn
  obtain ⟨d,hD,he⟩ := hr _ hu' _ _ f
  exact ⟨(lifted_pos hm.left).le,ha,hq,lifted_rate hm hn (mixing_nn _ _ _ _)
    (mul_nonneg (by norm_num) (hx.sign _ hv)) hk hD he⟩

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
