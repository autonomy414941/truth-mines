module

public import TruthMines.Results.VacuumCumulativeContinuation.FourFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed divergence formula without the spatial connection -/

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

variable {g : Sym2Field4} {U : Set V} {p : V}

def spectrumCost (V₁ : Idx → Pair) (u : Triple) (a : Idx) :=
  (∑ d, work (V₁ d) (mix (generator 0 u) V₁ d) a) +
  ∑ d, cost (V₁ d) u a

def volumeCost (X : Pair) (u : Triple) (a : Idx) :=
  generator 0 u 0 a * (2 * cubic X)

def errors (X : Pair) (V₁ : Idx → Pair) (u : Idx → Triple) :=
  (∑ a, spectrumCost V₁ (u a) a) + (∑ a, volumeCost X (u a) a) +
    2 * changeCubic X (tilt (u 0) X)

theorem Region.first_sum (h : Region g U) (hp : p ∈ U) (a : Idx) :
    ∑ d, diagonalPart g p (firstFlux g d) a =
      (∑ d, work (modesD g p d) (modesDD g p a d) a) +
        spectrumCost (modesD g p) (pushAt g p a) a := by
  simp_rw [h.first_diagonal hp,h.generate' hp a,mix_split (modesD g p) (spinAt g p a) (pushAt g p a),
    work_add,Finset.sum_add_distrib]
  rw [work_skew,zero_add,spectrumCost,add_assoc]

private theorem same_time (v u : Triple) (a : Idx) :
    generator v u 0 a = generator 0 u 0 a := by
  simp [generator]

private theorem sum_cubic (X : Pair) (V₁ : Idx → Pair) (C : Idx → Axes)
    (v u : Idx → Triple) (hc : ∀ a, C a = generator (v a) (u a))
    (he : ∃ E B, X = blocks E B) :
    (∑ a, ((if a = 0 then 2 * changeCubic X (V₁ a + act (v a) (u a) X) else 0) +
        ∑ b, C a b a * (if b = 0 then 2 * cubic X else 0))) =
      2 * changeCubic X (V₁ 0) + 2 * changeCubic X (tilt (u 0) X) +
      ∑ a, volumeCost X (u a) a := by
  have hvol (a : Idx) : (∑ b, C a b a * (if b = 0 then 2 * cubic X else 0)) =
      volumeCost X (u a) a := by
    have h₀ : C a 0 a = generator 0 (u a) 0 a :=
      (congrArg (fun D : Axes => D 0 a) (hc a)).trans (same_time _ _ a)
    simp [volumeCost,h₀]
  simp_rw [hvol]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
  obtain ⟨E,B,rfl⟩ := he
  have hz : changeCubic (blocks E B) (rot (v 0) (blocks E B)) = 0 :=
    cubic_rotation E B (v 0)
  simp only [Finset.mem_univ,ite_true,split_act,cubic_add,hz,zero_add,mul_add]

theorem Region.correct_sum (h : Region g U) (hp : p ∈ U) :
    ∑ a, diagonalPart g p (correction g) a =
      2 * changeCubic (modes g p) (modesD g p 0) +
      2 * changeCubic (modes g p) (tilt (pushAt g p 0) (modes g p)) +
      ∑ a, volumeCost (modes g p) (pushAt g p a) a := by
  refine Eq.trans ?_ (sum_cubic (modes g p) (modesD g p) (gamma g p)
    (spinAt g p) (pushAt g p) (h.generate' hp) (h.polarized hp))
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun z => z + ∑ b, gamma g p a b a * correction g p b)
    (h.correction_rate hp a).rate

theorem Region.base_divergence (h : Region g U) (hp : p ∈ U) :
    divergence g (vector g (baseFlux g)) p =
      ∑ a, cost (modes g p) (pushAt g p a) a := by
  rw [h.div_components hp (fun a => (h.base_regular hp a).differentiableAt one_ne_zero)]
  change ∑ a, diagonalPart g p (baseFlux g) a = _
  simp_rw [h.base_diagonal hp]
  rw [Finset.sum_add_distrib,work_source,h.maxwell hp]
  simp [pairDot,inn]

/-- No bound on the rotating spatial axes occurs on the right.
The free derivative term has two magnetic factors. -/
theorem Region.corrected_divergence (h : Region g U) (hp : p ∈ U) :
    divergence g (vector g (corrected g)) p =
      12 * cycle (modesD g p 0).1 (modes g p).2 (modes g p).2 +
      errors (modes g p) (modesD g p) (pushAt g p) := by
  rw [h.div_components hp (fun a => (h.corrected_regular hp a).differentiableAt one_ne_zero)]
  change ∑ a, diagonalPart g p (corrected g) a = _
  simp_rw [h.diagonal_sum hp, h.first_sum hp]
  rw [Finset.sum_add_distrib,h.correct_sum hp,Finset.sum_add_distrib,
    ← h.principal_identity hp,errors]
  ring

end TruthMines.Results.VacuumCumulativeContinuation
