module

public import TruthMines.Results.Zolotarev.Cancellation

/-!
# Removing lower derivatives from an arbitrary smooth test
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

variable {d n p : ℕ} {W : Profile} {D L : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Space d → ℝ}

lemma remove {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (h : ContDiff ℝ ∞ f) {i : ℕ} (hi : n < i) (x : E) :
    iteratedFDeriv ℝ i (f - diagonal (coefficient f n)) x = iteratedFDeriv ℝ i f x := by
  rw [iteratedFDeriv_sub (h.of_le (by simp)) ((diagonal_smooth _).of_le (by simp)),
    high (coeff_symmetric h n) hi,sub_zero]

/-- It suffices to check anchored functions and stability under addition of a homogeneous
polynomial of smaller degree. This works also for the scalar projected tests. -/
lemma Smooth.induct_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : Smooth f p L) {P : (E → ℝ) → Prop}
    (base : ∀ g, Anchored g p L → P g)
    (step : ∀ i < p, ∀ T : Tensor i E, ∀ g, Smooth g p L → P g → P (g + diagonal T))
    (hn : n ≤ p) (hz : ∀ i, n ≤ i → i < p → iteratedFDeriv ℝ i f 0 = 0) : P f := by
  induction n generalizing f with
  | zero =>
    have hh : Anchored f p L := ⟨hf,fun i => hz i (Nat.zero_le i)⟩
    exact base f hh
  | succ n ih =>
    let T := coefficient f n
    let P := diagonal T
    have hc : Smooth (f - P) p L :=
      ⟨hf.regular.sub (diagonal_smooth T),fun x => by
        rw [show P = diagonal (coefficient f n) by rfl,remove hf.regular hn]
        exact hf.bound _⟩
    have he (i : ℕ) (hl : n ≤ i) (hi : i < p) :
        iteratedFDeriv ℝ i (f - P) 0 = 0 := by
      rw [show P = diagonal (coefficient f n) by rfl]
      rcases hl.eq_or_lt with rfl|hl
      · rw [iteratedFDeriv_sub (hf.regular.of_le (by simp))
          ((diagonal_smooth _).of_le (by simp)),Pi.sub_apply,extract hf.regular,sub_self]
      rw [remove hf.regular hl,hz i hl hi]
    have hh := step n hn T (f - P) hc (ih hc (by omega) he)
    simpa [P] using hh

lemma anchor_of_cancel
    (cancel : ∀ i < p, ∀ T : Tensor i (Space d), gap μ ν (diagonal T) = 0) (hμ : Budget W p μ)
    (hν : Budget W p ν) (hn : n ≤ p) (hf : Smooth f p L)
    (hz : ∀ i, n ≤ i → i < p → iteratedFDeriv ℝ i f 0 = 0) :
    Integrable f μ ∧ Integrable f ν ∧
    ∃ g, Anchored g p L ∧ gap μ ν f = gap μ ν g := by
  refine hf.induct_jets (P := fun f => Integrable f μ ∧ Integrable f ν ∧
    ∃ g, Anchored g p L ∧ gap μ ν f = gap μ ν g) ?_ ?_ hn hz
  · intro g hg
    exact ⟨(hg.paid hμ).1,(hg.paid hν).1,g,hg,rfl⟩
  rintro i hi T g _ ⟨ha,hb,u,hu,he⟩
  have hT := hμ.diagonal_integrable hi.le T
  have hU := hν.diagonal_integrable hi.le T
  refine ⟨ha.add hT,hb.add hU,u,hu,?_⟩
  have hc := cancel i hi T
  unfold gap at he hc ⊢
  simp only [Pi.add_apply]
  rw [integral_add ha hT, integral_add hb hU]
  linarith

lemma Projected.anchor_aux (h : Projected μ ν p D) (hμ : Budget W p μ)
    (hν : Budget W p ν) (hn : n ≤ p) (hf : Smooth f p L)
    (hz : ∀ i, n ≤ i → i < p → iteratedFDeriv ℝ i f 0 = 0) :
    Integrable f μ ∧ Integrable f ν ∧
    ∃ g, Anchored g p L ∧ gap μ ν f = gap μ ν g :=
  anchor_of_cancel (fun _ hi => h.cancel hμ hν hi) hμ hν hn hf hz

theorem Projected.anchor (h : Projected μ ν p D) (hμ : Budget W p μ)
    (hν : Budget W p ν) (hf : Smooth f p L) :
    Integrable f μ ∧ Integrable f ν ∧
    ∃ g, Anchored g p L ∧ gap μ ν f = gap μ ν g :=
  h.anchor_aux hμ hν le_rfl hf (fun _ hl hi => (hi.not_ge hl).elim)

end TruthMines.Zolotarev
