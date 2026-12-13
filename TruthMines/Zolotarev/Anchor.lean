module

public import TruthMines.Zolotarev.Cancellation

/-!
# Removing lower derivatives from an arbitrary smooth test
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

variable {d n p : ℕ} {W : Profile} {D L : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Space d → ℝ}

lemma remove (h : ContDiff ℝ ∞ f) {i : ℕ} (hi : n < i) (x : Space d) :
    iteratedFDeriv ℝ i (f - diagonal (coefficient f n)) x = iteratedFDeriv ℝ i f x := by
  rw [iteratedFDeriv_sub (h.of_le (by simp)) ((diagonal_smooth _).of_le (by simp)),
    high (coeff_symmetric h n) hi,sub_zero]

lemma Projected.anchor_aux (h : Projected μ ν p D) (hμ : Budget W p μ)
    (hν : Budget W p ν) (hn : n ≤ p) (hf : Smooth f p L)
    (hz : ∀ i, n ≤ i → i < p → iteratedFDeriv ℝ i f 0 = 0) :
    Integrable f μ ∧ Integrable f ν ∧
    ∃ g, Anchored g p L ∧ gap μ ν f = gap μ ν g := by
  induction n generalizing f with
  | zero =>
    have hh : Anchored f p L := ⟨hf,fun i => hz i (Nat.zero_le i)⟩
    exact ⟨(hh.paid hμ).1,(hh.paid hν).1,f,hh,rfl⟩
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
    obtain ⟨ha,hb,g,hg,heq⟩ := ih (by omega) hc he
    have hT := hμ.diagonal_integrable (show n ≤ p by omega) T
    have hU := hν.diagonal_integrable (show n ≤ p by omega) T
    have hm : Integrable f μ := by simpa [P] using ha.add hT
    have hk : Integrable f ν := by simpa [P] using hb.add hU
    refine ⟨hm,hk,g,hg,?_⟩
    rw [← heq,gap_sub hm hT hk hU,h.cancel hμ hν hn,sub_zero]

theorem Projected.anchor (h : Projected μ ν p D) (hμ : Budget W p μ)
    (hν : Budget W p ν) (hf : Smooth f p L) :
    Integrable f μ ∧ Integrable f ν ∧
    ∃ g, Anchored g p L ∧ gap μ ν f = gap μ ν g :=
  h.anchor_aux hμ hν le_rfl hf (fun _ hl hi => (hi.not_ge hl).elim)

end TruthMines.Zolotarev
