/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PhysicalFrame
public import TruthMines.Results.TripleProductBasic.Average

/-!
# Permutation symmetry on the full orbit

All three row directions, all eight tensor entries and the three
matrix arguments participate in the same permutation.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

namespace Geometry

variable (s : Perm)

private def permute (e : Frame v) : Frame v :=
  ⟨e.x.permute s,e.w ∘ s,e.d,(e.r.1 ∘ s,e.r.2),e.u ∘ s,e.k ∘ s⟩

private lemma entry_perm (r : Rotation v) (a c : Corner) :
    tensorMatrix v (r.1 ∘ s,r.2) (c ∘ s) a = tensorMatrix v r c (a ∘ s.symm) := by
  have he := Equiv.prod_comp s fun i => (r.1 i).val.val (c i) (a (s.symm i))
  simp only [Equiv.symm_apply_apply] at he
  exact he

private lemma permute_tip (i : B) : tip i = tip (s i) ∘ s := by
  funext j
  simp only [tip,Function.comp_apply,Equiv.apply_eq_iff_eq]

private lemma point_perm (e : Frame v) : (permute s e).point v = exchange v s (e.point v) := by
  apply Prod.ext
  · rfl
  · funext a
    rw [Frame.point,turn_tensor,exchange,Frame.point]
    dsimp only
    rw [turn_tensor]
    have ht := entry_perm s e.r a top
    have hi (i : B) :
        tensorMatrix v (e.r.1 ∘ s,e.r.2) (tip i) a =
          tensorMatrix v e.r (tip (s i)) (a ∘ s.symm) := by
      rw [permute_tip s i,entry_perm]
    change e.r.2.val.val * (e.d * tensorMatrix v (e.r.1 ∘ s,e.r.2) (top ∘ s) a +
      ∑ i, fiber v e.x e.w (s i) * tensorMatrix v (e.r.1 ∘ s,e.r.2) (tip i) a) = _
    rw [ht]
    simp_rw [hi]
    exact congrArg (fun z => e.r.2.val.val * (e.d * tensorMatrix v e.r top (a ∘ s.symm) + z))
      (Equiv.sum_comp s fun i => fiber v e.x e.w i * tensorMatrix v e.r (tip i) (a ∘ s.symm))

private lemma exchange_cancel (p : Ambient v) :
    exchange v s.symm (exchange v s p) = p := by
  simp [exchange,Function.comp_def]

variable {b : Physical v} {F : Bundle v} {χ : Scale v} {A : Weights} {f : Weights → Section v}
  (h : Extends F b) (hf : Lifts χ (average f A) F)

include h hf

private lemma at_frame (ha : A.standard ∘ s = A.standard) (hb : A.rankin ∘ s = A.rankin)
    (e : Frame v) :
    b (exchange v s (e.point v)) (e.matrices v ∘ s) = b (e.point v) (e.matrices v) := by
  have hA : A.permute s = A := by
    cases A
    simp only [Weights.permute] at *
    congr 1
  have hc : charge v χ (permute s e).x.T (permute s e).u = charge v χ e.x.T e.u :=
    congrArg (fun a => phase v χ (-a)) (Equiv.sum_comp s fun i =>
      power v (e.x.T i) * (e.u i).val.val 0 1)
  have hw := average_symmetry s A f e.x e.w (e.y v) e.d
  rw [hA] at hw
  have hk : (∑ i, ((permute s e).x.κ i : ℤ)) = ∑ i, (e.x.κ i : ℤ) :=
    Equiv.sum_comp s fun i => (e.x.κ i : ℤ)
  rw [← point_perm,show e.matrices v ∘ s = (permute s e).matrices v from rfl,
    h.frame_value hf,h.frame_value hf,hc,hk]
  exact congrArg (fun z => (rootQ v : ℂ) ^ (-(∑ i, (e.x.κ i : ℤ))) *
    (charge v χ e.x.T e.u * z)) hw

public lemma Extends.symmetry : symmetric v A b := by
  intro t ha hb p g
  by_cases hn : b p g = 0
  · rw [hn]
    by_contra ht
    obtain ⟨e,he,hg⟩ := h.coverage hf _ _ ht
    have ha' : A.standard ∘ t.symm = A.standard := by
      rw [← ha]
      simp [Function.comp_def]
      exact ha.symm
    have hb' : A.rankin ∘ t.symm = A.rankin := by
      rw [← hb]
      simp [Function.comp_def]
      exact hb.symm
    have hh := at_frame t.symm h hf ha' hb' e
    rw [← he,← hg,exchange_cancel,show (g ∘ t) ∘ t.symm = g by ext i; simp,hn] at hh
    exact ht hh.symm
  obtain ⟨e,rfl,rfl⟩ := h.coverage hf _ _ hn
  exact at_frame t h hf ha hb e

end Geometry

end TruthMines.Results.TripleProductBasic
