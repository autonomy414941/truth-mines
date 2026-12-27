/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrameDecay
public import TruthMines.Results.TripleProductBasic.Permute

/-!
# Symmetrizing a family of spherical sections

We permute the row coordinates and the six auxiliary weights
together. The exact constants in the decay estimate are preserved.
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

@[expose] public def pull (s : Perm) (f : Section v) : Section v :=
  fun x w y d => f (x.permute s) (w ∘ s) (y ∘ s) d

@[expose] public def average (F : Weights → Section v) (A : Weights) : Section v :=
  fun x w y d => (6 : ℂ)⁻¹ * ∑ s : Perm, pull s (F (A.permute s)) x w y d

variable (s : Perm) {f : Section v} {F : Weights → Section v} (A : Weights)

public lemma perm_card : Fintype.card Perm = 6 := by
  rw [Fintype.card_perm,Fintype.card_fin]
  decide

public lemma pull_supported (h : supported v f) : supported v (pull s f) := by
  intro x w y d hn
  obtain ⟨hx,hd,hy⟩ := h _ _ _ _ hn
  refine ⟨?_,hd,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := s.surjective i
    exact hx j
  · intro i
    obtain ⟨j,rfl⟩ := s.surjective i
    exact hy j

public lemma pull_smooth (h : smooth v f) : smooth v (pull s f) := by
  intro x
  let e : Domain v → Domain v := fun z => (z.1 ∘ s,z.2.1 ∘ s,z.2.2)
  have he : Continuous e :=
    (continuous_pi fun i => (continuous_apply (s i)).comp continuous_fst).prodMk
      ((continuous_pi fun i => (continuous_apply (s i)).comp continuous_snd.fst).prodMk
        continuous_snd.snd)
  exact (h (x.permute s)).comp_continuous he

public lemma pull_spherical (h : spherical v f) : spherical v (pull s f) := by
  intro x w w' y y' d d' ε u a t hε he hd
  have hsum := Equiv.sum_comp s fun i => fiber v x w' i * a i
  exact h (x.permute s) (w ∘ s) (w' ∘ s) (y ∘ s) (y' ∘ s) d d'
    ε (u ∘ s) (a ∘ s) (t ∘ s) hε (fun i => he (s i))
    (hd.trans (congrArg (ε*d + ·) hsum.symm))

public lemma average_symmetry (F : Weights → Section v) (x : Base)
    (w : Angles v) (y : Triple v) (d : LocalField v) :
    average F (A.permute s) (x.permute s) (w ∘ s) (y ∘ s) d = average F A x w y d := by
  apply congrArg ((6 : ℂ)⁻¹ * ·)
  exact Equiv.sum_comp (Equiv.mulLeft s) fun t => pull t (F (A.permute t)) x w y d

public lemma average_smooth (h : ∀ A, smooth v (F A)) : smooth v (average F A) := by
  intro x
  apply (IsLocallyConstant.const _).mul
  induction (univ : Finset Perm) using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact IsLocallyConstant.const _
  | @insert a t ha ih =>
    simp only [sum_insert ha]
    exact (pull_smooth a (h _) x).add ih

public lemma average_supported (h : ∀ A, supported v (F A)) : supported v (average F A) := by
  intro x w y d hn
  unfold average at hn
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  exact pull_supported t (h _) x w y d ht

public lemma average_spherical (h : ∀ A, spherical v (F A)) : spherical v (average F A) := by
  intro x w w' y y' d d' ε u a t hε he hd
  apply congrArg ((6 : ℂ)⁻¹ * ·)
  exact sum_congr rfl fun i _ => pull_spherical i (h _) x w w' y y' d d' ε u a t hε he hd

public lemma average_standard (h : ∀ A, standard v (F A)) : standard v (average F A) := by
  intro w y d hy hd
  have he (i : Perm) : pull i (F (A.permute i)) ⟨0,0,0,0⟩ w y d = 1 :=
    h _ (w ∘ i) (y ∘ i) d (fun j => hy (i j)) hd
  simp only [average,he,sum_const,card_univ,perm_card]
  norm_num

public lemma norm_average (F : Weights → Section v) (x : Base)
    (w : Angles v) (y : Triple v) (d : LocalField v) :
    ‖average F A x w y d‖ ≤ (6 : ℝ)⁻¹ * ∑ i : Perm, ‖pull i (F (A.permute i)) x w y d‖ := by
  rw [average,norm_mul,norm_inv,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

public lemma average_decay (h : ∀ A, decay v (F A)) : decay v (average F A) := by
  intro x w y d hx
  refine le_trans (norm_average A F x w y d) ?_
  have ht (i : Perm) := h (A.permute i) (x.permute i) (w ∘ i) (y ∘ i) d
    (by rw [Base.permute_mass]; exact hx)
  simp only [Base.permute_mass,permute_gauge] at ht
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ht i)
    (by positivity : 0 ≤ (6 : ℝ)⁻¹)) ?_
  rw [sum_const,card_univ,perm_card,nsmul_eq_mul,Nat.cast_ofNat,inv_mul_cancel_left₀ (by norm_num)]

end TruthMines.Results.TripleProductBasic
