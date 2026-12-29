/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Frames
public import TruthMines.Results.TripleProductBasic.Glue
public import TruthMines.Results.TripleProductBasic.Rapid

/-!
# Intrinsic height bounds and permutation symmetry
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Every supported point has a frame

The spherical estimate holds for all such frames, including the
compact parts, the arbitrary upper coordinates and the density.
-/

section

variable {v}

namespace Geometry

variable {χ : Scale v} {f : Section v} {F : Bundle v} {b : Physical v}
  (h : Extends F b) (hf : Lifts χ f F)
include h hf

public lemma Extends.coverage : covered v b := by
  intro p g hn
  have hp : p ∈ openOrbit v := by_contra fun hh => hn (h.2 p g hh)
  obtain ⟨T,κ,w,d,r,rfl⟩ := hp
  rw [h.1,prolong] at hn
  split at hn
  swap
  · exact (hn rfl).elim
  next hi =>
    obtain ⟨u,m,k,he⟩ := frame_exists (block v r * g)
    rw [he,hf,value] at hn
    split at hn
    swap
    · exact (hn (mul_zero _)).elim
    next hm =>
      let x := Base.read (fun i => (T i).toNat) (fun i => (κ i).toNat) m
      refine ⟨⟨x,w,d,r,u,k⟩,?_,?_⟩
      · have ht : (fun i => (x.T i : ℤ)) = T := funext fun i => Int.toNat_of_nonneg (hi.1 i)
        have hk : (fun i => (x.κ i : ℤ)) = κ := funext fun i => Int.toNat_of_nonneg (hi.2 i)
        change _ = turn v (coordinates v (fun i => x.T i) (fun i => x.κ i) w d) r
        rw [ht,hk]
      · change g = (block v r)⁻¹ * matrixTuple u x.diagonal k
        rw [show x.diagonal = m from hm,← he,inv_mul_cancel_left]

public lemma Extends.frame_value (e : Frame v) :
    b (e.point v) (e.matrices v) =
      (rootQ v : ℂ) ^ (-(∑ i, (e.x.κ i : ℤ))) *
        (charge v χ e.x.T e.u * f e.x e.w (e.y v) e.d) := by
  have hp (t : Orders) : (0 : Levels) ≤ (fun i => (t i : ℤ)) := fun i => Int.natCast_nonneg _
  have he : block v e.r * e.matrices v = matrixTuple e.u e.x.diagonal e.k :=
    mul_inv_cancel_left _ _
  rw [Frame.point,h.1,he,prolong]
  simp only [ite_eq_left (And.intro (hp e.x.T) (hp e.x.κ)),Int.toNat_natCast,hf.at_point]
  rfl

public lemma Extends.frame_norm (e : Frame v) :
    ‖b (e.point v) (e.matrices v)‖ =
      rootQ v ^ (-(∑ i, (e.x.κ i : ℤ))) * ‖f e.x e.w (e.y v) e.d‖ := by
  rw [h.frame_value hf,norm_mul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (root_positive v),norm_mul,charge,phase_norm,one_mul]

public lemma Extends.rapid {cutoff : ℕ → ℝ} (hs : supported v f) (hr : HC.rapid v cutoff f) :
    physicalRapid v (fun D => cutoff (5*D)) b := by
  intro D
  obtain ⟨C,hC,hb,hD⟩ := hr (5*D)
  refine ⟨C,hC,hb,?_⟩
  intro e
  rw [h.frame_norm hf]
  by_cases hn : f e.x e.w (e.y v) e.d = 0
  · rw [hn,norm_zero,mul_zero,zero_mul]
    exact mul_nonneg hC.le (Real.sqrt_nonneg _)
  obtain ⟨hx,hd,hy⟩ := hs _ _ _ _ hn
  refine le_trans ?_ (hD e.x e.w (e.y v) e.d)
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_nonneg v _ _ _ _)
    (height_le hx e.w hy hd) D)
    (mul_nonneg (zpow_pos (root_positive v) _).le (norm_nonneg _))

end Geometry

end

/-!
## Permutation symmetry on the full orbit

All three row directions, all eight tensor entries and the three
matrix arguments participate in the same permutation.
-/

section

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

public lemma Extends.symmetry (hu : A = unitWeights) : symmetric v b := by
  subst A
  intro t p g
  have ha : unitWeights.standard ∘ t = unitWeights.standard := rfl
  have hb : unitWeights.rankin ∘ t = unitWeights.rankin := rfl
  by_cases hn : b p g = 0
  · rw [hn]
    by_contra ht
    obtain ⟨e,he,hg⟩ := h.coverage hf _ _ ht
    have hh := at_frame t.symm h hf rfl rfl e
    rw [← he,← hg,exchange_cancel,show (g ∘ t) ∘ t.symm = g by ext i; simp,hn] at hh
    exact ht hh.symm
  obtain ⟨e,rfl,rfl⟩ := h.coverage hf _ _ hn
  exact at_frame t h hf ha hb e

end Geometry

end

end TruthMines.Results.TripleProductBasic
