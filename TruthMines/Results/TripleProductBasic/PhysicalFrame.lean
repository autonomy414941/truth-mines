/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PhysicalHeight
public import TruthMines.Results.TripleProductBasic.Extension
public import TruthMines.Results.TripleProductBasic.Lift
public import TruthMines.Results.TripleProductBasic.BallTransform

/-!
# Every supported point has a frame

The spherical estimate holds for all such frames, including the
compact parts, the arbitrary upper coordinates and the density.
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

end TruthMines.Results.TripleProductBasic
