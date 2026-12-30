module
public import TruthMines.Results.DistributedReadoutBarrier.RootEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! At distance d, sufficiently small YES energy forces NO energy of order 1/d². -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace FormNorm

variable {α : Type} [Fintype α] {U G H : Op α} {δ : ℝ}

public theorem crossed (hg : G.IsHermitian) (hh : H.IsHermitian) (hd : 0 < δ)
    (h : ∀ v, |energy H (U *ᵥ v) - energy G v| ≤ δ * vectorNormSq v) (v : α → ℂ) :
    vectorNormSq (Uᴴ *ᵥ (H *ᵥ (U *ᵥ v)) - G *ᵥ v) ≤ δ^2 * vectorNormSq v := by
  let A := Uᴴ * H * U - G
  have hA : A.IsHermitian := by
    simp [A, Matrix.IsHermitian,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,
      hh.eq, hg.eq,Matrix.mul_assoc]
  have he (x : α → ℂ) : energy A x = energy H (U *ᵥ x) - energy G x := by
    unfold A energy overlap
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have h' := norm_bound hA hd (fun x => (he x).symm ▸ h x) v
  unfold A at h'
  rwa [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at h'

public theorem pulled [DecidableEq α] (hu : U * Uᴴ = 1) (v : α → ℂ) :
    vectorNormSq (Uᴴ *ᵥ v) = vectorNormSq v := by
  rw [← norm_self, ← norm_self]
  unfold overlap
  rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,hu,Matrix.one_mulVec]

end FormNorm

public theorem root_distance_verified : Claim.root_distance := by
  intro α _ _ d r m H ends hd hs hy hn
  obtain ⟨U,hl,hr,h,_⟩ := distance_verified α d r m H ends hd hs
  have hp : 0 < decay d := by
    have hd' : 0 < d := by omega
    unfold decay
    positivity
  have hc (i : Fin m) := FormNorm.crossed (hy i).1 (hn i).1 hp (h i)
  refine ⟨U,hl,hr,hc,?_⟩
  intro p hw hm v hv
  let u i := Uᴴ *ᵥ (H r i *ᵥ (U *ᵥ v))
  let w i := H 0 i *ᵥ v
  have hs' := FormNorm.root_both hw hm hp (u := u) (v := w)
    (fun i => (hc i v).trans_eq (by rw [hv,mul_one]))
  have he (i : Fin m) : energy (H r i) (U *ᵥ v) = vectorNormSq (u i) := by
    rw [(energy_proj (hn i).1 (hn i).2 _).1]
    exact (FormNorm.pulled hr _).symm
  have he' (i : Fin m) : energy (H 0 i) v = vectorNormSq (w i) :=
    (energy_proj (hy i).1 (hy i).2 _).1
  unfold program
  simp only [energy_weighted, he, he']
  exact hs'

end
end TruthMines.Results.DistributedReadoutBarrier
