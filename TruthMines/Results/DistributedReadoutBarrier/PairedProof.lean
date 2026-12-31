module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.FramePair
public import TruthMines.Results.DistributedReadoutBarrier.SymmetricEnergy
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Cancellation under the two global choices, using exact edge-specific rotations. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace SymmetricEnergy

variable {α : Type} [Fintype α] [DecidableEq α] {U V S T G H : Op α} {δ : ℝ}

public theorem cancel (hu : U.IsHermitian) (u2 : U*U = 1)
    (hs : S.IsHermitian) (s2 : S*S = 1) (hc : (S*U)ᴴ = T*V)
    (hd : ∀ x, vectorNormSq (U *ᵥ x - S *ᵥ x) ≤ δ^2 * vectorNormSq x)
    (hG : G.IsHermitian) (hp : G*G=G)
    (hx : ∀ v, energy H v = energy G (S *ᵥ v))
    (hy : ∀ v, energy H v = energy G (T *ᵥ v)) :
    twoPhases U V G H (δ^2) := by
  have hr : (S*U)ᴴ * (S*U) = 1 := by
    rw [Matrix.conjTranspose_mul, hu.eq,hs.eq,← Matrix.mul_assoc,Matrix.mul_assoc U S S,
      s2,mul_one,u2]
  have hd' (x : α → ℂ) :
      vectorNormSq ((S*U) *ᵥ x - x) ≤ δ^2 * vectorNormSq x := by
    have h := hd x
    rw [← SharpAngle.iso hs s2 (_-_),Matrix.mulVec_sub, SharpAngle.twice s2,
      Matrix.mulVec_mulVec] at h
    exact h
  intro x
  have h := control hr (projection_effect hG hp) hd' x
  rw [hc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← hx,← hy] at h
  exact h

end SymmetricEnergy

public theorem paired_change_verified : Claim.paired_change := by
  intro α β _ _ _ _ q M E hq h
  obtain ⟨f,hf,ht⟩ := Interlace.pair (M.erases h hq)
  have hf' := Interlace.conjugate hf
  have hu := M.refl_herm f
  have h2 := Frame.refl_sq h.1 (Frame.paired hf)
  refine ⟨M.reflection f,M.reflection fᴴ,hu,h2,M.refl_herm _,
    Frame.refl_sq h.1 (Frame.paired hf'),fun _ hg =>
      ⟨Frame.preserves_passive hf hg,Frame.preserves_passive hf' hg⟩,?_⟩
  intro G H hp
  obtain ⟨hG,gp,hH,hp,F,A,ρ,z,hF,hA,he,_,hz,h1,h2'⟩ := hp
  obtain ⟨g,hg,hfg,hd⟩ := ht F hF
  have hg' := Interlace.conjugate hg
  have hs := M.refl_herm g
  have hs2 := Frame.refl_sq h.1 (Frame.paired hg)
  have ht2 := Frame.refl_sq h.1 (Frame.paired hg')
  have hc := Frame.relative h.1 hf hg hfg
  have hb := Frame.reflection_distance h.1 (Frame.paired hf) (Frame.paired hg) hd
  have hx := Frame.exact_test h.1 hg hA he hG gp hH hp hz h1 h2'
  have hy := Frame.exact_test h.1 hg' hA he hG gp hH hp hz h1 h2'
  have hx' (v : α → ℂ) : energy H v = energy G (M.reflection g *ᵥ v) := by
    rw [← hx,SharpAngle.twice hs2]
  have hy' (v : α → ℂ) : energy H v = energy G (M.reflection gᴴ *ᵥ v) := by
    rw [← hy,SharpAngle.twice ht2]
  exact ⟨SymmetricEnergy.cancel hu h2 hs hs2 hc hb hG gp hx' hy',
    SymmetricEnergy.cancel hu h2 hs hs2 hc hb hH hp (fun x => (hx x).symm) (fun x => (hy x).symm)⟩

end
end TruthMines.Results.DistributedReadoutBarrier
