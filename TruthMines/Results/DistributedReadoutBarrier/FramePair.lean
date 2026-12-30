module
public import TruthMines.Results.DistributedReadoutBarrier.FrameSpan
public import TruthMines.Results.DistributedReadoutBarrier.FlagPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Relative rotations for the opposite two phases are adjoints. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Frame

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Frame α β} {E : PortTests β} {q : ℕ}


variable {f g : Op β} {F : Finset (Fin E.n)}

omit [Fintype α] [DecidableEq α] in
private theorem comm_star (hf : fᴴ * f = 1) (hc : f*g = g*f) : fᴴ*g = g*fᴴ := by
  calc
    _ = fᴴ * (g*f) * fᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc g,
      mul_eq_one_comm.mp hf,Matrix.mul_one]
    _ = g*fᴴ := by rw [← hc, ← Matrix.mul_assoc fᴴ,hf,Matrix.one_mul]

public theorem relative (h : M.valid) (hf : (M.hidden E q).solution ∅ f)
    (hg : (M.hidden E q).solution F g) (hc : f*g = g*f) :
    (M.reflection g * M.reflection f)ᴴ = M.reflection gᴴ * M.reflection fᴴ := by
  rw [Matrix.conjTranspose_mul,(M.refl_herm f).eq,(M.refl_herm g).eq]
  apply resolve (M := M)
  · rw [Matrix.mul_assoc, outside h, outside h,Matrix.mul_assoc,outside h,outside h]
  · intro b y
    cases b
    · have he := comm_star hf.1 hc
      rw [Matrix.mul_assoc,exchange h,← Matrix.mul_assoc, inverse_side h (paired hf),
        Matrix.mul_assoc _ _ g,he, Matrix.mul_assoc _ _ (M.B false y),exchange h,
        ← Matrix.mul_assoc (M.reflection gᴴ),
        inverse_side h (paired (Interlace.conjugate hg)),Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    · have he := (comm_star hg.1 hc.symm).symm
      rw [Matrix.mul_assoc,inverse_side h (paired hg),← Matrix.mul_assoc, exchange h,
        Matrix.mul_assoc _ _ gᴴ,he, Matrix.mul_assoc _ _ (M.B true y),
        inverse_side h (paired (Interlace.conjugate hf)),Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc (M.reflection gᴴ),exchange h,Matrix.mul_assoc]

public theorem exact_test (h : M.valid) (hg : (M.hidden E q).solution F g)
    {A : Op β} (ha : A.IsHermitian) (he : A ∈ E.seen F)
    {G H : Op α} (hG : G.IsHermitian) (gp : G * G = G)
    (hH : H.IsHermitian) (hp : H * H = H) {ρ : ℂ} {z : Fin M.symbols → ℂ}
    (hz : (∑ y, star (z y) * z y) = 1)
    (h1 : ∀ v, G *ᵥ v = 0 ↔ ∃ x, A *ᵥ x = 0 ∧ v = M.dress ρ z false *ᵥ x)
    (h2 : ∀ v, H *ᵥ v = 0 ↔ ∃ x, A *ᵥ x = 0 ∧ v = M.dress ρ z true *ᵥ x) (v : α → ℂ) :
    energy H (M.reflection g *ᵥ v) = energy G v := by
  have hb := paired hg
  have hU := M.refl_herm g
  have hs := refl_sq h hb
  obtain ⟨hk,hk'⟩ := preserves_parent hg ha he
  have hz' (x : β → ℂ) : vectorNormSq (g *ᵥ x - g *ᵥ x) ≤ (0:ℝ)^2 * vectorNormSq x := by
    simp [vectorNormSq]
  obtain ⟨hc,hc'⟩ := paired_kernels h hb hb (le_refl 0) (show Real.sqrt 2 * 0 ≤ 0 by simp)
    hz' (K := fun x => A *ᵥ x = 0) hk hk' hz (ρ := ρ) h1 h2
  have hi := SharpAngle.conjugate_bound hU hs hG gp hH hp (le_refl 0) hc v
  have hj := SharpAngle.conjugate_bound hU hs hH hp hG gp (le_refl 0) hc' (M.reflection g *ᵥ v)
  rw [SharpAngle.twice hs] at hj
  linarith

end Frame

end
end TruthMines.Results.DistributedReadoutBarrier
