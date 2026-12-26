module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeFlux
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeFour

/-!
# Factoring a zero of order at least four at one pole
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


def weighted (s : ℝ) (n : ℕ) (f : Fn) : Fn := fun z => (s+z)^n • f z

lemma weighted_regular {f : Fn} (hf : Regular f) (s : ℝ) (n : ℕ) :
    Regular (weighted s n f) :=
  ((contDiffOn_const.add contDiffOn_id).pow n).smul hf

lemma weighted_step {f g : Fn} (hf : Regular f) (s : ℝ) (n : ℕ)
    (h : EqOn g (weighted s (n+1) f) segment) :
    EqOn (slope g) (weighted s n (euler s (n+1) f)) segment := by
  intro z hz
  have h₁ : HasDerivWithinAt (fun x : ℝ => s+x) 1 segment z :=
    ((hasDerivAt_id' z).const_add s).hasDerivWithinAt
  have h₂ := ((h₁.pow (n+1)).smul
    (hf.differentiableOn (by simp) z hz).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) z hz)
  change derivWithin g segment z = _
  rw [derivWithin_congr h (h hz)]
  erw [h₂]
  simp only [Pi.pow_apply, weighted, euler, slope, Nat.add_sub_cancel, mul_one, smul_add,
    ← mul_smul, pow_succ]
  rw [mul_comm ((n+1 : ℕ) : ℝ)]

theorem weighted_flat_fourth {f : Fn} (hf : Regular f) (s : ℝ) (n : ℕ)
    (hs : -s ∈ segment) :
    flat (weighted s (n+4) f) (-s) ∧
    EqOn (fourth (weighted s (n+4) f)) (weighted s n (four s s n (n+2) f)) segment := by
  have h₁ := weighted_step hf s (n+3) (g := weighted s (n+4) f) (fun _ _ => rfl)
  have hf₁ := euler_regular hf s (n+4)
  have h₂ := weighted_step hf₁ s (n+2) h₁
  have hf₂ := euler_regular hf₁ s (n+3)
  have h₃ := weighted_step hf₂ s (n+1) h₂
  have hf₃ := euler_regular hf₂ s (n+2)
  have h₄ := weighted_step hf₃ s n h₃
  refine ⟨?_, ?_⟩
  · unfold flat third second
    rw [h₃ hs, h₂ hs, h₁ hs]
    simp [weighted]
  · exact h₄

end TruthMines.SubextremalKerrHorizonGluing.Latitude
