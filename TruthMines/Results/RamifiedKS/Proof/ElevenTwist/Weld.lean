module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Overlap
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Ordinary
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Mark

/-!
# The transition in both period lattices

The actual signed coordinate is determined on the whole overlap.
Both signs are regular on this overlap and they lie in the two
simultaneous period domains.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Cover

variable {u : ℝ} {a b d ρ : ℂ} {H G f : ℂ → ℂ} {X Y : ℂ → A}
  {I F : ℂ × ℂ → ℂ × ℂ}

def Weld (u : ℝ) (a b d ρ : ℂ) (H G f : ℂ → ℂ)
    (X Y : ℂ → A) (I : ℂ × ℂ → ℂ × ℂ) (s : ℂ) : Prop :=
  ∀ k : Band,
    let w := splice ρ X Y s k
    let l := first a b d H G f w
    let r := first a b d (-H) G f w
    let z := (q k,s)
    reciprocal ρ X z = w.1⁻¹ ∧ w.1 ≠ 0 ∧ disturbance Y z / w.1 = w.2 ∧
    Sound a b d H G f w ∧ GoodPeriod u (radial u l r, signAxis u l r) ∧
    I (p k,s) = sheet u (radial u l r) (signAxis u l r) ∧ signAxis u l r ≠ 0

theorem ring_away (k : Band) : 1/4 ≤ ‖p k‖ := by
  have hq : ‖q k‖ ≤ 1 := mem_closedBall_zero_iff.mp (right k).property
  have h := mul_le_of_le_one_right (norm_nonneg (p k)) hq
  rw [← norm_mul,relation] at h
  norm_num at h ⊢
  exact h

theorem sheet_agrees (u : ℝ) (l r : ℂ × ℂ → ℂ) (w : ℂ × ℂ) :
    squareMap (c (u:ℂ)) (sumCoord (α u) (β u) l r) (diffCoord (β u) l r) w =
      sheet u (radial u (l w) (r w)) (signAxis u (l w) (r w)) := by
  change (_,signAxis u (l w) (r w)^2 - (c (u:ℂ)*radial u (l w) (r w))^2) = _
  unfold sheet folded mirrorSlope
  refine Prod.ext rfl ?_
  dsimp only
  ring

theorem weld (hu : u^2 = u+1) (hp : 1 < u)
    (ha : Agrees (c (u:ℂ)) ρ
      (sumCoord (α u) (β u) (first a b d H G f) (first a b d (-H) G f))
      (diffCoord (β u) (first a b d H G f) (first a b d (-H) G f)) X Y I)
    (hs : ∀ᶠ s in 𝓝 0, ∀ k, Sound a b d H G f (splice ρ X Y s k))
    (hc : CentralDisk (mirrorSlope u) I)
    (he : ∀ᶠ s in 𝓝 0, Exterior ρ X Y s) :
    ∀ᶠ s in 𝓝 0, Weld u a b d ρ H G f X Y I s := by
  filter_upwards [ha,hs,away_from_edge hc,he] with s h1 h2 h3 h4 k
  let w := splice ρ X Y s k
  let l := first a b d H G f w
  let r := first a b d (-H) G f w
  obtain ⟨h₁,h₂⟩ := band_coordinate ρ s X Y k
  have hn : numerator ρ X (q k,s) ≠ 0 := (h4.1 _ (right k).property).1
  change numerator ρ X (q k,s) = q k * w.1 at h₁
  rw [h₁] at hn
  obtain ⟨hq,hw⟩ := mul_ne_zero_iff.mp hn
  have hi : I (p k,s) = sheet u (radial u l r) (signAxis u l r) :=
    (h1 k).trans (sheet_agrees u _ _ _)
  have h' := h2 k
  obtain ⟨_,_,_,_,_,_,hl,hr⟩ := h'
  refine ⟨?_,hw,?_,h2 k,in_disk hu hp hl hr,hi,?_⟩
  · change q k / numerator ρ X (q k,s) = w.1⁻¹
    rw [h₁]
    field_simp
  · change disturbance Y ((right k).val,s) / w.1 = _
    rw [h₂]
    rfl
  · intro hz
    have ht : discrim u I s (p k) = 0 := by
      rw [discrim,hi,hz];simp [branchValue,sheet,folded]
    exact (not_lt_of_ge (ring_away k))
      (mem_ball_zero_iff.mp (h3 _ (left k).property ht))

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
