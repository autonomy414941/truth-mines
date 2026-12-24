module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Three

/-!
# Local signs at an ordinary base point and at infinity

The same branch of the reversed cubic is used at the two ends of
the chart and is even in the uniformizing coordinate.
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

theorem root_one {n : ℕ} (hn : n ≠ 0) : ∃ w : ℂ → ℂ,
    AnalyticAt ℂ w 1 ∧ w 1 = 1 ∧ ∀ᶠ z in 𝓝 1, w z ^ n = z := by
  let f := fun z : ℂ => z^n
  have hf : AnalyticAt ℂ f 1 := by unfold f; fun_prop
  have h₀ : f 1 = 1 := one_pow n
  have he : HasDerivAt f (n:ℂ) 1 := by simpa [f] using! (hasDerivAt_id' (1:ℂ)).pow n
  have hd : deriv f 1 ≠ 0 := by rw [he.deriv];exact_mod_cast hn
  let w := hf.hasStrictDerivAt.localInverse _ _ _ hd
  have hw : AnalyticAt ℂ w (f 1) := hf.analyticAt_localInverse hd
  have hr : ∀ᶠ z in 𝓝 (f 1), w z^n = z := hf.hasStrictDerivAt.eventually_right_inverse hd
  have hl : ∀ᶠ z in 𝓝 1, w (f z) = z := hf.hasStrictDerivAt.eventually_left_inverse hd
  rw [h₀] at hw hr
  exact ⟨w,hw,by simpa only [h₀] using hl.self_of_nhds,hr⟩

structure RootAtZero (a b c : ℂ) (Y : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ Y 0
  ne : Y 0 ≠ 0
  root : ∀ᶠ t in 𝓝 0, Y t^2 = cub a b c t

structure RootAtInfinity (a b c : ℂ) (G : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ G 0
  unit : G 0 = 1
  even : ∀ t, G (-t) = G t
  root : ∀ᶠ t in 𝓝 0, G t^2 = rev a b c t

theorem reversed_root (a b c : ℂ) : ∃ G, RootAtInfinity a b c G := by
  obtain ⟨w,hw,hw₀,he⟩ := root_one (n:=2) two_ne_zero
  have h : rev a b c 0 = 1 := by simp [rev]
  have ha : AnalyticAt ℂ (rev a b c) 0 := by unfold rev; fun_prop
  rw [← h] at hw he
  refine ⟨w ∘ rev a b c,hw.comp ha,by simp only [Function.comp_apply,h,hw₀],?_,
    ha.continuousAt.eventually he⟩
  intro t
  simp [rev]

theorem central_root {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ Y, RootAtZero a b c Y := by
  have h : cub a b c 0 ≠ 0 := by simp [cub,ha,hb,hc]
  obtain ⟨g,hg,he⟩ := sqrt_germ h
  have ht : AnalyticAt ℂ (cub a b c) 0 := by unfold cub; fun_prop
  refine ⟨g ∘ cub a b c,hg.comp ht,?_,ht.continuousAt.eventually he⟩
  intro h₀
  change g (cub a b c 0) = 0 at h₀
  exact h (by rw [← he.self_of_nhds,h₀]; norm_num)

def move (a b c : ℂ) (Y G : ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  value a b c p.1 (Y p.1) p.2 (G p.2)

@[simp] theorem move_central (a b c : ℂ) (Y G : ℂ → ℂ) (t : ℂ) :
    move a b c Y G (t,0) = t := by simp [move]

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
