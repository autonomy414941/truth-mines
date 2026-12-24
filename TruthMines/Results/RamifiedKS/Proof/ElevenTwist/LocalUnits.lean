module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Signs

/-!
# Simultaneous square-root choices near a finite old mark

The sign in the special coordinate must agree with the sign on
the common punctured chart. The same reversed root works at all
three marks.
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

variable {a b c : ℂ} {G U V W : ℂ → ℂ}

structure Factors (a b c : ℂ) (G U V W : ℂ → ℂ) : Prop where
  left : AnalyticAt ℂ U a
  left_ne : U a ≠ 0
  left_sq : ∀ᶠ t in 𝓝 a, U t^2 = (t-b)*(t-c)
  mid : AnalyticAt ℂ V 0
  mid_one : V 0 = 1
  right : AnalyticAt ℂ W 0
  right_one : W 0 = 1
  rule : ∀ᶠ h in 𝓝 0, V h^2 = (1-b*h^2)*(1-c*h^2) ∧ W h^2 = 1-a*h^2 ∧
    V h*W h = G h

theorem factors (hab : a ≠ b) (hac : a ≠ c) (hg : RootAtInfinity a b c G) :
    ∃ U V W, Factors a b c G U V W := by
  let T := fun t : ℂ => (t-b)*(t-c)
  let H := fun h : ℂ => 1-a*h^2
  have ht : T a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
  have hh : H 0 = 1 := by simp [H]
  have hT : AnalyticAt ℂ T a := by unfold T;fun_prop
  have hH : AnalyticAt ℂ H 0 := by unfold H;fun_prop
  obtain ⟨f,hf,hf₂⟩ := sqrt_germ ht
  obtain ⟨g,hg',hg₀,hg₂⟩ := root_one (n:=2) two_ne_zero
  let U := f ∘ T
  let W := g ∘ H
  let V := fun h => G h / W h
  have hw : AnalyticAt ℂ W 0 := hg'.comp_of_eq hH hh
  have hw₀ : W 0 = 1 := by simp [W,hh,hg₀]
  have hw₂ : ∀ᶠ h in 𝓝 0, W h ^ 2 = 1-a*h^2 :=
    hH.continuousAt.eventually (by rw [hh];exact hg₂)
  have hne : W 0 ≠ 0 := hw₀.symm ▸ one_ne_zero
  refine ⟨U,V,W,hf.comp hT,?_,hT.continuousAt.eventually hf₂,hg.analytic.div hw hne,
    by simp [V,hw₀,hg.unit],hw,hw₀,?_⟩
  · intro he
    change f (T a) = 0 at he
    exact ht (by rw [← hf₂.self_of_nhds,he];norm_num)
  filter_upwards [hw₂,hg.root,hw.continuousAt.eventually_ne hne] with h h₂ h₃ hn
  refine ⟨?_,h₂,div_mul_cancel₀ _ hn⟩
  rw [show V h = G h / W h from rfl,div_pow,div_eq_iff (pow_ne_zero _ hn),h₃,h₂]
  unfold rev
  ring

theorem root_rotates (hg : RootAtInfinity a b c G) : RootAtInfinity b c a G := by
  refine ⟨hg.analytic,hg.unit,hg.even,?_⟩
  filter_upwards [hg.root] with t ht
  rw [ht];unfold rev;ring

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
