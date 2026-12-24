module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Opening
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Connect

/-!
# The mirror equation in normalized coordinates
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

structure UnitsNear (f g : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  nonzero : f 0 ≠ 0
  multiplier : AnalyticAt ℂ g 0
  invertible : g 0 ≠ 0

theorem mirror_units {a : ℂ} (ha : a ≠ 0) {R S : ℂ × ℂ → ℂ}
    {j m : ℂ → ℂ} (e : OldChart R S) (n : Normalizer a R S j m) :
    ∃ f g, UnitsNear f g ∧ ∀ᶠ t in 𝓝 (0:ℂ), g t ≠ 0 ∧
      ∀ y : ℂ, y*m t + (a*central R t)^2 = g t * (t^2 + f t*y) := by
  have hc := central_analytic e.first
  have hd : analyticOrderAt (central R) 0 = ↑(1:ℕ) := by
    simpa using hc.analyticOrderAt_eq_one_of_zero_deriv_ne_zero e.center e.along
  obtain ⟨u,hu,hu₀,he⟩ := hc.analyticOrderAt_eq_natCast.mp hd
  let g := fun t => (a*u t)^2
  have hg : AnalyticAt ℂ g 0 := (analyticAt_const.mul hu).pow 2
  have hg₀ : g 0 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hu₀)
  refine ⟨m/g,g,⟨n.hm.div hg hg₀,div_ne_zero n.unit hg₀,hg,hg₀⟩,?_⟩
  filter_upwards [he,hg.continuousAt.eventually_ne hg₀] with t ht hn
  refine ⟨hn,fun y => ?_⟩
  rw [ht,smul_eq_mul,sub_zero,pow_one,Pi.div_apply,mul_add,← mul_assoc (g t),mul_div_cancel₀ _ hn]
  unfold g
  ring

def ScalarLift (f : ℂ → ℂ) (r : ℂ) (H : A → A) : Prop :=
  AnalyticAt ℂ H (r • Z) ∧
    ∀ᶠ x in 𝓝 (r • Z), ∀ z : D, (H x).val z = f (x.val z)

theorem scalar_lift {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    ∃ H, ∀ᶠ r in 𝓝 0, ScalarLift f r H := by
  have ht : AnalyticAt ℂ (fun x : ℂ × ℂ => f x.1) 0 :=
    h.comp (f:=Prod.fst) (x:=0) analyticAt_fst
  obtain ⟨F,hF,hx⟩ := apply_lift A ht
  have hf : AnalyticAt ℂ (fun x : A => F (x,0)) 0 :=
    hF.comp (f:=fun x => (x,0)) (x:=0) (analyticAt_id.prod analyticAt_const)
  have hv : ∀ᶠ x : A in 𝓝 0, ∀ z : D, (F (x,0)).val z = f (x.val z) := by
    have hu : Tendsto (fun x : A => (x,(0:A))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact hu.eventually hx
  have hs : Tendsto (fun r : ℂ => r • Z) (𝓝 0) (𝓝 0) := by
    simpa using! (continuousAt_id (x:=(0:ℂ))).tendsto.smul (tendsto_const_nhds (x:=Z))
  exact ⟨_,hs.eventually (hf.eventually_analyticAt.and (eventually_eventually_nhds.mpr hv))⟩

theorem constant_lift {f : ℂ → ℂ} {r : ℂ} {H : A → A} (h : ScalarLift f r H) :
    constant (H (r • Z)) = f 0 := by
  rw [← at_zero]
  unfold extend
  rw [h.2.self_of_nhds]
  change f (r*(clip 0).val) = _
  rw [clip_val (mem_closedBall_self zero_le_one),mul_zero]

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
