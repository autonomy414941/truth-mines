module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Variation

/-!
# Open sets of point and tangent pairs on the resulting spheres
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

variable {P Q : Params → A} {a r : ℂ}

namespace Variation

variable (e : Variation P Q a r) (hr : r ≠ 0)
include e hr

theorem injective : Function.Injective (fderiv ℂ (tangentMap P Q) 0) := by
  have k : ∀ v, fderiv ℂ (tangentMap P Q) 0 v = 0 → v = 0 := by
    rintro ⟨x,v⟩ hv
    rw [show (x,v) = x • ((1,0):Frame) + (0,v) by simp,map_add,map_smul,e.in_disk hr] at hv
    have hs := congrArg Prod.snd hv
    rw [Prod.snd_add,Prod.smul_snd,e.in_parameters hr] at hs
    have h₂ : v.2 = 0 := by simpa using congrArg Prod.snd hs
    have h₁ : v.1 = 0 := by simpa [h₂] using congrArg Prod.fst hs
    have hv' : v = 0 := Prod.ext h₁ h₂
    subst v
    rw [show ((0,0):Frame) = 0 from rfl,map_zero,add_zero] at hv
    have hx := congrArg Prod.fst hv
    simp [hr] at hx
    subst x
    rfl
  intro x y h
  exact sub_eq_zero.mp (k (x-y) (by rw [map_sub,h,sub_self]))

theorem invert :
    ∃ J : Frame → Frame, AnalyticAt ℂ J 0 ∧ J 0 = 0 ∧
      (∀ᶠ p in 𝓝 0, J (tangentMap P Q p) = p) ∧ (∀ᶠ u in 𝓝 0, tangentMap P Q (J u) = u) := by
  have hi := e.injective hr
  have hs := (LinearMap.injective_iff_surjective
    (f:=(fderiv ℂ (tangentMap P Q) 0).toLinearMap)).mp hi
  obtain ⟨J,hj,hl,hj'⟩ := inverse_germ (e.analytic hr) ⟨hi,hs⟩
  have h₀ : tangentMap P Q 0 = 0 := by
    have hz := (central_tangent e.initP e.hQ e.initQ).self_of_nhds
    rw [mul_zero] at hz
    exact hz
  have hj₀ := hl.self_of_nhds
  rw [h₀] at hj hj₀ hj'
  exact ⟨J,hj,hj₀,hl,hj'⟩

theorem open_tangents :
    ∀ᶠ p : Frame in 𝓝 0, speed P p ≠ 0 ∧
      HasDerivAt (extend (P p.2).val) (speed P p) p.1 ∧
      HasDerivAt (extend (Q p.2).val) (speed Q p) p.1 ∧
      ∀ s ∈ 𝓝 p, tangentMap P Q '' s ∈ 𝓝 (tangentMap P Q p) := by
  obtain ⟨J,hj,_,hl,hj'⟩ := e.invert hr
  have h₀ : tangentMap P Q 0 = 0 := by
    have hz := (central_tangent e.initP e.hQ e.initQ).self_of_nhds
    rw [mul_zero] at hz
    exact hz
  have ht := (e.analytic hr).continuousAt.tendsto
  rw [h₀] at ht
  have hn : speed P 0 ≠ 0 := by rw [speed_initial e.hP e.initP];exact hr
  filter_upwards [speed_deriv e.hP,speed_deriv e.hQ,hl,
    ht.eventually hj.eventually_analyticAt,ht.eventually (eventually_eventually_nhds.mpr hj'),
    (analytic_speed e.hP).continuousAt.eventually_ne hn] with p hp hq he ha hx hne
  refine ⟨hne,hp,hq,fun s hs => ?_⟩
  rw [← he] at hs
  filter_upwards [ha.continuousAt.preimage_mem_nhds hs,hx] with z hz he'
  exact ⟨J z,hz,he'⟩

end Variation

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
