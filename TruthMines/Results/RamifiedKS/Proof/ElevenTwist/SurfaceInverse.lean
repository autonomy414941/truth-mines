module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TwoBranches
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Analytic inverse at a simple mirror point

The inverse is joint in the parameter and on the quotient surface,
so the signed coordinate after taking the cover is genuinely free.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter
open scoped Topology

theorem inverse_germ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    {f : E → F} {x : E} (h : AnalyticAt ℂ f x)
    (he : Function.Bijective (fderiv ℂ f x)) :
    ∃ g : F → E, AnalyticAt ℂ g (f x) ∧
      (∀ᶠ z in 𝓝 x, g (f z) = z) ∧ ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  let e : E ≃L[ℂ] F := ContinuousLinearEquiv.ofBijective (fderiv ℂ f x)
    (LinearMap.ker_eq_bot.mpr he.1) (LinearMap.range_eq_top.mpr he.2)
  have hd : HasStrictFDerivAt f (e : E →L[ℂ] F) x := h.hasStrictFDerivAt
  let m := hd.toOpenPartialHomeomorph _
  have hm : x ∈ m.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨m.symm,m.analyticAt_symm' (i:=e) hm h rfl,?_,?_⟩
  · filter_upwards [m.open_source.mem_nhds hm] with z hz using m.left_inv hz
  · have h' : f x ∈ m.target := m.map_source hm
    filter_upwards [m.open_target.mem_nhds h'] with z hz using m.right_inv hz

theorem plane_inverse {f : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ} (h : AnalyticAt ℂ f x)
    (he : ∀ z, fderiv ℂ f x z = 0 → z = 0) :
    ∃ g : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ g (f x) ∧
      (∀ᶠ z in 𝓝 x, g (f z) = z) ∧ ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  have hi := (injective_iff_map_eq_zero (fderiv ℂ f x)).mpr he
  exact inverse_germ h ⟨hi, (LinearMap.injective_iff_surjective (f:=(fderiv ℂ f x).toLinearMap)).mp hi⟩

theorem solve_first {f : ℂ × ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f (x,0))
    (hd : deriv (fun r => f (r,0)) x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = x ∧
      (∀ᶠ z in 𝓝 0, f (g z,z) = f (x,0)) ∧
      ∀ᶠ p in 𝓝 (x,(0:ℂ)), f p = f (x,0) → p.1 = g p.2 := by
  let m := fun p : ℂ × ℂ => (f p,p.2)
  have hm : AnalyticAt ℂ m (x,0) := hf.prod analyticAt_snd
  have he : fderiv ℂ f (x,0) (1,0) ≠ 0 := by
    have hh := (hasDerivAt_id' x).prodMk (hasDerivAt_const x (0:ℂ))
    exact ((hf.differentiableAt.hasFDerivAt.comp_hasDerivAt x hh).deriv ▸ hd)
  have hi : ∀ z, fderiv ℂ m (x,0) z = 0 → z = 0 := by
    rintro ⟨r,v⟩ h
    unfold m at h
    rw [(hf.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv] at h
    change (fderiv ℂ f (x,0) (r,v),v) = 0 at h
    have hv : v = 0 := congrArg Prod.snd h
    subst v
    have hr : fderiv ℂ f (x,0) (r,0) = 0 := congrArg Prod.fst h
    have hx : ((r,0) : ℂ × ℂ) = r • ((1,0):ℂ × ℂ) := by simp
    rw [hx,map_smul,smul_eq_zero] at hr
    rw [hr.resolve_right he]
    rfl
  obtain ⟨g,hg,hl,hr⟩ := plane_inverse hm hi
  let c := fun t : ℂ => (f (x,0),t)
  have hc : AnalyticAt ℂ c 0 := analyticAt_const.prod analyticAt_id
  change AnalyticAt ℂ g (c 0) at hg
  refine ⟨fun z => (g (c z)).1,analyticAt_fst.comp (hg.comp hc),
    congrArg Prod.fst hl.self_of_nhds,?_,?_⟩
  · filter_upwards [hc.continuousAt.eventually hr] with z hz
    have h₂ : (g (c z)).2 = z := congrArg Prod.snd hz
    change f ((g (c z)).1,z) = _
    conv_lhs => arg 1; arg 2; rw [← h₂]
    exact congrArg Prod.fst hz
  · filter_upwards [hl] with p hp h
    have eq : c p.2 = m p := by simp [c,m,h]
    rw [eq,hp]

end Tilt

end Bend

end

end TruthMines.ElevenTwist
