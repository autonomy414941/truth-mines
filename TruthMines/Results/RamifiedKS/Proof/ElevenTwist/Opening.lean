module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Prepare

/-!
# Independent splitting parameters for two ordinary contacts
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

theorem mid_analytic : AnalyticAt ℂ mid 0 := by
  have ha : AnalyticAt ℂ (fun x : Remainders => x.2.1) 0 :=
    analyticAt_fst.comp (f:=Prod.snd) analyticAt_snd
  exact ha.neg.div analyticAt_const two_ne_zero

theorem opening_analytic : AnalyticAt ℂ opening 0 :=
  ((mid_analytic.mul mid_analytic).sub analyticAt_fst).congr
    (Eventually.of_forall fun x => by simp [opening,pow_two])

variable {F : Params → A} {x : Params → Remainders}

theorem Prepared.holo (e : Prepared F x) : AnalyticAt ℂ (opening ∘ x) 0 :=
  opening_analytic.comp_of_eq e.analytic e.origin

theorem Prepared.d_open (e : Prepared F x) (v : Params) :
    fderiv ℂ (opening ∘ x) 0 v = -constant (fderiv ℂ F 0 v) := by
  have h : AnalyticAt ℂ (mid ∘ x) 0 := mid_analytic.comp_of_eq e.analytic e.origin
  have hd := h.differentiableAt.hasFDerivAt
  have hh := (hd.mul hd).sub e.analytic.differentiableAt.hasFDerivAt.fst
  have he : opening ∘ x = (mid ∘ x) * (mid ∘ x) - fun b => (x b).1 :=
    funext fun b => by simp [opening,pow_two]
  rw [he,hh.fderiv,← e.constant_term v]
  simp [e.origin,mid_zero]

def LinearOpening (f : Params → ℂ) (c : ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧
  ∃ a : ℂ, a ≠ 0 ∧ ∀ v : Params, fderiv ℂ f 0 v = a * affine v c

theorem independent {f g : Params → ℂ} {c d : ℂ} (h : LinearOpening f c)
    (k : LinearOpening g d) (hne : c ≠ d) :
    ∃ J : Params → Params, AnalyticAt ℂ J 0 ∧ J 0 = 0 ∧
      (∀ᶠ b in 𝓝 0, J (f b,g b) = b) ∧ ∀ᶠ b in 𝓝 0, (f (J b),g (J b)) = b := by
  obtain ⟨hf,hf₀,a,ha,he⟩ := h
  obtain ⟨hg,hg₀,t,ht,hk⟩ := k
  have hu : AnalyticAt ℂ (fun b => (f b,g b)) 0 := hf.prod hg
  have hi : ∀ v, fderiv ℂ (fun b => (f b,g b)) 0 v = 0 → v = 0 := by
    intro v hv
    rw [(hf.differentiableAt.hasFDerivAt.prodMk hg.differentiableAt.hasFDerivAt).fderiv] at hv
    change (fderiv ℂ f 0 v,fderiv ℂ g 0 v) = 0 at hv
    rw [he,hk] at hv
    have h₁ : v.1+v.2*c = 0 := (mul_eq_zero.mp (congrArg Prod.fst hv)).resolve_left ha
    have h₂ : v.1+v.2*d = 0 := (mul_eq_zero.mp (congrArg Prod.snd hv)).resolve_left ht
    have hv₂ : v.2 = 0 :=
      (mul_eq_zero.mp (show v.2 * (c-d) = 0 by linear_combination h₁-h₂)).resolve_right
        (sub_ne_zero.mpr hne)
    exact Prod.ext (by simpa [hv₂] using h₁) hv₂
  obtain ⟨J,hj,hl,hr⟩ := plane_inverse hu hi
  have hj₀ := hl.self_of_nhds
  rw [hf₀,hg₀] at hj hj₀ hr
  exact ⟨J,hj,hj₀,hl,hr⟩

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
