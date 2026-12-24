module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.JointValue

/-!
# The inverse parameter for a transverse family of discs

Both inverse identities are local equalities in the two surface
coordinates. The inverse parameter vanishes along the central disk.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def second (E : ℂ × ℂ → ℂ × ℂ) (z : ℂ × ℂ) : ℂ := (E z).2

structure Transverse (E : ℂ × ℂ → ℂ × ℂ) (r : ℂ) : Prop where
  holo : AnalyticAt ℂ E 0
  base : ∀ᶠ z : ℂ in 𝓝 0, E (z,0) = (r*z,0)
  along : r ≠ 0
  across : (fderiv ℂ E 0 (0,1)).2 ≠ 0

theorem along_axis {E : ℂ × ℂ → ℂ × ℂ} {r : ℂ} (h : Transverse E r) :
    fderiv ℂ E 0 (1,0) = (r,0) := by
  have he := (hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ))
  have ha : HasDerivAt (fun z => (r*z,(0:ℂ))) (r,0) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul r).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ))
  exact (h.holo.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => (z,(0:ℂ))) 0 he).unique
    (ha.congr_of_eventuallyEq h.base)

theorem nonsingular {E : ℂ × ℂ → ℂ × ℂ} {r : ℂ} (h : Transverse E r)
    (v : ℂ × ℂ) (hv : fderiv ℂ E 0 v = 0) : v = 0 := by
  obtain ⟨x,y⟩ := v
  rw [show (x,y) = x • ((1,0):ℂ × ℂ) + y • ((0,1):ℂ × ℂ) by simp,
    map_add,map_smul,map_smul,along_axis h] at hv
  have hy := congrArg Prod.snd hv
  simp [h.across] at hy
  subst y
  have hx := congrArg Prod.fst hv
  simp [h.along] at hx
  subst x
  rfl

theorem inverse_parameter {E : ℂ × ℂ → ℂ × ℂ} {r : ℂ} (h : Transverse E r) :
    ∃ F : ℂ × ℂ → ℂ × ℂ, Transverse F r⁻¹ ∧
      (∀ᶠ z in 𝓝 0, F (E z) = z) ∧ (∀ᶠ z in 𝓝 0, E (F z) = z) := by
  obtain ⟨F,hF,hl,hr⟩ := plane_inverse h.holo (nonsingular h)
  have h₀ : E 0 = 0 := by
    have hb := h.base.self_of_nhds
    rw [mul_zero] at hb
    exact hb
  rw [h₀] at hF hr
  have hf₀ : F 0 = 0 := by simpa only [h₀] using hl.self_of_nhds
  refine ⟨F,⟨hF,?_,inv_ne_zero h.along,?_⟩,hl,hr⟩
  · have ht : Tendsto (fun z : ℂ => r⁻¹*z) (𝓝 0) (𝓝 0) :=
      by simpa using! (continuousAt_const (y:=r⁻¹) |>.mul (continuousAt_id (x:=(0:ℂ)))).tendsto
    have hs : Tendsto (fun z : ℂ => (r⁻¹*z,(0:ℂ))) (𝓝 0) (𝓝 0) :=
      ht.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually h.base,hs.eventually hl] with z he hh
    rwa [he,mul_inv_cancel_left₀ h.along] at hh
  · have he : E ∘ F =ᶠ[𝓝 0] id := hr
    have hd : fderiv ℂ (E ∘ F) 0 = fderiv ℂ E 0 ∘L fderiv ℂ F 0 := by
      rw [fderiv_comp _ (hf₀.symm ▸ h.holo.differentiableAt) hF.differentiableAt,hf₀]
    rw [he.fderiv_eq,fderiv_id] at hd
    intro hc
    have hv := DFunLike.congr_fun hd (0,1)
    let x := (fderiv ℂ F 0 (0,1)).1
    have hs : fderiv ℂ F 0 (0,1) = x • ((1,0):ℂ × ℂ) := Prod.ext (by simp [x]) (by simpa using hc)
    change ((0,1):ℂ × ℂ) = fderiv ℂ E 0 (fderiv ℂ F 0 (0,1)) at hv
    rw [hs,map_smul,along_axis h] at hv
    simpa using congrArg Prod.snd hv

theorem transverse_second {F : ℂ × ℂ → ℂ × ℂ} {r : ℂ} (h : Transverse F r) :
    AnalyticAt ℂ (second F) 0 ∧ (∀ᶠ t in 𝓝 0, second F (t,0) = 0) ∧
      fderiv ℂ (second F) 0 (0,1) ≠ 0 := by
  refine ⟨analyticAt_snd.comp h.holo,h.base.mono fun t ht => congrArg Prod.snd ht,?_⟩
  erw [(hasFDerivAt_snd.comp 0 h.holo.differentiableAt.hasFDerivAt).fderiv]
  exact h.across

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
