module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Adjust

/-!
# A local inverse on the original mirror quotient

Evaluation on the inner disk after the normalization can be inverted
on an open neighborhood in both quotient coordinates. Its second
inverse coordinate separates the leaves and is transverse.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {a r : ℂ} {R D : ℂ × ℂ → ℂ} {j m : ℂ → ℂ}
  {E : ℂ × ℂ → ℂ × ℂ}

def inner (R : ℂ × ℂ → ℂ) (m : ℂ → ℂ) (E : ℂ × ℂ → ℂ × ℂ) :=
  unadjust R m ∘ E

structure Parameter (I F : ℂ × ℂ → ℂ × ℂ) : Prop where
  map : AnalyticAt ℂ I 0
  inv : AnalyticAt ℂ F 0
  origin : I 0 = 0
  left : ∀ᶠ p in 𝓝 0, F (I p) = p
  right : ∀ᶠ p in 𝓝 0, I (F p) = p
  vanishes : ∀ᶠ t in 𝓝 0, second F (t,0) = 0
  derivative : fderiv ℂ (second F) 0 (0,1) ≠ 0

theorem second_analytic {I F : ℂ × ℂ → ℂ × ℂ} (p : Parameter I F) :
    AnalyticAt ℂ (second F) 0 := analyticAt_snd.comp p.inv

theorem coordinate_parameter (e : OldChart R D) (n : Normalizer a R D j m)
    (v : Transverse E r) : ∃ F, Parameter (inner R m E) F := by
  obtain ⟨F,hF,hl,hr⟩ := inverse_parameter v
  obtain ⟨h₁,h₂,h₃⟩ := transverse_second hF
  have hv : E 0 = 0 := by
    have h := v.base.self_of_nhds; rw [mul_zero] at h; exact h
  have ha := adjust_analytic n
  have hu := unadjust_analytic e n
  have hz := adjust_zero n
  have ht : Tendsto E (𝓝 0) (𝓝 0) := by simpa only [hv] using v.holo.continuousAt.tendsto
  have hs : Tendsto (adjust j m) (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
  have hd : Tendsto j (𝓝 0) (𝓝 0) := by simpa only [n.j₀] using n.hj.continuousAt.tendsto
  have hh : AnalyticAt ℂ F (adjust j m 0) := by rw [hz];exact hF.holo
  refine ⟨F ∘ adjust j m,AnalyticAt.comp (g:=unadjust R m) (f:=E) (by rw [hv];exact hu)
    v.holo,hh.comp ha,?_,?_,?_,?_,?_⟩
  · rw [inner,Function.comp_apply,hv,unadjust_zero e]
  · filter_upwards [hl,ht.eventually (adjust_inv n).1] with p hlp hvp
    simp only [inner,Function.comp_apply,hvp,hlp]
  · filter_upwards [(adjust_inv n).2,hs.eventually hr] with p hap hrp
    simp only [inner,Function.comp_apply,hrp,hap]
  · filter_upwards [hd.eventually h₂] with t h
    simpa [adjust,second] using h
  · let l := fun z : ℂ => ((0:ℂ),z)
    have h₄ : HasDerivAt l ((0:ℂ),1) 0 :=
      (hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ))
    have hs₁ : HasDerivAt (adjust j m ∘ l) ((0:ℂ),1/m 0) 0 := by
      have hs₂ := (hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk
        ((hasDerivAt_id' (0:ℂ)).div_const (m 0))
      simpa [adjust,l,Function.comp_def,n.j₀] using hs₂
    have ha₁ := (analyticAt_snd.comp (hh.comp ha)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f:=l) 0 h₄
    have ha₂ : AnalyticAt ℂ (second F) ((adjust j m ∘ l) 0) := by
      change AnalyticAt ℂ _ (adjust j m 0); rw [hz]; exact h₁
    have ha₃ := ha₂.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=adjust j m ∘ l) 0 hs₁
    have hd' := ha₁.unique ha₃
    change fderiv ℂ (second (F ∘ adjust j m)) 0 (0,1) =
      fderiv ℂ (second F) (adjust j m 0) (0,1/m 0) at hd'
    rw [hd',hz,show ((0,1/m 0):ℂ × ℂ) = (m 0)⁻¹ • ((0,1):ℂ × ℂ) by simp [one_div],map_smul]
    exact smul_ne_zero (inv_ne_zero n.unit) h₃

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
