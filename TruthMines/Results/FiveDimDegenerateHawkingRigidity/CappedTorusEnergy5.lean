/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.RecordMinimizerSaturatedCarleman3
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CappedBundleArithmetic5

@[expose] public noncomputable section

open Filter Finset Function Set
open scoped Topology Real

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- The cap estimate with the zero sector retained explicitly. This is
applied to genuine tensor pullback components on each torus orbit; it
does not impose a false zero-mean hypothesis on the modified curvature. -/
theorem capped_torus_energy_with_zero_mode
    {Ω₁ Ω₂ ε c τ ρ : ℝ}
    (hcap : ∀ m₁ m₂ : ℤ,(m₁≠0 ∨ m₂≠0) →
      τ^2≤ε*((((m₁:ℝ)*Ω₁+(m₂:ℝ)*Ω₂)/ρ)^2+c*((m₁:ℝ)^2+(m₂:ℝ)^2)))
    {v v₁ v₂ : ℝ→ℝ→ℝ}
    (hv : Continuous (Function.uncurry v)) (hv₁ : Continuous (Function.uncurry v₁))
    (hv₂ : Continuous (Function.uncurry v₂))
    (hd₁ : ∀ x y,HasDerivAt (fun z=>v z y) (v₁ x y) x)
    (hd₂ : ∀ x y,HasDerivAt (fun z=>v x z) (v₂ x y) y)
    (hp₁ : ∀ y,v (2*Real.pi) y=v 0 y) (hp₂ : ∀ x,v x (2*Real.pi)=v x 0) :
    τ^2*cylL2Sq v ≤ ε*((1/ρ^2)*cylL2Sq (fun x y=>Ω₁*v₁ x y+Ω₂*v₂ x y)+
        c*(cylL2Sq v₁+cylL2Sq v₂))+τ^2*‖torus2FourierCoeff v 0 0‖^2 := by
  let vω := fun x y=>Ω₁*v₁ x y+Ω₂*v₂ x y
  have hvω : Continuous (Function.uncurry vω) := (continuous_const.mul hv₁).add (continuous_const.mul hv₂)
  let f := fun p : ℤ×ℤ=>‖torus2FourierCoeff v p.2 p.1‖^2
  let f₁ := fun p : ℤ×ℤ=>‖torus2FourierCoeff v₁ p.2 p.1‖^2
  let f₂ := fun p : ℤ×ℤ=>‖torus2FourierCoeff v₂ p.2 p.1‖^2
  let fω := fun p : ℤ×ℤ=>‖torus2FourierCoeff vω p.2 p.1‖^2
  let d := fun p : ℤ×ℤ=>if p=(0,0) then τ^2*f p else 0
  have hd : Summable d := summable_of_ne_finset_zero (s:={(0,0)}) fun p hp=>by
    unfold d; rw [ite_eq_right]; simpa using hp
  have hdts : ∑' p,d p=τ^2*f (0,0) := by
    unfold d
    have he : (fun p : ℤ×ℤ=>if p=(0,0) then τ^2*f p else 0)=
      (fun p : ℤ×ℤ=>if p=(0,0) then τ^2*f (0,0) else 0) := by
      funext p; split <;> rename_i hp <;> simp [hp]
    rw [he,tsum_ite_eq]
  have hmode (p : ℤ×ℤ) : τ^2*f p≤ε*((1/ρ^2)*fω p+c*(f₁ p+f₂ p))+d p := by
    let m₁ := p.2
    let m₂ := p.1
    have he₁ := torus2FourierCoeff_deriv1 hv hv₁ hd₁ hp₁ m₁ m₂
    have he₂ := torus2FourierCoeff_deriv2 hv₂ hd₂ hp₂ m₁ m₂
    have heω : torus2FourierCoeff vω m₁ m₂=
        (Complex.I * (((m₁:ℝ)*Ω₁+(m₂:ℝ)*Ω₂:ℝ):ℂ))*torus2FourierCoeff v m₁ m₂ := by
      dsimp [vω]
      rw [torus2FourierCoeff_linComb hv₁ hv₂ Ω₁ Ω₂ m₁ m₂,he₁,he₂]
      push_cast; ring
    have hn₁ : f₁ p=(m₁:ℝ)^2*f p := by
      change ‖torus2FourierCoeff v₁ m₁ m₂‖^2=(m₁:ℝ)^2*‖torus2FourierCoeff v m₁ m₂‖^2
      rw [he₁,norm_mul,norm_mul,Complex.norm_I,one_mul,show ‖(m₁:ℂ)‖=|(m₁:ℝ)| by simp,mul_pow,sq_abs]
    have hn₂ : f₂ p=(m₂:ℝ)^2*f p := by
      change ‖torus2FourierCoeff v₂ m₁ m₂‖^2=(m₂:ℝ)^2*‖torus2FourierCoeff v m₁ m₂‖^2
      rw [he₂,norm_mul,norm_mul,Complex.norm_I,one_mul,show ‖(m₂:ℂ)‖=|(m₂:ℝ)| by simp,mul_pow,sq_abs]
    have hnω : fω p=((m₁:ℝ)*Ω₁+(m₂:ℝ)*Ω₂)^2*f p := by
      change ‖torus2FourierCoeff vω m₁ m₂‖^2=((m₁:ℝ)*Ω₁+(m₂:ℝ)*Ω₂)^2*‖torus2FourierCoeff v m₁ m₂‖^2
      rw [heω,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [hn₁,hn₂,hnω]
    by_cases hp : p=(0,0)
    · subst p
      simp [d,m₁,m₂]
    · have hne : m₁≠0 ∨ m₂≠0 := by
        by_contra hn
        push Not at hn
        exact hp (Prod.ext hn.2 hn.1)
      have h := mul_le_mul_of_nonneg_right (hcap m₁ m₂ hne) (sq_nonneg ‖torus2FourierCoeff v m₁ m₂‖)
      change τ^2*f p≤(ε*((((m₁:ℝ)*Ω₁+(m₂:ℝ)*Ω₂)/ρ)^2+
        c*((m₁:ℝ)^2+(m₂:ℝ)^2)))*f p at h
      simp only [d,hp,ite_false,add_zero]
      calc
        _ ≤ _ := h
        _ = _ := by ring
  obtain ⟨hs,hsv⟩ := summable_prod_torus2FourierCoeff_sq hv
  obtain ⟨hs₁,hsv₁⟩ := summable_prod_torus2FourierCoeff_sq hv₁
  obtain ⟨hs₂,hsv₂⟩ := summable_prod_torus2FourierCoeff_sq hv₂
  obtain ⟨hsω,hsvω⟩ := summable_prod_torus2FourierCoeff_sq hvω
  change Summable f at hs
  change Summable f₁ at hs₁
  change Summable f₂ at hs₂
  change Summable fω at hsω
  have hangular := (hs₁.add hs₂).mul_left c
  have hangularω := (hsω.mul_left (1/ρ^2)).add hangular
  have htotal := (hangularω.mul_left ε).add hd
  have hts := (hs.mul_left (τ^2)).tsum_le_tsum hmode htotal
  rw [tsum_mul_left,(hangularω.mul_left ε).tsum_add hd,tsum_mul_left,
    (hsω.mul_left (1/ρ^2)).tsum_add hangular,tsum_mul_left,tsum_mul_left,
    hs₁.tsum_add hs₂,hdts] at hts
  change ∑' p,f p=cylL2Sq v at hsv
  change ∑' p,f₁ p=cylL2Sq v₁ at hsv₁
  change ∑' p,f₂ p=cylL2Sq v₂ at hsv₂
  change ∑' p,fω p=cylL2Sq vω at hsvω
  rw [hsv,hsv₁,hsv₂,hsvω] at hts
  exact hts

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
