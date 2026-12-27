module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JunctionCovariance

/-! Coordinate invariance of the integrated expanding vacuum lapse. -/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Correction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem algebraicLapse_ray_congr {a t : ℝ} {C D : Data X} {φ ψ L M N l m n : Field X}
    {x : X} {p q : Pt2}
    (hc : C x p=D x q)
    (hv : pderiv4 1 (φ x) (mkVec4 0 t p.1 p.2)=pderiv4 1 (ψ x) (mkVec4 0 t q.1 q.2))
    (hi : ∀ u∈uIcc a t,
      raychaudhuriShearIntegrand4 (φ x) (L x) (M x) (N x) (mkVec4 0 u p.1 p.2)=
      raychaudhuriShearIntegrand4 (ψ x) (l x) (m x) (n x) (mkVec4 0 u q.1 q.2)) :
    algebraicLapse (fun _=>a) C φ L M N x (mkVec4 0 t p.1 p.2)=
      algebraicLapse (fun _=>a) D ψ l m n x (mkVec4 0 t q.1 q.2) := by
  unfold algebraicLapse raychaudhuriAlgebraicOmega0
  simp only [projH4_eq_self (mkVec4_zero _ _ _ _),initSlice4_eq_mkVec4,mkVec4_one,
    mkVec4_two,mkVec4_three,angle,hc,hv,Prod.mk.eta]
  rw [intervalIntegral.integral_congr hi]

lemma stereo_metric_derivatives {lo hi : ℝ} {L M N l m n : Vec4 → ℝ}
    (hL : ContDiffOn ℝ 1 L (cylH4 lo hi)) (hM : ContDiffOn ℝ 1 M (cylH4 lo hi))
    (hN : ContDiffOn ℝ 1 N (cylH4 lo hi)) (hl : ContDiffOn ℝ 1 l (cylH4 lo hi))
    (hm : ContDiffOn ℝ 1 m (cylH4 lo hi)) (hn : ContDiffOn ℝ 1 n (cylH4 lo hi))
    (he : ∀ z∈annulusCylH4 lo hi (1/4),![L z,M z,N z]=pullAngular (angle z)
      ![l (stereoTransition4 z),m (stereoTransition4 z),n (stereoTransition4 z)])
    {z : Vec4} (hz : z∈annulusCylH4 lo hi (1/4))
    (hd : 0<l (stereoTransition4 z)*n (stereoTransition4 z)-(m (stereoTransition4 z))^2) :
    sphereMetricVShearSq4 L M N z=sphereMetricVShearSq4 l m n (stereoTransition4 z) := by
  let A : Fin 3 → Vec4 → ℝ := ![L,M,N]
  let B : Fin 3 → Vec4 → ℝ := ![l,m,n]
  have hw := (stereoTransition4_mem_cylH4_of_annulus hz).1
  have hA (i : Fin 3) : DifferentiableAt ℝ (A i) z := by
    fin_cases i
    · exact (hL.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
    · exact (hM.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
    · exact (hN.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
  have hB (i : Fin 3) : DifferentiableAt ℝ (B i) (stereoTransition4 z) := by
    fin_cases i
    · exact (hl.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt one_ne_zero
    · exact (hm.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt one_ne_zero
    · exact (hn.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt one_ne_zero
  have hnear : ∀ᶠ w in 𝓝 z,w∈annulusCylH4 lo hi (1/4) := (isOpen_annulusCylH4 _ _ _).mem_nhds hz
  have hk : ∀ᶠ w in 𝓝 z,pullAngular (angle w) (fun i=>B i (stereoTransition4 w))=fun i=>A i w := by
    filter_upwards [hnear] with w hw
    have h1 : (fun i=>A i w)=![L w,M w,N w] := by funext i; fin_cases i <;> rfl
    have h2 : (fun i=>B i (stereoTransition4 w))=![l (stereoTransition4 w),m (stereoTransition4 w),n (stereoTransition4 w)] := by
      funext i; fin_cases i <;> rfl
    rw [h1,h2]
    exact (he w hw).symm
  have hD := angular_deriv_stereo hA hB hk
  have h1 : (fun i=>pderiv4 1 (A i) z)=![pderiv4 1 L z,pderiv4 1 M z,pderiv4 1 N z] := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun i=>pderiv4 1 (B i) (stereoTransition4 z))=
      ![pderiv4 1 l (stereoTransition4 z),pderiv4 1 m (stereoTransition4 z),pderiv4 1 n (stereoTransition4 z)] := by
    funext i; fin_cases i <;> rfl
  rw [h1,h2] at hD
  have hp : normSq2 (angle z)≠0 := by change (z 2)^2+(z 3)^2≠0; linarith [hz.2]
  rw [shearSq_as_angular,shearSq_as_angular,he z hz,←hD]
  exact angularShearSq_pull (angle z) hp (show angularDet _≠0 from hd.ne')

theorem raychaudhuri_integrand_stereo {lo hi : ℝ} {φ ψ L M N l m n : Vec4 → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (cylH4 lo hi)) (hψ : ContDiffOn ℝ 1 ψ (cylH4 lo hi))
    (hL : ContDiffOn ℝ 1 L (cylH4 lo hi)) (hM : ContDiffOn ℝ 1 M (cylH4 lo hi))
    (hN : ContDiffOn ℝ 1 N (cylH4 lo hi)) (hl : ContDiffOn ℝ 1 l (cylH4 lo hi))
    (hm : ContDiffOn ℝ 1 m (cylH4 lo hi)) (hn : ContDiffOn ℝ 1 n (cylH4 lo hi))
    (hφs : EqOn φ (fun z=>ψ (stereoTransition4 z)) (annulusCylH4 lo hi (1/4)))
    (hS : ∀ z∈annulusCylH4 lo hi (1/4),![L z,M z,N z]=pullAngular (angle z)
      ![l (stereoTransition4 z),m (stereoTransition4 z),n (stereoTransition4 z)])
    {z : Vec4} (hz : z∈annulusCylH4 lo hi (1/4))
    (hd : 0<l (stereoTransition4 z)*n (stereoTransition4 z)-(m (stereoTransition4 z))^2) :
    raychaudhuriShearIntegrand4 φ L M N z=
      raychaudhuriShearIntegrand4 ψ l m n (stereoTransition4 z) := by
  have hw := (stereoTransition4_mem_cylH4_of_annulus hz).1
  have hnear : ∀ᶠ w in 𝓝 z,w∈annulusCylH4 lo hi (1/4) := (isOpen_annulusCylH4 _ _ _).mem_nhds hz
  have hSpeed := stereo_time_deriv_scalar ((hφ.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero)
    ((hψ.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt one_ne_zero) (hnear.mono hφs)
  unfold raychaudhuriShearIntegrand4
  rw [stereo_metric_derivatives hL hM hN hl hm hn hS hz hd,hφs hz,hSpeed]

end TruthMines.SubextremalKerrHorizonGluing.Collar

