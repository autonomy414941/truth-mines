module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrAngularCovariance

/-!
# Coordinate invariance of the solved optical radius

The shear coefficient is the trace of the square of a logarithmic
metric derivative. In the stereographic overlap its two component
representations are related by a time-independent congruence.
The backward optical solution is then identified by the original
linear transport uniqueness, rather than independently patched.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

def angularTraceNumerator (m v : Fin 3→ℝ) :=
  m 2*v 0+m 0*v 2-2*m 1*v 1

def angularShearSq (m v : Fin 3→ℝ) :=
  ((m 2*v 0-m 1*v 1)/angularDet m)^2+
  2*((m 2*v 1-m 1*v 2)/angularDet m)*((-m 1*v 0+m 0*v 1)/angularDet m)+
  ((-m 1*v 1+m 0*v 2)/angularDet m)^2

lemma angularShearSq_trace (m v : Fin 3→ℝ) (hm : angularDet m≠0) :
    angularShearSq m v=(angularTraceNumerator m v/angularDet m)^2-
      2*angularDet v/angularDet m := by
  unfold angularShearSq angularTraceNumerator
  field_simp [hm]
  unfold angularDet
  ring

lemma angularTraceNumerator_pull (p : Pt2) (m v : Fin 3→ℝ) :
    angularTraceNumerator (pullAngular p m) (pullAngular p v)=
      transitionDet p*angularTraceNumerator m v := by
  simp [angularTraceNumerator,pullAngular,transitionDet]
  ring

lemma angularShearSq_pull (p : Pt2) {m v : Fin 3→ℝ}
    (hp : normSq2 p≠0) (hm : angularDet m≠0) :
    angularShearSq (pullAngular p m) (pullAngular p v)=angularShearSq m v := by
  have hD := (transitionDet_pos hp).ne'
  have h := angularDet_pull p m
  rw [angularShearSq_trace _ _ (h.trans_ne (mul_ne_zero hD hm)),
    angularShearSq_trace _ _ hm,angularTraceNumerator_pull,angularDet_pull,angularDet_pull]
  field_simp [hD,hm]

lemma shearSq_as_angular (l m n : Vec4→ℝ) (z : Vec4) :
    sphereMetricVShearSq4 l m n z=
      angularShearSq (![l z,m z,n z]) (![pderiv4 1 l z,pderiv4 1 m z,pderiv4 1 n z]) := rfl

lemma pullAngular_deriv (p : Pt2) {G : Fin 3→ℝ→ℝ} {v : Fin 3→ℝ} {t : ℝ}
    (h : ∀ i,HasDerivAt (G i) (v i) t) (i : Fin 3) :
    HasDerivAt (fun x=>pullAngular p (fun j=>G j x) i) (pullAngular p v i) t := by
  fin_cases i
  · exact (((h 0).const_mul ((stereoJac2D11 p)^2)).fun_add
      ((h 1).const_mul (2*stereoJac2D11 p*stereoJac2D12 p))).fun_add
      ((h 2).const_mul ((stereoJac2D12 p)^2))
  · exact (((h 0).const_mul (stereoJac2D11 p*stereoJac2D12 p)).fun_add
      ((h 1).const_mul (stereoJac2D12 p^2-stereoJac2D11 p^2))).fun_sub
      ((h 2).const_mul (stereoJac2D11 p*stereoJac2D12 p))
  · exact (((h 0).const_mul ((stereoJac2D12 p)^2)).fun_sub
      ((h 1).const_mul (2*stereoJac2D11 p*stereoJac2D12 p))).fun_add
      ((h 2).const_mul ((stereoJac2D11 p)^2))

lemma angle_shift_v (z : Vec4) (t : ℝ) : angle (z+t•basisVec4 1)=angle z := by
  simp [angle,PiLp.add_apply,PiLp.smul_apply,basisVec4_apply]

lemma stereo_shift_v (z : Vec4) (t : ℝ) :
    stereoTransition4 (z+t•basisVec4 1)=stereoTransition4 z+t•basisVec4 1 := by
  ext i
  fin_cases i <;> simp [stereoTransition4,PiLp.add_apply,PiLp.smul_apply,basisVec4_apply]

lemma turn_shift_v (z : Vec4) (t : ℝ) :
    halfTurnPolar4 (z+t•basisVec4 1)=halfTurnPolar4 z+t•basisVec4 1 := by
  ext i
  fin_cases i <;> simp [halfTurnPolar4,PiLp.add_apply,PiLp.smul_apply,basisVec4_apply]

private lemma coordinateLine_deriv {F : Vec4 → ℝ} {x : Vec4}
    (hF : DifferentiableAt ℝ F x) (d : Fin 4) :
    HasDerivAt (fun t : ℝ => F (x + t • basisVec4 d)) (pderiv4 d F x) 0 := by
  have hx0 : x + (0 : ℝ) • basisVec4 d = x := by simp
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • basisVec4 d) := by
    rw [hx0]; exact hF.hasFDerivAt
  have hlin : HasDerivAt (fun t : ℝ => x + t • basisVec4 d) (basisVec4 d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 d)).const_add x
  exact hF0.comp_hasDerivAt (0 : ℝ) hlin

/-- Differentiate the exact chart relation in the generator
direction; the angular change of coordinates is constant on that
line. -/
lemma angular_deriv_stereo {L M : Fin 3→Vec4→ℝ} {z : Vec4}
    (hL : ∀ i,DifferentiableAt ℝ (L i) z)
    (hM : ∀ i,DifferentiableAt ℝ (M i) (stereoTransition4 z))
    (he : ∀ᶠ w in 𝓝 z,pullAngular (angle w) (fun i=>M i (stereoTransition4 w))=fun i=>L i w) :
    pullAngular (angle z) (fun i=>pderiv4 1 (M i) (stereoTransition4 z))=
      fun i=>pderiv4 1 (L i) z := by
  have hline : ContinuousAt (fun t : ℝ=>z+t•basisVec4 1) 0 := by fun_prop
  have hline' : Tendsto (fun t : ℝ=>z+t•basisVec4 1) (𝓝 0) (𝓝 z) := by
    simpa using hline.tendsto
  funext i
  have he' := hline'.eventually he
  have hg := pullAngular_deriv (angle z)
    (G:=fun i t=>M i (stereoTransition4 z+t•basisVec4 1))
    (fun j=>coordinateLine_deriv (hM j) 1) i
  apply (hg.congr_of_eventuallyEq ?_).unique (coordinateLine_deriv (hL i) 1)
  filter_upwards [he'] with t ht
  rw [angle_shift_v,stereo_shift_v] at ht
  exact (congrFun ht i).symm

end TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

/-- The same radius is obtained on two chart descriptions of every
generator, when the actual transformed lapse and metric have equal
optical coefficients. -/
theorem RadiusSolution.coordinate_change {a b t : ℝ} {r : ℕ}
    (hr : 1≤r) {Ω₁ l₁ m₁ n₁ Ω₂ l₂ m₂ n₂ : Vec4→ℝ}
    {Y₁ Y₂ : Vec4→Fin 2→ℝ}
    (h₁ : RadiusSolution a b t r Ω₁ l₁ m₁ n₁ (fun _=>1) Y₁)
    (h₂ : RadiusSolution a b t r Ω₂ l₂ m₂ n₂ (fun _=>1) Y₂)
    {W : Set Vec4} (hop : IsOpen W) (hW : W⊆cylH4 a b)
    {T : Vec4→Vec4} (hT : ContDiffOn ℝ 1 T W) (hmap : MapsTo T W (cylH4 a b))
    (hproj : ∀ z∈W,projH4 z∈W) (hcomm : ∀ z∈W,T (projH4 z)=projH4 (T z))
    (h0 : ∀ z∈W,z 0=0→T z 0=0) (h1 : ∀ z∈W,T z 1=z 1)
    (hshift : ∀ z∈W,∀ u : ℝ,T (z+u•basisVec4 1)=T z+u•basisVec4 1)
    (hA : ContinuousOn (radiusMatrix Ω₁ l₁ m₁ n₁) W)
    (hc : ∀ z∈W,speedCoefficient Ω₁ z=speedCoefficient Ω₂ (T z) ∧
      shearCoefficient l₁ m₁ n₁ z=shearCoefficient l₂ m₂ n₂ (T z))
    {z : Vec4} (hz : z∈W) (hray : ∀ u∈Icc (0:ℝ) 1,rayToZ4 t u z∈W) :
    Y₁ z=Y₂ (T z) := by
  have hd₁ : ContDiffOn ℝ 1 Y₁ (cylH4 a b) := h₁.regular.of_le (by exact_mod_cast hr)
  have hd₂ : ContDiffOn ℝ 1 Y₂ (cylH4 a b) := h₂.regular.of_le (by exact_mod_cast hr)
  apply unique_linear_v_ode_on_ray_open (v₀:=t) (W:=W)
    (A:=radiusMatrix Ω₁ l₁ m₁ n₁) (F:=0) (y₁:=Y₁) (y₂:=fun w=>Y₂ (T w))
    hop hA (hd₁.mono hW) (hd₂.comp hT hmap)
    (fun w _=>h₁.projected w) (fun w hw=>by rw [hcomm w hw,h₂.projected])
  · intro w hw hw0 ht
    rw [h₁.terminal w (hW hw) ht,h₂.terminal (T w) (hmap hw) ((h1 w hw).trans ht)]
    funext i; simp [initialRadius]
  · intro w hw hw0 i
    fin_cases i
    · change pderiv4 1 (fun q=>Y₁ q 0) w = radiusMatrix Ω₁ l₁ m₁ n₁ w (Y₁ w) 0 + 0
      rw [h₁.first w (hW hw),radiusMatrix_fst]; simp
    · change pderiv4 1 (fun q=>Y₁ q 1) w = radiusMatrix Ω₁ l₁ m₁ n₁ w (Y₁ w) 1 + 0
      rw [h₁.second w (hW hw) hw0,radiusMatrix_snd]; simp
  · intro w hw hw0 i
    have hF (j : Fin 2) : DifferentiableAt ℝ (fun q=>Y₂ q j) (T w) :=
      ((contDiffOn_pi.mp hd₂ j).contDiffAt ((isOpen_cylH4 _ _).mem_nhds (hmap hw))).differentiableAt (by norm_num)
    have hT' := (hT.contDiffAt (hop.mem_nhds hw)).differentiableAt (by norm_num)
    have hv (j : Fin 2) : pderiv4 1 (fun q=>Y₂ (T q) j) w =
        pderiv4 1 (fun q=>Y₂ q j) (T w) :=
      pderiv4_comp_shift (hshift w hw) (hF j) hT'
    fin_cases i
    · change pderiv4 1 (fun q=>Y₂ (T q) 0) w = radiusMatrix Ω₁ l₁ m₁ n₁ w (Y₂ (T w)) 0 + 0
      rw [hv,h₂.first (T w) (hmap hw),radiusMatrix_fst]; simp
    · change pderiv4 1 (fun q=>Y₂ (T q) 1) w = radiusMatrix Ω₁ l₁ m₁ n₁ w (Y₂ (T w)) 1 + 0
      rw [hv,h₂.second (T w) (hmap hw) (h0 w hw hw0),radiusMatrix_snd,(hc w hw).1,(hc w hw).2]
      simp
  · exact hz
  · exact hray

end TruthMines.SubextremalKerrHorizonGluing.Optics
