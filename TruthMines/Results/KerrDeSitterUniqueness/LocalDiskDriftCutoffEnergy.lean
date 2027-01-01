/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauderGreen
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension

/-! # Unweighted compactly supported testing of the drift-square inequality

The native Laplacian and true Euclidean gradients enter the
inequality. Testing with a compact smooth square and absorbing
the two cross terms gives an explicit energy estimate. The
coercive drift-square inequality itself remains a hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff RealInnerProductSpace ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem cutoff_gradient_sq {b : Plane→ℝ} {x : Plane}
    (hb : DifferentiableAt ℝ b x) :
    planarGradient (fun z=>b z^2) x=(2*b x) • planarGradient b x := by
  ext i
  exact partialDeriv_sq hb

private theorem cutoff_gradient_inner (b f : Plane→ℝ) (x : Plane) :
    (inner ℝ (planarGradient b x) (planarGradient f x)) =
      ∑ i:Fin 2,partialDeriv i b x*partialDeriv i f x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [planarGradient,dotProduct,mul_comm]

private theorem cutoff_gradient_eq {b f : Plane→ℝ} {x : Plane}
    (h : b=ᶠ[𝓝 x] f) : planarGradient b x=planarGradient f x := by
  unfold planarGradient partialDeriv
  rw [h.fderiv_eq]

private theorem cutoff_gradient_zero {φ : Plane→ℝ} {x : Plane}
    (hx : x∉tsupport φ) : planarGradient φ x=0 := by
  have e : φ=ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [cutoff_gradient_eq e]
  ext i
  simp [planarGradient,partialDeriv]

private theorem cutoff_integrable {g φ : Plane→ℝ}
    (hg : Continuous g) (hφ : HasCompactSupport φ)
    (h0 : ∀x∉tsupport φ,g x=0) : Integrable g := by
  apply hg.integrable_of_hasCompactSupport
  exact hφ.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx=>by
      by_contra hn
      exact hx (h0 x hn)) isClosed_closure)

private theorem cutoff_green_sq (b φ : Plane→ℝ) (hb : ContDiff ℝ ∞ b)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫x, φ x^2*Laplacian.laplacian (fun z=>b z^2) x)=
      -(∫x,4*φ x*b x*(inner ℝ (planarGradient φ x) (planarGradient b x))) := by
  let a := fun x=>b x^2
  let ψ := fun x=>φ x^2
  have ha : ContDiff ℝ 2 a := (hb.pow 2).of_le (by norm_num)
  have hψ : ContDiff ℝ 2 ψ := (hφ.pow 2).of_le (by norm_num)
  have hψc : HasCompactSupport ψ := by
    rw [show ψ=φ*φ by funext z; simp [ψ,pow_two,Pi.mul_apply]]
    exact hc.mul_right
  have hI (i:Fin 2) : Integrable (fun x=>partialDeriv i a x*partialDeriv i ψ x) :=
    ((partialDeriv_smooth (hb.pow 2) i).continuous.mul
      (partialDeriv_smooth (hφ.pow 2) i).continuous).integrable_of_hasCompactSupport
      (hψc.fderiv_apply ℝ (stdBasis i)).mul_left
  calc
    _ = ∫x,a x*Laplacian.laplacian ψ x := by
      rw [weakSchauder_integral_green_second ha hψ hψc]
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by simp [a,ψ,mul_comm]
    _ = -(∑ i:Fin 2,∫x,partialDeriv i a x*partialDeriv i ψ x) :=
      weakSchauder_integral_green_first (ha.of_le (by norm_num)) hψ hψc
    _ = _ := by
      rw [←integral_finsetSum _ (fun i _=>hI i)]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [cutoff_gradient_inner,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [a,ψ]
      rw [partialDeriv_sq (hb.differentiable (by simp) x),
        partialDeriv_sq (hφ.differentiable (by simp) x)]
      ring

private theorem cutoff_young {B c X Y Z : ℝ} (_hB : 0≤B) (hc : 0<c) :
    4*B*X*Z+2*B*Y*Z ≤ c/2*Z^2+(16*B^2/c)*(X^2+Y^2) := by
  have h₁ : c*(4*B*X*Z)≤c*(c/4*Z^2)+16*B^2*X^2 := by
    nlinarith [sq_nonneg (c*Z/2-4*B*X)]
  have h₂ : c*(2*B*Y*Z)≤c*(c/4*Z^2)+4*B^2*Y^2 := by
    nlinarith [sq_nonneg (c*Z/2-2*B*Y)]
  have h₃ : 4*B^2*Y^2≤16*B^2*Y^2 := by
    nlinarith only [mul_nonneg (sq_nonneg B) (sq_nonneg Y)]
  have H : (4*B*X*Z+2*B*Y*Z)*c≤(c/2*Z^2+(16*B^2/c)*(X^2+Y^2))*c := by
    rw [show (c/2*Z^2+(16*B^2/c)*(X^2+Y^2))*c =
          c*(c/2*Z^2)+16*B^2*(X^2+Y^2) by field_simp [hc.ne']]
    nlinarith only [h₁,h₂,h₃]
  exact le_of_mul_le_mul_right H hc

private theorem cutoff_drift_energy_global {B c : ℝ} (hB : 0≤B) (hc : 0<c)
    (b f T φ : Plane→ℝ) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (hφ : IsSmoothTestOn univ φ) (hT : IntegrableOn T (tsupport φ))
    (hdata : ∀z∈tsupport φ, |b z|≤B ∧ 0≤T z ∧
      c*(‖planarGradient b z‖^2+T z)≤Laplacian.laplacian (fun x=>b x^2) z+
        (inner ℝ (planarGradient f z) (planarGradient (fun x=>b x^2) z))) :
    (∫z,φ z^2*(‖planarGradient b z‖^2+T z))≤
      (32*B^2/c^2)*((∫z,‖planarGradient φ z‖^2)+
        ∫z,φ z^2*‖planarGradient f z‖^2) := by
  let E := fun z=>φ z^2*(‖planarGradient b z‖^2+T z)
  let X := fun z=>‖planarGradient φ z‖^2
  let Y := fun z=>φ z^2*‖planarGradient f z‖^2
  let L := fun z=>φ z^2*Laplacian.laplacian (fun x=>b x^2) z
  let D := fun z=>φ z^2*(inner ℝ (planarGradient f z) (planarGradient (fun x=>b x^2) z))
  let K := fun z=>4*φ z*b z*(inner ℝ (planarGradient φ z) (planarGradient b z))
  have hcφ := hφ.2.1
  have hs (z : Plane) (hz : z∉tsupport φ) : φ z=0 := image_eq_zero_of_notMem_tsupport hz
  have hψ : IsSmoothTestOn univ (fun z=>φ z^2) := by
    simpa [pow_two] using hφ.mul_right_of_contDiff hφ.1
  have hT' : Integrable (fun z=>φ z^2*T z) := by
    apply (integrableOn_iff_integrable_of_support_subset
      (s:=tsupport φ) (f:=fun z=>φ z^2*T z) ?_).mp
    · exact hT.mul_of_top_right ((hψ.memLp (⊤:ℝ≥0∞)).restrict (tsupport φ))
    · intro z hz
      by_contra hn
      exact hz (by simp [hs z hn])
  have hbG := (planarGradient_smooth hb).continuous
  have hfG := (planarGradient_smooth hf).continuous
  have hφG := (planarGradient_smooth hφ.1).continuous
  have hb2G := (planarGradient_smooth (hb.pow 2)).continuous
  have hEi : Integrable E := by
    have h0 : Integrable (fun z=>φ z^2*‖planarGradient b z‖^2) :=
      cutoff_integrable ((hφ.continuous.pow 2).mul (hbG.norm.pow 2)) hcφ
        (fun z hz=>by simp [hs z hz])
    refine (h0.add hT').congr ?_
    filter_upwards with z
    change φ z^2*‖planarGradient b z‖^2+φ z^2*T z=E z
    dsimp [E]; ring
  have hXi : Integrable X :=
    cutoff_integrable (hφG.norm.pow 2) hcφ (fun z hz=>by simp [X,cutoff_gradient_zero hz])
  have hYi : Integrable Y :=
    cutoff_integrable ((hφ.continuous.pow 2).mul (hfG.norm.pow 2)) hcφ
      (fun z hz=>by simp [Y,hs z hz])
  have hLi : Integrable L :=
    cutoff_integrable ((hφ.continuous.pow 2).mul (laplacian_continuous (hb.pow 2)))
      hcφ (fun z hz=>by simp [L,hs z hz])
  have hDi : Integrable D :=
    cutoff_integrable ((hφ.continuous.pow 2).mul (hfG.inner hb2G)) hcφ
      (fun z hz=>by simp [D,hs z hz])
  have hKi : Integrable K :=
    cutoff_integrable (((continuous_const.mul hφ.continuous).mul hb.continuous).mul
      (hφG.inner hbG)) hcφ (fun z hz=>by simp [K,hs z hz])
  have hE (z : Plane) : c*E z≤L z+D z := by
    by_cases hz : z∈tsupport φ
    · have H := mul_le_mul_of_nonneg_left (hdata z hz).2.2 (sq_nonneg (φ z))
      dsimp [E,L,D]
      nlinarith only [H]
    · simp [E,L,D,hs z hz]
  have hcross (z : Plane) : -K z+D z≤c/2*E z+(16*B^2/c)*(X z+Y z) := by
    by_cases hz : z∈tsupport φ
    · obtain ⟨hbound,hpos,_⟩ := hdata z hz
      let x := ‖planarGradient φ z‖
      let y := |φ z| *‖planarGradient f z‖
      let w := |φ z| *‖planarGradient b z‖
      have hK : -K z≤4*B*x*w := by
        calc
          -K z≤|K z| := neg_le_abs _
          _ = 4* |φ z| * |b z| * |(inner ℝ (planarGradient φ z) (planarGradient b z))| := by
            simp [K,abs_mul]
          _ ≤ 4* |φ z| *B*(‖planarGradient φ z‖*‖planarGradient b z‖) := by
            gcongr
            exact abs_real_inner_le_norm _ _
          _ = _ := by dsimp [x,w];ring
      have hD : D z≤2*B*y*w := by
        calc
          D z≤|D z| := le_abs_self _
          _ = (φ z)^2*(2* |b z|)* |(inner ℝ (planarGradient f z) (planarGradient b z))| := by
            simp [D,cutoff_gradient_sq (hb.differentiable (by simp) z),
              real_inner_smul_right,abs_mul,abs_pow,sq_abs,mul_assoc]
          _ ≤ (φ z)^2*(2*B)*(‖planarGradient f z‖*‖planarGradient b z‖) := by
            gcongr
            exact abs_real_inner_le_norm _ _
          _ = _ := by dsimp [y,w]; rw [←sq_abs (φ z)]; ring
      have hw : w^2≤E z := by
        dsimp [w,E]
        rw [mul_pow,sq_abs]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpos) (sq_nonneg _)
      have he : x^2+y^2=X z+Y z := by simp [x,y,X,Y,mul_pow,sq_abs]
      exact (add_le_add hK hD).trans ((cutoff_young hB hc (X:=x) (Y:=y) (Z:=w)).trans
        (by rw [he]; gcongr))
    · simp [K,D,E,X,Y,hs z hz,cutoff_gradient_zero hz]
  have H1 := integral_mono (hEi.const_mul c) (hLi.add hDi) hE
  have H2 := integral_mono (hKi.neg.add hDi)
    ((hEi.const_mul (c/2)).add ((hXi.add hYi).const_mul (16*B^2/c))) hcross
  have hGreen : (∫z,L z)=-(∫z,K z) := cutoff_green_sq b φ hb hφ.1 hcφ
  change (∫z,c*E z)≤(∫z,L z+D z) at H1
  change (∫z,-K z+D z)≤(∫z,c/2*E z+(16*B^2/c)*(X z+Y z)) at H2
  rw [integral_const_mul, integral_add hLi hDi,hGreen] at H1
  have hKn : Integrable (fun z=>-K z) :=
    hKi.neg.congr (Eventually.of_forall fun _=>rfl)
  have hXY : Integrable (fun z=>X z+Y z) :=
    (hXi.add hYi).congr (Eventually.of_forall fun _=>rfl)
  rw [integral_add hKn hDi,integral_neg,
    integral_add (hEi.const_mul (c/2)) (hXY.const_mul (16*B^2/c)),
    integral_const_mul,integral_const_mul,integral_add hXi hYi] at H2
  have H : (c/2)*(∫z,E z)≤(16*B^2/c)*((∫z,X z)+∫z,Y z) := by linarith
  have hdiv : (∫z,E z)≤((16*B^2/c)*((∫z,X z)+∫z,Y z))/(c/2) :=
    (le_div_iff₀ (show 0<c/2 by positivity)).mpr (by rw [mul_comm]; exact H)
  change (∫z,E z)≤(32*B^2/c^2)*((∫z,X z)+∫z,Y z)
  calc
    _ ≤ _ := hdiv
    _ = _ := by field_simp [hc.ne']; ring

/-- Native local unweighted cutoff estimate for a coercive drift-square
inequality. No global smoothness or equation is imposed outside the
open set containing the compact support of the test. -/
theorem drift_twist_cutoff_energy {U : Set Plane} (hU : IsOpen U)
    {B c : ℝ} (hB : 0≤B) (hc : 0<c) (b f T φ : Plane→ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hf : ContDiffOn ℝ ∞ f U)
    (hφ : IsSmoothTestOn U φ) (hT : IntegrableOn T (tsupport φ))
    (hdata : ∀z∈U, |b z|≤B ∧ 0≤T z ∧
      c*(‖planarGradient b z‖^2+T z)≤Laplacian.laplacian (fun x=>b x^2) z+
        (inner ℝ (planarGradient f z) (planarGradient (fun x=>b x^2) z))) :
    (∫z,φ z^2*(‖planarGradient b z‖^2+T z))≤
      (32*B^2/c^2)*((∫z,‖planarGradient φ z‖^2)+
        ∫z,φ z^2*‖planarGradient f z‖^2) := by
  obtain ⟨b',hb',_,eb⟩ := exists_compact_smooth_extension hφ.2.1 hU hφ.2.2
    (fun z hz=>hb.contDiffAt (hU.mem_nhds hz))
  obtain ⟨f',hf',_,ef⟩ := exists_compact_smooth_extension hφ.2.1 hU hφ.2.2
    (fun z hz=>hf.contDiffAt (hU.mem_nhds hz))
  have hdata' (z : Plane) (hz : z∈tsupport φ) := hdata z (hφ.2.2 hz)
  have H (z : Plane) (hz : z∈tsupport φ) :
      |b' z|≤B ∧ 0≤T z ∧
      c*(‖planarGradient b' z‖^2+T z)≤Laplacian.laplacian (fun x=>b' x^2) z+
        (inner ℝ (planarGradient f' z) (planarGradient (fun x=>b' x^2) z)) := by
    have e : (fun x=>b' x^2)=ᶠ[𝓝 z] (fun x=>b x^2) :=
      by filter_upwards [eb z hz] with x hx; rw [hx]
    rw [(eb z hz).eq_of_nhds, cutoff_gradient_eq (eb z hz),
      (InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds,
      cutoff_gradient_eq (ef z hz),cutoff_gradient_eq e]
    exact hdata' z hz
  have G := cutoff_drift_energy_global hB hc b' f' T φ hb' hf'
    (hφ.mono (subset_univ _)) hT H
  have Eb : (fun z=>φ z^2*(‖planarGradient b' z‖^2+T z))=
      (fun z=>φ z^2*(‖planarGradient b z‖^2+T z)) := by
    funext z
    by_cases hz : z∈tsupport φ
    · rw [cutoff_gradient_eq (eb z hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have Ef : (fun z=>φ z^2*‖planarGradient f' z‖^2)=
      (fun z=>φ z^2*‖planarGradient f z‖^2) := by
    funext z
    by_cases hz : z∈tsupport φ
    · rw [cutoff_gradient_eq (ef z hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simpa only [Eb,Ef] using G

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
