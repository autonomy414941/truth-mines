/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanCompactOrbitFamily
public import Mathlib.Topology.Algebra.Group.Units

/-! # Smoothness of actual Archimedean column Fourier synthesis

Polynomial jet bounds and Schwartz decay yield smoothness of column synthesis.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {X A E : Type*} [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of multilinear families from evaluations on a finite-dimensional domain. -/
theorem continuous_multilinear_fin_apply {m : ℕ} (f : X→A [×m]→L[ℝ] E)
    (h : ∀ w,Continuous fun x=>f x w) : Continuous f := by
  induction m with
  | zero =>
    let C := continuousMultilinearCurryFin0 ℝ A E
    have hc : Continuous (fun x=>C (f x)) := h 0
    have he : (C.symm ∘ fun x=>C (f x))=f := funext fun x=>C.symm_apply_apply _
    rw [←he]
    exact C.symm.continuous.comp hc
  | succ m ih =>
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1)=>A) E
    have hc : Continuous (fun x=>C (f x)) := by
      apply continuous_clm_apply.mpr
      intro v
      apply ih
      intro w
      exact h (Fin.cons v w)
    have he : (C.symm ∘ fun x=>C (f x))=f := funext fun x=>C.symm_apply_apply _
    rw [←he]
    exact C.symm.continuous.comp hc

section PolynomialIntegrability
variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Polynomially weighted norms of Schwartz families are integrable. -/
theorem integrable_schwartz_weighted_norm (f : 𝓢(V,Y)) (m : ℕ) :
    Integrable (fun u=>(1+‖u‖)^m*‖f u‖) := by
  let M := fun u : V=>(2:ℝ)^m*(‖f u‖+‖u‖^m*‖f u‖)
  have hM : Integrable M :=
    (f.integrable.norm.add (f.integrable_pow_mul volume m)).const_mul _
  apply hM.mono'
  · exact ((continuous_const.add continuous_norm).pow m |>.mul f.continuous.norm).aestronglyMeasurable
  · exact Eventually.of_forall fun u=>by
      have h0 : 0≤(1+‖u‖)^m*‖f u‖ := by positivity
      rw [Real.norm_of_nonneg h0]
      change _ ≤ (2:ℝ)^m*(‖f u‖+‖u‖^m*‖f u‖)
      by_cases hu : ‖u‖≤1
      · calc
          _ ≤ (2:ℝ)^m*‖f u‖ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
      · have hu' : 1≤‖u‖ := le_of_lt (lt_of_not_ge hu)
        calc
          _ ≤ (2*‖u‖)^m*‖f u‖ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
          _ = (2:ℝ)^m*(‖u‖^m*‖f u‖) := by rw [mul_pow,mul_assoc]
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A strongly continuous column family of polynomially bounded operators
takes the Fourier transform of every Schwartz family to an integrable
vector family. -/
theorem integrable_rowFourierSynthesis_of_polynomial_bound
    (ρ : V→(E→L[ℂ]E)) (hρ : ∀ x,Continuous fun u=>ρ u x)
    (P : V→ℝ) (hP : Continuous P) (hnorm : ∀ u x,‖ρ u x‖≤P u*‖x‖)
    (q : ℕ) (C : ℝ) (hC : 0≤C) (hbound : ∀ u,P u≤C*(1+‖u‖)^q)
    (w : 𝓢(V,E)) :
    Integrable (fun u=>ρ u ((𝓕 w) u)) :=
  ((integrable_schwartz_weighted_norm (𝓕 w) q).const_mul C).mono'
    (continuous_bounded_evaluation ρ hρ P hP hnorm (𝓕 w).continuous).aestronglyMeasurable
    (.of_forall fun u=>(hnorm _ _).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbound u) (norm_nonneg _)))

end PolynomialIntegrability

section RowSynthesis
variable {R V B : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [FiniteDimensional ℝ R]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
variable (ρ : Rˣ→*(B→L[ℂ]B))
variable (hρ : ∀ x,Continuous fun a=>ρ a x)
variable (P : Rˣ→ℝ) (hP : Continuous P) (hP₀ : ∀ a,0≤P a)
variable (hPmul : ∀ a b,P (a*b)≤P a*P b)
variable (hnorm : ∀ a x,‖ρ a x‖≤P a*‖x‖)
variable (b : V→Rˣ) (hb : Continuous b)
local notation "Ω" => unitAlgebraDomain R

include hρ hP hP₀ hPmul hnorm hb in
set_option maxHeartbeats 1200000 in
/-- Column Fourier synthesis retains smoothness when units and inverses have linear growth. -/
theorem smoothUnitVector_rowFourierSynthesis_of_polynomial_bound
    (q : ℕ) (B₀ : ℝ) (hB₀ : 0≤B₀)
    (hPbound : ∀ u,P (b u)≤B₀*(1+‖u‖)^q)
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ u,‖(b u:R)‖≤C*(1+‖u‖))
    (hibound : ∀ u,‖(((b u)⁻¹:Rˣ):R)‖≤C*(1+‖u‖))
    (w : 𝓢(V,B)) (hw : SmoothCompactOrbitFamily ρ w) :
    SmoothUnitVector ρ (rowFourierSynthesis (fun u=>ρ (b u)) w) := by
  let v (u : V) := ρ (b u) ((𝓕 w) u)
  have hi : Integrable v :=
    integrable_rowFourierSynthesis_of_polynomial_bound (fun u=>ρ (b u))
      (fun x=>(hρ x).comp hb) (P ∘ b) (hP.comp hb) (fun u x=>hnorm _ _)
      q B₀ hB₀ hPbound w
  choose J hJ using fun m=>exists_schwartz_identityJet ρ w hw m
  have hjs (u : V) (m : ℕ) :
      iteratedFDeriv ℝ m (unitOrbit ρ ((𝓕 w) u)) 1=(𝓕 (J m)) u :=
    (smoothUnitVector_fourier_identityJet ρ w hw u).2 m (J m) (hJ m)
  have hv (u : V) : SmoothUnitVector ρ (v u) :=
    smoothUnitVector_translate ρ _ (smoothUnitVector_fourier_identityJet ρ w hw u).1 _
  let F (a : R) (u : V) := unitOrbit ρ (v u) a
  let D (a : R) (u : V) (m : ℕ) := iteratedFDeriv ℝ m (unitOrbit ρ (v u)) a
  have hDform (a : R) (ha : a∈Ω) (u : V) (m : ℕ) :
      D a u m=(unitActionEquiv ρ ((show IsUnit a from ha).unit*b u) : B→L[ℝ]B).compContinuousMultilinearMap
        (((𝓕 (J m)) u).compContinuousLinearMap fun _=>
          (unitSandwich ((show IsUnit a from ha).unit*b u)⁻¹ (b u) : R→L[ℝ]R)) := by
    change iteratedFDeriv ℝ m (unitOrbit ρ (ρ (b u) ((𝓕 w) u))) a=_
    let g := (show IsUnit a from ha).unit
    have he : (g:R)=a := (show IsUnit a from ha).unit_spec
    calc
      _ = iteratedFDeriv ℝ m (unitOrbit ρ (ρ (b u) ((𝓕 w) u))) (g:R) := congrArg _ he.symm
      _ = _ := by rw [iteratedFDeriv_unitOrbit_translate,hjs]
  have hc (a : R) (ha : a∈Ω) (m : ℕ) : Continuous (fun u=>D a u m) := by
    apply continuous_multilinear_fin_apply
    intro t
    have he (u : V) : D a u m t =
        ρ ((show IsUnit a from ha).unit*b u) (((𝓕 (J m)) u) (fun i=>
          ((((show IsUnit a from ha).unit*b u)⁻¹:Rˣ):R)*t i*(b u:R))) := by rw [hDform a ha]; rfl
    simp_rw [he]
    apply continuous_bounded_evaluation (fun u=>ρ ((show IsUnit a from ha).unit*b u))
      (fun x=>(hρ x).comp (continuous_const.mul hb))
      (fun u=>P ((show IsUnit a from ha).unit*b u))
      (hP.comp (continuous_const.mul hb)) (fun u x=>hnorm _ _)
    have ht : Continuous fun u : V=>fun i : Fin m=>
        ((((show IsUnit a from ha).unit*b u)⁻¹:Rˣ):R)*t i*(b u:R) :=
      continuous_pi fun i=>((Units.continuous_val.comp
        (continuous_const.mul hb).inv).mul continuous_const).mul (Units.continuous_val.comp hb)
    exact (continuous_eval.comp
      ((𝓕 (J m)).continuous.prodMk ht))
  have hnormD (a : R) (ha : a∈Ω) (u : V) (m : ℕ) :
      ‖D a u m‖ ≤ (P (show IsUnit a from ha).unit*B₀*(‖Ring.inverse a‖*C*C)^m) *
        ((1+‖u‖)^(q+2*m)*‖(𝓕 (J m)) u‖) := by
    let g := (show IsUnit a from ha).unit
    have he : (g:R)=a := (show IsUnit a from ha).unit_spec
    have hInv : Ring.inverse a=((g⁻¹:Rˣ):R) := by rw [←he,Ring.inverse_unit]
    have hDa : D a u m=iteratedFDeriv ℝ m (unitOrbit ρ (ρ (b u) ((𝓕 w) u))) (g:R) :=
      congrArg (fun z=>D z u m) he.symm
    rw [hDa,hInv]
    have hp : ‖(((g*b u)⁻¹:Rˣ):R)‖*‖(b u:R)‖ ≤
        (‖((g⁻¹:Rˣ):R)‖*C*C)*((1+‖u‖)*(1+‖u‖)) := by
      rw [mul_inv_rev,Units.val_mul]
      calc
        _ ≤ (‖(((b u)⁻¹:Rˣ):R)‖*‖((g⁻¹:Rˣ):R)‖)*‖(b u:R)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((C*(1+‖u‖))*‖((g⁻¹:Rˣ):R)‖)*(C*(1+‖u‖)) := by
          gcongr
          · exact hibound u
          · exact hbound u
        _ = _ := by ring
    have hjet := norm_iteratedFDeriv_unitOrbit_translate_le_of_bound ρ ((𝓕 w) u) g (b u) m
      (P (g*b u)) (hP₀ _) (hnorm _)
    rw [hjs] at hjet
    calc
      _ ≤ P (g*b u)*(‖(𝓕 (J m)) u‖*(‖(((g*b u)⁻¹:Rˣ):R)‖*‖(b u:R)‖)^m) := hjet
      _ ≤ (P g*(B₀*(1+‖u‖)^q))*
          (‖(𝓕 (J m)) u‖*((‖((g⁻¹:Rˣ):R)‖*C*C)*((1+‖u‖)*(1+‖u‖)))^m) := by
        have hPG := (hPmul g (b u)).trans
          (mul_le_mul_of_nonneg_left (hPbound u) (hP₀ g))
        exact mul_le_mul hPG (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hp _) (norm_nonneg _)) (by positivity)
          (mul_nonneg (hP₀ g) (mul_nonneg hB₀ (pow_nonneg (by positivity) _)))
      _ = _ := by
        rw [mul_pow,←pow_two (1+‖u‖),←pow_mul,pow_add]
        ring
  have hInt (m : ℕ) (a : R) (ha : a∈Ω) : Integrable (fun u=>D a u m) :=
    ((integrable_schwartz_weighted_norm (𝓕 (J m)) (q+2*m)).const_mul
      (P (show IsUnit a from ha).unit*B₀*(‖Ring.inverse a‖*C*C)^m)).mono'
      (hc a ha m).aestronglyMeasurable (Eventually.of_forall fun u=>hnormD a ha u m)
  have hDom (m : ℕ) (a : R) (ha : a∈Ω) :
      ∃ t∈𝓝 a,t⊆Ω∧∃ Bnd : V→ℝ,Integrable Bnd ∧
        ∀ᵐ u,∀ y∈t,‖D y u (m+1)‖≤Bnd u := by
    obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (Units.isOpen.mem_nhds ha)
    let t := Metric.closedBall a (r/2)
    have ht : IsCompact t := isCompact_closedBall _ _
    have hts : t⊆Ω := fun y hy=>hrsub (Metric.closedBall_subset_ball (by linarith) hy)
    have hc' : ContinuousOn (fun a : R=>‖Ring.inverse a‖) Ω := by
      intro y hy
      have h := (contDiffAt_ringInverse ℝ (n:=∞) (show IsUnit y from hy).unit).continuousAt
      rw [(show IsUnit y from hy).unit_spec] at h
      exact h.norm.continuousWithinAt
    obtain ⟨M,hM⟩ := ht.exists_bound_of_continuousOn (hc'.mono hts)
    have htc : IsCompact ((Units.val : Rˣ→R) ⁻¹' t) :=
      Units.isOpenEmbedding_val.isInducing.isCompact_preimage' ht (fun y hy=>hts hy)
    obtain ⟨N,hN⟩ := htc.exists_bound_of_continuousOn hP.continuousOn
    let Bnd (u : V) := (|N| * B₀*(|M| * C*C)^(m+1))*
      ((1+‖u‖)^(q+2*(m+1))*‖(𝓕 (J (m+1))) u‖)
    have hBnd : Integrable Bnd :=
      (integrable_schwartz_weighted_norm (𝓕 (J (m+1))) (q+2*(m+1))).const_mul _
    refine ⟨t,Metric.closedBall_mem_nhds _ (by positivity),hts,Bnd,hBnd,?_⟩
    exact Eventually.of_forall fun u y hy=>by
      have hInv : ‖Ring.inverse y‖≤ |M| := by
        have h := hM y hy
        change ‖‖Ring.inverse y‖‖≤M at h
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h
        exact h.trans (le_abs_self _)
      have hPy : P (show IsUnit y from hts hy).unit≤ |N| := by
        have hy' : (show IsUnit y from hts hy).unit ∈ (Units.val : Rˣ→R) ⁻¹' t := by
          change ((show IsUnit y from hts hy).unit:R)∈t
          rwa [(show IsUnit y from hts hy).unit_spec]
        exact ((Real.le_norm_self _).trans (hN _ hy')).trans (le_abs_self _)
      refine (hnormD y (hts hy) u (m+1)).trans ?_
      change _ ≤ (|N| * B₀*(|M| * C*C)^(m+1))*_
      gcongr
  have hDeriv (m : ℕ) (a : R) (ha : a∈Ω) (u : V) :
      HasFDerivAt (fun y=>D y u m) (D a u (m+1)).curryLeft a := by
    have h := ((hv u).contDiffAt (Units.isOpen.mem_nhds ha)).iteratedFDeriv_right
      (m:=1) (i:=m) (by simp)
    have hd := (h.differentiableAt (by simp)).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at hd
    exact hd
  obtain ⟨hs,_⟩ := contDiffOn_integral_dominatedJets Units.isOpen F D
    (fun _ _ _=>by simp [D,F,iteratedFDeriv_zero_eq_comp]) hDeriv hInt hDom
  unfold SmoothUnitVector
  rw [show unitOrbit ρ (rowFourierSynthesis (fun u=>ρ (b u)) w)=
      (fun a=>∫ u,F a u) from funext (unitOrbit_integral ρ v hi)]
  exact hs

include hρ in
/-- Column Fourier synthesis in the isometric case. -/
theorem smoothUnitVector_rowFourierSynthesis
    (hiso : ∀ a x,‖ρ a x‖=‖x‖)
    (b : V→Rˣ) (hb : Continuous b)
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ u,‖(b u:R)‖≤C*(1+‖u‖))
    (hibound : ∀ u,‖(((b u)⁻¹:Rˣ):R)‖≤C*(1+‖u‖))
    (w : 𝓢(V,B)) (hw : SmoothCompactOrbitFamily ρ w) :
    SmoothUnitVector ρ (rowFourierSynthesis (fun u=>ρ (b u)) w) :=
  smoothUnitVector_rowFourierSynthesis_of_polynomial_bound ρ hρ (fun _=>1)
    continuous_const (fun _=>zero_le_one) (fun _ _=>by simp)
    (fun a x=>by rw [hiso,one_mul]) b hb 0 1 zero_le_one
    (fun _=>by simp) C hC hbound hibound w hw

end RowSynthesis
end TruthMines.Core.NumberTheory.Automorphic.Global
end
