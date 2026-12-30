/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveFiniteSteinComparison
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveIteratedLimit
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveIntegratedHessianBound
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ModelThermodynamicAssembly
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLawGaugeAndIsotropy

/-!
# Ordered finite-regulator and thermodynamic massive comparison

Fix the positive regulator before taking the volume limit. The actual
massive finite comparisons and Ward-density error estimates then
permit removal of the regulator with no aspect-ratio assumption.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Filter Set
open scoped BigOperators Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

private theorem finiteStein_charge_weaken (a V C e emax Ysq Ycos Yexp : ℝ)
    (ha : 0≤a) (hC : 0≤C) (he : 0≤e) (hem : e≤emax)
    (h : let B := Real.sqrt (V-a)+Real.sqrt (e^2*C*a)
      a/(1+e^2*C)≤Ysq ∧
      |Ycos-Real.exp (-a/2)|≤B ∧
      Real.exp (a/2)-Real.exp V*B≤Yexp) :
    let B := Real.sqrt (V-a)+Real.sqrt (emax^2*C*a)
    a/(1+emax^2*C)≤Ysq ∧
    |Ycos-Real.exp (-a/2)|≤B ∧
    Real.exp (a/2)-Real.exp V*B≤Yexp := by
  let B := Real.sqrt (V-a)+Real.sqrt (e^2*C*a)
  let Bmax := Real.sqrt (V-a)+Real.sqrt (emax^2*C*a)
  have hcoef : e^2*C≤emax^2*C := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hem 2) hC
  have hd : 0<1+e^2*C := by positivity
  have hB : B≤Bmax := add_le_add le_rfl
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcoef ha))
  have h₁ : a/(1+emax^2*C)≤a/(1+e^2*C) :=
    div_le_div_of_nonneg_left ha hd (add_le_add le_rfl hcoef)
  refine ⟨h₁.trans h.1,h.2.1.trans hB,?_⟩
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hB (Real.exp_nonneg V)) _).trans h.2.2

private theorem finiteStein_coefficient_error (a V c err δ e emax Ysq Ycos Yexp : ℝ)
    (ha : 0≤a) (hc : 0≤c) (herr : 0≤err) (hδ : 0<δ) (he : 0≤e) (hem : e≤emax)
    (h : let C := c+err/δ
      let B := Real.sqrt (V-a)+Real.sqrt (e^2*C*a)
      a/(1+e^2*C)≤Ysq ∧ |Ycos-Real.exp (-a/2)|≤B ∧
      Real.exp (a/2)-Real.exp V*B≤Yexp) :
    let b := emax^2*c
    let E := emax^2*err
    let B := Real.sqrt (V-a)+Real.sqrt ((b+E/δ)*a)
    a/(1+b+E/δ)≤Ysq ∧
      |Ycos-Real.exp (-(1/2:ℝ)*a)|≤B ∧
      Real.exp ((1/2:ℝ)*a)-Real.exp V*B≤Yexp := by
  have hC : 0≤c+err/δ := add_nonneg hc (div_nonneg herr hδ.le)
  have h' := finiteStein_charge_weaken a V (c+err/δ) e emax Ysq Ycos Yexp ha hC he hem h
  have hd : emax^2*(c+err/δ)=emax^2*c+(emax^2*err)/δ := by ring
  simp only at h' ⊢
  rw [hd] at h'
  simpa only [add_assoc,show -(1/2:ℝ)*a=-a/2 by ring,show (1/2:ℝ)*a=a/2 by ring] using h'

private theorem finiteModelLimit_of_regulated (L : ℕ→Fin 4→ℕ) [∀ n i,NeZero (L n i)]
    (hL : ∀ i,Tendsto (fun n=>L n i) atTop atTop)
    (e : ℕ→ℝ) (he : ∀ n,0<e n) (emax cmodel : ℝ) (hc : 0≤cmodel)
    (err : ℕ→ℝ) (her0 : ∀ n,0≤err n) (herr : Tendsto err atTop (𝓝 0))
    (P : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ)
    (hFinite : ∀ m,∀ᶠ n in atTop,
      let a := regularizedSourceQuadratic (regulatorSequence m) (regulatorSequence_pos m)
        (plaquetteLinkSource (torusPlaquetteTest (L:=L n) supp c))
      let V := freeMaxwellExpectation (L n) (e n) 1 (fun A=>(fieldStrengthPairing
        (torusPlaquetteTest supp c) A)^2)
      let C := cmodel+err n/regulatorSequence m
      let B := Real.sqrt (V-a)+Real.sqrt ((e n)^2*C*a)
      e n≤emax ∧
      a/(1+(e n)^2*C)≤(∫ F,(plaquettePairingZ4 supp c F)^2 ∂(P n : Measure _)) ∧
      |(∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(P n : Measure _))-Real.exp (-a/2)|≤B ∧
      Real.exp (a/2)-Real.exp V*B≤(∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(P n : Measure _)))
    (ε : ℝ) (hε : 0<ε) :
    let Q := freeMaxwellZ4QuadraticForm supp c
    let b := emax^2*cmodel
    ∀ᶠ n in atTop,
      Q/(1+b)-ε≤(∫ F,(plaquettePairingZ4 supp c F)^2 ∂(P n : Measure _)) ∧
      |(∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(P n : Measure _))-
        Real.exp (-(1/2:ℝ)*Q)|≤Real.sqrt (b*Q)+ε ∧
      Real.exp ((1/2:ℝ)*Q)-Real.exp Q*Real.sqrt (b*Q)-ε≤
        (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(P n : Measure _)) := by
  let Q := freeMaxwellZ4QuadraticForm supp c
  let b := emax^2*cmodel
  let a m n := regularizedSourceQuadratic (regulatorSequence m) (regulatorSequence_pos m)
    (plaquetteLinkSource (torusPlaquetteTest (L:=L n) supp c))
  let A m := regularizedMaxwellZ4Quadratic (regulatorSequence m) supp c
  let V n := freeMaxwellExpectation (L n) (e n) 1
    (fun A=>(fieldStrengthPairing (torusPlaquetteTest supp c) A)^2)
  let E n := emax^2*err n
  let Ysq n := ∫ F,(plaquettePairingZ4 supp c F)^2 ∂(P n : Measure _)
  let Ycos n := ∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(P n : Measure _)
  let Yexp n := ∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(P n : Measure _)
  have ha (m : ℕ) : Tendsto (a m) atTop (𝓝 (A m)) :=
    regularizedSourceQuadratic_tendsto L hL _ (regulatorSequence_pos m) supp c
  have hA : Tendsto A atTop (𝓝 Q) := regularizedMaxwellZ4Quadratic_tendsto supp c
  have hV : Tendsto V atTop (𝓝 Q) := freeMaxwell_torusPlaquetteTest_tendsto L hL e he supp c
  have hE : Tendsto E atTop (𝓝 0) := by simpa [E] using (tendsto_const_nhds (x:=emax^2)).mul herr
  have hb : 0≤b := mul_nonneg (sq_nonneg _) hc
  refine massive_iterated_comparison Q b hb a A V E Ycos Yexp Ysq ha hA hV hE ?_ ε hε
  intro m
  filter_upwards [hFinite m] with n hn
  have ha0 : 0≤a m n := regularizedSourceQuadratic_nonneg _ _ _
  exact finiteStein_coefficient_error (a m n) (V n) cmodel (err n) (regulatorSequence m)
    (e n) emax (Ysq n) (Ycos n) (Yexp n) ha0 hc (her0 n) (regulatorSequence_pos m)
    (he n).le hn.1 hn.2

private theorem wilsonModelLimit_eventual
    (L K : ℕ→Fin 4→ℕ) [∀ n i,NeZero (L n i)]
    (hK : ∀ n i,1≤K n i) (hLK : ∀ n i,L n i=4*K n i)
    (hL : ∀ i,Tendsto (fun n=>L n i) atTop atTop)
    (Nf : ℕ) (κ e : ℕ→ℝ) (he : ∀ n,0<e n)
    (κmax emax : ℝ) (hκ0 : 0≤κmax) (hκmax : κmax<1/8)
    (hParam : ∀ᶠ n in atTop,|κ n|≤κmax ∧ e n≤emax)
    (P : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (hP : ∀ n,(P n : Measure PlaquetteConfigZ4)=(wilsonPlaquetteProbability (L:=L n) Nf (κ n) (e n) 1 (he n) one_pos : Measure PlaquetteConfigZ4))
    (hUpper : ∀ n (_hn : |κ n|≤κmax) (δ : ℝ) (hδ : 0<δ) (c : Site4D (L n)→Fin 4→Fin 4→ℝ),
      wilsonExpectation (L n) (2*Nf) (κ n) (e n) 1
        (massiveFermionSecond (wilsonEffectiveAction (κ n) Nf) (e n)
          (regularizedSourcePotential δ hδ (plaquetteLinkSource c)))≤
      (wilsonInfraredVacuumPolarizationConst Nf κmax+wilsonWardDensityError (L n) κmax Nf/δ)*
        regularizedSourceQuadratic δ hδ (plaquetteLinkSource c))
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) (ε : ℝ) (hε : 0<ε) :
    let Q := freeMaxwellZ4QuadraticForm supp c
    let b := emax^2*wilsonInfraredVacuumPolarizationConst Nf κmax
    ∀ᶠ n in atTop,
      Q/(1+b)-ε≤(∫ F,(plaquettePairingZ4 supp c F)^2 ∂(P n : Measure _)) ∧
      |(∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(P n : Measure _))-
        Real.exp (-(1/2:ℝ)*Q)|≤Real.sqrt (b*Q)+ε ∧
      Real.exp ((1/2:ℝ)*Q)-Real.exp Q*Real.sqrt (b*Q)-ε≤
        (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(P n : Measure _)) := by
  let C := wilsonInfraredVacuumPolarizationConst Nf κmax
  let err n := wilsonWardDensityError (L n) κmax Nf
  have hc : 0≤C := by unfold C wilsonInfraredVacuumPolarizationConst; positivity
  have herr0 (n : ℕ) : 0≤err n := wilsonWardDensityError_nonneg (L n) κmax hκ0 Nf
  have herr : Tendsto err atTop (𝓝 0) := wilsonWardDensityError_tendsto L hL κmax hκ0 hκmax Nf
  refine finiteModelLimit_of_regulated L hL e he emax C hc err herr0 herr P supp c ?_ ε hε
  intro m
  filter_upwards [hParam] with n hn
  let f := torusPlaquetteTest (L:=L n) supp c
  let δ := regulatorSequence m
  let hδ := regulatorSequence_pos m
  have hZ := wilsonPartition_positive_of_haar (K n) (hK n) (hLK n) Nf (κ n) (e n) 1 (he n) one_pos
  have hSq : (∫ F,(plaquettePairingZ4 supp c F)^2 ∂(P n : Measure _))=
      wilsonExpectation (L n) (2*Nf) (κ n) (e n) 1 (fun A=>(fieldStrengthPairing f A)^2) := by
    rw [hP n, integral_wilsonPlaquetteProbability Nf (κ n) (e n) 1 (he n) one_pos hZ (fun F => (plaquettePairingZ4 supp c F)^2)
      ((continuous_plaquettePairingZ4 supp c).pow 2)]
    simp_rw [← fieldStrengthPairing_torusPlaquetteTest]
    rfl
  have hCos : (∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(P n : Measure _))=
      wilsonExpectation (L n) (2*Nf) (κ n) (e n) 1 (fun A=>Real.cos (fieldStrengthPairing f A)) := by
    rw [hP n,integral_wilsonPlaquetteProbability Nf (κ n) (e n) 1 (he n) one_pos hZ (fun F => Real.cos (plaquettePairingZ4 supp c F))
      (Real.continuous_cos.comp (continuous_plaquettePairingZ4 supp c))]
    simp_rw [← fieldStrengthPairing_torusPlaquetteTest]
    rfl
  have hExp : (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(P n : Measure _))=
      wilsonExpectation (L n) (2*Nf) (κ n) (e n) 1 (fun A=>Real.exp (fieldStrengthPairing f A)) := by
    rw [hP n,integral_wilsonPlaquetteProbability Nf (κ n) (e n) 1 (he n) one_pos hZ (fun F => Real.exp (plaquettePairingZ4 supp c F))
      (Real.continuous_exp.comp (continuous_plaquettePairingZ4 supp c))]
    simp_rw [← fieldStrengthPairing_torusPlaquetteTest]
    rfl
  have h := wilsonFiniteSteinComparison (K n) (hK n) (hLK n) (κ n) (lt_of_le_of_lt hn.1 hκmax)
    Nf (e n) (he n) δ hδ f (C+err n/δ)
    (add_nonneg hc (div_nonneg (herr0 n) hδ.le)) (hUpper n hn.1 δ hδ f)
  refine ⟨hn.2,?_⟩
  simpa only [hSq,hCos,hExp] using h

private theorem staggeredModelLimit_eventual
    (L K : ℕ→Fin 4→ℕ) [∀ n i,NeZero (L n i)]
    (hK : ∀ n i,1≤K n i) (hLK : ∀ n i,L n i=4*K n i)
    (hL : ∀ i,Tendsto (fun n=>L n i) atTop atTop)
    (hEven : ∀ n i,2∣L n i)
    (Nf : ℕ) (hNf : 1≤Nf) (m e : ℕ→ℝ) (hm : ∀ n,0≤m n) (he : ∀ n,0<e n)
    (mmin emax : ℝ) (hmmin : 0<mmin)
    (hParam : ∀ᶠ n in atTop,mmin≤m n ∧ e n≤emax)
    (P : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (hP : ∀ n,(P n : Measure PlaquetteConfigZ4)=(staggeredPlaquetteProbability (hEven n) Nf (m n) (e n) 1 (hm n) (he n) one_pos : Measure PlaquetteConfigZ4))
    (hUpper : ∀ n (_hn : mmin≤m n) (δ : ℝ) (hδ : 0<δ) (c : Site4D (L n)→Fin 4→Fin 4→ℝ),
      staggeredExpectation (L n) Nf (m n) (e n) 1
        (massiveFermionSecond (staggeredEffectiveAction (m n) Nf) (e n)
          (regularizedSourcePotential δ hδ (plaquetteLinkSource c)))≤
      (staggeredInfraredVacuumPolarizationConst Nf mmin+staggeredWardDensityError (L n) mmin Nf/δ)*
        regularizedSourceQuadratic δ hδ (plaquetteLinkSource c))
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) (ε : ℝ) (hε : 0<ε) :
    let Q := freeMaxwellZ4QuadraticForm supp c
    let b := emax^2*staggeredInfraredVacuumPolarizationConst Nf mmin
    ∀ᶠ n in atTop,
      Q/(1+b)-ε≤(∫ F,(plaquettePairingZ4 supp c F)^2 ∂(P n : Measure _)) ∧
      |(∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(P n : Measure _))-
        Real.exp (-(1/2:ℝ)*Q)|≤Real.sqrt (b*Q)+ε ∧
      Real.exp ((1/2:ℝ)*Q)-Real.exp Q*Real.sqrt (b*Q)-ε≤
        (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(P n : Measure _)) := by
  let C := staggeredInfraredVacuumPolarizationConst Nf mmin
  let err n := staggeredWardDensityError (L n) mmin Nf
  have hc : 0≤C := by unfold C staggeredInfraredVacuumPolarizationConst; positivity
  have herr0 (n : ℕ) : 0≤err n := staggeredWardDensityError_nonneg (L n) mmin hmmin Nf
  have herr : Tendsto err atTop (𝓝 0) := staggeredWardDensityError_tendsto L hL mmin hmmin Nf
  refine finiteModelLimit_of_regulated L hL e he emax C hc err herr0 herr P supp c ?_ ε hε
  intro k
  filter_upwards [hParam] with n hn
  let f := torusPlaquetteTest (L:=L n) supp c
  let δ := regulatorSequence k
  let hδ := regulatorSequence_pos k
  have hZ := staggeredPartition_positive_of_haar (K n) (hK n) (hLK n) Nf hNf (m n) (e n) 1 (hm n) (he n) one_pos
  have hSq : (∫ F,(plaquettePairingZ4 supp c F)^2 ∂(P n : Measure _))=
      staggeredExpectation (L n) Nf (m n) (e n) 1 (fun A=>(fieldStrengthPairing f A)^2) := by
    rw [hP n, integral_staggeredPlaquetteProbability (hEven n) Nf (m n) (e n) 1 (hm n) (he n) one_pos hZ (fun F => (plaquettePairingZ4 supp c F)^2)
      ((continuous_plaquettePairingZ4 supp c).pow 2)]
    simp_rw [← fieldStrengthPairing_torusPlaquetteTest]
    rfl
  have hCos : (∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(P n : Measure _))=
      staggeredExpectation (L n) Nf (m n) (e n) 1 (fun A=>Real.cos (fieldStrengthPairing f A)) := by
    rw [hP n,integral_staggeredPlaquetteProbability (hEven n) Nf (m n) (e n) 1 (hm n) (he n) one_pos hZ (fun F => Real.cos (plaquettePairingZ4 supp c F))
      (Real.continuous_cos.comp (continuous_plaquettePairingZ4 supp c))]
    simp_rw [← fieldStrengthPairing_torusPlaquetteTest]
    rfl
  have hExp : (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(P n : Measure _))=
      staggeredExpectation (L n) Nf (m n) (e n) 1 (fun A=>Real.exp (fieldStrengthPairing f A)) := by
    rw [hP n,integral_staggeredPlaquetteProbability (hEven n) Nf (m n) (e n) 1 (hm n) (he n) one_pos hZ (fun F => Real.exp (plaquettePairingZ4 supp c F))
      (Real.continuous_exp.comp (continuous_plaquettePairingZ4 supp c))]
    simp_rw [← fieldStrengthPairing_torusPlaquetteTest]
    rfl
  have h := staggeredFiniteSteinComparison (K n) (hK n) (hLK n) (m n) (lt_of_lt_of_le hmmin hn.1)
    Nf (e n) (he n) δ hδ f (C+err n/δ)
    (add_nonneg hc (div_nonneg (herr0 n) hδ.le)) (hUpper n hn.1 δ hδ f)
  refine ⟨hn.2,?_⟩
  simpa only [hSq,hCos,hExp] using h

private theorem reciprocal_screening_parameter (b : ℝ) (hb : 0≤b) (z : ℝ)
    (hz : z=1/(1+b)) : 0<z ∧ z≤1 ∧ (1-z)/z=b ∧ ∀ Q : ℝ,z*Q=Q/(1+b) := by
  have hd : 0<1+b := by linarith
  subst z
  refine ⟨div_pos one_pos hd,(div_le_iff₀ hd).2 (by linarith),?_,?_⟩
  · field_simp [hd.ne']
    ring
  · intro Q
    ring

/-- The original Wilson sequence law satisfies the complete finite-limit
bounds for every genuinely admissible massive screening parameter.
The only separate estimate is the actual finite averaged Hessian bound. -/
theorem wilsonMassiveFiniteLimitBounds (Nf : ℕ)
    (K L : ℕ→Fin 4→ℕ) [∀ n i,NeZero (L n i)]
    (hK : ∀ i,Tendsto (fun n=>K n i) atTop atTop)
    (hBox : ∀ n i,1≤K n i ∧ L n i=4*K n i)
    (κ e ξ : ℕ→ℝ) (hpar : ∀ n,0<e n ∧ 0<ξ n)
    (hUpper : ∀ (κmax : ℝ) (_hκ0 : 0≤κmax) (_hκmax : κmax<1/8)
      (n : ℕ) (_hn : |κ n|≤κmax) (δ : ℝ) (hδ : 0<δ) (c : Site4D (L n)→Fin 4→Fin 4→ℝ),
      wilsonExpectation (L n) (2*Nf) (κ n) (e n) 1
        (massiveFermionSecond (wilsonEffectiveAction (κ n) Nf) (e n)
          (regularizedSourcePotential δ hδ (plaquetteLinkSource c)))≤
      (wilsonInfraredVacuumPolarizationConst Nf κmax+wilsonWardDensityError (L n) κmax Nf/δ)*
        regularizedSourceQuadratic δ hδ (plaquetteLinkSource c)) :
    MassiveFiniteLimitBounds (wilsonSequenceLaw Nf K L hBox κ e ξ hpar)
      (fun z=>∃ κmax emax : ℝ,0≤κmax ∧ κmax<1/8 ∧ 0<emax ∧
        (∀ᶠ n in atTop,|κ n|≤κmax ∧ e n≤emax) ∧
        z=1/(1+wilsonInfraredVacuumPolarizationConst Nf κmax*emax^2)) := by
  intro z hz
  obtain ⟨κmax,emax,hκ0,hκmax,_,hParam,hzEq⟩ := hz
  let b := emax^2*wilsonInfraredVacuumPolarizationConst Nf κmax
  have hb : 0≤b := by unfold b wilsonInfraredVacuumPolarizationConst; positivity
  have hz' : z=1/(1+b) := by simpa [b,mul_comm] using hzEq
  obtain ⟨hz0,hz1,hr,hq⟩ := reciprocal_screening_parameter b hb z hz'
  refine ⟨hz0,hz1,?_⟩
  intro supp c ε hε
  have hk (n : ℕ) (i : Fin 4) : 1≤K n i := (hBox n i).1
  have hl (n : ℕ) (i : Fin 4) : L n i=4*K n i := (hBox n i).2
  have hL (i : Fin 4) : Tendsto (fun n=>L n i) atTop atTop := by
    apply tendsto_atTop_mono _ (hK i)
    intro n; rw [hl]; omega
  let P := wilsonSequenceLaw Nf K L hBox κ e ξ hpar
  have hP (n : ℕ) : (P n : Measure PlaquetteConfigZ4)=
      (wilsonPlaquetteProbability (L:=L n) Nf (κ n) (e n) 1 (hpar n).1 one_pos : Measure PlaquetteConfigZ4) :=
    wilsonPlaquetteProbability_gauge (K n) (hk n) (hl n) Nf (κ n) (e n) (ξ n) 1 (hpar n).1 (hpar n).2 one_pos
  have h := wilsonModelLimit_eventual L K hk hl hL Nf κ e (fun n=>(hpar n).1)
    κmax emax hκ0 hκmax hParam P hP (hUpper κmax hκ0 hκmax) supp c ε hε
  simpa only [hq,hr,b,P] using h

/-- The positive-mass branch for the actual staggered sequence law.
Masslessness at finitely many earlier indices remains allowed. -/
theorem staggeredMassiveFiniteLimitBounds (Nf : ℕ) (hNf : 1≤Nf)
    (K L : ℕ→Fin 4→ℕ) [∀ n i,NeZero (L n i)]
    (hK : ∀ i,Tendsto (fun n=>K n i) atTop atTop)
    (hBox : ∀ n i,1≤K n i ∧ L n i=4*K n i)
    (m e ξ : ℕ→ℝ) (hpar : ∀ n,0≤m n ∧ 0<e n ∧ 0<ξ n)
    (hUpper : ∀ (mmin : ℝ) (_hmmin : 0<mmin)
      (n : ℕ) (_hn : mmin≤m n) (δ : ℝ) (hδ : 0<δ) (c : Site4D (L n)→Fin 4→Fin 4→ℝ),
      staggeredExpectation (L n) Nf (m n) (e n) 1
        (massiveFermionSecond (staggeredEffectiveAction (m n) Nf) (e n)
          (regularizedSourcePotential δ hδ (plaquetteLinkSource c)))≤
      (staggeredInfraredVacuumPolarizationConst Nf mmin+staggeredWardDensityError (L n) mmin Nf/δ)*
        regularizedSourceQuadratic δ hδ (plaquetteLinkSource c)) :
    MassiveFiniteLimitBounds (staggeredSequenceLaw Nf K L hBox m e ξ hpar)
      (fun z=>∃ mmin emax : ℝ,0<mmin ∧ 0<emax ∧
        (∀ᶠ n in atTop,mmin≤m n ∧ e n≤emax) ∧
        z=1/(1+staggeredInfraredVacuumPolarizationConst Nf mmin*emax^2)) := by
  intro z hz
  obtain ⟨mmin,emax,hmmin,_,hParam,hzEq⟩ := hz
  let b := emax^2*staggeredInfraredVacuumPolarizationConst Nf mmin
  have hb : 0≤b := by unfold b staggeredInfraredVacuumPolarizationConst; positivity
  have hz' : z=1/(1+b) := by simpa [b,mul_comm] using hzEq
  obtain ⟨hz0,hz1,hr,hq⟩ := reciprocal_screening_parameter b hb z hz'
  refine ⟨hz0,hz1,?_⟩
  intro supp c ε hε
  have hk (n : ℕ) (i : Fin 4) : 1≤K n i := (hBox n i).1
  have hl (n : ℕ) (i : Fin 4) : L n i=4*K n i := (hBox n i).2
  have hEven (n : ℕ) (i : Fin 4) : 2∣L n i := ⟨2*K n i,by rw [hl]; omega⟩
  have hL (i : Fin 4) : Tendsto (fun n=>L n i) atTop atTop := by
    apply tendsto_atTop_mono _ (hK i)
    intro n; rw [hl]; omega
  let P := staggeredSequenceLaw Nf K L hBox m e ξ hpar
  have hP (n : ℕ) : (P n : Measure PlaquetteConfigZ4)=
      (staggeredPlaquetteProbability (hEven n) Nf (m n) (e n) 1 (hpar n).1 (hpar n).2.1 one_pos : Measure PlaquetteConfigZ4) :=
    staggeredPlaquetteProbability_gauge (K n) (hk n) (hl n) (hEven n) Nf hNf (m n) (e n) (ξ n) 1
      (hpar n).1 (hpar n).2.1 (hpar n).2.2 one_pos
  have h := staggeredModelLimit_eventual L K hk hl hL hEven Nf hNf m e
    (fun n=>(hpar n).1) (fun n=>(hpar n).2.1)
    mmin emax hmmin hParam P hP (hUpper mmin hmmin) supp c ε hε
  simpa only [hq,hr,b,P] using h

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
