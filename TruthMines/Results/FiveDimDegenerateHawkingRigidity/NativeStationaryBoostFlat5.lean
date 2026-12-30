/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryBoostFrame5
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

def nativeScaledBoostFrame5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) :
    Matrix (Fin 5) (Fin 5) ℝ := fun i j=>
  let w:=basisVec5 j
  let X:=proj4 x
  let ρ:=calR5 S g x
  embed4_5 (w 0)
    (ρ • calibratedBoostSpatial4 S X (collingFactor4 S g X) ρ (fderiv ℝ (collingFactor4 S g) X) (proj4 w)) i

lemma nativeScaledBoost_eq5 (S : CompactT2HorizonShell3) (g : Sym2Field5) {x : Vec5}
    (hρ : calR5 S g x≠0) :
    nativeScaledBoostFrame5 S g x=calR5 S g x • nativeBoostFrameMatrix5 S g x := by
  have hρ' : calR4 S g (proj4 x)≠0 := hρ
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,nativeBoostFrameMatrix_basis5]
  unfold nativeScaledBoostFrame5 calibratedBoostVector5
  fin_cases i <;> simp [embed4_5,mkVec5,calR5,div_eq_mul_inv] ; field_simp [hρ']

lemma nativeScaledBoost_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativeScaledBoostFrame5 S g z i j) S.collarDomain5 := by
  let w:=basisVec5 j
  let X:=fun z : Vec5=>proj4 z
  have hX : ContDiffOn ℝ ∞ X S.collarDomain5:=contDiff_proj4.contDiffOn
  have hmap : MapsTo X S.collarDomain5 S.U_shell:=fun _ hz=>hz
  have hρ := contDiffOn_calR5 D
  have hΓ := contDiffOn_collingFactor5 D
  have hν := S.contDiffOn_gradR4.comp hX hmap
  have hP : ContDiffOn ℝ ∞ (fun z=>S.tangentProj4 (X z) (proj4 w)) S.collarDomain5 :=
    by simpa only [Function.comp_apply,tangentProj4CLM_apply] using
      ((tangentProj4CLM_smooth S).comp hX hmap).clm_apply (contDiffOn_const (c:=proj4 w))
  have hN : ContDiffOn ℝ ∞ (fun z=>⟪S.gradR4 (X z),proj4 w⟫_ℝ) S.collarDomain5 :=
    hν.inner ℝ contDiffOn_const
  have hd := (((contDiffOn_collingFactor4 D).fderiv_of_isOpen S.isOpen_shell (by simp)).comp hX hmap).clm_apply hP
  unfold nativeScaledBoostFrame5 calibratedBoostSpatial4
  exact (proj5CLM i).contDiff.comp_contDiffOn (contDiff_embed4_5.comp_contDiffOn
    (contDiffOn_const.prodMk (hρ.smul (hP.add (((hΓ.mul hρ).mul hN |>.add (hρ.mul hd)).smul hν)))))

def nativeScaledStationaryBoost5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  (jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x)⁻¹*nativeScaledBoostFrame5 S g (stationaryChart5 Ω₁ Ω₂ x)

def nativeStationaryBoostDetExtension5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (x : Vec5) : ℝ :=
  collingFactor5 S g (stationaryChart5 Ω₁ Ω₂ x)/(jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x).det

lemma nativeScaledStationaryBoost_eq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ} {x : Vec5}
    (hx : x∈nativeNonzeroCalibratedDomain5 S g) :
    nativeScaledStationaryBoost5 S g Ω₁ Ω₂ x=calR5 S g x • nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x := by
  unfold nativeScaledStationaryBoost5 nativeStationaryBoostFrame5
  rw [nativeScaledBoost_eq5 S g (stationaryChart_maps_nonzero5 S g Ω₁ Ω₂ hx).2,Matrix.mul_smul,
    stationaryChart_calibratedRadius5 S g Ω₁ Ω₂ hx.1]

lemma nativeStationaryBoostDetExtension_eq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ} {x : Vec5}
    (hx : x∈nativeNonzeroCalibratedDomain5 S g) :
    (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x).det=nativeStationaryBoostDetExtension5 S g Ω₁ Ω₂ x := by
  unfold nativeStationaryBoostFrame5 nativeStationaryBoostDetExtension5
  have hy:=stationaryChart_maps_nonzero5 S g Ω₁ Ω₂ hx
  rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv',nativeBoostFrame_det5 S g hy.1 hy.2]
  ring

lemma nativeScaledStationaryBoost_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativeScaledStationaryBoost5 S g Ω₁ Ω₂ z i j) S.collarDomain5 := by
  let F:=stationaryChart5 Ω₁ Ω₂
  have hf : ContDiffOn ℝ ∞ F S.collarDomain5 := (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn
  have hJ:=Coordinate.smooth_jacobian_entry basisVec5 proj5CLM S.isOpen_collarDomain5 hf
  have hI:=Coordinate.smooth_inv hJ (fun z hz=>stationaryChartJac_det_ne5 D hz)
  have hB(i j : Fin 5) := (nativeScaledBoost_smooth5 D i j).comp hf (stationaryChart5_maps S Ω₁ Ω₂)
  unfold nativeScaledStationaryBoost5
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _=>(hI i k).mul (hB k j)

lemma nativeStationaryBoostDetExtension_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ ∞ (nativeStationaryBoostDetExtension5 S g Ω₁ Ω₂) S.collarDomain5 := by
  let F:=stationaryChart5 Ω₁ Ω₂
  have hf : ContDiffOn ℝ ∞ F S.collarDomain5 := (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn
  have hJ:=Coordinate.smooth_jacobian_entry basisVec5 proj5CLM S.isOpen_collarDomain5 hf
  exact ((contDiffOn_collingFactor5 D).comp hf (stationaryChart5_maps S Ω₁ Ω₂)).div
    (Coordinate.smooth_det hJ) (fun z hz=>stationaryChartJac_det_ne5 D hz)

lemma nativeStationaryBoostDetExtension_ne5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.collarDomain5) :
    nativeStationaryBoostDetExtension5 S g Ω₁ Ω₂ x≠0 :=
  div_ne_zero (collingFactor5_pos S g _).ne' (stationaryChartJac_det_ne5 D hx)

def nativeScaledStationaryBoostInv5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  (nativeStationaryBoostDetExtension5 S g Ω₁ Ω₂ x)⁻¹ • (nativeScaledStationaryBoost5 S g Ω₁ Ω₂ x).adjugate

lemma nativeScaledStationaryBoostInv_eq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ} {x : Vec5}
    (hx : x∈nativeNonzeroCalibratedDomain5 S g) :
    nativeScaledStationaryBoostInv5 S g Ω₁ Ω₂ x=
      (calR5 S g x)^4 • (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x)⁻¹ := by
  unfold nativeScaledStationaryBoostInv5
  rw [nativeScaledStationaryBoost_eq5 hx,←nativeStationaryBoostDetExtension_eq5 hx,Matrix.adjugate_smul,Matrix.inv_def]
  simp [Ring.inverse_eq_inv',smul_smul,mul_comm]

lemma nativeMatrixAdjugate_smooth5 {U : Set Vec5} {M : Sym2Field5}
    (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) U) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>(M z).adjugate i j) U := by
  simp only [Matrix.adjugate_apply]
  apply Coordinate.smooth_det
  intro a b
  by_cases ha : a=j
  · subst a; simpa using (contDiffOn_const (c:=((Pi.single i (1:ℝ) : Fin 5→ℝ) b)) : ContDiffOn ℝ ∞ _ U)
  · simpa [ha] using hM a b

lemma nativeScaledStationaryBoostInv_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativeScaledStationaryBoostInv5 S g Ω₁ Ω₂ z i j) S.collarDomain5 :=
  ((nativeStationaryBoostDetExtension_smooth5 D).inv fun _ hz=>nativeStationaryBoostDetExtension_ne5 D hz).mul
    (nativeMatrixAdjugate_smooth5 (nativeScaledStationaryBoost_smooth5 D) i j)

lemma frameTensor_scaled5 {n : ℕ} (B : Matrix (Fin 5) (Fin 5) ℝ) (a : ℝ)
    (T : Fin 5→(Fin n→Fin 5)→ℝ) (k : Fin 5) (i : Fin n→Fin 5) :
    vectorPush (fun p q=>a^4*B⁻¹ p q) (lowerPull (fun p q=>a*B p q) T) k i=
      a^(n+4)*frameTensor B T k i := by
  have hw (j : Fin n→Fin 5) : lowerWeight (fun p q=>a*B p q) i j=a^n*lowerWeight (fun p q=>B p q) i j := by
    unfold lowerWeight
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    simp
  change (∑ p : Fin 5,a^4*B⁻¹ k p*(∑ j : Fin n→Fin 5,lowerWeight (fun v w=>a*B v w) i j*T p j))=
    a^(n+4)*(∑ p : Fin 5,B⁻¹ k p*(∑ j : Fin n→Fin 5,lowerWeight (fun v w=>B v w) i j*T p j))
  simp_rw [hw,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _=>?_
  rw [show n+4=4+n by omega,pow_add]
  exact Finset.sum_congr rfl fun j _=>by ring

/-- The actual boosted stationary mixed tensor components have
smooth flat extensions even though their unscaled frame has poles.
The proof clears the exact finite frame denominator and uses
arbitrary-order ambient Hadamard division; no flatness of a
singularly transformed tensor is assumed. -/
theorem nativeStationaryBoostFlat_extension5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>T z k i))
    (k : Fin 5) (i : Fin n→Fin 5) :
    ∃ Q : Vec5→ℝ,AmbientFlat5 S.collarDomain5 S.horizonSet5 Q ∧
      ∀ x∈nativeNonzeroCalibratedDomain5 S g,
        Q x=frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x) (T x) k i := by
  let B:=nativeScaledStationaryBoost5 S g Ω₁ Ω₂
  let I:=nativeScaledStationaryBoostInv5 S g Ω₁ Ω₂
  let F:=fun z=>vectorPush (fun a b=>I z a b) (lowerPull (fun a b=>B z a b) (T z)) k i
  have hB (i j : Fin 5) := nativeScaledStationaryBoost_smooth5 D i j
  have hI (i j : Fin 5) := nativeScaledStationaryBoostInv_smooth5 D i j
  have hF : AmbientFlat5 S.collarDomain5 S.horizonSet5 F := by
    unfold F vectorPush lowerPull
    exact AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ fun p _=>
      (AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ fun j _=>
        (hT p j).mul_left S.isOpen_collarDomain5 (fun _ h=>h.1)
        (by unfold lowerWeight; exact contDiffOn_prod fun t _=>hB (j t) (i t))).mul_left
          S.isOpen_collarDomain5 (fun _ h=>h.1) (hI k p)
  obtain ⟨Q,hQ,hEq⟩ := exists_smooth_radial_pow_quotient S (n+4) hF.1
    (fun m _ x hx=>(AmbientFlat5_iterate_radial S hF m).2 x hx [])
  let R:=fun z=>collingFactor5 S g z^(n+4)*Q z
  have hR : ContDiffOn ℝ ∞ R S.collarDomain5 := ((contDiffOn_collingFactor5 D).pow _).mul hQ
  have he (x : Vec5) (hx : x∈S.collarDomain5) : F x=calR5 S g x^(n+4)*R x := by
    rw [hEq x hx]
    unfold R calR5 calR4 collingFactor5
    rw [div_pow]
    field_simp [(collingFactor4_pos S g (proj4 x)).ne']
  refine ⟨R,ambientFlat5_cancel_calibrated_pow D hR _ (hF.congr_on S.isOpen_collarDomain5 (fun _ h=>h.1) he),fun x hx=>?_⟩
  have hf : F x=calR5 S g x^(n+4)*frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x) (T x) k i := by
    unfold F B I
    rw [nativeScaledStationaryBoost_eq5 hx,nativeScaledStationaryBoostInv_eq5 hx]
    simp only [Matrix.smul_apply,smul_eq_mul]
    exact frameTensor_scaled5 _ _ _ _ _
  rw [he x hx.1] at hf
  exact mul_left_cancel₀ (pow_ne_zero _ hx.2) hf

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
