/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLinearizedWaveJet
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedCurvatureWave

/-!
# Actual differentiation of the finite wave jet

The abstract linearization is identified with the derivative of
the genuine smooth coefficient jet. The only product to
differentiate is the inverse-basis identity; its scaled derivative
contains exactly the first scaled generator derivatives of the
inverse basis. All these variables admit flat extensions and thus
the polynomial initial tail moments used by the logarithmic
Carleman argument.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma matrixDirection_neg {U:Set E} (hU:IsOpen U) {X:E→E} {A:MetricField}
    (hA:∀ i j,ContDiffOn ℝ ∞ (fun y=>A y i j) U) {z:E} (hz:z∈U) :
    matrixDirection X (fun y=> -A y) z= -matrixDirection X A z := by
  ext i j
  change (∑ a:I,X z a*D a (fun y=> -A y i j) z)= -(∑ a:I,X z a*D a (fun y=>A y i j) z)
  have he(a:I):D a (fun y=> -A y i j) z= -D a (fun y=>A y i j) z := by
    unfold D Coordinate.partialAlong
    change fderiv ℝ (-(fun y=>A y i j)) z (e a)=_
    rw [(((hA i j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.neg.fderiv]
    rfl
  simp only [he,mul_neg,Finset.sum_neg_distrib]

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

lemma variation_D0_basis {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.W) (i j:I) :
    D 0 (fun y=>P.basis Γ y i j) z=
      SubsonicVariation.linearizedJet (P.jet Γ z) (P.variation Γ z) (.basis i j) := by
  rw [SubsonicVariation.linearizedJet_basis]
  have h:=congrFun (congrFun (P.basis_D0_eq hg hΩ hz) i) j
  exact h

lemma variation_D0_basisD {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V) (a i j:I) :
    D 0 (c.regularScaledDerivative Γ a (fun y=>P.basis Γ y i j)) z=
      SubsonicVariation.linearizedJet (P.jet Γ z) (P.variation Γ z) (.basisD a i j) := by
  let B:=P.basis Γ
  let L:=P.invBasis Γ
  let X:=fun y=>c.chartScaledFrame Γ y a
  let DL:=matrixPartial 0 L
  have hB:=P.basis_smooth hg hΩ
  have hL (i j:I):ContDiffOn ℝ ∞ (fun y=>L y i j) P.W:=
    ((allGeneratorFlat_iff P.W_open).mp (P.invBasis_flat hg hΩ i j)).1
  have hDL(i j:I):ContDiffOn ℝ ∞ (fun y=>DL y i j) P.W:=D_smooth P.W_open (hL i j) 0
  have hMul(i j:I):ContDiffOn ℝ ∞ (fun y=>(B y*DL y) i j) P.W:=by
    change ContDiffOn ℝ ∞ (fun y=>∑ r:I,B y i r*DL y r j) P.W
    exact ContDiffOn.sum fun r _=>(hB i r).mul (hDL r j)
  have hProd(i j:I):ContDiffOn ℝ ∞ (fun y=>(B y*DL y*B y) i j) P.W:=by
    change ContDiffOn ℝ ∞ (fun y=>∑ r:I,(B y*DL y) i r*B y r j) P.W
    exact ContDiffOn.sum fun r _=>(hMul i r).mul (hB r j)
  have hE:=matrixDirection_congr P.W_open (X:=X) (fun y hy=>P.basis_D0_eq hg hΩ hy) hz.1
  change matrixDirection X (matrixPartial 0 B) z=
    matrixDirection X (fun y=> -(B y*DL y*B y)) z at hE
  rw [matrixDirection_neg P.W_open hProd hz.1,
    matrixDirection_mul P.W_open hMul hB hz.1,matrixDirection_mul P.W_open hB hDL hz.1] at hE
  have hDb:matrixDirection X B z=(P.jet Γ z).EP a := by
    ext p q
    exact (c.regularScaledDerivative_eq P.open_U (P.basis_flat hg hΩ p q) hz.1 hz.2 a).symm
  have hDLb:matrixDirection X DL z=(P.variation Γ z).EDL a := by
    ext p q
    exact (c.regularScaledDerivative_eq P.open_U
      ((P.invBasis_flat hg hΩ p q).D P.W_open 0) hz.1 hz.2 a).symm
  have he:=congrFun (congrFun hE i) j
  change cylDirection X (D 0 (fun y=>B y i j)) z=
    -(((matrixDirection X B z*DL z+B z*matrixDirection X DL z)*B z)+
      B z*DL z*matrixDirection X B z) i j at he
  rw [hDb,hDLb] at he
  rw [c.generator_regularScaledDerivative_commute hg P.open_U P.W_sub
    (P.basis_flat hg hΩ i j) hz.1 hz.2 a,
    c.regularScaledDerivative_eq P.open_U ((P.basis_flat hg hΩ i j).D P.W_open 0) hz.1 hz.2 a,
    SubsonicVariation.linearizedJet_basisD]
  change cylDirection X (D 0 (fun y=>B y i j)) z=
    -( (P.jet Γ z).EP a*DL z*B z+B z*(P.variation Γ z).EDL a*B z+
      B z*DL z*(P.jet Γ z).EP a) i j
  rw [he,add_mul]

theorem variation_jet_D0 {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V) :
    fderiv ℝ (P.jet Γ) z (e 0)=SubsonicVariation.linearizedJet (P.jet Γ z) (P.variation Γ z) := by
  have hd:=((P.jet_smooth hg hΩ).contDiffAt (P.W_open.mem_nhds hz.1)).differentiableAt (by simp)
  funext s
  have he: D 0 (fun y=>P.jet Γ y s) z=fderiv ℝ (P.jet Γ) z (e 0) s:=by
    unfold D Coordinate.partialAlong
    change fderiv ℝ ((ContinuousLinearMap.proj s : SubsonicWaveJet→L[ℝ]ℝ)∘P.jet Γ) z (e 0)=_
    rw [fderiv_comp z (ContinuousLinearMap.proj s : SubsonicWaveJet→L[ℝ]ℝ).differentiableAt hd,
      ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
    rfl
  rw [←he]
  cases s with
  | gramInv i j=>exact P.refInv_D0_zero hg hΩ hz.1 i j
  | basis i j=>exact P.variation_D0_basis hg hΩ hz.1 i j
  | inverseBasis i j=>rfl
  | conn a i j=>rfl
  | basisD a i j=>exact P.variation_D0_basisD hg hΩ hz a i j
  | connD a b i j=>
      exact c.generator_regularScaledDerivative_commute hg P.open_U P.W_sub
        (P.conn_flat hg hΩ b i j) hz.1 hz.2 a
  | curvature i j=>rfl
  | curvatureD a i j=>
      exact c.generator_regularScaledDerivative_commute hg P.open_U P.W_sub
        (P.curv_flat hg hΩ i j) hz.1 hz.2 a

/-- Every independently differentiated component is flat to any
radial order, or agrees off the horizon with such a flat field. -/
theorem variation_flat_extension {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:SubsonicVariationIndex) :
    ∃ f:E→ℝ,AllRadialFlat P.W f ∧ ∀ z∈P.V,f z=P.variation Γ z s := by
  have hder {f:E→ℝ} (hf:AllGeneratorFlat P.W f) (a:I):
      ∃ v:E→ℝ,AllRadialFlat P.W v ∧ ∀ z∈P.V,v z=c.regularScaledDerivative Γ a (D 0 f) z := by
    obtain ⟨v,hv,h⟩:=c.flat_chartScaledFrame_derivative hg P.open_U P.W_sub
      (hf.D0_radialFlat P.W_open) a
    refine ⟨v,hv,?_⟩
    intro z hz
    rw [h z hz.1 hz.2,c.regularScaledDerivative_eq P.open_U (hf.D P.W_open 0) hz.1 hz.2 a,
      cylDirection_eq_fderiv]
  cases s with
  | invBasis i j=>
      exact ⟨_,(P.invBasis_flat hg hΩ i j).D0_radialFlat P.W_open,fun _ _=>rfl⟩
  | conn a i j=>
      exact ⟨_,(P.conn_flat hg hΩ a i j).D0_radialFlat P.W_open,fun _ _=>rfl⟩
  | curv i j=>
      exact ⟨_,(P.curv_flat hg hΩ i j).D0_radialFlat P.W_open,fun _ _=>rfl⟩
  | invBasisD a i j=>exact hder (P.invBasis_flat hg hΩ i j) a
  | connD a b i j=>exact hder (P.conn_flat hg hΩ b i j) a
  | curvD a i j=>exact hder (P.curv_flat hg hΩ i j) a

theorem preparedWaveSource_D0_bound {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W) (i:I) (j:Fin 3→I) :
    ∃ C≥0,∀ z∈K,z∈P.V→
      |D 0 (fun y=>(P.jet Γ y).waveRhs i j) z|≤C*SubsonicVariation.l1 (P.variation Γ z) := by
  obtain ⟨C,hC,h⟩:=finiteWaveJet_derivative_bound P.W_open hK hKW (P.jet_smooth hg hΩ)
    (SubsonicWaveJet.waveRhs_smooth i j)
  obtain ⟨M,hM,hMbd⟩:=SubsonicVariation.linearizedJet_compact_bound
    (hK.image_of_continuousOn ((P.jet_smooth hg hΩ).continuousOn.mono hKW))
  refine ⟨C*M,mul_nonneg hC hM,?_⟩
  intro z hz hzV
  have hh:=h z hz
  change |D 0 (fun y=>(P.jet Γ y).waveRhs i j) z|≤C*‖fderiv ℝ (P.jet Γ) z (e 0)‖ at hh
  rw [P.variation_jet_D0 hg hΩ hzV] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hMbd _ ⟨z,hz,rfl⟩ _) hC).trans_eq
    (by ring))

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
