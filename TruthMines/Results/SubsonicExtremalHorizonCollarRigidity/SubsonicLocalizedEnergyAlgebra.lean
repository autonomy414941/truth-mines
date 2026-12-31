/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCurvatureEnergy
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLocalizedEquations
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanAbsorption
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCutoffAbsorptionAlgebra

/-!
# Component mass and derivative energy of the actual compact tests

Every component of the coupled field is retained: curvature,
five scaled curvature derivatives, and the six types of
transported matrix components. The differentiated curvature
cutoff error contains only the undifferentiated curvature field,
which is controlled by its separate overlap mass estimate.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4 PreparedRadialFrame

def variationSplit:SubsonicVariationIndex≃CurvatureIndex⊕((I×CurvatureIndex)⊕TransportedIndex) where
  toFun
    | .curv a b=>.inl (a,b)
    | .curvD i a b=>.inr (.inl (i,a,b))
    | .invBasis a b=>.inr (.inr (.invBasis a b))
    | .conn a b c=>.inr (.inr (.conn a b c))
    | .invBasisD a b c=>.inr (.inr (.invBasisD a b c))
    | .connD a b c d=>.inr (.inr (.connD a b c d))
  invFun
    | .inl (a,b)=>.curv a b
    | .inr (.inl (i,a,b))=>.curvD i a b
    | .inr (.inr q)=>q.toVariation
  left_inv q:=by cases q <;> rfl
  right_inv q:=by
    rcases q with ⟨a,b⟩|⟨i,a,b⟩|q
    · rfl
    · rfl
    · cases q <;> rfl

lemma variation_sum_split (f:SubsonicVariationIndex→ℝ):
    (∑ q:SubsonicVariationIndex,f q)=
      (∑ q:CurvatureIndex,f (.curv q.1 q.2))+
        (∑ i:I,∑ q:CurvatureIndex,f (.curvD i q.1 q.2))+
        (∑ q:TransportedIndex,f q.toVariation):=by
  rw [Fintype.sum_equiv variationSplit f (fun q=>f (variationSplit.symm q)) (fun q=>by simp),
    Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [variationSplit,Equiv.coe_fn_mk,Equiv.symm_mk,add_assoc]
  rw [Fintype.sum_prod_type (fun q:CurvatureIndex=>f (.curv q.1 q.2)),
    Fintype.sum_prod_type (fun q:I×CurvatureIndex=>f (.curvD q.1 q.2.1 q.2.2))]

lemma PreparedRadialFrame.logFieldEnergy_split {S:HorizonShell4}
    {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)
    (Γ:E4→ℝ) (sgn:ℝ) (z:E):
    P.logFieldEnergy Γ sgn z=P.logCurvatureEnergy Γ sgn z+
      (∑ i:I,∑ q:CurvatureIndex,(P.logVariation Γ sgn (.curvD i q.1 q.2) z)^2)+
      (∑ q:TransportedIndex,(P.logVariation Γ sgn q.toVariation z)^2):=
  variation_sum_split _

lemma PreparedRadialFrame.logCurvatureEnergy_le {S:HorizonShell4}
    {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)
    (Γ:E4→ℝ) (sgn:ℝ) (z:E):
    P.logCurvatureEnergy Γ sgn z≤P.logFieldEnergy Γ sgn z:=by
  rw [P.logFieldEnergy_split]
  linarith only [Finset.sum_nonneg (fun i (_:i∈(univ:Finset I))=>
    Finset.sum_nonneg (fun q (_:q∈(univ:Finset CurvatureIndex))=>
      sq_nonneg (P.logVariation Γ sgn (.curvD i q.1 q.2) z))),
    Finset.sum_nonneg (fun q (_:q∈(univ:Finset TransportedIndex))=>
      sq_nonneg (P.logVariation Γ sgn q.toVariation z))]

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem localizedTransportTests {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {phase:ℝ→ℝ} (hp:ContDiff ℝ ∞ phase)
    (T:ℝ) (N:ℕ) (hband:A.spatialBand T N⊆A.P.logSpatialDomain Γ):
    ∃ u:TransportedIndex→CylTestFn (HorizonShell4.period Ω),
      (∀ q,∀ z∈A.P.logDomain Γ,u q z=A.localizedVariation Γ sgn T N phase q.toVariation z) ∧
      (∀ q,∀ z,proj4 z∉A.spatialBand T N→u q z=0):=by
  classical
  choose f hf he hz using fun q:TransportedIndex=>
    A.localizedVariation_extend hg hΩ hs hp T N q.toVariation hband
  exact ⟨fun q=>⟨f q,hf q⟩,he,hz⟩

/-- The phase-corrected scaled derivative of the actual curvature. -/
theorem localizedCurvature_derivative_identity {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (α β ε:ℝ) (hε:0<ε)
    (T:ℝ) (N:ℕ) (us:CurvatureIndex→E→ℝ)
    (hu:∀ q,EqOn (us q) (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) (.curv q.1 q.2)) (A.P.logDomain Γ))
    {z:E} (hz:z∈A.P.logDomain Γ) (q:CurvatureIndex) (a:I):
    let er:=Real.exp (subsonicLogPhase α β ε (z 1))
    let φ:=A.localCutoff T N z
    let slope:=subsonicLogSlope α β ε (z 1)
    er*φ*A.P.logVariation Γ sgn (.curvD a q.1 q.2) z=
      cylScaledPartial a (us q) z-er*(logBasisScale z a*D a (A.localCutoff T N) z)*
        A.P.logVariation Γ sgn (.curv q.1 q.2) z-
        (if a=1 then slope*us q z else 0):=by
  intro er φ slope
  have h:=A.localizedVariation_scaled_derivative hg hΩ hs α β ε hε T N
    (.curv q.1 q.2) (hu q) hz a
  have hD:=A.P.logVariation_curvD hg hΩ A.periodic hs hz a q.1 q.2
  unfold cylScaledPartial
  rw [h,←hD,hu q hz,A.localizedVariation_phase_eq]
  by_cases ha:a=1
  · subst a
    simp only [ite_true,logBasisScale,show (1:I)≠0 by decide,ite_false]
    unfold er φ slope
    ring
  · simp only [ite_eq_right ha]
    unfold er φ
    ring

theorem localized_full_energy_bound {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (α β ε:ℝ) (hε:0<ε)
    (T:ℝ) (N:ℕ) (us:CurvatureIndex→E→ℝ) (ws:TransportedIndex→E→ℝ)
    (hu:∀ q,EqOn (us q) (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) (.curv q.1 q.2)) (A.P.logDomain Γ))
    (hw:∀ q,EqOn (ws q) (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) q.toVariation) (A.P.logDomain Γ))
    {z:E} (hz:z∈A.P.logDomain Γ) {J B:ℝ} (_hB:0≤B) (_hJ:0≤J)
    (ha:1≤subsonicLogSlope α β ε (z 1))
    (hcut:∀ a:I,(logBasisScale z a*D a (A.localCutoff T N) z)^2≤B*J):
    let er:=Real.exp (subsonicLogPhase α β ε (z 1))
    let φ:=A.localCutoff T N z
    let slope:=subsonicLogSlope α β ε (z 1)
    er^2*φ^2*A.P.logFieldEnergy Γ sgn z≤
      16*(∑ q:CurvatureIndex,((∑ a:I,(cylScaledPartial a (us q) z)^2)+slope^2*(us q z)^2))+
        (∑ q:TransportedIndex,(ws q z)^2)+15*B*er^2*J*A.P.logCurvatureEnergy Γ sgn z:=by
  intro er φ slope
  have huu(q:CurvatureIndex):us q z=er*φ*A.P.logVariation Γ sgn (.curv q.1 q.2) z:=by
    rw [hu q hz,A.localizedVariation_phase_eq];unfold er φ;ring
  have hww(q:TransportedIndex):ws q z=er*φ*A.P.logVariation Γ sgn q.toVariation z:=by
    rw [hw q hz,A.localizedVariation_phase_eq];unfold er φ;ring
  have hsquared(q:CurvatureIndex)(a:I):
      (er*φ*A.P.logVariation Γ sgn (.curvD a q.1 q.2) z)^2≤
        3*((cylScaledPartial a (us q) z)^2+slope^2*(us q z)^2+
          B*er^2*J*(A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2):=by
    have he:=A.localizedCurvature_derivative_identity hg hΩ hs α β ε hε T N us hu hz q a
    have h:=cutoff_conjugated_derivative_bound _ _ _ _ he
    have hm:(er*(logBasisScale z a*D a (A.localCutoff T N) z)*
      A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2≤
        B*er^2*J*(A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2:=by
      rw [mul_pow,mul_pow]
      calc
        _≤(er^2*(B*J))*(A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2:=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcut a) (sq_nonneg er)) (sq_nonneg _)
        _=_:=by ring
    have hk:(if a=1 then slope*us q z else 0)^2≤slope^2*(us q z)^2:=by
      split_ifs
      · rw [mul_pow]
      · simpa using mul_nonneg (sq_nonneg slope) (sq_nonneg (us q z))
    exact h.trans (by linarith only [hm,hk])
  have hU(q:CurvatureIndex):(er*φ*A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2≤
      slope^2*(us q z)^2:=by
    rw [←huu]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith only [ha,sq_nonneg (slope-1)])
  have hsum:(∑ a:I,∑ q:CurvatureIndex,(er*φ*A.P.logVariation Γ sgn (.curvD a q.1 q.2) z)^2)
        ≤∑ a:I,∑ q:CurvatureIndex,
        3*((cylScaledPartial a (us q) z)^2+slope^2*(us q z)^2+
          B*er^2*J*(A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2):=
    Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun q _=>hsquared q a
  have hdecomp:
      er^2*φ^2*A.P.logFieldEnergy Γ sgn z=
        (∑ q:CurvatureIndex,(er*φ*A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2)+
        (∑ a:I,∑ q:CurvatureIndex,(er*φ*A.P.logVariation Γ sgn (.curvD a q.1 q.2) z)^2)+
        (∑ q:TransportedIndex,(ws q z)^2):=by
    rw [A.P.logFieldEnergy_split]
    unfold PreparedRadialFrame.logCurvatureEnergy
    simp only [mul_add,Finset.mul_sum,←mul_pow,←hww]
  rw [hdecomp]
  have hUtotal:∑ q:CurvatureIndex,(er*φ*A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2≤
      ∑ q:CurvatureIndex,slope^2*(us q z)^2:=Finset.sum_le_sum fun q _=>hU q
  have hS:0≤∑ q:CurvatureIndex,∑ a:I,(cylScaledPartial a (us q) z)^2:=
    Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hsumEq:
      (∑ a:I,∑ q:CurvatureIndex,
        3*((cylScaledPartial a (us q) z)^2+slope^2*(us q z)^2+
          B*er^2*J*(A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2))=
      3*(∑ q:CurvatureIndex,∑ a:I,(cylScaledPartial a (us q) z)^2)+
      15*(∑ q:CurvatureIndex,slope^2*(us q z)^2)+
      15*B*er^2*J*A.P.logCurvatureEnergy Γ sgn z:=by
    simp_rw [mul_add, Finset.sum_add_distrib, ←Finset.mul_sum]
    rw [Finset.sum_comm (s:=univ) (t:=univ)]
    unfold PreparedRadialFrame.logCurvatureEnergy
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hsumEq] at hsum
  rw [Finset.sum_add_distrib]
  linarith only [hUtotal,hsum,hS]

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
