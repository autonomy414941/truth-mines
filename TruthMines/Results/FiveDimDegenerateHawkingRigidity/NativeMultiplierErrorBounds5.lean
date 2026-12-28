/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierSpatialCommutator5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierMetricDerivative5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeSliceFamily_radial_small4 {ι : Type*} [Fintype ι]
    (S : CompactT2HorizonShell3) {f : ι→Vec4→ℝ} (hf : ∀ i,ContDiffOn ℝ ∞ (f i) S.U_shell) :
    ∃ C≥1,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ i,
      |fderiv ℝ (f i) X (nativeEulerRadial4 S X)|≤C*|S.r_fn X| := by
  choose C hC hb using fun i=>nativeSliceRadialDerivative_small4 S (hf i)
  have hs:0≤∑ i,C i:=Finset.sum_nonneg fun i _=>hC i
  refine ⟨1+∑ i,C i,by linarith,fun X hx hr i=>?_⟩
  exact (hb i X hx hr).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun k _=>hC k) (Finset.mem_univ i)).trans (by linarith)) (abs_nonneg _))

lemma nativeAbs_sub_le (x y : ℝ) : |x-y|≤|x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

lemma nativeAbs_mul_small {x y C D r : ℝ} (hC : 0≤C) (hx : |x|≤C)
    (hy : |y|≤D*r) : |x*y|≤C*D*r := by
  rw [abs_mul,mul_assoc]
  exact mul_le_mul hx hy (abs_nonneg _) hC

lemma nativeAbs_sum_small {ι : Type*} [Fintype ι] {x : ι→ℝ} {C r : ℝ}
    (hx : ∀ i,|x i|≤C*r) : |∑ i,x i|≤(Fintype.card ι:ℝ)*C*r := by
  calc
    _≤∑ i,|x i| :=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _ : ι,C*r:=Finset.sum_le_sum fun i _=>hx i
    _=_:=by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem nativeMultiplierSpatialCommError_small4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ i j,
      |nativeMultiplierSpatialCommError4 S g H i j X|≤C*|S.r_fn X| := by
  intro H
  let E:=nativeMultiplierCoefficientError4 S g H
  obtain ⟨C,hC,hb⟩:=nativeMultiplierCoefficientError_small4 D hΩ hsub hAs hBs hA hB
  change ∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ i j,
    |E i X|≤C*|S.r_fn X|∧|fderiv ℝ (E i) X (nativeReferenceSpatialDirection4 S g (basisVec4 j) X)|≤C*|S.r_fn X| at hb
  obtain ⟨K,hK,hk⟩:=nativeSliceFamily_compact_bound4 S
    (f:=fun p : Fin 4×Fin 4×Fin 4=>fun X=>nativeSpatialBracketCoefficient4 S (basisVec4 p.1) (basisVec4 p.2.1) (retractSection S X) p.2.2)
    (fun p=>((proj4CLM p.2.2).contDiff.comp_contDiffOn
      ((nativeSpatialBracketCoefficient_smooth4 S _ _).comp (retractSection_smooth S) (fun _ hx=>(retractSection_mem S hx).1))).continuousOn)
  refine ⟨C+4*K*C,by positivity,fun X hx hr i j=>?_⟩
  refine Fin.cases ?_ (fun j=>?_) j
  · rw [nativeMultiplierSpatialCommError_zero4]
    exact (hb X hx hr 0 i).2.trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (by linarith : 0≤4*K) hC] : C≤C+4*K*C) (abs_nonneg _))
  · rw [nativeMultiplierSpatialCommError_succ4]
    have hsum : |∑ l : Fin 4,E l.succ X*nativeSpatialBracketCoefficient4 S
        (basisVec4 i) (basisVec4 l) (retractSection S X) j|≤4*K*C*|S.r_fn X| := by
      have h := nativeAbs_sum_small (ι:=Fin 4) (C:=K*C) (r:=|S.r_fn X|)
        (x:=fun l=>E l.succ X*nativeSpatialBracketCoefficient4 S (basisVec4 i) (basisVec4 l) (retractSection S X) j)
        (fun l=>by rw [mul_comm]; exact nativeAbs_mul_small (by linarith : 0≤K) (hk X hx hr (i,l,j)) (hb X hx hr l.succ i).1)
      simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_assoc] using h
    exact (abs_add_le _ _).trans (by nlinarith only [(hb X hx hr j.succ i).2,hsum])

lemma nativeInverseRadius_small4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {X : Vec4}
    (hx : X∈nativeSignedShell4 S) {L C Γ : ℝ}
    (hL : |L|≤C*|S.r_fn X| ^2) (hΓ : collingFactor4 S g X≤Γ) :
    |(calR4 S g X)⁻¹*L|≤Γ*C*|S.r_fn X| := by
  have hr : 0 < |S.r_fn X| :=abs_pos.mpr hx.2
  have hp:=collingFactor4_pos S g X
  rw [calR4,inv_div,abs_mul,abs_div,abs_of_pos hp]
  have h₁ : collingFactor4 S g X/|S.r_fn X| *|L|≤
      (Γ/|S.r_fn X|)*(C*|S.r_fn X| ^2):=
    mul_le_mul (div_le_div_of_nonneg_right hΓ hr.le) hL (abs_nonneg _) (div_nonneg (hp.le.trans hΓ) hr.le)
  apply h₁.trans
  field_simp [hr.ne']
  ring_nf
  exact le_rfl

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

