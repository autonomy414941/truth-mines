/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.AllRankWhittakerUnfolding

/-! # Genuine mirabolic to unipotent quotient for parameterized cusp forms -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical NNReal ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {n : ℕ} {K : Type*} [Field K] [NumberField K]
local notation "G" => normOneGL (n+1) K
local notation "A" => AdelicGL (n+1) K
variable {X : Type*} [TopologicalSpace X]
variable (j : normOneGL (n+1) K→X)
variable (φ ψ : X→AdelicGL (n+1) K→ℂ)
variable (w : normOneGL (n+1) K→ℂ)
variable (hj : Continuous j)
variable (hjI : ∀ u : normOneGL (n+1) K,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,j (u*g)=j g)
variable (hφc : Continuous (Function.uncurry φ)) (hψc : Continuous (Function.uncurry ψ))
variable (hφ : ∀ x,IsCuspidalAutomorphicFunction (φ x))
variable (hψ : ∀ x,IsCuspidalAutomorphicFunction (ψ x))
variable (hwc : Continuous w)
variable (hw : ∀ u : normOneGL (n+1) K,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,w (u*g)=w g)
local notation "terminal" => fun g=>φ (j g) (Subtype.val g)*starRingEnd ℂ (ψ (j g) (Subtype.val g))*w g
local notation "diagTerminal" => fun φ g=>‖φ (j g) (Subtype.val g)*starRingEnd ℂ (φ (j g) (Subtype.val g))*w g‖ₑ

include hjI hφ hψ hw in
private theorem terminalFamilyPair_integral (μ : Measure G) [μ.IsHaarMeasure] :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
      whittakerPairStage (n+1) (φ (j g)) (ψ (j g)) w g ∂μ)=
      ∫ g in mirabolicDomain n K,terminal g ∂μ := by
  let J : Subgroup G := rationalWhittakerNormOne (K:=K) (le_refl (n+1))
  have hInv (u : J) (g : G) :
      whittakerPairStage (n+1) (φ (j (u.val*g))) (ψ (j (u.val*g))) w (u.val*g)=
        whittakerPairStage (n+1) (φ (j g)) (ψ (j g)) w g := by
    rw [hjI _ (mem_mirabolic_rationalWhittakerNormOne (le_refl (n+1)) u) g]
    exact whittakerPairStage_rational_invariant (le_refl (n+1))
      (hφ (j g)).left_invariant (hψ (j g)).left_invariant hw u g
  have hd := isFundamentalDomain_exactDomain J μ
  have hd' : IsFundamentalDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1)))
      (mirabolicDomain n K) μ := by
    rw [rationalWhittakerNormOne_end_succ]
    exact isFundamentalDomain_mirabolicDomain μ
  rw [hd.setIntegral_eq hd' hInv]
  simp only [whittakerPairStage,columnWhittakerPeriod_end]

include hjI hφ hw in
private theorem terminalFamilyDiag_lintegral (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
      whittakerPairStageDiagonal (n+1) (φ (j g)) w g ∂μ)=
      ∫⁻ g in mirabolicDomain n K,diagTerminal φ g ∂μ := by
  let J : Subgroup G := rationalWhittakerNormOne (K:=K) (le_refl (n+1))
  have hInv (u : J) (g : G) :
      whittakerPairStageDiagonal (n+1) (φ (j (u.val*g))) w (u.val*g)=
        whittakerPairStageDiagonal (n+1) (φ (j g)) w g := by
    simp only [←whittakerPairStage_diag_enorm]
    rw [hjI _ (mem_mirabolic_rationalWhittakerNormOne (le_refl (n+1)) u) g]
    exact congrArg enorm (whittakerPairStage_rational_invariant (le_refl (n+1))
      (hφ (j g)).left_invariant (hφ (j g)).left_invariant hw u g)
  have hd := isFundamentalDomain_exactDomain J μ
  have hd' : IsFundamentalDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1)))
      (mirabolicDomain n K) μ := by
    rw [rationalWhittakerNormOne_end_succ]
    exact isFundamentalDomain_mirabolicDomain μ
  rw [hd.setLIntegral_eq hd' _ hInv]
  simp only [←whittakerPairStage_diag_enorm,whittakerPairStage,columnWhittakerPeriod_end]

include hj hjI hφc hψc hφ hψ hwc hw in
theorem whittakerFamilyPair_mirabolic_to_quotient (μ : Measure G) [μ.IsHaarMeasure]
    (hD₁ : (∫⁻ g in mirabolicDomain n K,diagTerminal φ g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in mirabolicDomain n K,diagTerminal ψ g ∂μ)<⊤) :
    (∫ g in mirabolicDomain n K,terminal g ∂μ)=
      ∫ q : G⧸adelicUnipotentNormOne (n+1) K,
        (globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val*
          starRingEnd ℂ (globalWhittakerCoeff (ψ (j q.out⁻¹)) q.out⁻¹.val))*w q.out⁻¹
        ∂unipotentQuotientMeasure μ := by
  have hd₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
      whittakerPairStageDiagonal (n+1) (φ (j g)) w g ∂μ)<⊤ := by
    rw [terminalFamilyDiag_lintegral j φ w hjI hφ hw μ]; exact hD₁
  have hd₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
      whittakerPairStageDiagonal (n+1) (ψ (j g)) w g ∂μ)<⊤ := by
    rw [terminalFamilyDiag_lintegral j ψ w hjI hψ hw μ]; exact hD₂
  calc
    _ = ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
        whittakerPairStage (n+1) (φ (j g)) (ψ (j g)) w g ∂μ :=
      (terminalFamilyPair_integral j φ ψ w hjI hφ hψ hw μ).symm
    _ = ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n+1)),
        whittakerPairStage 1 (φ (j g)) (ψ (j g)) w g ∂μ :=
      (whittakerFamilyPair_induction j φ ψ w hj hjI hφc hψc hφ (fun x=>(hψ x).left_invariant) hwc hw (le_refl (n+1)) μ hd₁ hd₂).symm
    _ = _ :=
      whittakerFamilyPair_one_to_adelicQuotient j φ ψ w hj hjI hφc hψc
        (fun x=>(hφ x).left_invariant) (fun x=>(hψ x).left_invariant) hwc hw
        (by omega : 1≤n+1) μ

include hj hjI hφc hφ hwc hw in
theorem whittakerFamilyDiag_mirabolic_to_quotient (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ g in mirabolicDomain n K,diagTerminal φ g ∂μ)=
      ∫⁻ q : G⧸adelicUnipotentNormOne (n+1) K,
        ENNReal.ofReal (‖globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val‖^2*‖w q.out⁻¹‖)
        ∂unipotentQuotientMeasure μ := by
  calc
    _ = ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
        whittakerPairStageDiagonal (n+1) (φ (j g)) w g ∂μ :=
      (terminalFamilyDiag_lintegral j φ w hjI hφ hw μ).symm
    _ = ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n+1)),
        whittakerPairStageDiagonal 1 (φ (j g)) w g ∂μ :=
      (whittakerFamilyDiag_induction j φ w hj hjI hφc hφ hwc hw (le_refl (n+1)) μ).symm
    _ = _ := by
      have h := lintegral_whittakerFamilyPair_eq_stageOne j φ φ w hj hjI hφc hφc
        (fun x=>(hφ x).left_invariant) (fun x=>(hφ x).left_invariant) hwc hw
        (by omega : 1≤n+1) μ
      calc
        _ = ∫⁻ q : G⧸adelicUnipotentNormOne (n+1) K,
            ‖(globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val*
              starRingEnd ℂ (globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val))*w q.out⁻¹‖ₑ
              ∂unipotentQuotientMeasure μ := by
                simpa only [whittakerPairStage_diag_enorm] using h.symm
        _ = _ := by
          apply lintegral_congr
          intro q
          rw [←ofReal_norm]
          simp [pow_two,norm_mul]

/-- Joint continuity of the genuine quotient integrand, including
both the mirabolic-invariant row parameter and the external idelic
variable. The chosen quotient representatives need not be continuous. -/
theorem continuous_whittakerFamilyQuotient_pair {T : Type*} [TopologicalSpace T]
    (J : normOneGL (n+1) K×T→X) (hJ : Continuous J)
    (hJI : ∀ (t : T) (u : G),u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,J (u*g,t)=J (g,t))
    (W : normOneGL (n+1) K×T→ℂ) (hW : Continuous W)
    (hWI : ∀ (t : T) (u : G),u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,W (u*g,t)=W (g,t))
    (hφc : Continuous (Function.uncurry φ)) (hψc : Continuous (Function.uncurry ψ))
    (hφ : ∀ x,IsLeftRationalGLInvariant (φ x))
    (hψ : ∀ x,IsLeftRationalGLInvariant (ψ x)) :
    Continuous (fun p : (G⧸adelicUnipotentNormOne (n+1) K)×T=>
      (globalWhittakerCoeff (φ (J (p.1.out⁻¹,p.2))) p.1.out⁻¹.val*
        starRingEnd ℂ (globalWhittakerCoeff (ψ (J (p.1.out⁻¹,p.2))) p.1.out⁻¹.val))*W (p.1.out⁻¹,p.2)) := by
  let H : Subgroup G := adelicUnipotentNormOne (n+1) K
  let P (g : G) (t : T) : ℂ := whittakerPairStage 1 (φ (J (g,t))) (ψ (J (g,t)))
      (fun g=>W (g,t)) g
  let F (q : G⧸H) (t : T) : ℂ :=
    (globalWhittakerCoeff (φ (J (q.out⁻¹,t))) q.out⁻¹.val*
      starRingEnd ℂ (globalWhittakerCoeff (ψ (J (q.out⁻¹,t))) q.out⁻¹.val))*W (q.out⁻¹,t)
  have hp₁ := (continuous_columnWhittakerPeriod_family 1 hφc).comp
    (hJ.prodMk (continuous_subtype_val.comp continuous_fst))
  have hp₂ := (continuous_columnWhittakerPeriod_family 1 hψc).comp
    (hJ.prodMk (continuous_subtype_val.comp continuous_fst))
  have hP : Continuous (Function.uncurry P) :=
    (hp₁.mul (continuous_star.comp hp₂)).mul hW
  have hInv (u : H) (g : G) (t : T) : P (u.val*g) t=P g t := by
    have he : H=(radicalNormOne (K:=K) (afterColumns (n+1) 1)).range := by
      rw [afterColumns_one]
    let v : (radicalNormOne (K:=K) (afterColumns (n+1) 1)).range :=
      ⟨u.val,he ▸ u.property⟩
    unfold P
    rw [hJI t _ (mem_mirabolic_radicalNormOne 1 v) g]
    exact whittakerPairStage_one_radical_invariant (hφ (J (g,t))) (hψ (J (g,t))) (hWI t) u g
  have hRep (g : G) (t : T) : F (inverseCoset H g) t=P g t := by
    let q:=inverseCoset H g
    obtain ⟨u,hu⟩ := (inverseCoset_eq_iff H g q.out⁻¹).mp (by simp [q])
    change F q t=P g t
    unfold F
    rw [←columnWhittakerPeriod_one,←columnWhittakerPeriod_one]
    change P q.out⁻¹ t=P g t
    rw [hu,hInv]
  change Continuous (Function.uncurry F)
  have hc : IsOpenQuotientMap (inverseCoset H : G→G⧸H) :=
    ⟨inverseCoset_surj H,continuous_inverseCoset H,isOpenMap_inverseCoset H⟩
  apply (hc.prodMap (IsOpenQuotientMap.id (X:=T))).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : G×T=>F (inverseCoset H p.1) p.2)
  simp only [hRep]
  exact hP

end TruthMines.Core.NumberTheory.Automorphic.Global
end
