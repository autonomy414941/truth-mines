/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.GlobalEulerProduct

/-! # Eulerian zeta integrals for genuine cuspidal spectrum constituents -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.RepresentationTheory
open scoped Classical ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "G₁" => normOneGL (n+1) K

set_option maxHeartbeats 1200000 in
/-- Genuine nonzero irreducible cuspidal constituents with finite-order
central-character ratio admit rapid Petersson representatives whose
actual Rankin--Selberg zeta integral is Eulerian. All unramified
Whittaker factors and Satake parameters are obtained from the
representations themselves; no global factorization premise is used. -/
theorem cuspidalConstituents_exists_euler_product
    (μ : Measure G₁) [μ.IsHaarMeasure]
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
    (T : RestrictedTest (Fin (n+1)) K)
    (χ₁ χ₂ : Multiplicative ℝ→*Circle)
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
    (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥)
    (ω : CFT.Hecke K) (ω₁ ω₂ : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) (cuspidalSummandAction μ χ₁ S₁ hS₁)
      (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) (cuspidalSummandAction μ χ₂ S₂ hS₂)
      (scalarAdelicGL (n+1)) ω₂)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)) :
    ∃ (f : squareCuspWithCharacter χ₁ μ) (g : squareCuspWithCharacter χ₂ μ)
      (hmf : HasQuotientHeightMoments μ f.val.val.val)
      (hmg : HasQuotientHeightMoments μ g.val.val.val),
      cuspidalPeterssonVector χ₁ μ f∈S₁ ∧ cuspidalPeterssonVector χ₁ μ f≠0 ∧
      cuspidalPeterssonVector χ₂ μ g∈S₂ ∧ cuspidalPeterssonVector χ₂ μ g≠0 ∧
      ∃ (S : Finset (FinPlace K)) (a b : FinPlace K→SatakeParameter (n+1)),
        (∀ v∉S,IsAdelicSatakeParameter (E:=S₁) (cuspidalSummandAction μ χ₁ S₁ hS₁) v (a v) ∧
          IsAdelicSatakeParameter (E:=S₂) (cuspidalSummandAction μ χ₂ S₂ hS₂) v (b v)) ∧
        ∀ s : ℂ, 2 * (((n+1)+(n+1)*(n+1)+1 : ℕ):ℝ)+1<s.re →
          Integrable (exceptionalWhittakerKernel S T f.val.val.val g.val.val.val s)
            (exceptionalWhittakerMeasure S μC) ∧
          globalRankinSelberg T.eval ω (GlobalRapidInput.ofCusp μ f.val hmf)
            (GlobalRapidInput.ofCusp μ g.val hmg) s =
              (rankinSelbergHaarNormalization μ μC).toReal •
              ((∫ z,exceptionalWhittakerKernel S T f.val.val.val g.val.val.val s z
                ∂exceptionalWhittakerMeasure S μC) *
                partialRankinSelbergL S a (fun v=>(b v).reciprocal) s) ∧
          partialRankinSelbergL S a (fun v=>(b v).reciprocal) s≠0 := by
  obtain ⟨f,A,hA,hf,hf0,hmf,_,α₀,W₀,hW₀,hF₀,_⟩ :=
    cuspConstituent_exists_intrinsicWhittakerFactorization μ χ₁ hχ₁ S₁ hS₁ hmin₁ hS₁₀
  obtain ⟨g,B,hB,hg,hg0,hmg,_,β₀,V₀,hV₀,hG₀,_⟩ :=
    cuspConstituent_exists_intrinsicWhittakerFactorization μ χ₂ hχ₂ S₂ hS₂ hmin₂ hS₂₀
  have hgood : ∀ᶠ v : FinPlace K in cofinite,
      v∈A ∧ v∈B ∧ T.fin v=basicVec (Fin (n+1)) v ∧
        (Place.fin v).dx (Place.fin v).subring=1 := by
    filter_upwards [hA,hB,T.standard,Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K:=K))]
      with v ha hb ht hd
    exact ⟨ha,hb,ht,hd⟩
  let hbad := eventually_cofinite.mp hgood
  let S := hbad.toFinset
  have hS (v : FinPlace K) (hv : v∉S) :
      v∈A ∧ v∈B ∧ T.fin v=basicVec (Fin (n+1)) v ∧
        (Place.fin v).dx (Place.fin v).subring=1 := by
    by_contra hn
    exact hv (hbad.mem_toFinset.mpr hn)
  let I := {v : FinPlace K // v∉S}
  let iA (v : I) : A := ⟨v.val,(hS v.val v.property).1⟩
  let iB (v : I) : B := ⟨v.val,(hS v.val v.property).2.1⟩
  let α (v : I) := α₀ (iA v)
  let β (v : I) := β₀ (iB v)
  let W (v : I) := W₀ (iA v)
  let V (v : I) := V₀ (iB v)
  let a (v : FinPlace K) := if hv:v∉S then SatakeParameter.ofInducingValues (α ⟨v,hv⟩)
    else SatakeParameter.ofInducingValues (fun _ : Fin (n+1)=>1)
  let b (v : FinPlace K) := if hv:v∉S then SatakeParameter.ofInducingValues (β ⟨v,hv⟩)
    else SatakeParameter.ofInducingValues (fun _ : Fin (n+1)=>1)
  have ha (v : I) : SatakeParameter.ofInducingValues (α v)=a v.val := by simp [a,v.property]
  have hb (v : I) : SatakeParameter.ofInducingValues (β v)=b v.val := by simp [b,v.property]
  have hA' (v : I) : IsAdelicSatakeParameter (E:=S₁) (cuspidalSummandAction μ χ₁ S₁ hS₁)
      v.val (a v.val) := by rw [←ha v]; exact (hW₀ (iA v)).1
  have hB' (v : I) : IsAdelicSatakeParameter (E:=S₂) (cuspidalSummandAction μ χ₂ S₂ hS₂)
      v.val (b v.val) := by rw [←hb v]; exact (hV₀ (iB v)).1
  have hc₁ := fixedCusp_centralLaw_of_scalarAction μ χ₁ f ω₁
    (fun t=>congrArg Subtype.val (hω₁ t ⟨cuspidalPeterssonVector χ₁ μ f,hf⟩))
  have hc₂ := fixedCusp_centralLaw_of_scalarAction μ χ₂ g ω₂
    (fun t=>congrArg Subtype.val (hω₂ t ⟨cuspidalPeterssonVector χ₂ μ g,hg⟩))
  have hu₁ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁ hS₁
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₁)
  have hu₂ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂ hS₂
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₂)
  refine ⟨f,g,hmf,hmg,hf,hf0,hg,hg0,S,a,b,fun v hv=>⟨hA' ⟨v,hv⟩,hB' ⟨v,hv⟩⟩,?_⟩
  intro s hs
  exact globalRankinSelberg_partial_euler_product μC S T
    (fun v hv=>(hS v hv).2.2.1) (fun v hv=>(hS v hv).2.2.2)
    ω (GlobalRapidInput.ofCusp μ f.val hmf) (GlobalRapidInput.ofCusp μ g.val hmg)
    f.val.val.property g.val.val.property.continuous ω₁ ω₂ hc₁ hc₂ hω W V
    (fun v=>(hW₀ (iA v)).2.2.2.1) (fun v=>(hV₀ (iB v)).2.2.2.1)
    (fun v=>(hW₀ (iA v)).2.2.1) (fun v=>(hV₀ (iB v)).2.2.1)
    (fun v=>hF₀ (iA v)) (fun v=>hG₀ (iB v))
    hu₁ hu₂ a b α β ha hb hA' hB' (fun v=>(hW₀ (iA v)).2.1)
    (fun v=>(hW₀ (iA v)).2.2.2.2) (fun v=>(hV₀ (iB v)).2.2.2.2) s hs

end TruthMines.Core.NumberTheory.Automorphic.Global
end
