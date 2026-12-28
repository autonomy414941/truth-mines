/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StrongMultiplicityOne
public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant
import Mathlib.Algebra.Polynomial.Roots

/-! Finite central-character discrepancy from cofinite equality of abelian
base-change Satake parameters. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem scalar_mem_integral (v : FinPlace K) (x : (Place.fin v).Completionˣ)
    (hx : ‖(x : (Place.fin v).Completion)‖=1) :
    Gn.scalar (n+1) x∈finitePlaceIntegralSubgroup (n+1) v := by
  apply mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one
  · intro i j
    change ‖(if i=j then (x:(Place.fin v).Completion) else 0)‖≤1
    split <;> simp [hx]
  · change ‖((Gn.det (Gn.scalar (n+1) x)) : (Place.fin v).Completion)‖=1
    rw [Gn.det_scalar,Units.val_pow_eq_pow_val,norm_pow,hx,one_pow]

private theorem iwasawaDiagonal_scalar (v : FinPlace K) :
    iwasawaDiagonal v (fun _ : Fin (n+1)=>1)=Gn.scalar (n+1) v.uniformizer := by
  apply Units.ext
  ext i j
  by_cases hij : i=j <;> simp [iwasawaDiagonal,Gn.scalar,hij]

private theorem local_central_from_factor (v : FinPlace K)
    (ω : Idele K→*Circle) (α : Fin (n+1)→ℂˣ)
    (W : FinitePlaceGL (n+1) v→ℂ)
    (hW₁ : W 1=1) (hW : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) W)
    (he : HasMinusculeEigenvalues v α W)
    (hω : ∀ u : (Place.fin v).Completionˣ,W (Gn.scalar (n+1) u)=(ω (Idele.single (.fin v) u):ℂ))
    (u : (Place.fin v).Completionˣ) :
    (ω (Idele.single (.fin v) u):ℂ)=(∏ i,(α i:ℂ))^v.ord u := by
  let k := u / v.uniformizer^v.ord u
  have hk : v.ord k=0 := by simp [k,FinPlace.ord_div,FinPlace.ord_zpow]
  have hk' := (v.ord_eq_zero_iff k).mp hk
  have hscalar : Gn.scalar (n+1) k∈finitePlaceIntegralSubgroup (n+1) v := scalar_mem_integral v k hk'
  have hunit : (ω (Idele.single (.fin v) k):ℂ)=1 := by
    rw [←hω]
    simpa only [one_mul,hW₁] using hW.right ⟨_,hscalar⟩ 1
  have hpi := hW.central_one v α he 1
  rw [one_mul,hW₁,mul_one,iwasawaDiagonal_scalar,hω] at hpi
  have hu : u=k*v.uniformizer^v.ord u := by simp [k]
  calc
    _ = (ω (Idele.single (.fin v) k):ℂ)*
        (ω (Idele.single (.fin v) v.uniformizer):ℂ)^v.ord u := by
      conv_lhs=> rw [hu]
      simp [map_mul,map_zpow]
    _ = _ := by rw [hunit,hpi,one_mul]

variable (μ : MeasureTheory.Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "π" => cuspidalSummandAction μ χ S hS
local notation "B" => boundedConstituent χ μ S

/-- A genuine full central character of a closed cuspidal constituent,
including its principal triviality and recovery from native Satake roots. -/
structure CuspConstituentCentralData where
  character : Idele K→*Circle
  continuous : Continuous character
  action : HasCentralAction (E:=S) π (scalarAdelicGL (n+1)) character
  principal : ∀ a : Kˣ,character (Idele.diag a)=1
  satake : ∀ᶠ v : FinPlace K in cofinite,∀ a : SatakeParameter (n+1),
    IsAdelicSatakeParameter (E:=S) π v a→∀ u : (Place.fin v).Completionˣ,
      (character (Idele.single (.fin v) u):ℂ)=(a.eigenvalues.prod:ℂ)^v.ord u

set_option maxHeartbeats 700000 in
/-- Actual cuspidal central character, principal triviality and cofinite
recovery from the unordered native Satake roots. -/
theorem nonempty_cuspConstituentCentralData
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (hmin : IsMinimalCuspidal μ χ S) (hS₀ : S≠⊥) :
    Nonempty (CuspConstituentCentralData μ χ S hS) := by
  obtain ⟨ω,hωc,hω⟩ := cuspConstituent_hasCentralCharacter μ χ hχ S hS hmin hS₀
  obtain ⟨good,hgood,α,W,hW,f,hF,hf⟩ :=
    exists_boundedConstituent_normalizedFactors μ χ S hS hχ hmin hS₀
  have hωf := boundedConstituent_centralLaw μ χ S hS ω hω f
  have hnon : globalWhittakerCoeff f.val.val 1≠0 := by
    change boundedWhittakerAt μ χ S 1 f≠0
    rw [hf]
    exact one_ne_zero
  have hfn := boundedConstituent_ne_zero_at_some_point μ χ S f hf
  refine ⟨⟨ω,hωc,hω,fullCentralCharacter_principal_of_nonzero ω f.val.prop.left_invariant hfn hωf,?_⟩⟩
  filter_upwards [hgood] with v hv a ha u
  let i : good := ⟨v,hv⟩
  obtain ⟨hA,_,hW₁,hWs,hWe⟩ := hW i
  letI : CompleteSpace S := S.isClosed.completeSpace_coe
  letI := ha.1
  obtain ⟨b,_,hb⟩ := existsUnique_adelicSatakeParameter (E:=S) π
    (closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ) S hS
      (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ))
    (cuspConstituent_cyclic μ (Nat.succ_pos n) χ S hS hmin) v
  have he : a=SatakeParameter.ofInducingValues (α i) := (hb a ha).trans (hb _ hA).symm
  have hc (t : (Place.fin v).Completionˣ) :=
    globalWhittaker_factor_centerValue v (globalWhittakerCoeff f.val.val) ω (W i)
      ⟨1,hnon⟩ (globalWhittakerCoeff_central ω hωf)
      (fun g hg x=>(mem_whittakerFactorClosed_iff μ χ S good W f).mp hF i g hg x) t
  rw [he]
  simpa only [SatakeParameter.ofInducingValues,SatakeParameter.eigenvalues,Multiset.prod_coe,
    List.prod_ofFn,Units.coe_prod] using local_central_from_factor v ω (α i) (W i)
      hW₁ hWs hWe hc u

/-- A continuous principal-trivial circle character of positive finite
exponent is an actual finite-order Hecke character valued in the fixed
algebraic closure. -/
theorem exists_hecke_of_finite_exponent (ω : Idele K→*Circle)
    (hc : Continuous ω) (hp : ∀ a : Kˣ,ω (Idele.diag a)=1)
    (d : ℕ) (hd : 0<d) (hpow : ∀ t,ω t^d=1) :
    ∃ η : CFT.Hecke K,∀ t,(η t:ℂ)=(ω t:ℂ) := by
  have hC (t : Idele K) : (ω t:ℂ)^d=1 := by
    exact congrArg (fun z : Circle => (z:ℂ)) (hpow t)
  let f : Idele K→*qbar := {
    toFun := fun t=>⟨(ω t:ℂ),mem_algebraicClosure_iff'.2
      (IsIntegral.of_pow hd ((hC t).symm ▸ isIntegral_one))⟩
    map_one' := by ext; simp
    map_mul' x y := by ext; simp }
  let P : Polynomial ℂ := Polynomial.X^d-Polynomial.C 1
  have hP : P≠0 := Polynomial.X_pow_sub_C_ne_zero hd 1
  have hroot (t : Idele K) : (ω t:ℂ)∈P.rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne hP]
    simp [P,hC]
  let E := P.rootSet ℂ \ ({1}:Set ℂ)
  have hE : E.Finite := (P.rootSet_finite ℂ).subset Set.sdiff_subset
  have he : (f.ker:Set (Idele K)) = (fun t=>(ω t:ℂ)) ⁻¹' Eᶜ := by
    ext t
    change f t=1 ↔ ¬((ω t:ℂ)∈P.rootSet ℂ ∧ (ω t:ℂ)∉({1}:Set ℂ))
    rw [←Subtype.coe_injective.eq_iff]
    simp [f,hroot]
  let C : CFT.Char (Idele K) := ⟨f,he.symm ▸ (continuous_subtype_val.comp hc).isOpen_preimage _ hE.isClosed.isOpen_compl⟩
  refine ⟨⟨C,fun a=>Subtype.ext (by change (ω (Idele.diag a):ℂ)=1; rw [hp]; rfl)⟩,fun _=>rfl⟩

section BaseChangeCenter
variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
variable (e : F≤L)
open scoped IsMulCommutative

/-- Cofinitely all relative ramification indices are one, so the native local-degree
sum is exactly the residue-degree sum, for any extension of number fields. -/
theorem eventually_unramified_degree_sum :
    ∀ᶠ v : FinPlace F in cofinite,
      (letI := incAlg e; ∑ w ∈ Artin.above e v,w.relF (inc e)=Module.finrank F L) := by
  letI := incAlg e
  filter_upwards [FinPlace.eventually_above (inc e) (FinPlace.eventually_relE (inc e))] with v hv
  calc
    _ = ∑ w ∈ Artin.above e v,(Place.fin w).relDeg (inc e) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [FinPlace.relDeg_fin,hv ⟨w,(Artin.mem_above e v).mp hw⟩,one_mul]
    _ = _ := above_relDeg_sum e v

private theorem SatakeParameter.prod_power {m : ℕ} (a : SatakeParameter m) (f : ℕ) :
    (a.pow f).eigenvalues.prod = a.eigenvalues.prod ^ f := by
  rw [SatakeParameter.eigenvalues_pow]
  simpa using (Multiset.prod_map_pow (m:=a.eigenvalues) (f:=id) (n:=f))

/-- Taking the product of the central Satake eigenvalues over the places
above v uses the sum of residue degrees, so no separate choice of a
Frobenius root or uniform residue degree is required. -/
theorem central_power_eq_of_baseChange
    (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w ∈ Artin.above e v,w.relF (inc e)=Module.finrank F L)
    (a b : SatakeParameter (n+1))
    (h : ∀ w ∈ Artin.above e v,a.baseChange (inc e) w=b.baseChange (inc e) w) :
    a.eigenvalues.prod ^ (letI := incAlg e; Module.finrank F L)=
      b.eigenvalues.prod ^ (letI := incAlg e; Module.finrank F L) := by
  letI := incAlg e
  have he (w : FinPlace L) (hw : w∈Artin.above e v) :
      a.eigenvalues.prod ^ w.relF (inc e)=b.eigenvalues.prod ^ w.relF (inc e) := by
    rw [←SatakeParameter.prod_power,←SatakeParameter.prod_power]
    exact congrArg (fun c : SatakeParameter (n+1)=>c.eigenvalues.prod) (h w hw)
  rw [←hdeg,←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl he

theorem exists_hecke_centralRatio_of_matchingBaseChange
    (ω₁ ω₂ : Idele F→*Circle) (hc₁ : Continuous ω₁) (hc₂ : Continuous ω₂)
    (hp₁ : ∀ a : Fˣ,ω₁ (Idele.diag a)=1) (hp₂ : ∀ a : Fˣ,ω₂ (Idele.diag a)=1)
    (a b : FinPlace F→SatakeParameter (n+1))
    (h₁ : ∀ᶠ v : FinPlace F in cofinite,∀ u : (Place.fin v).Completionˣ,
      (ω₁ (Idele.single (.fin v) u):ℂ)=((a v).eigenvalues.prod:ℂ)^v.ord u)
    (h₂ : ∀ᶠ v : FinPlace F in cofinite,∀ u : (Place.fin v).Completionˣ,
      (ω₂ (Idele.single (.fin v) u):ℂ)=((b v).eigenvalues.prod:ℂ)^v.ord u)
    (h : ∀ᶠ v : FinPlace F in cofinite,
      (letI := incAlg e; ∑ w ∈ Artin.above e v,w.relF (inc e)=Module.finrank F L) ∧
      ∀ w∈Artin.above e v,(a v).baseChange (inc e) w=(b v).baseChange (inc e) w) :
    ∃ η : CFT.Hecke F,∀ t,(η t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ) := by
  letI := incAlg e
  let d := Module.finrank F L
  have hd : 0<d := Module.finrank_pos
  have hpow : ω₁^d=ω₂^d := by
    apply fullCentralCharacter_eq_of_eventually_good
      (ω₁^d) (ω₂^d) (hc₁.pow _) (hc₂.pow _) (fun t=>by simp [hp₁]) (fun t=>by simp [hp₂])
    filter_upwards [h₁,h₂,h] with v ha hb hev u
    have he := congrArg (fun z : ℂˣ=>(z:ℂ)) (central_power_eq_of_baseChange e v hev.1 (a v) (b v) hev.2)
    apply Circle.ext
    change (ω₁ (Idele.single (.fin v) u):ℂ)^d=(ω₂ (Idele.single (.fin v) u):ℂ)^d
    rw [ha,hb]
    have hcomm (x : ℂ) : (x^v.ord u)^d=(x^d)^v.ord u := by
      simp only [←zpow_natCast,←_root_.zpow_mul]
      rw [mul_comm]
    rw [hcomm,hcomm]
    exact congrArg (fun z : ℂ=>z^v.ord u) (by
      simpa only [Units.val_pow_eq_pow_val] using he)
  let ξ := ω₁*ω₂⁻¹
  obtain ⟨η,hη⟩ := exists_hecke_of_finite_exponent ξ (hc₁.mul hc₂.inv)
    (fun t=>by simp [ξ,hp₁,hp₂]) d hd (fun t=>by
      change (ω₁ t*(ω₂ t)⁻¹)^d=1
      rw [mul_pow,inv_pow,show ω₁ t^d=ω₂ t^d from congrFun (congrArg DFunLike.coe hpow) t,mul_inv_cancel])
  refine ⟨η,fun t=>?_⟩
  rw [hη]
  change (ω₁ t:ℂ)*((ω₂ t)⁻¹:Circle)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)
  rw [Circle.coe_inv_eq_conj]
  rfl
end BaseChangeCenter

end TruthMines.Core.NumberTheory.Automorphic.Global

