/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalDeterminantConstituent
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.FibreEulerProduct
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalPartialPoleDichotomy

/-! The genuine global pole-counting step in Arthur--Clozel III.3.1. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix Filter Set Topology MeasureTheory
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open scoped Classical IsMulCommutative
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {F L : IntermediateField ℚ ℂ} [hF : NumberField F] [hL : NumberField L]
variable (e : F≤L) [letI := incAlg e; IsGalois F L]
  [letI := incAlg e; IsMulCommutative Gal(L/F)]
variable {n : ℕ}
variable (μ : Measure (normOneGL (n+1) F)) [hμ : μ.IsHaarMeasure]
variable (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "π₁" => cuspidalSummandAction μ χ₁ S₁ hS₁
local notation "π₂" => cuspidalSummandAction μ χ₂ S₂ hS₂
local notation "C" => heckeBaseChangeKer e

set_option maxHeartbeats 600000 in
include μC in
/-- The global pole-counting argument for actual cofinite cuspidal parameters,
with the finite-order central ratio supplied separately. -/
theorem cuspidalConstituents_recognition_from_parameters
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal μ χ₁ S₁) (hmin₂ : IsMinimalCuspidal μ χ₂ S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥)
    (a b : FinPlace F → SatakeParameter (n+1)) (E₀ : Finset (FinPlace F))
    (ha : ∀ v∉E₀, IsAdelicSatakeParameter (E:=S₁) π₁ v (a v))
    (hb : ∀ v∉E₀, IsAdelicSatakeParameter (E:=S₂) π₂ v (b v))
    (hdeg : ∀ v∉E₀, letI := incAlg e; ∑ w∈Artin.above e v,w.relF (inc e)=Module.finrank F L)
    (hm : ∀ v∉E₀, ∀ w∈Artin.above e v,(a v).baseChange (inc e) w=(b v).baseChange (inc e) w)
    (ω₁ ω₂ : Idele F→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂)
    (ξ : CFT.Hecke F) (hξ : ∀ t,(ξ t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)) :
    ∃ η : C,χ₁=χ₂ ∧ heckeDetTwistConstituent μ η.val S₁=S₂ := by
  letI := incAlg e
  let σ : ℝ := ((n+1+(n+1)*(n+1)+1:ℕ):ℝ)
  let T (η : C) := heckeDetTwistConstituent μ η.val S₁
  have hT (η : C) : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) (T η) :=
    heckeDetTwistConstituent_invariant μ χ₁ η.val S₁ hS₁
  have hTmin (η : C) : IsMinimalCuspidal μ χ₁ (T η) := heckeDetTwistConstituent_minimal μ χ₁ η.val S₁ hmin₁
  have hT₀ (η : C) : T η≠⊥ := heckeDetTwistConstituent_ne_bot μ η.val S₁ hS₁₀
  let Ω (η : C) := heckeCircle η.val^(n+1)*ω₁
  have hΩ (η : C) : HasCentralAction (E:=T η) (cuspidalSummandAction μ χ₁ (T η) (hT η))
      (scalarAdelicGL (n+1)) (Ω η) := heckeDetTwistConstituent_fullCenter μ χ₁ η.val S₁ hS₁ ω₁ hω₁
  have hΩ₁ (η : C) (t : Idele F) : ((η.val^(n+1)) t:ℂ)=((Ω η) t:ℂ)*star (ω₁ t:ℂ) := by
    rw [CFT.Hecke.pow_apply]
    push_cast
    change (η.val t:ℂ)^(n+1)=(η.val t:ℂ)^(n+1)*(ω₁ t:ℂ)*star (ω₁ t:ℂ)
    have hone : (ω₁ t:ℂ)*star (ω₁ t:ℂ)=1 := by
      rw [Complex.star_def]
      simpa only [Circle.norm_coe,one_pow,Complex.ofReal_one] using
        Complex.mul_conj' (ω₁ t:ℂ)
    rw [mul_assoc,hone,mul_one]
  have hΩ₂ (η : C) (t : Idele F) : ((η.val^(n+1)*ξ) t:ℂ)=((Ω η) t:ℂ)*star (ω₂ t:ℂ) := by
    rw [CFT.Hecke.mul_apply,CFT.Hecke.pow_apply]
    push_cast
    change (η.val t:ℂ)^(n+1)*(ξ t:ℂ)=(η.val t:ℂ)^(n+1)*(ω₁ t:ℂ)*star (ω₂ t:ℂ)
    rw [hξ,mul_assoc]
  have htw (η : C) (v : FinPlace F) (hv : v∉E₀) :
      IsAdelicSatakeParameter (E:=T η) (cuspidalSummandAction μ χ₁ (T η) (hT η))
        v (totalHeckeTwist a η.val v) := by
    have hη := unramified_of_mem_heckeBaseChangeKer e v (hdeg v hv) η
    simpa only [totalHeckeTwist,dif_pos hη] using
      heckeDetTwistConstituent_satake μ χ₁ η.val S₁ hS₁ v hη (a v) (ha v hv)

  have hsC (η : C) := cuspidalConstituents_partialL_exact_order_on_cofinal (μC:=μC)
    μ χ₁ χ₁ (T η) S₁ (hT η) hS₁ hc₁ hc₁ (hTmin η) hmin₁ (hT₀ η) hS₁₀
    E₀ (η.val^(n+1)) (Ω η) ω₁ (hΩ η) hω₁ (hΩ₁ η)
  have hcC (η : C) := cuspidalConstituents_partialL_exact_order_on_cofinal (μC:=μC)
    μ χ₁ χ₂ (T η) S₂ (hT η) hS₂ hc₁ hc₂ (hTmin η) hmin₂ (hT₀ η) hS₂₀
    E₀ (η.val^(n+1)*ξ) (Ω η) ω₂ (hΩ η) hω₂ (hΩ₂ η)
  choose Bs hBs hsCont using hsC
  choose Bc hBc hcCont using hcC
  let E := E₀ ∪ (Finset.univ.biUnion Bs) ∪ (Finset.univ.biUnion Bc)
  have hE₀E : E₀⊆E := by intro v hv; simp [E,hv]
  have hBsE (η : C) : Bs η⊆E := by
    intro v hv
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨η,Finset.mem_univ _,hv⟩
  have hBcE (η : C) : Bc η⊆E := by
    intro v hv
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨η,Finset.mem_univ _,hv⟩
  choose Rs hRs hsord using (fun η : C=>hsCont η E (hBsE η))
  choose Rc hRc hcord using (fun η : C=>hcCont η E (hBcE η))
  have hgoodE (v : FinPlace F) (hv : v∉E) : v∉E₀ :=
    fun he=>hv (hE₀E he)
  have hwE (η : C) (v : FinPlace F) (hv : v∉E) :=
    htw η v (fun he=>hv (hE₀E he))
  have hsa (η : C) (v : FinPlace F) (hv : v∉E) :
      (Rs η).a v=totalHeckeTwist a η.val v :=
    unique_cuspConstituent_parameter μ χ₁ (T η) (hT η) (hTmin η) v _ _
      ((Rs η).satake₁ v (by rw [hRs]; exact hv)) (hwE η v hv)
  have hsb (η : C) (v : FinPlace F) (hv : v∉E) : (Rs η).b v=a v :=
    unique_cuspConstituent_parameter μ χ₁ S₁ hS₁ hmin₁ v _ _
      ((Rs η).satake₂ v (by rw [hRs]; exact hv)) (ha v (hgoodE v hv))
  have hca (η : C) (v : FinPlace F) (hv : v∉E) :
      (Rc η).a v=totalHeckeTwist a η.val v :=
    unique_cuspConstituent_parameter μ χ₁ (T η) (hT η) (hTmin η) v _ _
      ((Rc η).satake₁ v (by rw [hRc]; exact hv)) (hwE η v hv)
  have hcb (η : C) (v : FinPlace F) (hv : v∉E) : (Rc η).b v=b v :=
    unique_cuspConstituent_parameter μ χ₂ S₂ hS₂ hmin₂ v _ _
      ((Rc η).satake₂ v (by rw [hRc]; exact hv)) (hb v (hgoodE v hv))
  have hu₁ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁ hS₁
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₁)
  have hu₂ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂ hS₂
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₂)
  have huT (η : C) := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₁) (T η) (hT η)
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₁)
  have hconja (v : FinPlace F) (hv : v∉E) : (a v).reciprocal=(a v).conj :=
    ((ha v (hgoodE v hv)).conj_eq_reciprocal hu₁).symm
  have hconjb (v : FinPlace F) (hv : v∉E) : (b v).reciprocal=(b v).conj :=
    ((hb v (hgoodE v hv)).conj_eq_reciprocal hu₂).symm
  have hsVal (η : C) (s : ℂ) (hs : 2*σ+1<s.re) :
      (Rs η).cross.value s=partialRankinSelbergL E (totalHeckeTwist a η.val) (fun v=>(a v).conj) s := by
    rw [(Rs η).cross.agrees s hs,hRs η]
    exact congrFun (partialRankinSelbergL_eq_of_eq_outside E
      (hsa η) (fun v hv=>by rw [hsb η v hv,hconja v hv])) s
  have hcVal (η : C) (s : ℂ) (hs : 2*σ+1<s.re) :
      (Rc η).cross.value s=partialRankinSelbergL E (totalHeckeTwist a η.val) (fun v=>(b v).conj) s := by
    rw [(Rc η).cross.agrees s hs,hRc η]
    exact congrFun (partialRankinSelbergL_eq_of_eq_outside E
      (hca η) (fun v hv=>by rw [hcb η v hv,hconjb v hv])) s
  have hboundA (v : FinPlace F) (hv : v∉E) (z : ℂˣ) (hz : z∈(a v).conj.eigenvalues) :
      ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
    change ‖star (u:ℂ)‖≤_
    rw [norm_star]
    simpa only [σ,Real.rpow_natCast] using (ha v (hgoodE v hv)).eigenvalue_growth hu₁ hu
  have hboundB (v : FinPlace F) (hv : v∉E) (z : ℂˣ) (hz : z∈(b v).conj.eigenvalues) :
      ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
    change ‖star (u:ℂ)‖≤_
    rw [norm_star]
    simpa only [σ,Real.rpow_natCast] using (hb v (hgoodE v hv)).eigenvalue_growth hu₂ hu
  have hboundT (η : C) (v : FinPlace F) (hv : v∉E) (z : ℂˣ)
      (hz : z∈(totalHeckeTwist a η.val v).eigenvalues) :
      ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
    simpa only [σ,Real.rpow_natCast] using (hwE η v hv).eigenvalue_growth (huT η) hz
  let P (η : C) := (Rs η).cross.value
  let Q (η : C) := (Rc η).cross.value
  have hP (η : C) : Meromorphic (P η) := meromorphicOn_univ.mp (Rs η).cross.nf.meromorphicOn
  have hQ (η : C) : Meromorphic (Q η) := meromorphicOn_univ.mp (Rc η).cross.nf.meromorphicOn
  have hPord (η : C) : meromorphicOrderAt (P η) 1≤0 := by
    change meromorphicOrderAt (Rs η).cross.value 1≤0
    rw [hsord η]
    split
    · exact WithTop.coe_le_coe.mpr (by omega : (-1:ℤ)≤0)
    · exact le_rfl
  have hPone : meromorphicOrderAt (P 1) 1=(-1:ℤ) := by
    change meromorphicOrderAt (Rs 1).cross.value 1=(-1:ℤ)
    rw [hsord 1]
    simp [T]
  have hPQ (s : ℂ) (hs : 2*σ+1<s.re) : (∏ η,P η s)=∏ η,Q η s := by
    simp only [P,Q,hsVal _ s hs,hcVal _ s hs]
    have hs' : σ+σ+1<s.re := by linarith
    symm
    exact partialEuler_twists_eq_of_matchingBaseChange e E a b
      (fun v hv=>hdeg v (hgoodE v hv)) (fun v hv=>hm v (hgoodE v hv)) s
      (fun η=>(partialRankinSelbergL_hasProd_and_ne_zero E _ _ (hboundT η) hboundA hs').1)
      (fun η=>(partialRankinSelbergL_hasProd_and_ne_zero E _ _ (hboundT η) hboundB hs').1)
  obtain ⟨η,hη⟩ := order_counting_fibre (1:C) P Q hP hQ hPone hPord (2*σ+1) hPQ
  have hOrder := hcord η
  have he : χ₁=χ₂∧T η=S₂ := by
    by_contra hn
    exact hη (by simpa [Q,hn] using hOrder)
  exact ⟨η,he⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
