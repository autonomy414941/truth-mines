module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.VirtualCharacters
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarFourierBasis

/-! # Ordinary irreducible characters and the integral norm-one criterion

Schur orthogonality is applied to the existing actual compact-group
irreducible models. Centrality and orbital averaging of matrix entries
give completeness among continuous central functions. An integral
virtual character of norm one is therefore a signed genuine
irreducible character.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix MeasureTheory Classical
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open TruthMines.Core.LinearAlgebra

open CompactGraph CompactHarmonic SUNWeylIntegration
variable {N : ℕ}

/-- Ordinary character of an existing true irreducible class. -/
def irrepCharacter (a : IrrepClass (SUN N)) : C(SUN N,ℂ) :=
  matrixCharacter a.representative.matrices a.representative.continuous_matrices

@[simp] theorem irrepCharacter_apply (a : IrrepClass (SUN N)) (x : SUN N) :
    irrepCharacter a x = (a.representative.matrices x).val.trace := matrixCharacter_apply _ _ _

theorem irrepCharacter_mem_finiteCharacters (a : IrrepClass (SUN N)) :
    irrepCharacter a ∈ finiteCharacters N :=
  matrixCharacter_mem_finiteCharacters _ _

theorem irrepCharacter_central (a : IrrepClass (SUN N)) : IsCentral (irrepCharacter a) :=
  matrixCharacter_central _ _

@[simp] theorem irrepCharacter_one (a : IrrepClass (SUN N)) :
    irrepCharacter a 1 = (a.dimension:ℂ) := by
  simp [irrepCharacter_apply]

private theorem integral_continuous (f : C(SUN N,ℂ)) : Integrable f (sunHaar N) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Ordinary irreducible characters are orthonormal for the actual
special-unitary Haar measure. -/
theorem irrepCharacter_pair (a b : IrrepClass (SUN N)) :
    characterPair (irrepCharacter a) (irrepCharacter b) = if a=b then 1 else 0 := by
  let ρ := a.representative.matrices
  let σ := b.representative.matrices
  have hρ := a.representative.continuous_matrices
  have hσ := b.representative.continuous_matrices
  have hpair : characterPair (irrepCharacter a) (irrepCharacter b) =
      ∑ j : Fin b.dimension, ∑ i : Fin a.dimension,
        ∫ x, (ρ x).val i i * star ((σ x).val j j) ∂sunHaar N := by
    simp only [characterPair_apply,irrepCharacter_apply,Matrix.trace,Matrix.diag,star_sum,
      Finset.sum_mul,Finset.mul_sum]
    change (∫ x, ∑ j : Fin b.dimension, ∑ i : Fin a.dimension,
      (ρ x).val i i * star ((σ x).val j j) ∂sunHaar N) = _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      apply integral_finsetSum
      intro i _
      exact integral_continuous (finiteMatrixEntry ρ hρ i i * star (finiteMatrixEntry σ hσ j j))
    · intro j _
      apply integrable_finsetSum
      intro i _
      exact integral_continuous (finiteMatrixEntry ρ hρ i i * star (finiteMatrixEntry σ hσ j j))
  rw [hpair]
  by_cases h : a=b
  · subst b
    rw [ite_eq_left rfl]
    let _ : Representation.IsIrreducible (asRepresentation ρ) := a.representative.irreducible_matrices
    have he (j : Fin a.dimension) :
        (∑ i : Fin a.dimension, ∫ x, (ρ x).val i i * star ((ρ x).val j j)
          ∂sunHaar N) = (a.dimension:ℂ)⁻¹ := by
      rw [Finset.sum_eq_single j]
      · rw [schurCoefficients_self (sunHaar N) ρ hρ]
        simp
      · intro i _ hij
        rw [schurCoefficients_self (sunHaar N) ρ hρ,ite_eq_right (fun e => hij e.1),zero_div]
      · simp
    change (∑ j : Fin a.dimension, ∑ i : Fin a.dimension,
      ∫ x, (ρ x).val i i * star ((ρ x).val j j) ∂sunHaar N) = 1
    simp_rw [he]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply mul_inv_cancel₀
    exact_mod_cast (Nat.zero_lt_succ a.representative.dimensionMinusOne).ne'
  · rw [ite_eq_right h]
    let _ : Representation.IsIrreducible (asRepresentation ρ) := a.representative.irreducible_matrices
    let _ : Representation.IsIrreducible (asRepresentation σ) := b.representative.irreducible_matrices
    let _ : IsEmpty (Representation.Equiv (asRepresentation σ) (asRepresentation ρ)) :=
      inequivalent_representatives (Ne.symm h)
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro i _
    exact schurCoefficients_of_inequivalent (sunHaar N) σ ρ hσ hρ j j i i

theorem characterPair_add_right (f g h : C(SUN N,ℂ)) :
    characterPair f (g+h) = characterPair f g + characterPair f h := by
  simp only [characterPair,star_add,mul_add,map_add]

theorem characterPair_neg_right (f g : C(SUN N,ℂ)) :
    characterPair f (-g) = -characterPair f g := by
  simp only [characterPair,star_neg,mul_neg,map_neg]

theorem characterPair_smul_right (c : ℂ) (f g : C(SUN N,ℂ)) :
    characterPair f (c • g) = star c * characterPair f g := by
  rw [characterPair,star_smul,mul_smul_comm,map_smul,smul_eq_mul]
  rfl

theorem characterPair_star_symm (f g : C(SUN N,ℂ)) :
    star (characterPair f g) = characterPair g f := by
  simp only [characterPair_apply]
  change (starRingEnd ℂ) (∫ x, f x * star (g x) ∂sunHaar N) = _
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change star (f x * star (g x)) = _
    simp [star_mul,mul_comm]

theorem characterPair_self_re (f : C(SUN N,ℂ)) :
    (characterPair f f).re = ∫ x, ‖f x‖^2 ∂sunHaar N := by
  have hi : Integrable (fun x => f x * star (f x)) (sunHaar N) :=
    integral_continuous (f*star f)
  rw [characterPair_apply]
  change RCLike.re (∫ x, f x * star (f x) ∂sunHaar N) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change RCLike.re (f x * star (f x)) = _
    rw [complex_mul_star_eq_norm_sq]
    rfl

theorem characterPair_self_re_nonneg (f : C(SUN N,ℂ)) : 0 ≤ (characterPair f f).re := by
  rw [characterPair_self_re]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Nondegeneracy of the Haar norm on actual continuous functions. -/
theorem characterPair_self_zero {f : C(SUN N,ℂ)} (hf : characterPair f f = 0) : f = 0 := by
  have hz := characterPair_self_re f
  rw [hf,Complex.zero_re] at hz
  have hc : Continuous (fun x => ‖f x‖^2) := f.continuous.norm.pow _
  have hi := hc.integrable_of_hasCompactSupport (μ := sunHaar N) (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖) hi).mp hz.symm
  have he := Measure.eq_of_ae_eq hae hc continuous_const
  ext x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun he x))

set_option maxHeartbeats 500000 in
theorem orbitalAverage_rawCoefficient (a : IrrepClass (SUN N)) (i j : Fin a.dimension)
    (g : SUN N) :
    orbitalAverage (rawIrrepCoefficient a i j) g =
      (if i=j then (a.dimension:ℂ)⁻¹ else 0) * irrepCharacter a g := by
  classical
  let ρ := a.representative.matrices
  have hρ := a.representative.continuous_matrices
  let _ : Representation.IsIrreducible (asRepresentation ρ) := a.representative.irreducible_matrices
  have h := averagedMatrix_eq_trace_smul (sunHaar N) ρ hρ (ρ g).val
  have he := congrArg (fun M : Matrix (Fin a.dimension) (Fin a.dimension) ℂ => M i j) h
  rw [averagedMatrix_apply (sunHaar N) ρ ρ hρ hρ,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Fintype.card_fin] at he
  simp only [orbitalAverage_apply,rawIrrepCoefficient_apply,irrepCharacter_apply]
  change (∫ v, (ρ (v*g*v⁻¹)).val i j ∂sunHaar N) = _
  have heq (v : SUN N) : (ρ (v*g*v⁻¹)).val i j =
      orbit ρ ρ (ρ g).val v i j := by simp [orbit,map_mul,Submonoid.coe_mul]
  simp_rw [heq]
  rw [he]
  split_ifs <;> simp_all [div_eq_mul_inv,ρ,mul_comm]

private theorem pair_central_raw (f : C(SUN N,ℂ)) (hf : IsCentral f)
    (a : IrrepClass (SUN N)) (i j : Fin a.dimension)
    (hz : characterPair f (irrepCharacter a) = 0) :
    characterPair f (rawIrrepCoefficient a i j) = 0 := by
  let e := rawIrrepCoefficient a i j
  have hcentral := isCentral_iff_conj_apply.mp hf
  have horb : orbitalAverage (f * star e) = f * star (orbitalAverage e) := by
    ext g
    simp only [orbitalAverage_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply,hcentral]
    rw [integral_const_mul]
    congr 1
    exact integral_conj
  let c : ℂ := if i=j then (a.dimension:ℂ)⁻¹ else 0
  have hcoef : orbitalAverage e = c • irrepCharacter a := by
    ext g
    rw [ContinuousMap.smul_apply,smul_eq_mul]
    have h := orbitalAverage_rawCoefficient a i j g
    by_cases hij : i=j
    · simpa only [e,c,ite_eq_left hij] using h
    · simpa only [e,c,ite_eq_right hij] using h
  change groupMean N (f * star e) = 0
  rw [← groupMean_orbitalAverage,horb,hcoef]
  exact (characterPair_smul_right c f (irrepCharacter a)).trans (by rw [hz,mul_zero])

/-- Ordinary irreducible characters separate continuous central
functions under the Haar pairing. -/
theorem exists_irrepCharacter_pair_ne_zero (f : C(SUN N,ℂ)) (hf : IsCentral f) (hne : f ≠ 0) :
    ∃ a : IrrepClass (SUN N), characterPair f (irrepCharacter a) ≠ 0 := by
  classical
  by_contra! hz
  let E : Set C(SUN N,ℂ) := {g | characterPair f g = 0}
  have hcont : Continuous (characterPair f) :=
    (groupMean N).continuous.comp (continuous_const.mul continuous_star)
  have hclosed : IsClosed E := isClosed_eq hcont continuous_const
  have hsub : (irrepCoefficientSpan (G := SUN N) : Set C(SUN N,ℂ)) ⊆ E := by
    intro g hg
    change characterPair f g = 0
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨⟨a,i,j⟩,rfl⟩ := hg
      have he : normalizedCoefficient a i j =
          irrepCoefficientScale a • rawIrrepCoefficient a i j := by
        rw [rawIrrepCoefficient,smul_smul,mul_inv_cancel₀ (irrepCoefficientScale_ne_zero a),one_smul]
      change characterPair f (normalizedCoefficient a i j) = 0
      rw [he,characterPair_smul_right,pair_central_raw f hf a i j (hz a),mul_zero]
    | zero => simp [characterPair]
    | add g h _ _ hg hh => rw [characterPair_add_right,hg,hh,add_zero]
    | smul c g _ hg => rw [characterPair_smul_right,hg,mul_zero]
  have hd := dense_irrepCoefficientSpan_compactHausdorff (sunHaar N)
  have hmem := closure_minimal hsub hclosed (hd f)
  exact hne (characterPair_self_zero hmem)

/-- Norm-one integral virtual characters have exactly one genuine
irreducible constituent with multiplicity +1 or −1. -/
theorem norm_one_virtual_signed_irrep {f : C(SUN N,ℂ)}
    (hf : f ∈ virtualCharacterRing N) (h1 : characterPair f f = 1) :
    ∃ a : IrrepClass (SUN N), f = irrepCharacter a ∨ f = -irrepCharacter a := by
  have hn : f ≠ 0 := fun h => by simp [h,characterPair] at h1
  obtain ⟨a,ha⟩ := exists_irrepCharacter_pair_ne_zero f (virtualCharacter_central hf) hn
  obtain ⟨z,hz⟩ := virtualCharacter_pair_integral hf (irrepCharacter_mem_finiteCharacters a)
  have hzne : z ≠ 0 := fun h => ha (by rw [hz,h,Int.cast_zero])
  let χ := irrepCharacter a
  let u := f - (z:ℂ) • χ
  have hχ : characterPair χ χ = 1 := by
    change characterPair (irrepCharacter a) (irrepCharacter a) = 1
    rw [irrepCharacter_pair,ite_eq_left rfl]
  have hχf : characterPair χ f = (z:ℂ) := by rw [← characterPair_star_symm,hz]; simp
  have hu : characterPair u u = 1 - (z:ℂ)^2 := by
    simp only [u,sub_eq_add_neg,characterPair_add_left,characterPair_add_right,
      characterPair_neg_left,characterPair_neg_right,characterPair_smul_left,characterPair_smul_right,
      hχ,h1,hχf,show characterPair f χ = (z:ℂ) from hz,star_intCast]
    ring
  have hb : 0 ≤ (characterPair u u).re := characterPair_self_re_nonneg u
  rw [hu,← Complex.ofReal_intCast,← Complex.ofReal_pow,Complex.sub_re,Complex.one_re,
    Complex.ofReal_re] at hb
  have hz1 : z=1 ∨ z=-1 := by
    by_contra! h
    have ho : z ≤ -2 ∨ 2 ≤ z := by omega
    rcases ho with h|h
    · have hr : (z:ℝ) ≤ -2 := by exact_mod_cast h
      nlinarith
    · have hr : (2:ℝ) ≤ z := by exact_mod_cast h
      nlinarith
  have hzero : characterPair u u = 0 := by rw [hu]; rcases hz1 with h|h <;> simp [h]
  have he := characterPair_self_zero hzero
  have heq : f = (z:ℂ) • χ := sub_eq_zero.mp he
  refine ⟨a,?_⟩
  rcases hz1 with h|h
  · left; simpa [h,χ] using heq
  · right; simpa [h,χ] using heq

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
