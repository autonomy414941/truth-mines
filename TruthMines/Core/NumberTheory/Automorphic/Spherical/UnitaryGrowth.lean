/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.MinusculeCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.AdelicParameter
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IdentitySum
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Fintype.Powerset

/-! # A uniform right-half-plane bound from genuine unitary spherical action -/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Polynomial
open TruthMines.Core.NumberTheory.Arith
open scoped Classical BigOperators NNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Spherical
open Minuscule CompactOpenHecke

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The finite minuscule coset support admits a uniform polynomial bound
in the residue cardinality, directly from its actual Schubert cells. -/
theorem minusculeCoset_card_le (v : FinPlace K) (I : Finset (Fin n)) :
    (sphericalCosetSupport_finite v (minusculeDiagonal v I)).toFinset.card ≤
      v.asIdeal.absNorm ^ (n+n*n) := by
  classical
  let q := v.asIdeal.absNorm
  let JType := {J : Finset (Fin n) // J.card=I.card}
  let : Fintype (Local.res (Place.fin v).Completion) := Fintype.ofFinite _
  have hq : Fintype.card (Local.res (Place.fin v).Completion)=q :=
    Nat.card_eq_fintype_card.symm.trans v.card_res
  have hz : 2≤q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hcard := minusculeCosetSum_eq_schubert (M:=ℕ) v I (fun _=>1) (fun _ _ _=>rfl)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,
    Fintype.card_fun,Fintype.card_coe,hq,Nat.cast_id] at hcard
  change _ = ∑ J:JType,q^(minusculeFreePositions J.val).card at hcard
  have hJ : Fintype.card JType≤2^n := by
    have h := Fintype.card_le_of_injective (Subtype.val : JType→Finset (Fin n)) Subtype.val_injective
    simpa only [Fintype.card_finset,Fintype.card_fin] using h
  calc
    _ = ∑ J:JType,q^(minusculeFreePositions J.val).card := hcard
    _ ≤ ∑ _J:JType,q^(n*n) := by
      apply Finset.sum_le_sum
      intro J _
      have h := Finset.card_le_univ (minusculeFreePositions J.val)
      simp only [Fintype.card_prod,Fintype.card_fin] at h
      exact Nat.pow_le_pow_right (by omega : 0<q) h
    _ = Fintype.card JType*q^(n*n) := by simp
    _ ≤ 2^n*q^(n*n) := Nat.mul_le_mul_right _ hJ
    _ ≤ q^n*q^(n*n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hz _)
    _ = q^(n+n*n) := (pow_add _ _ _).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For a genuine unitary spherical character, the native elementary
coefficient is bounded by the number of actual double-coset translates. -/
theorem IsAdelicSatakeParameter.minusculeCoefficient_bound
    {ρ : AdelicGL (n+1) K→*(E→L[ℂ] E)}
    (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    {v : FinPlace K} {α : Fin (n+1)→ℂˣ}
    (ha : IsAdelicSatakeParameter ρ v (SatakeParameter.ofInducingValues α))
    (I : Finset (Fin (n+1))) :
    ‖minusculeEulerCoefficient α I.card‖≤(v.asIdeal.absNorm : ℝ)^((n+1)+(n+1)*(n+1)) := by
  classical
  let H := Hyperspecial (n+1) v
  let j := placeGLEmbed (n+1) (.fin v)
  let : Nontrivial (hilbertFixed (ρ.comp j) H) := ha.1
  obtain ⟨x,hx⟩ := exists_ne (0 : hilbertFixed (ρ.comp j) H)
  have hx0 : (x.val : E)≠0 := fun he=>hx (Subtype.ext he)
  have hxpos : 0<‖x.val‖ := norm_pos_iff.mpr hx0
  have hnorm (g : AdelicGL (n+1) K) (y : E) : ‖ρ g y‖=‖y‖ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (ρ g)).mpr (by
      rw [hu]
      change ρ g⁻¹ * ρ g = 1
      rw [←map_mul,inv_mul_cancel,map_one]) y
  let D := (sphericalCosetSupport_finite v (minusculeDiagonal v I)).toFinset
  let c : ℂ := (residueCardSqrt v : ℂ)^(I.card*((n+1)-I.card))*minusculeEulerCoefficient α I.card
  have hs := ha.cosetSum (minusculeDiagonal v I) x
  rw [parameterCharacter_minuscule] at hs
  have he : ‖c‖*‖x.val‖≤(D.card:ℝ)*‖x.val‖ := by
    calc
      _ = ‖∑ t∈D,ρ (j (Quotient.out t)) x.val‖ := by
        rw [show (∑ t∈D,ρ (j (Quotient.out t)) x.val)=c • x.val from hs,norm_smul]
      _ ≤ ∑ t∈D,‖ρ (j (Quotient.out t)) x.val‖ := norm_sum_le _ _
      _ = _ := by simp [hnorm]
  have hc := le_of_mul_le_mul_right he hxpos
  have hq : (1:ℝ)≤v.asIdeal.absNorm := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have hr : 1≤‖(residueCardSqrt v : ℂ)‖ := by
    change 1≤‖(Real.sqrt (v.asIdeal.absNorm:ℝ):ℂ)‖
    simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using (Real.one_le_sqrt.mpr hq)
  have hc' : ‖(residueCardSqrt v : ℂ)‖^(I.card*((n+1)-I.card))*‖minusculeEulerCoefficient α I.card‖≤(D.card:ℝ) := by
    simpa only [c,norm_mul,norm_pow] using hc
  have hmul : ‖minusculeEulerCoefficient α I.card‖≤
      ‖(residueCardSqrt v : ℂ)‖^(I.card*((n+1)-I.card))*‖minusculeEulerCoefficient α I.card‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr)
  exact hmul.trans (hc'.trans (by exact_mod_cast minusculeCoset_card_le v I))

/-- The true unramified Satake roots of a unitary representation have a
uniform polynomial growth bound in the residue cardinality. This gives
a right half-plane of absolute convergence without a Ramanujan or
temperedness assumption. -/
theorem IsAdelicSatakeParameter.rootGrowth
    {ρ : AdelicGL (n+1) K→*(E→L[ℂ] E)} (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    {v : FinPlace K} {α : Fin (n+1)→ℂˣ}
    (ha : IsAdelicSatakeParameter ρ v (SatakeParameter.ofInducingValues α))
    (i : Fin (n+1)) :
    ‖(α i : ℂ)‖≤(v.asIdeal.absNorm:ℝ)^((n+1)+(n+1)*(n+1)+1) := by
  classical
  let q : ℝ := v.asIdeal.absNorm
  let N := n+1
  let C := N+N*N
  let p₀ : ℂ[X] := (SatakeParameter.ofInducingValues α).eulerPolynomial
  let p := p₀.reverse
  have hq : 2≤q := by
    have hq' : (2:ℕ)≤v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
    change (2:ℝ)≤(v.asIdeal.absNorm:ℝ)
    exact_mod_cast hq'
  have hcoeff (r : ℕ) (hr : r≤N) : ‖p₀.coeff r‖≤q^C := by
    let I := Finset.univ.filter (fun j : Fin N=>N-r≤j.val)
    have hI : I.card=r := minusculeTail_card hr
    have h := ha.minusculeCoefficient_bound hu I
    rw [hI,minusculeEulerCoefficient,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at h
    exact h
  have hpzero : p₀.coeff 0=1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,show p₀=(SatakeParameter.ofInducingValues α).eulerPolynomial from rfl,
      eulerPolynomial_ofInducingValues,Polynomial.eval_prod]
    simp
  have htd : p₀.natTrailingDegree=0 := Polynomial.natTrailingDegree_eq_zero.mpr
    (Or.inr (by simp [hpzero]))
  have hpmonic : p.Monic := by
    change p₀.reverse.leadingCoeff=1
    rw [Polynomial.reverse_leadingCoeff,Polynomial.trailingCoeff,htd,hpzero]
  have hpdeg : p₀.natDegree≤N := by
    rw [show p₀=(SatakeParameter.ofInducingValues α).eulerPolynomial from rfl,eulerPolynomial_ofInducingValues]
    apply (Polynomial.natDegree_prod_le _ _).trans
    apply le_trans (Finset.sum_le_sum (g:=fun _=>1) ?_)
    · simp [N]
    intro j _
    have h : (1-Polynomial.C (α j:ℂ)*Polynomial.X : ℂ[X])=
        Polynomial.C (-(α j:ℂ))*Polynomial.X+Polynomial.C 1 := by rw [map_neg,neg_mul,Polynomial.C_1,sub_eq_add_neg,add_comm]
    rw [h]
    exact Polynomial.natDegree_linear_le
  have hroot0 : p₀.eval ((α i:ℂ)⁻¹)=0 := by
    rw [show p₀=(SatakeParameter.ofInducingValues α).eulerPolynomial from rfl,
      eulerPolynomial_ofInducingValues,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [(α i).ne_zero]
  have hroot : p.IsRoot (α i:ℂ) := by
    let : Invertible ((α i:ℂ)⁻¹) := invertibleOfNonzero (inv_ne_zero (α i).ne_zero)
    have he := (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id ℂ) ((α i:ℂ)⁻¹) p₀).2
      (by simpa using hroot0)
    simpa [p,invOf_eq_inv] using he
  have hsup : (Finset.range p.natDegree).sup (fun r=>‖p.coeff r‖₊) ≤
      ⟨q^C,by positivity⟩ := by
    apply Finset.sup_le
    intro r hr
    have hr' : r≤p₀.natDegree := (Finset.mem_range.mp hr).le.trans (Polynomial.reverse_natDegree_le p₀)
    change ‖p.coeff r‖≤q^C
    rw [show p=p₀.reverse from rfl,Polynomial.coeff_reverse,Polynomial.revAt_le hr']
    exact hcoeff _ (Nat.sub_le _ _ |>.trans hpdeg)
  have hc := hroot.norm_lt_cauchyBound hpmonic.ne_zero
  have hcb : (p.cauchyBound:ℝ)≤q^C+1 := by
    unfold Polynomial.cauchyBound
    rw [hpmonic.leadingCoeff,nnnorm_one,div_one]
    change ((↑((Finset.range p.natDegree).sup (fun r=>‖p.coeff r‖₊)):ℝ)+1)≤q^C+1
    have hs' : ((↑((Finset.range p.natDegree).sup (fun r=>‖p.coeff r‖₊))):ℝ)≤q^C := hsup
    exact add_le_add_left hs' 1
  have hpow : 1≤q^C := one_le_pow₀ (by linarith)
  calc
    ‖(α i:ℂ)‖≤(p.cauchyBound:ℝ) := by exact_mod_cast hc.le
    _ ≤ q^C+1 := hcb
    _ ≤ q^C+q^C := add_le_add_right hpow _
    _ = 2*q^C := by ring
    _ ≤ q*q^C := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by rw [pow_succ,mul_comm]

/-- The same bound applies to the native multiset, independently of an
enumeration of the roots. -/
theorem IsAdelicSatakeParameter.eigenvalue_growth
    {ρ : AdelicGL (n+1) K→*(E→L[ℂ] E)} (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a)
    {z : ℂˣ} (hz : z∈a.eigenvalues) :
    ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^((n+1)+(n+1)*(n+1)+1) := by
  obtain ⟨α,rfl⟩ := exists_inducing_values (n+1) a
  change z∈Multiset.ofList (List.ofFn α) at hz
  have hz' : z∈List.ofFn α := hz
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' α z).mp hz'
  exact ha.rootGrowth hu i

end TruthMines.Core.NumberTheory.Automorphic.Spherical
end
