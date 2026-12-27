-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.OffPlaneClassification
public import TruthMines.Results.ArthurStratificationInversion.OffPlaneCyclic
public import TruthMines.Results.ArthurStratificationInversion.DynkinFiberEvaluation
import Mathlib.Tactic

/-! Möbius cancellation and exact off-plane Kloosterman inversion. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial ArithmeticFunction

/-- Every monic root-unit quotient of sufficiently small degree occurs in the ideal support. -/
def offPlaneIdealSupport (q o d : ℕ) [NeZero o] [NeZero (q*q)]
    (P : (ZMod o)[X]) (hP : P.Monic) (hroot : IsUnit (AdjoinRoot.root P))
    (hdeg : P.natDegree<4) (hcard : d=o^P.natDegree) (ho : o ∣ q*q) (c : ℤ) :
    FourierIdealSupport 4 (q*q) c d := by
  let J := modMonicIdeal o P
  have hJ : Nat.card (ℤ[X] ⧸ J)=d := (card_modMonicIdeal o P hP).trans hcard.symm
  have hO := modMonic_char_annihilation o P
  have hM : ((q*q : ℕ) : ℤ[X] ⧸ J)=0 := by
    obtain ⟨k,hk⟩ := ho
    rw [hk,Nat.cast_mul,hO,zero_mul]
  have hf := modMonic_quotientCoeffMap_surjective 4 (q*q) o P hP hroot hdeg hM
  let y := -((Ideal.Quotient.mk J X)^4+(-1 : ℤ[X] ⧸ J)^4*(c:ℤ[X] ⧸ J))
  exact ⟨J,hJ,(hf y).choose,
    (steinberg_mem_iff_coeffFiber 4 (q*q) J hM c _).mpr (hf y).choose_spec⟩

theorem offPlaneLinear_injective (d : ℕ) [Fact (1 < d)] :
    Function.Injective (fun t : (ZMod d)ˣ => modMonicIdeal d (binomialRelation 1 t)) := by
  intro t u h
  have hh := modMonicIdeal_injective_monic d (binomialRelation_monic 1 one_ne_zero t)
    (binomialRelation_monic 1 one_ne_zero u) (by rw [binomialRelation_natDegree,binomialRelation_natDegree]) h
  apply Units.ext
  have h0 := congrArg (fun P : (ZMod d)[X] => P.coeff 0) hh
  simpa [binomialRelation,coeff_sub,coeff_X_pow] using h0

theorem offPlaneQuadratic_injective (q : ℕ) [Fact (1 < q)] :
    Function.Injective (fun v : ZMod q × (ZMod q)ˣ => modMonicIdeal q
      (offPlaneRelation v.1 v.2)) := by
  intro t u h
  have hh := modMonicIdeal_injective_monic q (offPlaneRelation_monic t.1 t.2)
    (offPlaneRelation_monic u.1 u.2) (by rw [offPlaneRelation_natDegree,offPlaneRelation_natDegree]) h
  have h0 := congrArg (fun P : (ZMod q)[X] => P.coeff 0) hh
  have h1 := congrArg (fun P : (ZMod q)[X] => P.coeff 1) hh
  apply Prod.ext
  · simpa [offPlaneRelation,coeff_sub,coeff_C_mul,coeff_X_pow] using h1
  · apply Units.ext
    simpa [offPlaneRelation,coeff_sub,coeff_C_mul,coeff_X_pow] using h0

theorem offPlane_disjoint (q : ℕ) [Fact q.Prime] [Fact (1 < q)]
    [NeZero (q*q)] (t : (ZMod (q*q))ˣ) (s : ZMod q) (u : (ZMod q)ˣ) :
    modMonicIdeal (q*q) (binomialRelation 1 t) ≠ modMonicIdeal q (offPlaneRelation s u) := by
  intro h
  have hq0 := modMonic_char_annihilation q (offPlaneRelation s u)
  rw [← h] at hq0
  have hq' := congrArg (linearQuotientEval t) hq0
  rw [map_natCast,map_zero] at hq'
  have hdiv := (ZMod.natCast_eq_zero_iff q (q*q)).mp hq'
  exact (Nat.not_dvd_of_pos_of_lt (Fact.out (p := q.Prime)).pos
    (by have := Fact.out (p := 1 < q); nlinarith)) hdiv

def offPlaneLinearSupport (q d : ℕ) [Fact (1 < d)] [NeZero (q*q)]
    (hd : d ∣ q*q) (c : ℤ) (t : (ZMod d)ˣ) :
    FourierIdealSupport 4 (q*q) c d :=
  offPlaneIdealSupport q d d (binomialRelation 1 t) (binomialRelation_monic 1 one_ne_zero t)
    (binomialRoot_isUnit Nat.one_pos t) (by rw [binomialRelation_natDegree]; decide)
    (by rw [binomialRelation_natDegree,pow_one]) hd c

def offPlaneQuadraticSupport (q : ℕ) [Fact (1 < q)] [NeZero (q*q)]
    (c : ℤ) (v : ZMod q × (ZMod q)ˣ) : FourierIdealSupport 4 (q*q) c (q*q) :=
  offPlaneIdealSupport q q (q*q) (offPlaneRelation v.1 v.2)
    (offPlaneRelation_monic v.1 v.2) (offPlaneRoot_isUnit v.1 v.2)
    (by rw [offPlaneRelation_natDegree]; decide)
    (by rw [offPlaneRelation_natDegree,pow_two]) (Nat.dvd_mul_right _ _) c

theorem offPlane_raw_prime (q : ℕ) [Fact q.Prime] [Fact (1 < q)] [NeZero (q*q)]
    (c η₁ η₂ η₃ : ℤ) (hc : ¬ (q : ℤ) ∣ c) :
    rawIdealFourierCoeff 4 (q*q) q c (offPlaneFrequency q η₁ η₂ η₃) =
      ∑ t : (ZMod q)ˣ, (q : ℂ)^5 * cyclicPhase q η₁ η₂ η₃ c t := by
  classical
  have : Finite (FourierIdealSupport 4 (q*q) c q) := finite_fourierIdealSupport 4 (q*q) (by norm_num) c q (Fact.out (p := q.Prime)).ne_zero
  let _ := Fintype.ofFinite (FourierIdealSupport 4 (q*q) c q)
  rw [rawIdealFourierCoeff_eq_sum_ideals]
  let e := offPlaneLinearSupport q q (Nat.dvd_mul_right q q) c
  have hei : Function.Injective e := fun t u h =>
    offPlaneLinear_injective q (congrArg Subtype.val h)
  rw [sum_of_classified_support e hei]
  · apply Finset.sum_congr rfl
    intro t _
    change offPlaneFiber q η₁ η₂ η₃ c (modMonicIdeal q (binomialRelation 1 t)) = _
    rw [offPlaneCyclic_eval q q 5 (dvd_refl q) (Nat.dvd_mul_right q q) (by ring),
      ZMod.unitsMap_self]
    rfl
  · intro J _
    obtain ⟨t,ht⟩ := offPlane_support_prime q c hc J
    exact ⟨t,Subtype.ext ht.symm⟩

theorem offPlane_raw_square (q : ℕ) [Fact q.Prime] [Fact (1 < q)]
    [Fact (1 < q*q)] [NeZero (q*q)] (c η₁ η₂ η₃ : ℤ) (hc : ¬ (q : ℤ) ∣ c) :
    rawIdealFourierCoeff 4 (q*q) (q*q) c (offPlaneFrequency q η₁ η₂ η₃) =
      (∑ t : (ZMod (q*q))ˣ, (q:ℂ)^4 *
        cyclicPhase q η₁ η₂ η₃ c (ZMod.unitsMap (Nat.dvd_mul_right q q) t)) +
      ∑ v : ZMod q × (ZMod q)ˣ,
        offPlaneFiber q η₁ η₂ η₃ c (modMonicIdeal q (offPlaneRelation v.1 v.2)) := by
  classical
  have : Finite (FourierIdealSupport 4 (q*q) c (q*q)) := finite_fourierIdealSupport 4 (q*q) (by norm_num) c (q*q) (NeZero.ne _)
  let _ := Fintype.ofFinite (FourierIdealSupport 4 (q*q) c (q*q))
  rw [rawIdealFourierCoeff_eq_sum_ideals]
  let e : ((ZMod (q*q))ˣ ⊕ (ZMod q × (ZMod q)ˣ)) → FourierIdealSupport 4 (q*q) c (q*q) :=
    Sum.elim (offPlaneLinearSupport q (q*q) (dvd_refl _) c) (offPlaneQuadraticSupport q c)
  have hei : Function.Injective e := by
    intro t u h
    rcases t with t|t <;> rcases u with u|u
    · congr 1
      exact offPlaneLinear_injective (q*q) (congrArg Subtype.val h)
    · exact (offPlane_disjoint q t u.1 u.2 (congrArg Subtype.val h)).elim
    · exact (offPlane_disjoint q u t.1 t.2 (congrArg Subtype.val h.symm)).elim
    · congr 1
      exact offPlaneQuadratic_injective q (congrArg Subtype.val h)
  rw [sum_of_classified_support e hei,Fintype.sum_sum_type]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  change offPlaneFiber q η₁ η₂ η₃ c (modMonicIdeal (q*q) (binomialRelation 1 t)) = _
  exact offPlaneCyclic_eval q (q*q) 4 (Nat.dvd_mul_right q q) (dvd_refl _) (by ring) _ _ _ _ _
  · intro J _
    rcases offPlane_support_square q c hc J with ⟨t,ht⟩|⟨s,t,ht⟩
    · exact ⟨Sum.inl t,Subtype.ext ht.symm⟩
    · exact ⟨Sum.inr (s,t),Subtype.ext ht.symm⟩

/-- The lifted cyclic phases sum to exactly q times the lower-modulus phases. -/
theorem offPlane_cyclic_cancel (q : ℕ) [Fact q.Prime] [NeZero (q*q)]
    (η₁ η₂ η₃ c : ℤ) :
    (∑ t : (ZMod (q*q))ˣ, (q:ℂ)^4 *
      cyclicPhase q η₁ η₂ η₃ c (ZMod.unitsMap (Nat.dvd_mul_right q q) t)) =
    ∑ t : (ZMod q)ˣ, (q:ℂ)^5 * cyclicPhase q η₁ η₂ η₃ c t := by
  classical
  let f := ZMod.unitsMap (Nat.dvd_mul_right q q)
  have hfs : Function.Surjective f := ZMod.unitsMap_surjective _
  change (∑ t : (ZMod (q*q))ˣ, (q:ℂ)^4 *
      cyclicPhase q η₁ η₂ η₃ c (f t)) = _
  rw [← Fintype.sum_fiberwise' f (fun t => (q:ℂ)^4 * cyclicPhase q η₁ η₂ η₃ c t)]
  apply Finset.sum_congr rfl
  intro t _
  have hcard : Fintype.card {u // f u=t}=q := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hfs t)).trans
      (offPlane_unitsMap_card_ker q)
  rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
  ring

/-- Möbius inversion removes every cyclic contribution, leaving only noncyclic quadratics. -/
theorem offPlane_reduced_quadratic (q : ℕ) [Fact q.Prime] [Fact (1 < q)]
    [Fact (1 < q*q)] [NeZero (q*q)] (c η₁ η₂ η₃ : ℤ) (hc : ¬ (q : ℤ) ∣ c) :
    monogenicFourierCoeff 4 (q*q) c (offPlaneFrequency q η₁ η₂ η₃) =
      ∑ v : ZMod q × (ZMod q)ˣ,
        offPlaneFiber q η₁ η₂ η₃ c (modMonicIdeal q (offPlaneRelation v.1 v.2)) := by
  let ξ := offPlaneFrequency q η₁ η₂ η₃
  let hq := Fact.out (p := q.Prime)
  have hinv : monogenicFourierCoeff 4 (q*q) c ξ =
      rawIdealFourierCoeff 4 (q*q) (q*q) c ξ-rawIdealFourierCoeff 4 (q*q) q c ξ := by
    rw [monogenicFourierCoeff_eq_raw,show (q*q).divisors=(q^2).divisors by rw [pow_two],
      Nat.sum_divisors_prime_pow hq,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [pow_zero,pow_one,pow_two,Nat.div_one,Nat.div_self (Nat.mul_pos hq.pos hq.pos),
      Nat.mul_div_cancel_left _ hq.pos,ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hq]
    have hμ : ArithmeticFunction.moebius (q*q)=0 := by
      rw [←pow_two,ArithmeticFunction.moebius_apply_prime_pow hq (by decide : 2≠0)]
      rfl
    rw [hμ]
    simp
    ring
  rw [hinv,offPlane_raw_square q c η₁ η₂ η₃ hc,offPlane_raw_prime q c η₁ η₂ η₃ hc,
    offPlane_cyclic_cancel]
  ring

/-- Transport the exact reduced transform along equality of moduli. -/
theorem offPlane_reduced_quadratic_modulus (q M : ℕ) [Fact q.Prime] [Fact (1 < q)]
    [Fact (1 < q*q)] [NeZero (q*q)] [NeZero M] (hM : M=q*q)
    (c η₁ η₂ η₃ : ℤ) (hc : ¬ (q : ℤ) ∣ c) :
    monogenicFourierCoeff 4 M c (offPlaneFrequency q η₁ η₂ η₃) =
      ∑ v : ZMod q × (ZMod q)ˣ,
        offPlaneFiber q η₁ η₂ η₃ c (modMonicIdeal q (offPlaneRelation v.1 v.2)) := by
  subst M
  exact offPlane_reduced_quadratic q c η₁ η₂ η₃ hc

/-- The only compatible linear coefficient of the quadratic relation. -/
def offPlaneLinearCoeff (q : ℕ) (η₁ η₂ η₃ : ℤ) (t : (ZMod q)ˣ) : ZMod q :=
  -((η₁ : ZMod q)+(t:ZMod q)*(η₃ : ZMod q))*(η₂ : ZMod q)⁻¹

theorem offPlaneLinearCoeff_iff (q : ℕ) [Fact q.Prime] (η₁ η₂ η₃ : ℤ)
    (hη₂ : ¬ (q : ℤ) ∣ η₂) (s : ZMod q) (t : (ZMod q)ˣ) :
    s*(η₂ : ZMod q)+(t : ZMod q)*(η₃ : ZMod q)=-(η₁ : ZMod q) ↔
      s=offPlaneLinearCoeff q η₁ η₂ η₃ t := by
  have hne : (η₂ : ZMod q)≠0 := fun h =>
    hη₂ ((ZMod.intCast_zmod_eq_zero_iff_dvd η₂ q).mp h)
  rw [offPlaneLinearCoeff,← div_eq_mul_inv,eq_div_iff hne]
  constructor <;> intro h <;> linear_combination h

/-- The fully simplified phase of the surviving off-plane quadratic. -/
theorem offPlane_phase (q : ℕ) [Fact q.Prime] (c η₁ η₂ η₃ : ℤ)
    (hη₂ : ¬ (q : ℤ) ∣ η₂) (t : (ZMod q)ˣ) :
    let s := offPlaneLinearCoeff q η₁ η₂ η₃ t
    let Δ := (η₂ : ZMod q)-(η₂ : ZMod q)⁻¹*(η₁ : ZMod q)*(η₃ : ZMod q);
    -s*(η₁ : ZMod q)-(t : ZMod q)*(η₂ : ZMod q)+
      (c : ZMod q)*(-s*(η₃ : ZMod q)-(η₂ : ZMod q))*(↑t⁻¹ : ZMod q) =
      (η₂ : ZMod q)⁻¹*((η₁ : ZMod q)^2+(c : ZMod q)*(η₃ : ZMod q)^2) -
      Δ*((t : ZMod q)+(c : ZMod q)*(↑t⁻¹ : ZMod q)) := by
  dsimp [offPlaneLinearCoeff]
  rw [Units.val_inv_eq_inv_val]
  have hne : (η₂ : ZMod q)≠0 := fun h =>
    hη₂ ((ZMod.intCast_zmod_eq_zero_iff_dvd η₂ q).mp h)
  field_simp [hne,t.ne_zero]
  ring

/-- Exact off-plane inversion, for every prime including two and three. -/
theorem dynkin_off_plane (q : ℕ) (hq : q.Prime) [NeZero q] [NeZero (q^2)] (c η₁ η₂ η₃ : ℤ)
    (hc : ¬ (q : ℤ) ∣ c) (hη₂ : ¬ (q : ℤ) ∣ η₂) :
    let inv₂ := modInvRep q η₂
    let Δ := η₂-inv₂*η₁*η₃
    monogenicFourierCoeff 4 (q^2) c ![(q:ℤ)*η₁,(q:ℤ)*η₂,(q:ℤ)*η₃] =
      (q:ℂ)^4 * addCharMod q (inv₂*(η₁^2+c*η₃^2))*kloostermanSum q Δ (c*Δ) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  have : Fact (1 < q*q) := ⟨by have := hq.one_lt; nlinarith⟩
  have : NeZero (q*q) := ⟨Nat.mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let inv₂ := modInvRep q η₂
  let Δ := η₂-inv₂*η₁*η₃
  change monogenicFourierCoeff 4 (q^2) c (offPlaneFrequency q η₁ η₂ η₃) =
    (q:ℂ)^4 * addCharMod q (inv₂*(η₁^2+c*η₃^2))*kloostermanSum q Δ (c*Δ)
  rw [offPlane_reduced_quadratic_modulus q (q^2) (pow_two q) c η₁ η₂ η₃ hc]
  rw [Fintype.sum_prod_type_right]
  have hphase (t : (ZMod q)ˣ) : (∑ s : ZMod q,
      offPlaneFiber q η₁ η₂ η₃ c (modMonicIdeal q (offPlaneRelation s t))) =
        (q:ℂ)^4 * ZMod.stdAddChar
          (((inv₂*(η₁^2+c*η₃^2):ℤ):ZMod q) - (Δ : ZMod q)*((t : ZMod q)+(c : ZMod q)*(↑t⁻¹ : ZMod q))) := by
    simp_rw [offPlaneQuadratic_eval,offPlaneLinearCoeff_iff q η₁ η₂ η₃ hη₂]
    rw [Finset.sum_eq_single (offPlaneLinearCoeff q η₁ η₂ η₃ t)]
    · rw [ite_eq_left rfl,offPlane_phase q c η₁ η₂ η₃ hη₂]
      congr 1
      congr 1
      have hinv : (inv₂ : ZMod q)=(η₂ : ZMod q)⁻¹ := by
        dsimp [inv₂,modInvRep]
        rw [Int.cast_natCast,ZMod.natCast_zmod_val]
        rfl
      have hΔ : (Δ : ZMod q)=(η₂ : ZMod q)-(η₂ : ZMod q)⁻¹*(η₁ : ZMod q)*(η₃ : ZMod q) := by
        dsimp [Δ]
        simp only [Int.cast_sub,Int.cast_mul,hinv]
      simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,hinv,hΔ]
    · intro s _ hs
      rw [ite_eq_right hs]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hphase,sub_eq_add_neg,AddChar.map_add_eq_mul,← mul_assoc,← Finset.mul_sum]
  rw [addCharMod_eq_std,kloostermanSum_eq_stdChar]
  congr 1
  calc
    _ = ∑ t : (ZMod q)ˣ,
        ZMod.stdAddChar (((-t : (ZMod q)ˣ) : ZMod q)*(Δ : ZMod q) +
          (↑(-t)⁻¹ : ZMod q)*((c*Δ:ℤ):ZMod q)) := by
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      have hinv : (↑(-t)⁻¹ : ZMod q)=-(↑t⁻¹ : ZMod q) := rfl
      simp only [Units.val_neg,hinv,Int.cast_mul]
      ring
    _ = _ := Equiv.sum_comp (Equiv.neg ((ZMod q)ˣ))
      (fun t => ZMod.stdAddChar ((t:ZMod q)*(Δ:ZMod q)+(↑t⁻¹:ZMod q)*((c*Δ:ℤ):ZMod q)))

/-- All three clauses of the original, unchanged second claim. -/
theorem all_composite_dynkin_two_kloosterman_inversion_holds :
    Claim.all_composite_dynkin_two_kloosterman_inversion := by
  refine ⟨?_,?_,?_⟩
  · intro a q ha hq c ζ hc hζ
    have : Fact q.Prime := ⟨hq⟩
    exact dynkin_single_separator a q ha hq c ζ hζ
  · intro q hq c η₁ η₂ η₃ hc hη₂
    have : NeZero q := ⟨hq.ne_zero⟩
    have : NeZero (q^2) := ⟨pow_ne_zero _ hq.ne_zero⟩
    exact dynkin_off_plane q hq c η₁ η₂ η₃ hc hη₂
  · intro a b₀ q ha hb hq c ζ hc hz
    have : Fact q.Prime := ⟨hq⟩
    exact dynkin_multiple_separators a b₀ q ha hb hq c ζ hz

end TruthMines.Results.ArthurStratificationInversion
