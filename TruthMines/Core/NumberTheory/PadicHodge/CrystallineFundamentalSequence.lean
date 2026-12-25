module

public import TruthMines.Core.NumberTheory.PadicHodge.SemistableFrobenius
public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineFixedIntegral
public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineStableFiltration
public import Mathlib.Algebra.Exact.Basic

/-!
# Fontaine's crystalline fundamental exact sequences

The actual crystalline Frobenius and its induced Hodge filtration give the
fundamental exact sequences, in every integral filtration degree. The
integral part of the proof is in the cyclotomic divided-power and stable
filtration modules.

## Reference

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*,
  §6.2, Theorems 6.25(3) and 6.26(5).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal Finset Filter IsLocalRing TruthMines.Core.NumberTheory.Arith.Local

open scoped TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime]

local notation "C" => ℂ_[p]
local notation "O" => integers C
local notation "R" => PreTilt O p
local notation "A" => ACris p C
local notation "B⁺" => BDeRhamPlus O p
local notation "B" => BDeRham O p
local notation "D" => BCris p C
local notation "α" => algebraMap A D
local notation "β" => algebraMap B⁺ B
local notation "Φ" => frobeniusACris p C
local notation "F" => frobeniusBCris p C
local notation "t" => tCris p C
local notation "τ" => α t
local notation "Φn" => crystallineFrobeniusIter p C
local notation "Fil" => crystallineFiltration p C
set_option quotPrecheck false in
local notation "eps" => (exists_isTateGenerator p C).choose

private theorem coe_algebraMap_aCris (x : A) : (α x : B)=β (x : B⁺) := rfl

private theorem algebraMap_aCris_injective : Function.Injective α := by
  intro a b h
  apply Subtype.ext
  apply IsFractionRing.injective B⁺ B
  exact congrArg (fun z : D => (z : B)) h

local notation "κ" => algebraMap ℚ_[p] D

private theorem padicIntToBCris_eq (a : ℤ_[p]) :
    α (padicIntToACris p C a)=κ (a : ℚ_[p]) := by
  apply Subtype.ext
  change β (wittToBDeRhamPlus O p (padicIntToWitt p R a)) = β (algebraMap ℚ_[p] B⁺ a)
  rw [algebraMap_padicInt_bDeRhamPlus]

/-- The uniformizing crystalline period is an actual unit in B_cris. -/
noncomputable def crystallinePeriodUnit : Dˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := D) t).unit

@[simp] theorem coe_crystallinePeriodUnit : (crystallinePeriodUnit p : D)=τ :=
  (IsLocalization.Away.algebraMap_isUnit (S := D) t).unit_spec

/-- The prime p is an actual unit of the crystalline ring. -/
noncomputable def crystallinePrimeUnit : Dˣ := (isUnit_natCast_bCris p C).unit

@[simp] theorem coe_crystallinePrimeUnit : (crystallinePrimeUnit p : D)=(p : D) :=
  (isUnit_natCast_bCris p C).unit_spec

local notation "T" => crystallinePeriodUnit p
local notation "P" => crystallinePrimeUnit p

private theorem tau_ne_zero : τ≠0 := (IsLocalization.Away.algebraMap_isUnit (S := D) t).ne_zero

private theorem frobenius_tau : F τ=(p : D)*τ := by
  rw [frobeniusBCris_algebraMap,frobeniusACris_tCris,map_mul,map_natCast]

private theorem exists_localization_numerator (x : D) :
    ∃ n : ℕ, ∃ a : A, τ^n*x=α a := by
  obtain ⟨n,y,hy,hxy⟩ := x.prop
  exact ⟨n,⟨y,hy⟩,Subtype.ext hxy⟩

private theorem frobeniusIter_mul_eigen (a : A) (r : ℕ) (ha : Φ a=(p : A)^r*a)
    (k : ℕ) : Φn k a=(p : A)^(k*r)*a := by
  induction k with
  | zero => simp [crystallineFrobeniusIter]
  | succ k ih =>
    rw [crystallineFrobeniusIter,RingHom.comp_apply,ih,map_mul,map_pow,map_natCast,ha,
      Nat.succ_mul,pow_add,mul_assoc]

/-- The fixed crystalline periods of nonnegative Hodge filtration are
exactly the canonical p-adic scalars. -/
theorem frobeniusBCris_fixed_filZero (x : D) (hx : F x=x)
    (hplus : ∃ y : B⁺, β y=(x : B)) : ∃ a : ℚ_[p], κ a=x := by
  obtain ⟨r,a,ha⟩ := exists_localization_numerator p x
  have hφa : Φ a=(p : A)^r*a := by
    have h := congrArg F ha
    rw [map_mul,map_pow,frobenius_tau,mul_pow,hx,mul_assoc,ha,frobeniusBCris_algebraMap] at h
    apply algebraMap_aCris_injective p
    rw [map_mul,map_pow,map_natCast]
    exact h.symm
  obtain ⟨b,hb⟩ := hplus
  have ha' : (a : B⁺)=(t : B⁺)^r*b := by
    apply IsFractionRing.injective B⁺ B
    rw [map_mul,map_pow,hb]
    exact (congrArg (fun y : D => (y : B)) ha).symm
  have ht : (t : B⁺) ∈ maximalIdeal B⁺ :=
    (mem_maximalIdeal _).mpr (irreducible_tCris p C).not_isUnit
  have hfil : a∈Fil r := by
    change (a : B⁺) ∈ maximalIdeal B⁺^r
    rw [ha']
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht _)
  have hstable (k : ℕ) : Φn k a∈Fil r := by
    rw [frobeniusIter_mul_eigen p a r hφa]
    exact Ideal.mul_mem_left _ _ hfil
  obtain ⟨y,hy⟩ := exists_divided_periodLog_after_frobenius_two p C eps
    (exists_isTateGenerator p C).choose_spec r a hstable
  have hB : α (Φn 2 a)=τ^r*α y := by
    apply Subtype.ext
    change β (Φn 2 a : B⁺) = β (t : B⁺)^r*β (y : B⁺)
    rw [← map_pow,← map_mul]
    exact congrArg β hy
  have hY : α y=(p : D)^(2*r)*x := by
    rw [frobeniusIter_mul_eigen p a r hφa,map_mul,map_pow,map_natCast,← ha] at hB
    apply mul_left_cancel₀ (pow_ne_zero r (tau_ne_zero p))
    calc
      _ = _ := hB.symm
      _ = _ := by ring
  have hfix : Φ y=y := by
    have h := congrArg F hY
    rw [frobeniusBCris_algebraMap,map_mul,map_pow,map_natCast,hx,← hY] at h
    exact algebraMap_aCris_injective p h
  obtain ⟨q,hq⟩ := (frobeniusACris_fixed_iff p C eps (exists_isTateGenerator p C).choose_spec y).mp hfix
  have hq' : κ (q : ℚ_[p])=(p : D)^(2*r)*x := by rw [← padicIntToBCris_eq,← hq,hY]
  refine ⟨(q : ℚ_[p])/(p : ℚ_[p])^(2*r),?_⟩
  apply mul_left_cancel₀ (pow_ne_zero _ (isUnit_natCast_bCris p C).ne_zero)
  rw [← hq',← map_natCast κ,← map_pow,← map_mul]
  congr 1
  field_simp [show (p : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]

/-- In nonnegative Hodge filtration, Frobenius minus identity is onto the
whole crystalline ring, without any restriction on the right hand side. -/
theorem exists_bCris_filZero_frobenius_sub_self (b : D) :
    ∃ x : D, (∃ y : B⁺, β y=(x : B)) ∧ F x-x=b := by
  obtain ⟨n,a,ha⟩ := exists_localization_numerator p b
  obtain ⟨y,hy,hyφ⟩ := exists_filtered_frobenius_preimage p C eps
    (exists_isTateGenerator p C).choose_spec n a
  obtain ⟨v,hv⟩ := (IsLocalization.Away.algebraMap_isUnit (S := D) t).exists_right_inv
  let x : D := v^n*α y
  have hxy : τ^n*x=α y := by
    dsimp [x]
    rw [← mul_assoc,← mul_pow,hv,one_pow,one_mul]
  have hspan : maximalIdeal B⁺ = span {(t : B⁺)} :=
    maximalIdeal_bDeRhamPlus_eq_span_periodLog (exists_isTateGenerator p C).choose_spec
  change (y : B⁺) ∈ maximalIdeal B⁺^n at hy
  rw [hspan,mem_span_singleton_pow] at hy
  obtain ⟨z,hz⟩ := hy
  have hplus : β z=(x : B) := by
    apply mul_left_cancel₀ (pow_ne_zero n (algebraMap_tCris_ne_zero p C))
    rw [← map_pow,← map_mul,← hz]
    have hh := congrArg (fun y : D => (y : B)) hxy
    change β (t : B⁺)^n*(x : B)=β (y : B⁺) at hh
    rw [map_pow]
    exact hh.symm
  have hφ : (p : D)^n*(τ^n*F x)=α (Φ y) := by
    calc
      _ = F (τ^n*x) := by
        conv_rhs => rw [map_mul,map_pow,frobenius_tau,mul_pow,mul_assoc]
      _ = F (α y) := congrArg F hxy
      _ = _ := frobeniusBCris_algebraMap p C y
  have hφ' : (p : D)^n*(τ^n*F x)=(p : D)^n*(τ^n*x+τ^n*b) := by
    rw [hxy,ha]
    calc _ = α (Φ y) := hφ
      _ = _ := by rw [hyφ,map_mul,map_pow,map_natCast,map_add]
  have h := mul_left_cancel₀ (pow_ne_zero n (isUnit_natCast_bCris p C).ne_zero) hφ'
  refine ⟨x,⟨z,hplus⟩,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero n (tau_ne_zero p))
  linear_combination h

private theorem unit_neg_zpow_mul (u : Dˣ) (r : ℤ) :
    (↑(u^(-r)) : D)*(↑(u^r) : D)=1 := by
  rw [← Units.val_mul,← zpow_add,neg_add_cancel,zpow_zero,Units.val_one]

private theorem unit_zpow_mul_neg (u : Dˣ) (r : ℤ) :
    (↑(u^r) : D)*(↑(u^(-r)) : D)=1 := by
  rw [mul_comm,unit_neg_zpow_mul]

private theorem frobenius_zpow_period (r : ℤ) :
    F ((↑(T^r) : D)) = (↑(P^r) : D)*(↑(T^r) : D) := by
  have h : Units.map (F).toMonoidHom T=P*T := by
    apply Units.ext
    change F (T : D)=(P : D)*(T : D)
    rw [coe_crystallinePeriodUnit,coe_crystallinePrimeUnit,frobenius_tau]
  change (↑(Units.map (F).toMonoidHom (T^r)) : D) = _
  rw [map_zpow,h,mul_zpow,Units.val_mul]

/-- The de Rham-induced filtration on the actual B_cris at every integer
degree: multiplying by t^(-r) puts the period in B_dR^+. -/
noncomputable def crystallineFiltrationZ (r : ℤ) : Submodule ℚ_[p] D where
  carrier := {x | ∃ y : B⁺, β y = (((↑(T^(-r)) : D)*x : D) : B)}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨x+y,?_⟩
    rw [map_add,hx,hy,mul_add]
    rfl
  smul_mem' := by
    rintro a x ⟨y,hy⟩
    refine ⟨algebraMap ℚ_[p] B⁺ a*y,?_⟩
    rw [map_mul,hy,Algebra.smul_def]
    change (κ a : B)*(((↑(T^(-r)) : D)*x : D) : B) =
      (((↑(T^(-r)) : D)*(κ a*x)) : D)
    push_cast
    ring

local notation "FilZ" => crystallineFiltrationZ p

/-- The inclusion of the Tate line into filtration degree r, using the actual
cyclotomic period to trivialize the Tate twist. -/
noncomputable def crystallineTateInclusion (r : ℤ) : ℚ_[p] →ₗ[ℚ_[p]] FilZ r where
  toFun a := ⟨(↑(T^r) : D)*κ a, ⟨algebraMap ℚ_[p] B⁺ a, by
    change (κ a : B)=(((↑(T^(-r)) : D)*((↑(T^r) : D)*κ a)) : D)
    rw [← mul_assoc,unit_neg_zpow_mul,one_mul]⟩⟩
  map_add' a b := Subtype.ext (by simp [mul_add])
  map_smul' a b := Subtype.ext (by
    change (↑(T^r) : D)*κ (a*b)=κ a*((↑(T^r) : D)*κ b)
    rw [map_mul]
    ring)

/-- The normalized Frobenius minus identity on the actual crystalline
filtration. -/
noncomputable def crystallineFrobeniusDifference (r : ℤ) : FilZ r →ₗ[ℚ_[p]] D where
  toFun x := (↑(P^(-r)) : D)*F x-x
  map_add' x y := by
    change (↑(P^(-r)) : D)*F ((x : D)+y)-((x : D)+y) =
      ((↑(P^(-r)) : D)*F x-x)+((↑(P^(-r)) : D)*F y-y)
    rw [map_add]
    ring
  map_smul' a x := by
    change (↑(P^(-r)) : D)*F (κ a*x)-κ a*x =
      κ a*((↑(P^(-r)) : D)*F x-(x : D))
    rw [map_mul,frobeniusBCris_algebraMap_padic]
    ring

private theorem frobenius_difference_on_twist (r : ℤ) (y : D) :
    (↑(P^(-r)) : D)*F ((↑(T^r) : D)*y)-(↑(T^r) : D)*y =
      (↑(T^r) : D)*(F y-y) := by
  rw [map_mul,frobenius_zpow_period]
  linear_combination (↑(T^r) : D)*F y*unit_neg_zpow_mul p P r

/-- Fontaine–Ouyang, Theorem 6.25(3): the fundamental filtered crystalline
sequence is exact in every integer degree, including for p=2. -/
theorem crystalline_fundamental_filtered_sequence (r : ℤ) :
    Function.Injective (crystallineTateInclusion p r) ∧
    Function.Exact (crystallineTateInclusion p r) (crystallineFrobeniusDifference p r) ∧
    Function.Surjective (crystallineFrobeniusDifference p r) := by
  refine ⟨?_,?_,?_⟩
  · intro a b h
    apply (κ).injective
    apply mul_left_cancel₀ ((T^r).isUnit.ne_zero)
    exact congrArg Subtype.val h
  · intro x
    constructor
    · intro hx
      let y : D := (↑(T^(-r)) : D)*x
      have hdec : (x : D)=(↑(T^r) : D)*y := by
        dsimp [y]
        rw [← mul_assoc,unit_zpow_mul_neg,one_mul]
      have hzero : (↑(T^r) : D)*(F y-y)=0 := by
        change (↑(P^(-r)) : D)*F x-(x : D)=0 at hx
        rw [hdec,frobenius_difference_on_twist] at hx
        exact hx
      have hy : F y=y := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ((T^r).isUnit.ne_zero))
      obtain ⟨a,ha⟩ := frobeniusBCris_fixed_filZero p y hy x.prop
      refine ⟨a,Subtype.ext ?_⟩
      change (↑(T^r) : D)*κ a=(x : D)
      rw [ha,← hdec]
    · rintro ⟨a,rfl⟩
      change (↑(P^(-r)) : D)*F ((↑(T^r) : D)*κ a)-(↑(T^r) : D)*κ a=0
      rw [frobenius_difference_on_twist,frobeniusBCris_algebraMap_padic,sub_self,mul_zero]
  · intro b
    obtain ⟨y,⟨z,hz⟩,hy⟩ := exists_bCris_filZero_frobenius_sub_self p ((↑(T^(-r)) : D)*b)
    let x : FilZ r := ⟨(↑(T^r) : D)*y,⟨z,by
      rw [hz]
      change (y : B)=(((↑(T^(-r)) : D)*((↑(T^r) : D)*y)) : D)
      rw [← mul_assoc,unit_neg_zpow_mul,one_mul]⟩⟩
    refine ⟨x,?_⟩
    change (↑(P^(-r)) : D)*F ((↑(T^r) : D)*y)-(↑(T^r) : D)*y=b
    rw [frobenius_difference_on_twist,hy,← mul_assoc,unit_zpow_mul_neg,one_mul]

private theorem exists_crystalline_theta_lift (c : C) :
    ∃ y : B⁺, β y∈D ∧ thetaDeRham O p C y=c := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖c‖ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  have hz : ‖(p : C)^n*c‖≤1 := by
    rw [norm_mul,norm_pow,norm_p p C,inv_pow]
    exact inv_mul_le_one_of_le₀ hn.le (by positivity)
  obtain ⟨a,ha⟩ := thetaACris_surjective p C (⟨_,hz⟩ : O)
  let q : ℚ_[p] := ((p : ℚ_[p])^n)⁻¹
  let y := algebraMap ℚ_[p] B⁺ q*(a : B⁺)
  refine ⟨y,?_,?_⟩
  · dsimp [y]
    rw [map_mul]
    exact mul_mem (algebraMap_padic_mem_bCris q) (algebraMap_mem_bCris a.prop)
  · dsimp [y]
    rw [map_mul,thetaDeRham_algebraMap_padic,← coe_thetaACris,ha]
    change algebraMap ℚ_[p] C q*((p : C)^n*c)=c
    have hq : algebraMap ℚ_[p] C q*(p : C)^n=1 := by
      rw [← map_natCast (algebraMap ℚ_[p] C),← map_pow,← map_mul]
      dsimp [q]
      rw [inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)),map_one]
    rw [← mul_assoc,hq,one_mul]

private theorem exists_crystalline_approximation (n : ℕ) (x : B⁺) :
    ∃ y : B⁺, β y∈D ∧ x-y∈maximalIdeal B⁺^n := by
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,hxy⟩ := ih
    have hspan : maximalIdeal B⁺=span {(t : B⁺)} :=
      maximalIdeal_bDeRhamPlus_eq_span_periodLog (exists_isTateGenerator p C).choose_spec
    rw [hspan,mem_span_singleton_pow] at hxy
    obtain ⟨c,hc⟩ := hxy
    obtain ⟨z,hz,hθ⟩ := exists_crystalline_theta_lift p (thetaDeRham O p C c)
    refine ⟨y+(t : B⁺)^n*z,?_,?_⟩
    · rw [map_add,map_mul,map_pow]
      exact add_mem hy (mul_mem (pow_mem (algebraMap_mem_bCris (t).prop) n) hz)
    · have hcz : c-z∈maximalIdeal B⁺ := by rw [mem_maximalIdeal_bDeRhamPlus_iff,map_sub,hθ,sub_self]
      have ht : (t : B⁺)∈maximalIdeal B⁺ := (mem_maximalIdeal _).mpr (irreducible_tCris p C).not_isUnit
      have hh : x-(y+(t : B⁺)^n*z)=(t : B⁺)^n*(c-z) := by rw [← sub_sub,hc,mul_sub]
      rw [hh,pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ht _) hcz

/-- Every de Rham period is congruent modulo B_dR^+ to a crystalline
period. This follows from the actual theta-surjectivity and finite Hodge
jets, not an assumed comparison axiom. -/
theorem exists_crystalline_representative_mod_deRhamPlus (b : B) :
    ∃ x : D, ∃ y : B⁺, b-(x : B)=β y := by
  have : IsLocalization.Away (t : B⁺) B :=
    isLocalizationAway_periodLog (exists_isTateGenerator p C).choose_spec
  obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj (t : B⁺) b
  have hc' : β (t : B⁺)^n*b=β c := by simpa [mul_comm] using hc
  obtain ⟨z,hz,hcz⟩ := exists_crystalline_approximation p n c
  have hspan : maximalIdeal B⁺=span {(t : B⁺)} :=
    maximalIdeal_bDeRhamPlus_eq_span_periodLog (exists_isTateGenerator p C).choose_spec
  rw [hspan,mem_span_singleton_pow] at hcz
  obtain ⟨y,hy⟩ := hcz
  obtain ⟨v,hv⟩ := (IsLocalization.Away.algebraMap_isUnit (S := D) t).exists_right_inv
  let x : D := v^n*⟨β z,hz⟩
  have htx : τ^n*x=⟨β z,hz⟩ := by
    dsimp [x]
    rw [← mul_assoc,← mul_pow,hv,one_pow,one_mul]
  refine ⟨x,y,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero n (algebraMap_tCris_ne_zero p C))
  have htx' : β (t : B⁺)^n*(x : B)=β z := congrArg (fun x : D => (x : B)) htx
  rw [mul_sub,hc',htx',← map_sub,hy,map_mul,map_pow]

/-- The ring B_e of actual Frobenius-fixed crystalline periods, as a
subalgebra of B_cris. -/
noncomputable def crystallineBe : Subalgebra ℚ_[p] D :=
  { (F).eqLocus (RingHom.id D) with
    algebraMap_mem' := fun a => frobeniusBCris_algebraMap_padic p a }

local notation "Be" => crystallineBe p

/-- The canonical de Rham inclusion is linear over the p-adic field. -/
noncomputable def deRhamPlusInclusion : B⁺ →ₗ[ℚ_[p]] B where
  toFun := β
  map_add' := map_add _
  map_smul' a x := by
    change β (algebraMap ℚ_[p] B⁺ a*x)=algebraMap ℚ_[p] B a*β x
    rw [map_mul]
    rfl

/-- The actual image of B_dR^+ inside B_dR, considered as a p-adic vector
subspace. -/
noncomputable def deRhamPlusImage : Submodule ℚ_[p] B :=
  (deRhamPlusInclusion p).range

noncomputable def crystallineBeEmbedding : Be →ₗ[ℚ_[p]] B where
  toFun x := ((x : D) : B)
  map_add' _ _ := rfl
  map_smul' a x := by
    change ((κ a*(x : D) : D) : B)=algebraMap ℚ_[p] B a*((x : D) : B)
    rfl

/-- The quotient map from B_e into B_dR / B_dR^+. -/
noncomputable def crystallineBeToDeRhamQuotient :
    Be →ₗ[ℚ_[p]] B ⧸ deRhamPlusImage p :=
  (deRhamPlusImage p).mkQ.comp (crystallineBeEmbedding p)

/-- Fontaine's fundamental exact sequence
0 → Q_p → B_e → B_dR / B_dR^+ → 0, on the native period rings. -/
theorem crystalline_fundamental_exact_sequence :
    Function.Injective (Algebra.linearMap ℚ_[p] Be) ∧
    Function.Exact (Algebra.linearMap ℚ_[p] Be) (crystallineBeToDeRhamQuotient p) ∧
    Function.Surjective (crystallineBeToDeRhamQuotient p) := by
  refine ⟨(algebraMap ℚ_[p] Be).injective,?_,?_⟩
  · intro x
    constructor
    · intro hx
      change (deRhamPlusImage p).mkQ ((x : D) : B)=0 at hx
      obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
      have hfix : F (x : D)=x := x.prop
      obtain ⟨a,ha⟩ := frobeniusBCris_fixed_filZero p (x : D) hfix ⟨y,hy⟩
      exact ⟨a,Subtype.ext ha⟩
    · rintro ⟨a,rfl⟩
      change (deRhamPlusImage p).mkQ (β (algebraMap ℚ_[p] B⁺ a))=0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨algebraMap ℚ_[p] B⁺ a,rfl⟩
  · intro q
    obtain ⟨b,rfl⟩ := (deRhamPlusImage p).mkQ_surjective q
    obtain ⟨x,y,hxy⟩ := exists_crystalline_representative_mod_deRhamPlus p b
    obtain ⟨z,⟨w,hw⟩,hz⟩ := exists_bCris_filZero_frobenius_sub_self p (F x-x)
    let e : Be := ⟨x-z,by
      change F (x-z)=x-z
      rw [map_sub]
      linear_combination -hz⟩
    refine ⟨e,?_⟩
    change (deRhamPlusImage p).mkQ ((e : D) : B)=(deRhamPlusImage p).mkQ b
    rw [← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨-y-w,?_⟩
    change β (-y-w)=((e : D) : B)-b
    rw [map_sub,map_neg,← hxy,hw]
    dsimp [e]
    ring

private theorem coe_crystallinePeriodUnit_zpow (r : ℤ) :
    (((T^r : Dˣ) : D) : B)=β (t : B⁺)^r := by
  have h := congrArg Units.val (map_zpow (Units.map (BCris p C).subtype.toMonoidHom) T r)
  rw [Units.val_zpow_eq_zpow_val] at h
  refine h.trans (congrArg (·^r) ?_)
  exact congrArg Subtype.val (coe_crystallinePeriodUnit p)

/-- The true Galois action on every integral power of the cyclotomic
crystalline unit is the corresponding cyclotomic character. -/
theorem smul_crystallinePeriodUnit_zpow (r : ℤ) (g : GQp p) :
    g • (↑(T^r) : D)=κ (((cyc p g : ℤ_[p]) : ℚ_[p])^r)*(↑(T^r) : D) := by
  let c : ℚ_[p] := (cyc p g : ℤ_[p])
  apply Subtype.ext
  rw [coe_smul_bCris,coe_crystallinePeriodUnit_zpow,Subring.coe_mul,coe_crystallinePeriodUnit_zpow]
  have h : g • (β (t : B⁺)^r)=(g • β (t : B⁺))^r :=
    map_zpow₀ (MulSemiringAction.toRingHom (GQp p) B g) _ _
  rw [h,smul_algebraMap_bDeRham,smul_tCris,map_mul,mul_zpow]
  have h₁ : β (algebraMap ℚ_[p] B⁺ c)^r=β (algebraMap ℚ_[p] B⁺ (c^r)) :=
    (map_zpow₀ ((β).comp (algebraMap ℚ_[p] B⁺)) _ r).symm
  rw [h₁]
  rfl

private theorem smul_crystallinePrimeUnit_zpow (r : ℤ) (g : GQp p) :
    g • (↑(P^r) : D)=(↑(P^r) : D) := by
  let σ := MulSemiringAction.toRingHom (GQp p) D g
  have h : Units.map σ.toMonoidHom P=P := by
    apply Units.ext
    change σ (P : D)=P
    rw [coe_crystallinePrimeUnit,map_natCast]
  change (↑(Units.map σ.toMonoidHom (P^r)) : D)=_
  rw [map_zpow,h]

/-- The crystalline filtration is invariant under the absolute Galois group
for every integer filtration degree. -/
theorem crystallineFiltrationZ_smul_mem (r : ℤ) (g : GQp p) {x : D}
    (hx : x∈FilZ r) : g • x∈FilZ r := by
  let c : ℚ_[p] := (cyc p g : ℤ_[p])
  have hc : c≠0 := by
    rw [← norm_ne_zero_iff,show c=((cyc p g : ℤ_[p]) : ℚ_[p]) from rfl,← PadicInt.norm_def,PadicInt.norm_units]
    exact one_ne_zero
  obtain ⟨y,hy⟩ := hx
  have hg := congrArg (fun b : B => g • b) hy
  rw [smul_algebraMap_bDeRham,← coe_smul_bCris,smul_mul',smul_crystallinePeriodUnit_zpow] at hg
  have hprod : κ (c^r)*κ (c^(-r))=1 := by
    rw [← map_mul,← zpow_add₀ hc,add_neg_cancel,zpow_zero,map_one]
  refine ⟨algebraMap ℚ_[p] B⁺ (c^r)*g • y,?_⟩
  rw [map_mul,hg]
  change ((κ (c^r) * ((κ (c^(-r))*(↑(T^(-r)) : D))*(g • x)) : D) : B) =
    (((↑(T^(-r)) : D)*(g • x)) : D)
  apply congrArg (fun d : D => (d : B))
  linear_combination ((↑(T^(-r)) : D)*(g • x))*hprod

/-- The inclusion of the Tate line intertwines the actual cyclotomic twist
of the scalar with the actual crystalline Galois action. -/
theorem crystallineTateInclusion_galois (r : ℤ) (g : GQp p) (a : ℚ_[p]) :
    g • (crystallineTateInclusion p r a : D) =
      (crystallineTateInclusion p r ((((cyc p g : ℤ_[p]) : ℚ_[p])^r)*a) : D) := by
  have ha : g • κ a=κ a := (forall_smul_eq_iff_bCris.mpr ⟨a,rfl⟩) g
  change g • ((↑(T^r) : D)*κ a) = (↑(T^r) : D)*κ ((((cyc p g : ℤ_[p]) : ℚ_[p])^r)*a)
  rw [smul_mul',smul_crystallinePeriodUnit_zpow,ha,map_mul]
  ring

/-- The normalized filtered difference is Galois equivariant. -/
theorem crystallineFrobeniusDifference_galois (r : ℤ) (g : GQp p) (x : FilZ r) :
    crystallineFrobeniusDifference p r ⟨g • (x : D),crystallineFiltrationZ_smul_mem p r g x.prop⟩ =
      g • crystallineFrobeniusDifference p r x := by
  change (↑(P^(-r)) : D)*F (g • (x : D))-g • (x : D) =
    g • ((↑(P^(-r)) : D)*F x-(x : D))
  rw [smul_sub,smul_mul',smul_crystallinePrimeUnit_zpow,frobeniusBCris_smul]

/-- The subspace used in the quotient fundamental sequence is Galois stable. -/
theorem deRhamPlusImage_smul_mem (g : GQp p) {x : B}
    (hx : x∈deRhamPlusImage p) : g • x∈deRhamPlusImage p := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨g • y,(smul_algebraMap_bDeRham p C g y).symm⟩

/-- The ring B_e is Galois stable. -/
theorem crystallineBe_smul_mem (g : GQp p) {x : D}
    (hx : x∈Be) : g • x∈Be := by
  change F x=x at hx
  change F (g • x)=g • x
  rw [frobeniusBCris_smul,hx]

/-- Projection to the natural de Rham quotient intertwines the Galois
action on fixed crystalline periods with that on representative periods. -/
theorem crystallineBeToDeRhamQuotient_galois (g : GQp p) (x : Be) :
    crystallineBeToDeRhamQuotient p ⟨g • (x : D),crystallineBe_smul_mem p g x.prop⟩ =
      (deRhamPlusImage p).mkQ (g • ((x : D) : B)) := by
  change (deRhamPlusImage p).mkQ ((g • (x : D) : D) : B) = _
  rw [coe_smul_bCris]

end TruthMines.Core.NumberTheory.PadicHodge
