module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineFundamentalSequence
public import TruthMines.Core.NumberTheory.PadicHodge.HodgeTate

/-!
# Comparison of crystalline and de Rham filtrations

The native integer-indexed crystalline filtration pulls back the existing
de Rham Hodge filtration, and compares with the integral crystalline ideal.
The comparison is independent of the two choices of uniformizer.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal Finset Filter IsLocalRing TruthMines.Core.NumberTheory.Arith.Local
open scoped TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime]

local notation "C" => ℂ_[p]
local notation "O" => integers C
local notation "A" => ACris p C
local notation "B⁺" => BDeRhamPlus O p
local notation "B" => BDeRham O p
local notation "D" => BCris p C
local notation "α" => algebraMap A D
local notation "β" => algebraMap B⁺ B
local notation "t" => tCris p C
local notation "T" => crystallinePeriodUnit p
local notation "Fil" => crystallineFiltration p C
local notation "FilZ" => crystallineFiltrationZ p

private theorem mem_crystallineFiltrationZ_iff_mul (r : ℤ) (x : D) :
    x ∈ FilZ r ↔ ∃ y : B⁺, β (t : B⁺)^r*β y = (x : B) := by
  have ht : β (t : B⁺)≠0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B⁺ B)).2 (irreducible_tCris p C).ne_zero
  change (∃ y : B⁺, β y=(((↑(T^(-r)) : D)*x : D) : B)) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    rw [hy,Subring.coe_mul,coe_crystallinePeriodUnit_zpow,← mul_assoc,← zpow_add₀ ht,
      add_neg_cancel,zpow_zero,one_mul]
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    rw [Subring.coe_mul,coe_crystallinePeriodUnit_zpow,← hy,← mul_assoc,← zpow_add₀ ht,
      neg_add_cancel,zpow_zero,one_mul]

/-- The crystalline filtration is exactly the pullback of the existing
de Rham Hodge filtration, independently of the chosen uniformizer. -/
theorem mem_crystallineFiltrationZ_iff (K : IntermediateField ℚ_[p] (Qpbar p))
    (r : ℤ) (x : D) :
    x ∈ FilZ r ↔ (x : B) ∈ LinearMap.range (mulPeriodPow K r) := by
  rw [mem_crystallineFiltrationZ_iff_mul]
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.associated_of_irreducible B⁺
    (irreducible_tCris p C) (irreducible_periodT (p := p))
  have h : β (periodT p) = β (t : B⁺)*β (u : B⁺) := by rw [← hu,map_mul]
  have hupow (n : ℤ) : β (↑(u^n) : B⁺) = β (u : B⁺)^n := by
    have hh := congrArg Units.val (map_zpow (Units.map (β).toMonoidHom) u n)
    rw [Units.val_zpow_eq_zpow_val] at hh
    exact hh
  have hne : β (u : B⁺)≠0 := (u.isUnit.map β).ne_zero
  have hc : β (u : B⁺)^r*β (u : B⁺)^(-r)=1 := by
    rw [← zpow_add₀ hne,add_neg_cancel,zpow_zero]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨(↑(u^(-r)) : B⁺)*y,?_⟩
    change β (periodT p)^r*β ((↑(u^(-r)) : B⁺)*y)=(x : B)
    rw [h,map_mul,mul_zpow,hupow,← hy]
    linear_combination (β (t : B⁺)^r*β y)*hc
  · rintro ⟨y,hy⟩
    refine ⟨(↑(u^r) : B⁺)*y,?_⟩
    change β (periodT p)^r*β y=(x : B) at hy
    rw [h,mul_zpow] at hy
    rw [map_mul,hupow,← mul_assoc,hy]

/-- The integral and rational crystalline Hodge filtrations agree along
the canonical inclusion of the integral ring. -/
theorem algebraMap_aCris_mem_crystallineFiltrationZ (r : ℕ) (a : A) :
    α a ∈ FilZ (r : ℤ) ↔ a ∈ Fil r := by
  rw [mem_crystallineFiltrationZ_iff_mul]
  change (∃ y : B⁺, β (t : B⁺)^(r : ℤ)*β y = β (a : B⁺)) ↔
    (a : B⁺) ∈ maximalIdeal B⁺ ^ r
  rw [(irreducible_tCris p C).maximalIdeal_eq,span_singleton_pow,mem_span_singleton]
  simp only [zpow_natCast,← map_pow,← map_mul]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y, (IsFractionRing.injective B⁺ B hy).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,congrArg β hy.symm⟩

/-- The Hodge filtration on actual crystalline periods is decreasing. -/
theorem crystallineFiltrationZ_antitone : Antitone (FilZ) := by
  refine antitone_int_of_succ_le (fun i => ?_)
  intro x hx
  let K : IntermediateField ℚ_[p] (Qpbar p) := ⊥
  apply (mem_crystallineFiltrationZ_iff p K i x).2
  have h := (mem_crystallineFiltrationZ_iff p K (i+1) x).1 hx
  rw [mulPeriodPow_succ] at h
  exact LinearMap.range_comp_le_range _ _ h

/-- The Hodge filtration on actual crystalline periods is multiplicative. -/
theorem mul_mem_crystallineFiltrationZ (r s : ℤ) {x y : D}
    (hx : x ∈ FilZ r) (hy : y ∈ FilZ s) : x*y ∈ FilZ (r+s) := by
  obtain ⟨a,ha⟩ := (mem_crystallineFiltrationZ_iff_mul p r x).1 hx
  obtain ⟨b,hb⟩ := (mem_crystallineFiltrationZ_iff_mul p s y).1 hy
  have ht : β (t : B⁺)≠0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B⁺ B)).2 (irreducible_tCris p C).ne_zero
  refine (mem_crystallineFiltrationZ_iff_mul p (r+s) (x*y)).2 ⟨a*b,?_⟩
  rw [map_mul,zpow_add₀ ht,Subring.coe_mul,← ha,← hb]
  ring

/-- The actual crystalline filtration is exhaustive. -/
theorem exists_mem_crystallineFiltrationZ (x : D) : ∃ r : ℤ, x ∈ FilZ r := by
  obtain ⟨r,hr⟩ := exists_mem_range_mulPeriodPow (⊥ : IntermediateField ℚ_[p] (Qpbar p)) (x : B)
  exact ⟨r,(mem_crystallineFiltrationZ_iff p ⊥ r x).2 hr⟩

/-- The actual crystalline filtration is separated. -/
theorem eq_zero_of_forall_mem_crystallineFiltrationZ (x : D)
    (h : ∀ r : ℤ, x ∈ FilZ r) : x=0 := by
  apply Subtype.ext
  exact eq_zero_of_forall_mem_range_mulPeriodPow (⊥ : IntermediateField ℚ_[p] (Qpbar p))
    (fun r => (mem_crystallineFiltrationZ_iff p ⊥ r x).1 (h r))


/-- The de Rham plus image is the degree-zero piece of the existing de Rham
Hodge filtration. -/
theorem mem_deRhamPlusImage_iff (K : IntermediateField ℚ_[p] (Qpbar p)) (x : B) :
    x ∈ deRhamPlusImage p ↔ x ∈ LinearMap.range (mulPeriodPow K 0) := by
  change (∃ y : B⁺, β y=x) ↔ ∃ y : B⁺, β (periodT p)^(0 : ℤ)*β y=x
  simp


end TruthMines.Core.NumberTheory.PadicHodge
