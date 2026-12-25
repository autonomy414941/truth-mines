/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.SurfaceTameComparison

/-! # Local two-dimensional tame-symbol reciprocity
Both rational equations are allowed to have zeros or poles along the same
divisor. Orders are computed on the actual, potentially singular prime curve. -/

@[expose] public noncomputable section
open Function Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives.DivisorTame
open PeriodicIndex CurveBranch
universe u v
variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [IsLocalRing A]
variable {F : Type v} [Field F] [Algebra A F] [IsFractionRing A F]
variable (hd : ringKrullDim A = 2)
local instance {R : Type*} [CommRing R] [IsNoetherianRing R] : Fintype (minimalPrimes R) :=
  (minimalPrimes.finite_of_isNoetherianRing R).fintype

/-- The sum of true tame-symbol orders over any finite set containing all
height-one primes of the product of two regular equations is zero. -/
theorem reciprocity_regular (a b : A) (ha : a ≠ 0) (hb : b ≠ 0)
    (S : Finset (PrimeSpectrum A))
    (hS : ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 → a*b ∈ p.asIdeal → p ∈ S) :
    ∑ p ∈ S, flagTerm p hd (regularFunction (K := F) a ha) (regularFunction b hb) = 0 := by
  classical
  let R := modEqn (a*b)
  let I : Ideal A := Ideal.span {a*b}
  let g : A →+* R := Ideal.Quotient.mk I
  let e := principalComponentEquiv (a*b) (mul_ne_zero ha hb)
  let p : minimalPrimes R → PrimeSpectrum A := fun q ↦ (e q).val
  let B := Finset.univ.image p
  let term := fun q : PrimeSpectrum A ↦ flagTerm q hd (regularFunction (K := F) a ha) (regularFunction b hb)
  have hra := mem_nonZeroDivisors_iff_ne_zero.mpr ha
  have hrb := mem_nonZeroDivisors_iff_ne_zero.mpr hb
  have : Ring.KrullDimLE 1 R := by
    rw [Ring.krullDimLE_iff]
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    change ringKrullDim (A ⧸ I) + 1 ≤ 1 + 1
    have he := ringKrullDim_quotient_succ_le_of_nonZeroDivisor ((nonZeroDivisors A).mul_mem hra hrb)
    rw [hd] at he
    exact he
  have pinj : Injective p := fun q r h ↦ e.injective (Subtype.ext h)
  have iffB (q : PrimeSpectrum A) : q ∈ B ↔ q.asIdeal.height = 1 ∧ a*b ∈ q.asIdeal := by
    constructor
    · intro h
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
      exact (e r).property
    · intro h
      obtain ⟨r,hr⟩ := e.surjective ⟨q,h⟩
      exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,congrArg Subtype.val hr⟩
  have eSum : ∑ q ∈ B,term q = ∑ q ∈ S,term q := by
    apply Finset.sum_subset (fun q h ↦ hS q ((iffB q).mp h).1 ((iffB q).mp h).2)
    intro q hq h
    by_cases ht : q.asIdeal.height = 1
    · exact flagTerm_regular_zero q hd ha hb (fun hm ↦ h ((iffB q).mpr ⟨ht,hm⟩))
    · simp [term,flagTerm,ht]
  have eq (q : minimalPrimes R) : quotientBranchIndex a b q = -term (p q) := by
    have hh := (e q).property.1
    change _ = -flagTerm (p q) hd _ _
    rw [flagTerm,dif_pos hh]
    let h := branchAnnihilator (g a) (g b) (ModuleCat.of R R) (quotientAnnihilator a b) q
    have hf := quotientBranch_homology_finite a b hra hrb q
    exact branchIndex_eq_neg_tame (F := F) g Ideal.Quotient.mk_surjective q hh hd a b ha hb
      (Ideal.mk_ker (I := I)) (fun x ↦ principalQuotient_branchOrd (a*b) x ⟨q.val,q.property.isPrime⟩) h hf
  have total := sum_branchIndex_zero a b hra hrb
  simp_rw [eq] at total
  rw [Finset.sum_neg_distrib,neg_eq_zero] at total
  change ∑ q ∈ S,term q = 0
  rw [←eSum,Finset.sum_image (fun q _ r _ h ↦ pinj h)]
  exact total

/-- The two-dimensional tame-symbol reciprocity law for a normal Noetherian
local domain, without proper-intersection hypotheses, excellence, or a residue
field restriction. The set S need only contain the actual nonunit supports. -/
theorem reciprocity (x y : Fˣ) (S : Finset (PrimeSpectrum A))
    (hS : ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      (¬ isLocalFractionUnit p (x:F)) ∨ (¬ isLocalFractionUnit p (y:F)) → p ∈ S) :
    ∑ p ∈ S,flagTerm p hd x y = 0 := by
  classical
  have present (z : Fˣ) : ∃ (a b : A) (ha : a ≠ 0) (hb : b ≠ 0),
      z = regularFunction a ha/regularFunction b hb := by
    obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (A := A) (z:F)
    have ha : a ≠ 0 := fun h ↦ z.ne_zero (by rw [←e,h,map_zero,zero_div])
    exact ⟨a,b,ha,mem_nonZeroDivisors_iff_ne_zero.mp hb,Units.ext (by simpa only [Units.val_div_eq_div_val,regularFunction,Units.val_mk0] using e.symm)⟩
  obtain ⟨a,b,ha,hb,ex⟩ := present x
  obtain ⟨c,d,hc,hd',ey⟩ := present y
  let k := a*b*(c*d)
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hc hd')
  let T := S ∪ (finite_heightOne_through_equation hk).toFinset
  have enlarge : ∑ p ∈ S,flagTerm p hd x y = ∑ p ∈ T,flagTerm p hd x y := by
    apply Finset.sum_subset Finset.subset_union_left
    intro p _ hps
    by_cases hp : p.asIdeal.height = 1
    · apply flagTerm_localUnits
      · by_contra h; exact hps (hS p hp (Or.inl h))
      · by_contra h; exact hps (hS p hp (Or.inr h))
    · simp [flagTerm,hp]
  rw [enlarge,ex,ey]
  simp_rw [flagTerm_div_left,flagTerm_div_right]
  simp only [Finset.sum_sub_distrib]
  have includes (u v : A) (div : u*v ∣ k) (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)
      (hp' : u*v ∈ p.asIdeal) : p ∈ T := by
    apply Finset.mem_union_right
    apply (finite_heightOne_through_equation hk).mem_toFinset.mpr
    exact ⟨hp,Ideal.mem_of_dvd _ div hp'⟩
  rw [reciprocity_regular hd a c ha hc T (includes a c ⟨b*d,by dsimp [k];ring⟩),
    reciprocity_regular hd a d ha hd' T (includes a d ⟨b*c,by dsimp [k];ring⟩),
    reciprocity_regular hd b c hb hc T (includes b c ⟨a*d,by dsimp [k];ring⟩),
    reciprocity_regular hd b d hb hd' T (includes b d ⟨a*c,by dsimp [k];ring⟩)]
  norm_num

/-- The finite-support sum of the successive Gersten boundaries of any
Milnor symbol {x,y} vanishes at the closed point. -/
theorem finsum_tame_orders_eq_zero (x y : Fˣ) :
    (∑ᶠ p : PrimeSpectrum A,flagTerm p hd x y) = 0 := by
  classical
  let P := (finite_heightOne_nonunit (R := A) (x:F) x.ne_zero).toFinset ∪
    (finite_heightOne_nonunit (R := A) (y:F) y.ne_zero).toFinset
  have hP (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)
      (H : (¬ isLocalFractionUnit p (x:F)) ∨ (¬ isLocalFractionUnit p (y:F))) : p ∈ P := by
    rcases H with h|h
    · apply Finset.mem_union_left; exact (finite_heightOne_nonunit (R := A) (x:F) x.ne_zero).mem_toFinset.mpr ⟨hp,h⟩
    · apply Finset.mem_union_right; exact (finite_heightOne_nonunit (R := A) (y:F) y.ne_zero).mem_toFinset.mpr ⟨hp,h⟩
  rw [←reciprocity hd x y P hP]
  apply finsum_eq_sum_of_support_subset
  intro p hp
  by_contra h
  have H : flagTerm p hd x y = 0 := by
    by_cases hd' : p.asIdeal.height = 1
    · apply flagTerm_localUnits
      · by_contra hx; exact h (hP p hd' (Or.inl hx))
      · by_contra hy; exact h (hP p hd' (Or.inr hy))
    · simp [flagTerm,hd']
  exact hp H

end TruthMines.Core.Geometry.EtaleMotives.DivisorTame
