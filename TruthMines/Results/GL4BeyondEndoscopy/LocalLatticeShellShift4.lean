-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalConductorShellReciprocity4
public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderUnitAction4
public import TruthMines.Results.GL4BeyondEndoscopy.ConductorBoxShift4

/-! # Exact shell-numerator scaling for actual valuation multiplication -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "Z" => (monogenicLocalProductIntegers4 P v)
local notation "q" => v.asIdeal.absNorm
attribute [local instance] Place.Above.finite

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "d" => localConductorValuations4 P v hP
local notation "T" => (LocalConductorBox4 P v hP)
local notation "U" => (localConductorUnitGroup4 P v hP)

/-- Count the actual unit representatives whose valuation generator
belongs to the integral lattice, for arbitrary nonnegative tuples. -/
def localLatticeUnitMeanAt4 (M : AddSubgroup Z) (k : W → ℕ) : ℝ :=
  (Nat.card {u : U // (localConductorUnitRep4 P v hP u).val*
    localProductValuationGenerator4 P v k ∈ M} : ℝ)/Nat.card U

theorem localLatticeUnitMeanAt4_eq (M : AddSubgroup Z)
    (hM : (C₀).toAddSubgroup≤M) (t : T) :
    localConductorUnitMean4 P v hP (M.map (localConductorQuotientMap4 P v hP)) t =
      localLatticeUnitMeanAt4 P v hP M (fun w => (t w).val) := by
  let f := localConductorQuotientMap4 P v hP
  have he (u : U) :
      (u.val : G)*Ideal.Quotient.mk C₀ (localConductorBoxGenerator4 P v hP t) ∈ M.map f ↔
        (localConductorUnitRep4 P v hP u).val*localConductorBoxGenerator4 P v hP t ∈ M := by
    have hu : (u.val : G) = Ideal.Quotient.mk C₀ (localConductorUnitRep4 P v hP u).val :=
      (congrArg Units.val (localConductorUnitRep4_spec P v hP u)).symm
    rw [hu,←map_mul]
    change _ ∈ (M.map f).comap f ↔ _
    rw [AddSubgroup.comap_map_eq,localConductorQuotientMap4_ker,sup_of_le_left hM]
  unfold localConductorUnitMean4 localLatticeUnitMeanAt4
  congr 1
  exact congrArg (fun n : ℕ => (n : ℝ)) (Nat.card_congr (Equiv.subtypeEquivRight he))

theorem localValuationGenerator4_mul_add (k t : W → ℕ) :
    localProductValuationGenerator4 P v k * localProductValuationGenerator4 P v t =
      localProductValuationGenerator4 P v (fun w => k w+t w) := by
  let e := localProductIntegerEquiv4 P v
  apply e.injective
  rw [map_mul]
  funext w
  change (e ((localProductIntegerEquiv4 P v).symm _) w) *
    (e ((localProductIntegerEquiv4 P v).symm _) w) = _
  simp [e,localProductValuationGenerator4,pow_add]

/-- A cutoff deep enough to lie inside a lattice makes membership
invariant under truncation, before or after multiplication by an
actual unit. -/
theorem localLatticeUnitMeanAt4_clip (M : AddSubgroup Z) (e k : W → ℕ)
    (he : (Ideal.span {localProductValuationGenerator4 P v e}).toAddSubgroup ≤ M) :
    localLatticeUnitMeanAt4 P v hP M k =
      localLatticeUnitMeanAt4 P v hP M (fun w => min (k w) (e w)) := by
  let a := localProductValuationGenerator4 P v k
  let b := localProductValuationGenerator4 P v (fun w => min (k w) (e w))
  let I := Ideal.span {localProductValuationGenerator4 P v e}
  have hd : a-b ∈ I := by
    change a-b ∈ Ideal.span {localProductValuationGenerator4 P v e}
    rw [localValuationIdeal4_mem_iff]
    intro w
    rw [map_sub,Pi.sub_apply]
    change (localProductUniformizer4 P v w)^e w ∣
      (localProductUniformizer4 P v w)^k w-(localProductUniformizer4 P v w)^min (k w) (e w)
    by_cases h : k w≤e w
    · rw [min_eq_left h,sub_self]
      exact dvd_zero _
    · rw [min_eq_right (le_of_not_ge h)]
      exact dvd_sub (pow_dvd_pow _ (le_of_not_ge h)) (dvd_refl _)
  have h (u : U) :
      (localConductorUnitRep4 P v hP u).val*a∈M ↔
        (localConductorUnitRep4 P v hP u).val*b∈M := by
    let y := (localConductorUnitRep4 P v hP u).val
    have hh : y*(a-b)∈M := he (I.mul_mem_left y hd)
    constructor
    · intro hy
      exact (show y*a-y*(a-b)=y*b by ring) ▸ M.sub_mem hy hh
    · intro hy
      exact (show y*b+y*(a-b)=y*a by ring) ▸ M.add_mem hy hh
  unfold localLatticeUnitMeanAt4
  congr 1
  exact congrArg (fun n : ℕ => (n : ℝ)) (Nat.card_congr (Equiv.subtypeEquivRight h))

/-- Translating a lattice by a fixed genuine valuation tuple shifts
the unit-mean function by that tuple and kills all lower faces. -/
theorem localLatticeUnitMeanAt4_shift (M : AddSubgroup Z) (j k : W → ℕ) :
    localLatticeUnitMeanAt4 P v hP
      (M.map (valuationGeneratorMul4 P v j).toAddMonoidHom) k =
      if ∀ w,j w≤k w then
        localLatticeUnitMeanAt4 P v hP M (fun w => k w-j w) else 0 := by
  let z := localProductValuationGenerator4 P v j
  let A := valuationGeneratorMul4 P v j
  let b := localProductValuationGenerator4 P v k
  by_cases hj : ∀ w,j w≤k w
  · rw [ite_eq_left hj]
    let c := localProductValuationGenerator4 P v (fun w => k w-j w)
    have hc : z*c=b := by
      rw [show z*c=localProductValuationGenerator4 P v (fun w => j w+(k w-j w)) from
        localValuationGenerator4_mul_add P v _ _]
      congr 1
      funext w
      exact Nat.add_sub_of_le (hj w)
    have h (u : U) :
        (localConductorUnitRep4 P v hP u).val*b ∈ M.map A.toAddMonoidHom ↔
          (localConductorUnitRep4 P v hP u).val*c∈M := by
      let y := (localConductorUnitRep4 P v hP u).val
      have he : A (y*c)=y*b := by
        change z*(y*c)=y*b
        rw [mul_left_comm,hc]
      constructor
      · rintro ⟨x,hx,hx'⟩
        have hex : x=y*c := valuationGeneratorMul4_injective P v j (hx'.trans he.symm)
        exact hex ▸ hx
      · intro hx
        exact ⟨y*c,hx,he⟩
    unfold localLatticeUnitMeanAt4
    congr 1
    exact congrArg (fun n : ℕ => (n : ℝ)) (Nat.card_congr (Equiv.subtypeEquivRight h))
  · rw [ite_eq_right hj]
    have h (u : U) : ¬ (localConductorUnitRep4 P v hP u).val*b ∈ M.map A.toAddMonoidHom := by
      rintro ⟨x,hx,he⟩
      let y := localConductorUnitRep4 P v hP u
      let I := Ideal.span {z}
      have hm : y.val*b ∈ I := by
        apply Ideal.mem_span_singleton'.mpr
        exact ⟨x,by change z*x=y.val*b at he; rw [mul_comm]; exact he⟩
      have hb : b∈I := by
        have hh := I.mul_mem_left (↑y⁻¹) hm
        simpa only [←mul_assoc,Units.inv_mul,one_mul] using hh
      apply hj
      exact (localValuationIdeal4_le_iff P v j k).mp
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb))
    have : IsEmpty {u : U // (localConductorUnitRep4 P v hP u).val*
        localProductValuationGenerator4 P v k ∈ M.map (valuationGeneratorMul4 P v j).toAddMonoidHom} :=
      ⟨fun u => h u.val u.property⟩
    unfold localLatticeUnitMeanAt4
    rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]

/-- If the shifted lattice contains the exact conductor, the original
lattice already contains the conductor divided by the shift. -/
theorem localLatticeShift_contains4 (M : AddSubgroup Z) (j : W → ℕ)
    (hj : ∀ w,j w≤d w)
    (hN : (C₀).toAddSubgroup ≤ M.map (valuationGeneratorMul4 P v j).toAddMonoidHom) :
    (Ideal.span {localProductValuationGenerator4 P v (fun w => d w-j w)}).toAddSubgroup ≤ M := by
  let A := valuationGeneratorMul4 P v j
  intro x hx
  have hx' := (localValuationIdeal4_mem_iff P v _ x).mp hx
  have hAx : A x∈C₀ := by
    rw [localConductorValuations4_spec,localValuationIdeal4_mem_iff]
    intro w
    change (localProductUniformizer4 P v w)^d w ∣
      (localProductUniformizer4 P v w)^j w * localProductIntegerEquiv4 P v x w
    have h : d w=j w+(d w-j w) := (Nat.add_sub_of_le (hj w)).symm
    rw [h,pow_add]
    exact mul_dvd_mul_left _ (hx' w)
  obtain ⟨y,hy,hy'⟩ := hN hAx
  exact (valuationGeneratorMul4_injective P v j hy') ▸ hy

/-- Genuine shell-numerator scaling, for every complex argument. -/
theorem localConductorShellPolynomial4_shift (M : AddSubgroup Z) (j : W → ℕ)
    (hM : (C₀).toAddSubgroup≤M) (hj : ∀ w,j w≤d w)
    (hN : (C₀).toAddSubgroup≤ M.map (valuationGeneratorMul4 P v j).toAddMonoidHom) (X : ℂ) :
    localConductorShellPolynomial4 P v hP
      ((M.map (valuationGeneratorMul4 P v j).toAddMonoidHom).map (localConductorQuotientMap4 P v hP)) X =
      X^(∑ w : W, localProductInertiaDegree4 P v w*j w) *
        localConductorShellPolynomial4 P v hP (M.map (localConductorQuotientMap4 P v hP)) X := by
  let N := M.map (valuationGeneratorMul4 P v j).toAddMonoidHom
  let e : W → ℕ := fun w => d w-j w
  let r : W → ℂ := fun w => X^localProductInertiaDegree4 P v w
  let g : ConductorBox4 e → ℂ := fun t => localLatticeUnitMeanAt4 P v hP M (fun w => (t w).val)
  have he : ∀ w,e w≤d w := fun w => Nat.sub_le _ _
  have hMe := localLatticeShift_contains4 P v hP M j hj hN
  unfold localConductorShellPolynomial4
  simp_rw [localLatticeUnitMeanAt4_eq P v hP _ hN,localLatticeUnitMeanAt4_eq P v hP M hM]
  change (∑ t : T, (localLatticeUnitMeanAt4 P v hP N (fun w => (t w).val) : ℂ) *
      ∏ w : W, conductorShellWeight4 (r w) (t w)) = _
  have hshift (t : T) :
      (localLatticeUnitMeanAt4 P v hP N (fun w => (t w).val) : ℂ) *
        ∏ w : W, conductorShellWeight4 (r w) (t w) =
      if ht : ∀ w,j w≤(t w).val then g ((conductorBoxShiftEquiv4 d j hj).symm ⟨t,ht⟩) *
        ∏ w : W, conductorShellWeight4 (r w) (t w) else 0 := by
    rw [localLatticeUnitMeanAt4_shift P v hP M j]
    split_ifs <;> simp [g,conductorBoxShiftEquiv4]
  simp_rw [hshift]
  rw [conductorBoxShiftedWeightedSum4 d r j hj g]
  have hp : ∏ w : W, r w^j w = X^(∑ w : W, localProductInertiaDegree4 P v w*j w) := by
    simp_rw [r,←pow_mul]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [hp,← conductorBoxReduceWeightedSum4 d r e he g]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  change (localLatticeUnitMeanAt4 P v hP M (fun w => min (t w).val (e w)) : ℂ) =
    (localLatticeUnitMeanAt4 P v hP M (fun w => (t w).val) : ℂ)
  exact congrArg Complex.ofReal (localLatticeUnitMeanAt4_clip P v hP M e _ hMe).symm

/-- The exact lengths in the normalized-dual involution add to the
conductor length. -/
theorem localNormalizedDual4_colengthSum (M : NormalizedLocalOrderLattice4 P v hP) :
    normalizedLocalOrderColength4 P v hP M +
      normalizedLocalOrderColength4 P v hP (localNormalizedDual4 P v hP M).1 +
        (∑ w : W, localProductInertiaDegree4 P v w*(localNormalizedDual4 P v hP M).2 w) =
      2*monogenicLocalOrderColength4 P v hP := by
  let N := (localNormalizedDual4 P v hP M).1
  let j := (localNormalizedDual4 P v hP M).2
  let A := valuationGeneratorMul4 P v j
  have h := localConductorLatticeDual4_index P v hP M.carrier
    (normalizedLocalOrderLattice4_containsExactConductor P v hP M)
  have he : N.carrier.map A.toAddMonoidHom = localConductorLatticeDual4 P v hP M.carrier :=
    congrArg IntegralLocalOrderLattice4.carrier (localNormalizedDual4_spec P v hP M)
  rw [←he,N.carrier.index_map_of_injective (f := A.toAddMonoidHom)
    (valuationGeneratorMul4_injective P v j),
    normalizedLocalOrderColength4_spec,normalizedLocalOrderColength4_spec,
    show A.toAddMonoidHom.range.index = q^(∑ w : W,localProductInertiaDegree4 P v w*j w) from
      valuationGeneratorMul4_range_index P v j,localConductor4_index,localConductorValuations4_sum,
    ←mul_assoc,←pow_add,←pow_add] at h
  have hh := (Nat.pow_right_injective (rationalLocalAbsNorm_prime4 v).one_lt) h
  omega

end Local
end TruthMines.Results.GL4BeyondEndoscopy
