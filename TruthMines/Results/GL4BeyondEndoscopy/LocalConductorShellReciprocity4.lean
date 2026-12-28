-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalConductorBoxDual4

/-! # Reciprocal unit-shell numerators under the actual lattice dual -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

section BoxAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
local notation "T" => (ConductorBox4 d)

/-- Reversal of the geometric tail transform interchanges the box
factors by the elementary identity u+(k-u)_+=k+(u-k)_+. -/
theorem conductorReflectedBoxTransform4 (r : ι → ℝ) (a : T → ℝ) (c : ℝ) (k : T) :
    (∑ t : T,
      (c * (∏ i : ι, r i^((conductorBoxReverse4 d t) i).val) * a (conductorBoxReverse4 d t)) *
        ∏ i : ι, conductorBoxTail4 (r i) ((conductorBoxReverse4 d k) i) (t i)) =
      c*(∏ i : ι, r i^(k i).val) *
        (∑ u : T, a u * ∏ i : ι, conductorBoxTail4 (r i) (k i) (u i)) := by
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (conductorBoxReverse4 d)
  intro t
  let u := conductorBoxReverse4 d t
  have hprod : (∏ i : ι, r i^(u i).val) *
      (∏ i : ι, conductorBoxTail4 (r i) ((conductorBoxReverse4 d k) i) (t i)) =
      (∏ i : ι, r i^(k i).val) * ∏ i : ι, conductorBoxTail4 (r i) (k i) (u i) := by
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [conductorBoxTail4,←pow_add]
    change r i^(d i-(t i).val+((t i).val-(d i-(k i).val))) =
      r i^((k i).val+((d i-(t i).val)-(k i).val))
    congr 1
    omega
  change c*(∏ i : ι, r i^(u i).val)*a u *
      (∏ i : ι, conductorBoxTail4 (r i) ((conductorBoxReverse4 d k) i) (t i)) =
      c*(∏ i : ι, r i^(k i).val) * (a u*∏ i : ι, conductorBoxTail4 (r i) (k i) (u i))
  calc
    _ = c*a u*((∏ i : ι, r i^(u i).val) *
      ∏ i : ι, conductorBoxTail4 (r i) ((conductorBoxReverse4 d k) i) (t i)) := by ring
    _ = _ := by rw [hprod]; ring

end BoxAlgebra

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

/-- Exact relation of the finite lower cumulative coefficients for a
normalized stable lattice and its genuine dual. -/
theorem localConductorCoefficients4_reciprocal (M : NormalizedLocalOrderLattice4 P v hP) (t : T) :
    let H := M.carrier.map (localConductorQuotientMap4 P v hP)
    conductorBoxCoefficients4 d
      (localConductorUnitMean4 P v hP (localConductorAnnihilator4 P v hP H)) t =
      (q : ℝ)^normalizedLocalOrderColength4 P v hP M *
        (∏ w : W, (localConductorResidueInv4 P v w)^((conductorBoxReverse4 d t) w).val) *
        conductorBoxCoefficients4 d (localConductorUnitMean4 P v hP H) (conductorBoxReverse4 d t) := by
  dsimp only
  let H := M.carrier.map (localConductorQuotientMap4 P v hP)
  let r := localConductorResidueInv4 P v
  let a := conductorBoxCoefficients4 d (localConductorUnitMean4 P v hP H)
  let b := conductorBoxCoefficients4 d
    (localConductorUnitMean4 P v hP (localConductorAnnihilator4 P v hP H))
  let c := (q : ℝ)^normalizedLocalOrderColength4 P v hP M
  let b' : T → ℝ := fun t => c * (∏ w : W, r w^((conductorBoxReverse4 d t) w).val) *
    a (conductorBoxReverse4 d t)
  have hr (w : W) : r w ≠ 1 := by
    change ((q : ℝ)^localProductInertiaDegree4 P v w)⁻¹ ≠ 1
    have hq : (1 : ℝ)<q := by exact_mod_cast (rationalLocalAbsNorm_prime4 v).one_lt
    have hf := localProductInertiaDegree4_pos P v w
    have he := one_lt_pow₀ hq (Nat.ne_of_gt hf)
    exact (inv_lt_one_of_one_lt₀ he).ne
  have he : b=b' := conductorBoxTransform4_injective d r hr (by
    funext j
    let k := conductorBoxReverse4 d j
    have hk : conductorBoxReverse4 d k=j := conductorBoxReverse4_involutive d j
    have h1 := localConductorRelativeBoxMass4_transform P v hP
      (localConductorAnnihilator4 P v hP H) j
    have h2 := localNormalizedConductorBoxDual4_relativeMass P v hP M k
    rw [hk] at h2
    have h3 := localConductorRelativeBoxMass4_transform P v hP H k
    have h4 := conductorReflectedBoxTransform4 d r a c k
    rw [hk] at h4
    exact h1.symm.trans (h2.trans (by rw [h3]; exact h4.symm)))
  exact congrFun he t

/-- The actual shell polynomial of a lattice image, written in the
geometric truncated-tail form. -/
def localConductorShellPolynomial4 (H : AddSubgroup G) (X : ℂ) : ℂ :=
  ∑ t : T, (localConductorUnitMean4 P v hP H t : ℂ) *
    ∏ w : W, conductorShellWeight4 (X^localProductInertiaDegree4 P v w) (t w)

theorem localConductorShellPolynomial4_coefficients (H : AddSubgroup G) (X : ℂ) :
    localConductorShellPolynomial4 P v hP H X =
      ∑ t : T, (conductorBoxCoefficients4 d (localConductorUnitMean4 P v hP H) t : ℂ) *
        X^(∑ w : W, localProductInertiaDegree4 P v w*(t w).val) := by
  let a := conductorBoxCoefficients4 d (localConductorUnitMean4 P v hP H)
  let k₀ : T := fun w => ⟨0,Nat.zero_lt_succ _⟩
  have hk (t : T) : k₀≤t := fun w => Nat.zero_le _
  have hs (t : T) : (localConductorUnitMean4 P v hP H t : ℂ) =
      ∑ u : T, if u≤t then (a u : ℂ) else 0 := by
    calc
      _ = ((∑ u : T, if u≤t then a u else 0 : ℝ) : ℂ) :=
        congrArg Complex.ofReal (conductorBoxCoefficients4_spec d (localConductorUnitMean4 P v hP H) t).symm
      _ = _ := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
  unfold localConductorShellPolynomial4
  simp_rw [hs,mul_comm _ (∏ w, conductorShellWeight4 _ _)]
  have h := conductorBoxCumulativeWeightedSum4 d
    (fun w => X^localProductInertiaDegree4 P v w) (fun t => (a t : ℂ)) k₀
  simp_rw [ite_eq_left (hk _)] at h
  change _ = _
  rw [h]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  simp only [k₀,zero_le,max_eq_right]
  simp_rw [← pow_mul]
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- The actual shell polynomial of a genuine normalized lattice
satisfies the individual dual polynomial identity. -/
theorem localConductorShellPolynomial4_dual (M : NormalizedLocalOrderLattice4 P v hP)
    (X : ℂ) (hX : X≠0) :
    let H := M.carrier.map (localConductorQuotientMap4 P v hP)
    localConductorShellPolynomial4 P v hP (localConductorAnnihilator4 P v hP H) X =
      (q : ℂ)^normalizedLocalOrderColength4 P v hP M *
        X^(2*monogenicLocalOrderColength4 P v hP) *
        localConductorShellPolynomial4 P v hP H ((q*X)⁻¹) := by
  dsimp only
  let H := M.carrier.map (localConductorQuotientMap4 P v hP)
  let a := conductorBoxCoefficients4 d (localConductorUnitMean4 P v hP H)
  let wt : T → ℕ := fun t => ∑ w : W, localProductInertiaDegree4 P v w*(t w).val
  let ℓ := normalizedLocalOrderColength4 P v hP M
  let δ := monogenicLocalOrderColength4 P v hP
  have hq : (q : ℂ)≠0 := Nat.cast_ne_zero.mpr (rationalLocalAbsNorm_prime4 v).ne_zero
  have hLen (t : T) : wt (conductorBoxReverse4 d t) + wt t = 2*δ := by
    dsimp [wt,δ]
    rw [← Finset.sum_add_distrib,← localConductorValuations4_sum P v hP]
    apply Finset.sum_congr rfl
    intro w _
    change localProductInertiaDegree4 P v w*(d w-(t w).val)+
      localProductInertiaDegree4 P v w*(t w).val = _
    rw [←mul_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (t w).isLt)]
  rw [localConductorShellPolynomial4_coefficients,localConductorShellPolynomial4_coefficients]
  simp_rw [localConductorCoefficients4_reciprocal P v hP M]
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (conductorBoxReverse4 d)
  intro t
  let u := conductorBoxReverse4 d t
  have hprod : ((∏ w : W, (localConductorResidueInv4 P v w)^(u w).val : ℝ) : ℂ) =
      ((q : ℂ)^wt u)⁻¹ := by
    simp_rw [localConductorResidueInv4,inv_pow,←pow_mul]
    rw [Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum]
    push_cast
    rfl
  change (((q : ℝ)^ℓ * (∏ w : W, (localConductorResidueInv4 P v w)^(u w).val) *
      a u : ℝ) : ℂ) * X^wt t =
      (q : ℂ)^ℓ * X^(2*δ) * ((a u : ℂ) * ((q*X)⁻¹)^wt u)
  push_cast only [Nat.cast_pow,Complex.ofReal_mul,Complex.ofReal_pow]
  have hrev : conductorBoxReverse4 d u=t := conductorBoxReverse4_involutive d t
  rw [hprod,← hLen u,hrev,pow_add,inv_pow,mul_pow]
  field_simp [pow_ne_zero _ hq, pow_ne_zero _ hX]
  push_cast
  ring

end Local
end TruthMines.Results.GL4BeyondEndoscopy
