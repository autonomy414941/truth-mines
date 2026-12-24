module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.OrdinarySymbolMeasure
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

/-!
# Weight-two Mazur–Tate elements

We use the full finite group of units at conductor p^n. The coefficient
of a unit is the weight-two symbol oriented from infinity to a/p^n.
Reversing every edge, as in Pollack–Weston, changes every element by the
same sign but does not change the norm relation.

The native finite group-ring projection and corestriction give the
classical three-term formula of Pollack–Weston, *Mazur–Tate elements of
non-ordinary modular forms*, Proposition 2.5, in weight two. We keep the
full unit groups. The cases p = 2 and n = 0 (lower conductor one)
are extensions proved here, not part of Proposition 2.5 as stated.
Stabilization at a unit root gives exact finite norm compatibility and
its coefficients are the existing ordinary-symbol cylinder masses.
No algebraic period, complex special-value comparison, or assumption
of ordinarity is used for the original three-term relation.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate

open OrdinarySymbolMeasure

/-- The actual unit group of the residue ring at the given conductor. -/
abbrev CycUnits (p n : ℕ) := (ZMod (p^n))ˣ

variable (p : ℕ) [Fact p.Prime]

private theorem pPos : 0 < p := (Fact.out : p.Prime).pos

private instance powerNeZero (n : ℕ) : NeZero (p^n) := ⟨pow_ne_zero n (pPos p).ne'⟩

/-- Canonical reduction of cyclotomic unit groups. -/
abbrev reduce (n : ℕ) : CycUnits p (n+1) →* CycUnits p n :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ n))

theorem reduce_val (n : ℕ) (u : CycUnits p (n+1)) :
    (reduce p n u : ZMod (p^n)).val = (u : ZMod (p^(n+1))).val % p^n := by
  rw [reduce, ZMod.unitsMap_val, ← ZMod.natCast_val, ZMod.val_natCast]

private def lowerDigit (n : ℕ) (u : CycUnits p n) : Fin (p^n) :=
  ⟨(u : ZMod (p^n)).val, ZMod.val_lt _⟩

private theorem liftDigit_isUnit (n : ℕ) (hn : 0 < n) (u : CycUnits p n) (j : Fin p) :
    IsUnit ((residueChildren p n (lowerDigit p n u,j)).val : ZMod (p^(n+1))) := by
  have hu : ¬ p ∣ (u : ZMod (p^n)).val :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hn).mp (by
      rw [ZMod.natCast_zmod_val]
      exact u.isUnit)
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (Nat.succ_pos n), residueChildren_val]
  have hd : p ∣ p^n * j.val := (dvd_pow_self p hn.ne').trans (dvd_mul_right _ _)
  exact fun h ↦ hu ((Nat.dvd_add_iff_left hd).mpr h)

private def liftDigit (n : ℕ) (hn : 0 < n) (u : CycUnits p n) (j : Fin p) : CycUnits p (n+1) :=
  (liftDigit_isUnit p n hn u j).unit

private theorem liftDigit_val (n : ℕ) (hn : 0 < n) (u : CycUnits p n) (j : Fin p) :
    (liftDigit p n hn u j : ZMod (p^(n+1))).val = (u : ZMod (p^n)).val + p^n*j.val := by
  rw [liftDigit, IsUnit.unit_spec,ZMod.val_cast_of_lt (residueChildren p n (lowerDigit p n u,j)).isLt,residueChildren_val]
  rfl

private theorem reduce_liftDigit (n : ℕ) (hn : 0 < n) (u : CycUnits p n) (j : Fin p) :
    reduce p n (liftDigit p n hn u j) = u := by
  apply Units.ext
  apply ZMod.val_injective _
  rw [reduce_val, liftDigit_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- Over a positive-depth unit, every lift is obtained once by a base-p digit. -/
private def fiberEquiv (n : ℕ) (hn : 0 < n) (u : CycUnits p n) :
    Fin p ≃ {v : CycUnits p (n+1) // reduce p n v = u} := by
  let e (j : Fin p) : {v : CycUnits p (n+1) // reduce p n v = u} :=
    ⟨liftDigit p n hn u j,reduce_liftDigit p n hn u j⟩
  refine Equiv.ofBijective e ⟨?_,?_⟩
  · intro i j h
    have h' := congrArg (fun v : {v : CycUnits p (n+1) // reduce p n v = u} ↦
      (v.val : ZMod (p^(n+1))).val) h
    change (liftDigit p n hn u i : ZMod (p^(n+1))).val =
      (liftDigit p n hn u j : ZMod (p^(n+1))).val at h'
    rw [liftDigit_val,liftDigit_val] at h'
    exact Fin.ext (mul_left_cancel₀ (pow_ne_zero n (pPos p).ne') (add_left_cancel h'))
  · rintro ⟨v,hv⟩
    have hcast := congrArg (fun t : CycUnits p n ↦ (t : ZMod (p^n)).val) hv
    rw [reduce_val] at hcast
    let k : ℕ := (v : ZMod (p^(n+1))).val / p^n
    have hk : k < p := by
      apply (Nat.div_lt_iff_lt_mul (pow_pos (pPos p) n)).mpr
      rw [← pow_succ']
      exact ZMod.val_lt _
    refine ⟨⟨k,hk⟩,Subtype.ext ?_⟩
    apply Units.ext
    apply ZMod.val_injective _
    rw [liftDigit_val,← hcast]
    exact Nat.mod_add_div _ _

variable (R : Type*) [CommRing R]

/-- The finite group-ring projection along reduction of units. -/
def project (n : ℕ) : MonoidAlgebra R (CycUnits p (n+1)) →+* MonoidAlgebra R (CycUnits p n) :=
  MonoidAlgebra.mapDomainRingHom R (reduce p n)

/-- Corestriction is the sum of all lifts on basis elements; on
coefficients it is pullback under reduction. -/
@[no_expose] def corestrict (n : ℕ) :
    MonoidAlgebra R (CycUnits p n) →ₗ[R] MonoidAlgebra R (CycUnits p (n+1)) where
  toFun x := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun v ↦ x.coeff (reduce p n v)))
  map_add' x y := by ext v; rfl
  map_smul' a x := by ext v; rfl

omit [Fact p.Prime] in
@[simp] theorem corestrict_coeff (n : ℕ) (x : MonoidAlgebra R (CycUnits p n)) (v : CycUnits p (n+1)) :
    (corestrict p R n x).coeff v = x.coeff (reduce p n v) := by
  unfold corestrict
  rfl

/-- The theta element for an arbitrary positive conductor, in the native
group ring of its residue units. -/
@[no_expose] def thetaAtConductor (R : Type*) [CommRing R] (N m : ℕ) [NeZero m]
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) : MonoidAlgebra R (ZMod m)ˣ :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun u ↦
    symbolAt N φ (((u : ZMod m).val : ℚ)/(m : ℚ)))

@[simp] theorem thetaAtConductor_coeff (R : Type*) [CommRing R] (N m : ℕ) [NeZero m]
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : (ZMod m)ˣ) :
    (thetaAtConductor R N m φ).coeff u = symbolAt N φ (((u : ZMod m).val : ℚ)/(m : ℚ)) := by
  unfold thetaAtConductor
  rfl

/-- The theta element over the native full finite cyclotomic group ring. -/
@[no_expose] def theta (N n : ℕ) (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    MonoidAlgebra R (CycUnits p n) :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun u ↦
    symbolAt N φ (((u : ZMod (p^n)).val : ℚ)/(p : ℚ)^n))

omit [Fact p.Prime] in
@[simp] theorem theta_coeff (N n : ℕ) (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (u : CycUnits p n) :
    (theta p R N n φ).coeff u = symbolAt N φ (((u : ZMod (p^n)).val : ℚ)/(p : ℚ)^n) := by
  unfold theta
  rfl

omit [Fact p.Prime] in
/-- The `p`-power theta element agrees with `thetaAtConductor` at conductor `p^n`. -/
theorem theta_eq_thetaAtConductor (N n : ℕ) [NeZero (p^n)]
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    theta p R N n φ = thetaAtConductor R N (p^n) φ := by
  ext u
  simp only [theta_coeff, thetaAtConductor_coeff, Nat.cast_pow]

/-- A coefficient of the projection sums precisely over its fiber. -/
theorem project_coeff (n : ℕ) (x : MonoidAlgebra R (CycUnits p (n+1))) (u : CycUnits p n) :
    (project p R n x).coeff u =
      ∑ v : {v : CycUnits p (n+1) // reduce p n v = u}, x.coeff v.val := by
  classical
  change Finsupp.mapDomain (reduce p n) x.coeff u = _
  rw [Finsupp.mapDomain_apply,Finsupp.sum_fintype]
  · simp_rw [Finsupp.single_apply]
    rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
  · intro v
    simp

private theorem project_coeff_digits (n : ℕ) (hn : 0 < n)
    (x : MonoidAlgebra R (CycUnits p (n+1))) (u : CycUnits p n) :
    (project p R n x).coeff u = ∑ j : Fin p, x.coeff (liftDigit p n hn u j) := by
  rw [project_coeff]
  exact (Equiv.sum_comp (fiberEquiv p n hn u) (fun v ↦ x.coeff v.val)).symm

private theorem rat_liftDigit (n : ℕ) (hn : 0 < n) (u : CycUnits p n) (j : Fin p) :
    ((liftDigit p n hn u j : ZMod (p^(n+1))).val : ℚ)/(p : ℚ)^(n+1) =
      ((((u : ZMod (p^n)).val : ℚ)/(p : ℚ)^n)+(j.val : ℚ))/(p : ℚ) := by
  rw [liftDigit_val]
  simpa only [residueChildren_val, lowerDigit] using
    (residueChild_fraction (p := p) n (lowerDigit p n u) j)

private theorem theta_coeff_reduce (N n : ℕ)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : CycUnits p (n+1)) :
    (theta p R N n φ).coeff (reduce p n u) =
      symbolAt N φ ((p : ℚ) * (((u : ZMod (p^(n+1))).val : ℚ)/(p : ℚ)^(n+1))) := by
  rw [theta_coeff]
  exact (symbolAt_scaled_eq_previous φ n (u : ZMod (p^(n+1)))).symm

/-- The weight-two Mazur–Tate three-term norm relation on the full
cyclotomic unit groups, including descent to the conductor-one element.
No ordinary hypothesis on the eigensymbol is imposed. -/
theorem project_theta (N n : ℕ) (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (a : R)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = a * φ s) :
    project p R (n+1) (theta p R N (n+2) φ) =
      a • theta p R N (n+1) φ - corestrict p R n (theta p R N n φ) := by
  ext u
  rw [project_coeff_digits p R (n+1) (Nat.succ_pos n)]
  simp only [MonoidAlgebra.coeff_sub,MonoidAlgebra.coeff_smul,
    Finsupp.sub_apply,Finsupp.smul_apply,corestrict_coeff,smul_eq_mul]
  rw [theta_coeff_reduce]
  simp only [theta_coeff,rat_liftDigit]
  let q : ℚ := ((u : ZMod (p^(n+1))).val : ℚ)/(p : ℚ)^(n+1)
  change (∑ j : Fin p, symbolAt N φ ((q + j.val)/p)) =
    a * symbolAt N φ q - symbolAt N φ ((p : ℚ)*q)
  exact symbolAt_Hecke_digit_sum hcop φ a hφ q

private def firstLevelEquiv : CycUnits p 1 ≃ {b : ZMod p // b ≠ 0} :=
  (Units.mapEquiv (ZMod.ringEquivCongr (pow_one p)).toMulEquiv).toEquiv.trans {
    toFun := fun u ↦ ⟨u.val,u.ne_zero⟩
    invFun := fun b ↦ Units.mk0 b.val b.property
    left_inv := fun _ ↦ Units.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl }

private theorem firstLevelEquiv_val (u : CycUnits p 1) :
    (firstLevelEquiv p u).val.val = (u : ZMod (p^1)).val := by
  change (ZMod.ringEquivCongr (pow_one p) (u : ZMod (p^1))).val = _
  exact ZMod.ringEquivCongr_val _ _

omit [Fact p.Prime] in
private theorem theta_zero_coeff (N : ℕ) (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (u : CycUnits p 0) : (theta p R N 0 φ).coeff u = symbolAt N φ 0 := by
  have h0 : (u : ZMod (p^0)).val = 0 := by
    apply Nat.lt_one_iff.mp
    simpa only [pow_zero] using ZMod.val_lt (u : ZMod (p^0))
  simp only [theta_coeff,h0,Nat.cast_zero,zero_div]

/-- At conductor one every first-layer unit projects to the same basis element. -/
theorem project_coeff_zero (x : MonoidAlgebra R (CycUnits p 1)) (u : CycUnits p 0) :
    (project p R 0 x).coeff u = ∑ v : CycUnits p 1, x.coeff v := by
  rw [project_coeff]
  let _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  have hr (v : CycUnits p 1) : reduce p 0 v = u := Units.ext (Subsingleton.elim _ _)
  let e : CycUnits p 1 ≃ {v : CycUnits p (0+1) // reduce p 0 v = u} := {
    toFun := fun v ↦ ⟨v, hr v⟩
    invFun := fun v ↦ v.val
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Equiv.sum_comp e (fun v ↦ x.coeff v.val)]
  rfl

/-- One further projection removes the zero digit and has the boundary
factor a_p − 2, not the size-p transfer formula of the higher layers. -/
theorem project_theta_one (N : ℕ) (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (a : R)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = a * φ s) :
    project p R 0 (theta p R N 1 φ) = (a - 2) • theta p R N 0 φ := by
  classical
  ext u
  rw [project_coeff_zero,MonoidAlgebra.coeff_smul_apply,theta_zero_coeff,smul_eq_mul]
  let Ψ (b : ZMod p) := symbolAt N φ ((b.val : ℚ)/(p : ℚ))
  have hu (v : CycUnits p 1) : (theta p R N 1 φ).coeff v = Ψ ((firstLevelEquiv p) v).val := by
    rw [theta_coeff]
    change _ = symbolAt N φ ((((firstLevelEquiv p) v).val.val : ℚ)/(p : ℚ))
    rw [firstLevelEquiv_val]
    simp only [pow_one]
  simp_rw [hu]
  rw [Equiv.sum_comp (firstLevelEquiv p) (fun b : {b : ZMod p // b ≠ 0} ↦ Ψ b.val)]
  rw [← Finset.subtype_univ,Finset.sum_subtype_eq_sum_filter,Finset.filter_ne']
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod p))) Ψ (Finset.mem_univ 0)
  have hZ : Ψ 0 = symbolAt N φ 0 := by simp [Ψ]
  rw [hZ] at hs
  have h := symbolAt_Hecke_eigenrelation hcop φ a hφ 0
  have h' : a * symbolAt N φ 0 = symbolAt N φ 0 + ∑ b, Ψ b := by
    simpa only [mul_zero,zero_add,Ψ] using h
  linear_combination hs-h'

omit [Fact p.Prime] in
theorem project_smul (n : ℕ) (x : MonoidAlgebra R (CycUnits p (n+1))) (a : R) :
    project p R n (a • x) = a • project p R n x := by
  exact MonoidAlgebra.mapDomain_smul (reduce p n) a x

/-- On positive conductor layers the composition of a transfer and
projection has exactly p lifts in each fiber. -/
theorem project_corestrict (n : ℕ) (hn : 0 < n) (x : MonoidAlgebra R (CycUnits p n)) :
    project p R n (corestrict p R n x) = (p : R) • x := by
  ext u
  rw [project_coeff_digits p R n hn,MonoidAlgebra.coeff_smul_apply]
  simp only [corestrict_coeff,reduce_liftDigit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,smul_eq_mul]

/-- The bottom transfer has exactly p−1 lifts rather than p. -/
theorem project_corestrict_zero (x : MonoidAlgebra R (CycUnits p 0)) :
    project p R 0 (corestrict p R 0 x) = ((p : R) - 1) • x := by
  ext u
  rw [project_coeff_zero,MonoidAlgebra.coeff_smul_apply]
  let _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  have hred (v : CycUnits p 1) : reduce p 0 v = u := Units.ext (Subsingleton.elim _ _)
  have hcard : Fintype.card (CycUnits p 1) = p-1 := by
    calc
      _ = Fintype.card (ZMod p)ˣ :=
        Fintype.card_congr (Units.mapEquiv (ZMod.ringEquivCongr (pow_one p)).toMulEquiv).toEquiv
      _ = _ := (ZMod.card_units_eq_totient p).trans (Nat.totient_prime (Fact.out : p.Prime))
  simp only [corestrict_coeff,hred,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,smul_eq_mul,
    Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one]

omit [Fact p.Prime] in
private theorem unit_root_relation (a : R) (α : Rˣ)
    (hroot : (α : R)^2 - a*(α : R) + (p : R) = 0) :
    ((α⁻¹ : Rˣ) : R)*a - ((α⁻¹ : Rˣ) : R)^2*(p : R) = 1 := by
  let i : R := ((α⁻¹ : Rˣ) : R)
  have hαi : i * (α : R) = 1 := by
    simp only [i,← Units.val_mul,inv_mul_cancel,Units.val_one]
  calc
    i*a - i^2*(p : R) = i^2*(a*(α : R)-(p : R)) := by linear_combination (-i*a)*hαi
    _ = i^2*(α : R)^2 := by rw [show a*(α : R)-(p : R) = (α : R)^2 by linear_combination -hroot]
    _ = 1 := by rw [← mul_pow,hαi,one_pow]

/-- The finite theta element stabilized at a unit root, at conductor p^(n+1). -/
@[no_expose] def stabilizedTheta (N n : ℕ) (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (α : Rˣ) : MonoidAlgebra R (CycUnits p (n+1)) :=
  (((α⁻¹ : Rˣ) : R)^(n+1)) • (theta p R N (n+1) φ -
    ((α⁻¹ : Rˣ) : R) • corestrict p R n (theta p R N n φ))

omit [Fact p.Prime] in
/-- Coefficients of the stabilized finite theta element use the lower
coefficient at the reduced unit. -/
theorem stabilizedTheta_coeff_reduce (N n : ℕ) (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (α : Rˣ) (u : CycUnits p (n+1)) :
    (stabilizedTheta p R N n φ α).coeff u =
      (((α⁻¹ : Rˣ) : R)^(n+1)) * ((theta p R N (n+1) φ).coeff u -
        ((α⁻¹ : Rˣ) : R)*(theta p R N n φ).coeff (reduce p n u)) := by
  unfold stabilizedTheta
  simp only [MonoidAlgebra.coeff_smul_apply,MonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    smul_eq_mul,corestrict_coeff]

/-- The coefficient formula for stabilization over the same general coefficient ring. -/
theorem stabilizedTheta_coeff (N n : ℕ) (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (α : Rˣ) (u : CycUnits p (n+1)) :
    (stabilizedTheta p R N n φ α).coeff u =
      ((α⁻¹ : Rˣ) : R)^(n+1) *
        (symbolAt N φ (((u : ZMod (p^(n+1))).val : ℚ)/(p : ℚ)^(n+1)) -
         ((α⁻¹ : Rˣ) : R) *
           symbolAt N φ ((p : ℚ) * (((u : ZMod (p^(n+1))).val : ℚ)/(p : ℚ)^(n+1)))) := by
  rw [stabilizedTheta_coeff_reduce, theta_coeff_reduce, theta_coeff]

/-- The classical stabilization yields projectively compatible finite
group-ring elements on all positive conductor layers. -/
theorem project_stabilizedTheta (N n : ℕ) (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (a : R) (α : Rˣ)
    (hroot : (α : R)^2 - a*(α : R) + (p : R) = 0)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = a * φ s) :
    project p R (n+1) (stabilizedTheta p R N (n+1) φ α) = stabilizedTheta p R N n φ α := by
  let i : R := ((α⁻¹ : Rˣ) : R)
  have hrec := unit_root_relation p R a α hroot
  unfold stabilizedTheta
  rw [project_smul,map_sub,project_smul,project_theta p R N n hcop φ a hφ,
    project_corestrict p R (n+1) (Nat.succ_pos n)]
  ext u
  simp only [MonoidAlgebra.coeff_smul,MonoidAlgebra.coeff_sub,Finsupp.smul_apply,
    Finsupp.sub_apply,smul_eq_mul]
  let X := (theta p R N (n+1) φ).coeff u
  let Y := (corestrict p R n (theta p R N n φ)).coeff u
  change i^((n+1)+1)*(a*X - Y - i*((p : R)*X)) = i^(n+1)*(X-i*Y)
  rw [pow_succ i (n+1)]
  linear_combination (i^(n+1)*X)*hrec

/-- The bottom projection yields the exact two Euler factors of the
trivial character of the units. -/
theorem project_stabilizedTheta_zero (N : ℕ) (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (a : R) (α : Rˣ)
    (hroot : (α : R)^2 - a*(α : R) + (p : R) = 0)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = a * φ s) :
    project p R 0 (stabilizedTheta p R N 0 φ α) =
      (1 - ((α⁻¹ : Rˣ) : R))^2 • theta p R N 0 φ := by
  have hrec := unit_root_relation p R a α hroot
  unfold stabilizedTheta
  rw [project_smul,map_sub,project_smul,project_theta_one p R N hcop φ a hφ,project_corestrict_zero]
  ext u
  simp only [Nat.zero_add,pow_one,MonoidAlgebra.coeff_smul,MonoidAlgebra.coeff_sub,Finsupp.smul_apply,
    Finsupp.sub_apply,smul_eq_mul]
  linear_combination (theta p R N 0 φ).coeff u * hrec

/-- The coefficient of the stabilized finite element is the mass of the
same residue cylinder in the existing ordinary-symbol measure. -/
theorem stabilizedTheta_coeff_eq_ordinaryMass (N n : ℕ)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p]) (α : ℤ_[p]ˣ)
    (u : CycUnits p (n+1)) :
    (stabilizedTheta p ℤ_[p] N n φ α).coeff u = ordinarySymbolMass N φ α (n+1)
      ⟨(u : ZMod (p^(n+1))).val,ZMod.val_lt _⟩ := by
  exact stabilizedTheta_coeff p ℤ_[p] N n φ α u

end TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate
