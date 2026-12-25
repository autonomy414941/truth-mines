module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.MazurTateElements
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conductors and the norm relations of weight-two Mazur–Tate elements

At a prime not dividing the level, the Hecke decomposition gives the
norm relation for adjoining that prime to any positive conductor.
This is the weight-two case of Mazur–Tate, *Refined conjectures of the
"Birch and Swinnerton-Dyer type"*, §1.2, and Ota, *On the rank-part of
the Mazur–Tate refined conjecture for higher weight modular forms*,
Proposition 2.2(1).

At a prime dividing the level, the integral ramified operator `U_p` gives
both conductor cases without imposing an eigenrelation. In the coprime-to-
conductor case the norm subtracts a single unit translate, and in the
divisible case it is precisely the ramified transform.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate

open OrdinarySymbolMeasure HeckeMatrix

/-- Reduction of residue units along any divisibility of conductors. -/
abbrev reduceConductor {m M : ℕ} (h : m ∣ M) : (ZMod M)ˣ →* (ZMod m)ˣ :=
  ZMod.unitsMap h

theorem reduceConductor_coe {m M : ℕ} [NeZero M] (h : m ∣ M) (v : (ZMod M)ˣ) :
    (reduceConductor h v : ZMod m) = ((v : ZMod M).val : ZMod m) := by
  change ZMod.castHom h (ZMod m) (v : ZMod M) = _
  rw [← map_natCast (ZMod.castHom h (ZMod m)), ZMod.natCast_zmod_val]

theorem reduceConductor_val {m M : ℕ} [NeZero M] (h : m ∣ M) (v : (ZMod M)ˣ) :
    (reduceConductor h v : ZMod m).val = (v : ZMod M).val % m := by
  rw [reduceConductor_coe, ZMod.val_natCast]

variable (R : Type*) [CommRing R]

/-- Sum coefficients over the fibers of conductor reduction. -/
def projectConductor {m M : ℕ} (h : m ∣ M) :
    MonoidAlgebra R (ZMod M)ˣ →+* MonoidAlgebra R (ZMod m)ˣ :=
  MonoidAlgebra.mapDomainRingHom R (reduceConductor h)

theorem projectConductor_coeff {m M : ℕ} [NeZero M] (h : m ∣ M)
    (x : MonoidAlgebra R (ZMod M)ˣ) (u : (ZMod m)ˣ) :
    (projectConductor R h x).coeff u =
      ∑ v : {v : (ZMod M)ˣ // reduceConductor h v = u}, x.coeff v.val := by
  classical
  change Finsupp.mapDomain (reduceConductor h) x.coeff u = _
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype]
  · simp_rw [Finsupp.single_apply]
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  · intro v
    simp

/-- Transfer of a basis unit sums all its lifts. On coefficients this
is pullback along conductor reduction. -/
@[no_expose] def transferConductor {m M : ℕ} [NeZero M] (h : m ∣ M) :
    MonoidAlgebra R (ZMod m)ˣ →ₗ[R] MonoidAlgebra R (ZMod M)ˣ where
  toFun x := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun v ↦ x.coeff (reduceConductor h v)))
  map_add' x y := by ext v; rfl
  map_smul' a x := by ext v; rfl

@[simp] theorem transferConductor_coeff {m M : ℕ} [NeZero M] (h : m ∣ M)
    (x : MonoidAlgebra R (ZMod m)ˣ) (v : (ZMod M)ˣ) :
    (transferConductor R h x).coeff v = x.coeff (reduceConductor h v) := by
  unfold transferConductor
  rfl

private theorem thetaAtConductor_comp_smul_of_pointwise (N m : ℕ) [NeZero m]
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (T : Module.End ℤ (WeightTwoSymbols (Gamma0Projective N))) (a : R)
    (hφ : ∀ s, φ (T s) = a * φ s) :
    thetaAtConductor R N m (φ.comp T) = a • thetaAtConductor R N m φ := by
  ext u
  simp only [thetaAtConductor_coeff, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, symbolAt,
    LinearMap.comp_apply]
  exact hφ _

variable (p m : ℕ) [Fact p.Prime] [NeZero m]

private instance mulNeZero : NeZero (p * m) :=
  ⟨Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (NeZero.ne m)⟩

private def liftIndex (u : (ZMod m)ˣ) (b : ZMod p) : ℕ :=
  (u : ZMod m).val + m * b.val

private theorem liftIndex_lt (u : (ZMod m)ˣ) (b : ZMod p) : liftIndex p m u b < p * m := by
  exact (finProdFinEquiv (⟨b.val, ZMod.val_lt b⟩,
    ⟨(u : ZMod m).val, ZMod.val_lt (u : ZMod m)⟩) : Fin (p * m)).isLt

omit [NeZero m] in
private theorem liftIndex_isUnit_iff (u : (ZMod m)ˣ) (b : ZMod p) :
    IsUnit (liftIndex p m u b : ZMod (p * m)) ↔ ¬p ∣ liftIndex p m u b := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
  have hm : (liftIndex p m u b).Coprime m := by
    unfold liftIndex
    rw [Nat.coprime_add_mul_left_left]
    exact ZMod.val_coe_unit_coprime u
  rw [and_iff_left hm, Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]

private def digitUnit (u : (ZMod m)ˣ) (b : {b : ZMod p // ¬p ∣ liftIndex p m u b}) :
    (ZMod (p * m))ˣ :=
  ((liftIndex_isUnit_iff p m u b.val).mpr b.property).unit

private theorem digitUnit_val (u : (ZMod m)ˣ) (b : {b : ZMod p // ¬p ∣ liftIndex p m u b}) :
    (digitUnit p m u b : ZMod (p * m)).val = liftIndex p m u b := by
  rw [digitUnit, IsUnit.unit_spec, ZMod.val_natCast_of_lt (liftIndex_lt p m u b.val)]

private theorem reduceConductor_digitUnit (u : (ZMod m)ˣ) (b : {b : ZMod p // ¬p ∣ liftIndex p m u b}) :
    reduceConductor (dvd_mul_left m p) (digitUnit p m u b) = u := by
  apply Units.ext
  apply ZMod.val_injective _
  rw [reduceConductor_val, digitUnit_val, liftIndex, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (ZMod.val_lt (u : ZMod m))]

private def digitFiberEquiv (u : (ZMod m)ˣ) :
    {b : ZMod p // ¬p ∣ liftIndex p m u b} ≃ {v : (ZMod (p * m))ˣ // reduceConductor (dvd_mul_left m p) v = u} := by
  let e (b : {b : ZMod p // ¬p ∣ liftIndex p m u b}) :
      {v : (ZMod (p * m))ˣ // reduceConductor (dvd_mul_left m p) v = u} :=
    ⟨digitUnit p m u b, reduceConductor_digitUnit p m u b⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro b c he
    have hv := congrArg (fun v : {v : (ZMod (p * m))ˣ // reduceConductor (dvd_mul_left m p) v = u} ↦
      (v.val : ZMod (p * m)).val) he
    change (digitUnit p m u b : ZMod (p * m)).val = (digitUnit p m u c : ZMod (p * m)).val at hv
    rw [digitUnit_val, digitUnit_val, liftIndex, liftIndex] at hv
    exact Subtype.ext (ZMod.val_injective _ (mul_left_cancel₀ (NeZero.ne m) (add_left_cancel hv)))
  · rintro ⟨v, hv⟩
    let x := (v : ZMod (p * m)).val
    have hres : x % m = (u : ZMod m).val := by
      rw [← reduceConductor_val (dvd_mul_left m p) v, hv]
    have hxdiv : x / m < p :=
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))).mpr (ZMod.val_lt (v : ZMod (p * m)))
    let b : ZMod p := (x / m : ℕ)
    have hidx : liftIndex p m u b = x := by
      rw [liftIndex, ← hres, ZMod.val_natCast_of_lt hxdiv]
      exact Nat.mod_add_div x m
    have hb : ¬p ∣ liftIndex p m u b := (liftIndex_isUnit_iff p m u b).mp (by
      rw [hidx, ZMod.natCast_zmod_val]; exact v.isUnit)
    refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    apply Units.ext
    apply ZMod.val_injective _
    change (digitUnit p m u ⟨b, hb⟩ : ZMod (p * m)).val = x
    rw [digitUnit_val, hidx]

private theorem rational_liftIndex (u : (ZMod m)ˣ) (b : ZMod p) :
    ((liftIndex p m u b : ℚ) / (p * m : ℕ)) = ((((u : ZMod m).val : ℚ) / m + b.val) / p) := by
  rw [liftIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

private theorem projectTheta_coeff_digits (N : ℕ)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : (ZMod m)ˣ) :
    (projectConductor R (dvd_mul_left m p) (thetaAtConductor R N (p * m) φ)).coeff u =
      ∑ b : {b : ZMod p // ¬p ∣ liftIndex p m u b}, symbolAt N φ ((((u : ZMod m).val : ℚ) / m + b.val.val) / p) := by
  classical
  rw [projectConductor_coeff]
  rw [← Equiv.sum_comp (digitFiberEquiv p m u)]
  apply Finset.sum_congr rfl
  intro b _
  rw [thetaAtConductor_coeff]
  change symbolAt N φ (((digitUnit p m u b : ZMod (p * m)).val : ℚ) / (p * m : ℕ)) = _
  rw [digitUnit_val, rational_liftIndex]

/-- A rational endpoint with an arbitrary numerator can be reduced
modulo its conductor by the existing integral translation action. -/
private theorem symbolAt_nat_fraction_mod (N : ℕ)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (x : ℕ) :
    symbolAt N φ ((x : ℚ) / m) = symbolAt N φ ((((x : ZMod m).val : ℕ) : ℚ) / m) := by
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hdecomp : ((x % m : ℕ) : ℚ) + (m : ℚ) * ((x / m : ℕ) : ℚ) = x := by
    exact_mod_cast Nat.mod_add_div x m
  have hfrac : (x : ℚ) / m = ((x % m : ℕ) : ℚ) / m + ((x / m : ℕ) : ℚ) := by
    calc
      _ = (((x % m : ℕ) : ℚ) + (m : ℚ) * ((x / m : ℕ) : ℚ)) / m := by rw [hdecomp]
      _ = _ := by field_simp
  rw [ZMod.val_natCast, hfrac]
  simpa only [Int.cast_natCast] using symbolAt_add_int N φ (((x % m : ℕ) : ℚ) / m) ((x / m : ℕ) : ℤ)

omit [Fact p.Prime] in
private theorem symbolAt_prime_multiple (hpm : Nat.Coprime p m) (N : ℕ)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : (ZMod m)ˣ) :
    symbolAt N φ ((p : ℚ) * (((u : ZMod m).val : ℚ) / m)) =
      (thetaAtConductor R N m φ).coeff (ZMod.unitOfCoprime p hpm * u) := by
  rw [thetaAtConductor_coeff, ← mul_div_assoc, ← Nat.cast_mul, symbolAt_nat_fraction_mod]
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, Units.val_mul, ZMod.coe_unitOfCoprime]

private theorem nonunitLift_index (hpm : Nat.Coprime p m) (u : (ZMod m)ˣ)
    (b : ZMod p) (hb : p ∣ liftIndex p m u b) :
    liftIndex p m u b = p * (((ZMod.unitOfCoprime p hpm)⁻¹ * u : (ZMod m)ˣ) : ZMod m).val := by
  obtain ⟨k, hk⟩ := hb
  have hkl : k < m := (Nat.mul_lt_mul_left (Fact.out : p.Prime).pos).mp (by
    rw [← hk]; exact liftIndex_lt p m u b)
  have hcast : (p : ZMod m) * (k : ZMod m) = (u : ZMod m) := by
    rw [← Nat.cast_mul, ← hk, liftIndex, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  let e := ZMod.unitOfCoprime p hpm
  have hc : (k : ZMod m) = (e⁻¹ * u : (ZMod m)ˣ) := by
    calc
      (k : ZMod m) = (e⁻¹ : (ZMod m)ˣ) * ((e : ZMod m) * (k : ZMod m)) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = _ := by
        dsimp only [e]
        rw [ZMod.coe_unitOfCoprime, hcast, Units.val_mul]
  have hv : k = (((e⁻¹ * u : (ZMod m)ˣ) : ZMod m)).val := by
    simpa only [ZMod.val_natCast_of_lt hkl] using congrArg ZMod.val hc
  exact hk.trans (congrArg (p * ·) hv)

private theorem existsUnique_nonunitLift (hpm : Nat.Coprime p m) (u : (ZMod m)ˣ) :
    ∃! b : ZMod p, p ∣ liftIndex p m u b := by
  let v := (ZMod.unitOfCoprime p hpm)⁻¹ * u
  let x := p * (v : ZMod m).val
  have hx : x < p * m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (v : ZMod m)) (Fact.out : p.Prime).pos
  have hcast : (x : ZMod m) = (u : ZMod m) := by
    simp only [x, Nat.cast_mul, ZMod.natCast_zmod_val]
    dsimp only [v]
    rw [← ZMod.coe_unitOfCoprime p hpm, ← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  have hres : x % m = (u : ZMod m).val := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
  have hdiv : x / m < p := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))).mpr hx
  let b0 : ZMod p := (x / m : ℕ)
  have hidx : liftIndex p m u b0 = x := by
    rw [liftIndex, ← hres, ZMod.val_natCast_of_lt hdiv]
    exact Nat.mod_add_div x m
  refine ⟨b0, ?_, ?_⟩
  · change p ∣ liftIndex p m u b0
    rw [hidx]
    exact dvd_mul_right p _
  · intro b hb
    have hv : liftIndex p m u b = liftIndex p m u b0 :=
      (nonunitLift_index p m hpm u b hb).trans hidx.symm
    apply ZMod.val_injective _
    exact mul_left_cancel₀ (NeZero.ne m) (add_left_cancel hv)

private theorem nonunitLift_symbol (hpm : Nat.Coprime p m) (N : ℕ)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : (ZMod m)ˣ)
    (b : ZMod p) (hb : p ∣ liftIndex p m u b) :
    symbolAt N φ ((((u : ZMod m).val : ℚ) / m + b.val) / p) =
      (thetaAtConductor R N m φ).coeff ((ZMod.unitOfCoprime p hpm)⁻¹ * u) := by
  rw [← rational_liftIndex p m u b, nonunitLift_index p m hpm u b hb, thetaAtConductor_coeff]
  congr 1
  push_cast
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

private theorem projectTheta_coprimeConductor_coeff_add_exception (N : ℕ) (hpm : Nat.Coprime p m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : (ZMod m)ˣ) :
    (projectConductor R (dvd_mul_left m p) (thetaAtConductor R N (p * m) φ)).coeff u +
      (thetaAtConductor R N m φ).coeff ((ZMod.unitOfCoprime p hpm)⁻¹ * u) =
        ∑ b : ZMod p, symbolAt N φ (((((u : ZMod m).val : ℚ) / m) + b.val) / p) := by
  classical
  rw [projectTheta_coeff_digits]
  let q : ℚ := ((u : ZMod m).val : ℚ) / m
  let f (b : ZMod p) := symbolAt N φ ((q + b.val) / p)
  obtain ⟨b0, h0, hu⟩ := existsUnique_nonunitLift p m hpm u
  let _ : Unique {b : ZMod p // p ∣ liftIndex p m u b} := {
    default := ⟨b0, h0⟩
    uniq := fun b ↦ Subtype.ext (hu b.val b.property) }
  have hs := Fintype.sum_subtype_add_sum_subtype (fun b : ZMod p ↦ p ∣ liftIndex p m u b) f
  rw [Fintype.sum_unique] at hs
  change f b0 + (∑ b : {b : ZMod p // ¬p ∣ liftIndex p m u b}, f b.val) = ∑ b : ZMod p, f b at hs
  rw [show f b0 = _ from nonunitLift_symbol R p m hpm N φ u b0 h0] at hs
  change (∑ b : {b : ZMod p // ¬p ∣ liftIndex p m u b}, f b.val) + _ =
    ∑ b : ZMod p, f b
  exact (add_comm _ _).trans hs

/-- At a good prime newly adjoined to the conductor, the norm is the
Hecke-transformed theta element minus both reciprocal unit translates. -/
theorem projectTheta_good_coprimeConductor (N : ℕ) (hNp : Nat.Coprime N p) (hpm : Nat.Coprime p m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    projectConductor R (dvd_mul_left m p) (thetaAtConductor R N (p * m) φ) =
      thetaAtConductor R N m (φ.comp (weightTwoHecke N p (Fact.out : p.Prime).pos hNp)) -
        MonoidAlgebra.single (ZMod.unitOfCoprime p hpm) 1 * thetaAtConductor R N m φ -
        MonoidAlgebra.single (ZMod.unitOfCoprime p hpm)⁻¹ 1 * thetaAtConductor R N m φ := by
  classical
  ext u
  simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_inv]
  let q : ℚ := ((u : ZMod m).val : ℚ) / m
  have hs := projectTheta_coprimeConductor_coeff_add_exception R p m N hpm φ u
  have hh := symbolAt_comp_weightTwoHecke hNp φ q
  rw [show symbolAt N φ ((p : ℚ) * q) = _ from symbolAt_prime_multiple R p m hpm N φ u,
    ← thetaAtConductor_coeff R N m (φ.comp (weightTwoHecke N p (Fact.out : p.Prime).pos hNp)) u] at hh
  linear_combination hs - hh

/-- At a prime absent from the conductor, norm multiplies the
weight-two Mazur–Tate element by its two-sided Euler factor. -/
theorem projectTheta_coprimeConductor (N : ℕ) (hNp : Nat.Coprime N p) (hpm : Nat.Coprime p m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (a : R)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hNp s) = a * φ s) :
    projectConductor R (dvd_mul_left m p) (thetaAtConductor R N (p * m) φ) =
      a • thetaAtConductor R N m φ -
        MonoidAlgebra.single (ZMod.unitOfCoprime p hpm) 1 * thetaAtConductor R N m φ -
        MonoidAlgebra.single (ZMod.unitOfCoprime p hpm)⁻¹ 1 * thetaAtConductor R N m φ := by
  rw [projectTheta_good_coprimeConductor R p m N hNp hpm,
    thetaAtConductor_comp_smul_of_pointwise _ _ _ _ _ _ hφ]

omit [NeZero m] in
private theorem liftIndex_not_dvd_of_dvd (hpm : p ∣ m) (u : (ZMod m)ˣ) (b : ZMod p) :
    ¬p ∣ liftIndex p m u b := by
  unfold liftIndex
  have hu := (ZMod.val_coe_unit_coprime u).of_dvd_right hpm
  have hn := ((Fact.out : p.Prime).coprime_iff_not_dvd).mp hu.symm
  exact fun hv ↦ hn ((Nat.dvd_add_iff_left (hpm.trans (dvd_mul_right m b.val))).mpr hv)

private theorem projectTheta_dvdConductor_coeff_sum (N : ℕ) (hpm : p ∣ m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : (ZMod m)ˣ) :
    (projectConductor R (dvd_mul_left m p) (thetaAtConductor R N (p * m) φ)).coeff u =
      ∑ b : ZMod p, symbolAt N φ (((((u : ZMod m).val : ℚ) / m) + b.val) / p) := by
  classical
  rw [projectTheta_coeff_digits]
  let q : ℚ := ((u : ZMod m).val : ℚ) / m
  let f (b : ZMod p) := symbolAt N φ ((q + b.val) / p)
  have hz : (∑ b : {b : ZMod p // p ∣ liftIndex p m u b}, f b.val) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    exact False.elim (liftIndex_not_dvd_of_dvd p m hpm u b.val b.property)
  have hs := Fintype.sum_subtype_add_sum_subtype (fun b : ZMod p ↦ p ∣ liftIndex p m u b) f
  simpa only [hz, zero_add] using hs

/-- The coefficient at a reduced unit is its rational symbol evaluated
using any lifted numerator. -/
theorem thetaAtConductor_coeff_reduce (N : ℕ) {M : ℕ} [NeZero M] {k : ℕ} [NeZero k] (h : k ∣ M)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (v : (ZMod M)ˣ) :
    (thetaAtConductor R N k φ).coeff (reduceConductor h v) =
      symbolAt N φ (((v : ZMod M).val : ℚ) / k) := by
  rw [symbolAt_nat_fraction_mod, thetaAtConductor_coeff, reduceConductor_coe]

private theorem symbolAt_reduce_primeConductor (N k : ℕ) [NeZero k]
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (u : (ZMod (p * k))ˣ) :
    symbolAt N φ ((p : ℚ) * (((u : ZMod (p * k)).val : ℚ) / (p * k : ℕ))) =
      (thetaAtConductor R N k φ).coeff (reduceConductor (dvd_mul_left k p) u) := by
  have hfrac : (p : ℚ) * (((u : ZMod (p * k)).val : ℚ) / (p * k : ℕ)) =
      (((u : ZMod (p * k)).val : ℚ) / k) := by
    push_cast
    have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hk : (k : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne k
    field_simp
  rw [hfrac, thetaAtConductor_coeff_reduce]

/-- At a good prime already in the conductor, the diagonal contribution
is exactly the transfer of the smaller-conductor element. -/
theorem projectTheta_good_dvdConductor (N k : ℕ) [NeZero k] (hNp : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    projectConductor R (dvd_mul_left (p * k) p) (thetaAtConductor R N (p * (p * k)) φ) =
      thetaAtConductor R N (p * k) (φ.comp (weightTwoHecke N p (Fact.out : p.Prime).pos hNp)) -
        transferConductor R (dvd_mul_left k p) (thetaAtConductor R N k φ) := by
  classical
  ext u
  rw [projectTheta_dvdConductor_coeff_sum R p (p * k) N (dvd_mul_right p k)]
  simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, transferConductor_coeff]
  let q : ℚ := ((u : ZMod (p * k)).val : ℚ) / ((p * k : ℕ) : ℚ)
  have hh := symbolAt_comp_weightTwoHecke hNp φ q
  rw [show symbolAt N φ ((p : ℚ) * q) = _ from symbolAt_reduce_primeConductor R p N k φ u,
    ← thetaAtConductor_coeff R N (p * k) (φ.comp (weightTwoHecke N p (Fact.out : p.Prime).pos hNp)) u] at hh
  linear_combination -hh

/-- If the prime already divides the conductor, every digit over a
unit is a unit, and the infinity term is the lower corestriction. -/
theorem projectTheta_dvdConductor (N k : ℕ) [NeZero k] (hNp : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (a : R)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hNp s) = a * φ s) :
    projectConductor R (dvd_mul_left (p * k) p) (thetaAtConductor R N (p * (p * k)) φ) =
      a • thetaAtConductor R N (p * k) φ -
      transferConductor R (dvd_mul_left k p) (thetaAtConductor R N k φ) := by
  rw [projectTheta_good_dvdConductor R p N k hNp,
    thetaAtConductor_comp_smul_of_pointwise _ _ _ _ _ _ hφ]

private theorem projectTheta_dvdConductor_eq {M k : ℕ} [NeZero M] [NeZero k]
    (hl : k ∣ m) (hr : m ∣ M) (hm : m = p * k) (hM : M = p * m)
    (N : ℕ) (hNp : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (a : R)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hNp s) = a * φ s) :
    projectConductor R hr (thetaAtConductor R N M φ) =
      a • thetaAtConductor R N m φ - transferConductor R hl (thetaAtConductor R N k φ) := by
  subst M
  subst m
  exact projectTheta_dvdConductor R p N k hNp φ a hφ

/-- The repeated-prime norm relation in terms of the conductor quotient
`m / p`, with no chosen factorization of the positive conductor. -/
theorem projectTheta_primeDvdConductor (N : ℕ) (hNp : Nat.Coprime N p) (hpm : p ∣ m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (a : R)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hNp s) = a * φ s) :
    letI : NeZero (m / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hpm)
      (Fact.out : p.Prime).pos).ne'⟩
    projectConductor R (dvd_mul_left m p) (thetaAtConductor R N (p * m) φ) =
      a • thetaAtConductor R N m φ -
        transferConductor R (Nat.div_dvd_of_dvd hpm) (thetaAtConductor R N (m / p) φ) := by
  let _ : NeZero (m / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hpm)
    (Fact.out : p.Prime).pos).ne'⟩
  exact projectTheta_dvdConductor_eq R p m (Nat.div_dvd_of_dvd hpm) (dvd_mul_left m p)
    (Nat.mul_div_cancel' hpm).symm rfl N hNp φ a hφ

/-- At a level prime newly adjoined to the conductor, norm is the
`U_p`-transformed theta element minus the one omitted unit translate.
No `U_p`-eigenrelation is assumed. -/
theorem projectTheta_ramified_coprimeConductor (N : ℕ) (hpN : p ∣ N) (hpm : Nat.Coprime p m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    projectConductor R (dvd_mul_left m p) (thetaAtConductor R N (p * m) φ) =
      thetaAtConductor R N m (φ.comp (weightTwoUp N p hpN)) -
        MonoidAlgebra.single (ZMod.unitOfCoprime p hpm) 1 * thetaAtConductor R N m φ := by
  classical
  ext u
  simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]
  have hs := projectTheta_coprimeConductor_coeff_add_exception R p m N hpm φ u
  have hu := symbolAt_comp_weightTwoUp (p := p) N hpN φ (((u : ZMod m).val : ℚ) / m)
  rw [← thetaAtConductor_coeff R N m (φ.comp (weightTwoUp N p hpN)) u] at hu
  linear_combination hs - hu

/-- At a level prime already in the conductor the norm is exactly the
ramified-operator transform, with no lower corestriction term. -/
theorem projectTheta_ramified_dvdConductor (N : ℕ) (hpN : p ∣ N) (hpm : p ∣ m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) :
    projectConductor R (dvd_mul_left m p) (thetaAtConductor R N (p * m) φ) =
      thetaAtConductor R N m (φ.comp (weightTwoUp N p hpN)) := by
  ext u
  rw [projectTheta_dvdConductor_coeff_sum R p m N hpm, thetaAtConductor_coeff]
  exact (symbolAt_comp_weightTwoUp (p := p) N hpN φ (((u : ZMod m).val : ℚ) / m)).symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate
