module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FixedSpan
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteRingFixedUnit
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.GroupLayer
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Cyclic norms of units

Finite-field semilinear descent and trace-one lifting through a nilpotent
kernel give Hilbert 90; finite-group exactness then identifies the image
of the actual cyclic norm. No division by the extension degree is used.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MulAction
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

open MulAction

variable {G : Type*} [CommGroup G]

/-- The ordered cyclic product is a homomorphism in a commutative group. -/
def cyclicNormHom (F : MulAut G) (d : ℕ) : G →* G where
  toFun := twistedNorm F d
  map_one' := by induction d <;> simp_all [twistedNorm]
  map_mul' x y := by
    induction d with
    | zero => simp [twistedNorm]
    | succ r ih => simp only [twistedNorm, ih, map_mul]; ac_rfl

@[simp] theorem cyclicNormHom_apply (F : MulAut G) (d : ℕ) (x : G) :
    cyclicNormHom F d x = twistedNorm F d x := rfl

private theorem cyclicNorm_rotate (F : MulAut G) (d : ℕ) (x : G) :
    x * F (twistedNorm F d x) = twistedNorm F d x * (F ^ d) x := by
  induction d with
  | zero => simp [twistedNorm]
  | succ d ih =>
    change x * F (twistedNorm F d x * (F ^ d) x) =
      (twistedNorm F d x * (F ^ d) x) * (F ^ (d+1)) x
    rw [map_mul, ← mul_assoc, ih, pow_succ', MulAut.mul_apply]

theorem cyclicNorm_fixed (F : MulAut G) (d : ℕ) (hF : F ^ d = 1) (x : G) :
    F (twistedNorm F d x) = twistedNorm F d x := by
  apply mul_left_cancel (a := x)
  rw [cyclicNorm_rotate, hF, MulAut.one_apply, mul_comm]

private def cyclicDifference (F : MulAut G) : G →* G where
  toFun := fun a => a⁻¹ * F a
  map_one' := by simp
  map_mul' a b := by simp only [mul_inv_rev, map_mul]; ac_rfl

private theorem cyclicDifference_ker (F : MulAut G) : (cyclicDifference F).ker = fixedGroup F := by
  ext a
  change a⁻¹ * F a = 1 ↔ F a = a
  constructor
  · intro h
    calc F a = a * (a⁻¹ * F a) := by simp [← mul_assoc]
         _ = a := by rw [h, mul_one]
  · intro h
    rw [h, inv_mul_cancel]

/-- On a finite commutative group, exactness at the norm-one subgroup
forces the norm to hit every fixed point. -/
theorem cyclicNorm_surjective_of_hilbert90 [Finite G] (F : MulAut G) (d : ℕ)
    (hF : F ^ d = 1)
    (h90 : ∀ a : G, twistedNorm F d a = 1 → ∃ b : G, F b = b * a)
    (x : G) (hx : F x = x) : ∃ b : G, twistedNorm F d b = x := by
  let D := cyclicDifference F
  let N : G →* fixedGroup F := (cyclicNormHom F d).codRestrict _ (cyclicNorm_fixed F d hF)
  have hn : N.ker = D.range := by
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := h90 a (congrArg Subtype.val ha)
      refine ⟨b, ?_⟩
      change b⁻¹ * F b = a
      rw [hb]
      simp [← mul_assoc]
    · rintro ⟨b, hr⟩
      change b⁻¹ * F b = a at hr
      subst a
      apply Subtype.ext
      change twistedNorm F d (b⁻¹ * F b) = 1
      have hb : F b = b * (b⁻¹ * F b) := by simp [← mul_assoc]
      have h := pow_apply_of_lang_equation F hb d
      rw [hF, MulAut.one_apply] at h
      exact mul_left_cancel (h.symm.trans (mul_one b).symm)
  have hD := Subgroup.card_ker_mul_card_range D
  have hN := Subgroup.card_ker_mul_card_range N
  change Nat.card (cyclicDifference F).ker * Nat.card D.range = Nat.card G at hD
  rw [cyclicDifference_ker] at hD
  rw [hn] at hN
  have hcard : Nat.card N.range = Nat.card (fixedGroup F) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := D.range))
    exact hN.trans (hD.symm.trans (Nat.mul_comm _ _))
  have hsurj := MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq N.range hcard)
  obtain ⟨b, hb⟩ := hsurj ⟨x, hx⟩
  exact ⟨b, congrArg Subtype.val hb⟩

section UnitActions

variable {B : Type*} [Ring B]

/-- Coefficient ring automorphisms act on their genuine units. -/
abbrev coeffUnitsAut (σ : B ≃+* B) : MulAut Bˣ :=
  Units.mapEquiv σ.toMulEquiv

theorem coeffUnitsAut_pow_val (σ : B ≃+* B) (r : ℕ) (z : Bˣ) :
    ((coeffUnitsAut σ ^ r) z).val = (σ ^ r) z.val := by
  induction r with
  | zero => rfl
  | succ r hr =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, RingAut.mul_apply]
    exact congrArg σ hr

theorem coeffUnitsAut_period (σ : B ≃+* B) (d : ℕ) (hσ : σ ^ d = 1) :
    coeffUnitsAut σ ^ d = 1 := by
  apply MulEquiv.ext
  intro z
  apply Units.ext
  rw [coeffUnitsAut_pow_val, hσ]
  rfl

end UnitActions

variable {B C : Type*} [CommRing B] [CommRing C]

/-- The additive operator with a commutative multiplicative weight. -/
def weightedFrob (σ : B ≃+* B) (u : Bˣ) : B →+ B where
  toFun x := u.val * σ x
  map_zero' := by simp
  map_add' x y := by rw [map_add, mul_add]

theorem weightedFrob_iterate (σ : B ≃+* B) (u : Bˣ) (j : ℕ) (x : B) :
    (weightedFrob σ u : B → B)^[j] x =
      (twistedNorm (coeffUnitsAut σ) j u).val * (σ ^ j) x := by
  induction j generalizing x with
  | zero => simp [twistedNorm]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, twistedNorm, Units.val_mul, coeffUnitsAut_pow_val,
      pow_succ, RingAut.mul_apply]
    change _ * (σ ^ j) (u.val * σ x) = _
    rw [map_mul, mul_assoc]

theorem weightedFrob_period (σ : B ≃+* B) (d : ℕ) (hσ : σ ^ d = 1) (u : Bˣ)
    (hu : twistedNorm (coeffUnitsAut σ) d u = 1) (x : B) :
    (weightedFrob σ u : B → B)^[d] x = x := by
  rw [weightedFrob_iterate, hσ, hu]
  exact one_mul x

private theorem norm_inverse_one (σ : B ≃+* B) (d : ℕ) (u : Bˣ)
    (hu : twistedNorm (coeffUnitsAut σ) d u = 1) :
    twistedNorm (coeffUnitsAut σ) d u⁻¹ = 1 := by
  change cyclicNormHom (coeffUnitsAut σ) d u⁻¹ = 1
  rw [map_inv, cyclicNormHom_apply, hu, inv_one]

private theorem weightedFrob_inv_fixed_iff (σ : B ≃+* B) (u : Bˣ) (x : B) :
    weightedFrob σ u⁻¹ x = x ↔ σ x = u.val * x := by
  change u.inv * σ x = x ↔ σ x = u.val * x
  constructor
  · intro hx
    calc
      σ x = u.val * (u.inv * σ x) := by rw [← mul_assoc, u.val_inv, one_mul]
      _ = _ := congrArg (u.val * ·) hx
  · intro hx
    rw [hx, ← mul_assoc, u.inv_val, one_mul]

private theorem ringAut_pow_intertwining (q : B →+* C) (σ : B ≃+* B) (τ : C ≃+* C)
    (h : ∀ x : B, q (σ x) = τ (q x)) (j : ℕ) (x : B) :
    q ((σ ^ j) x) = (τ ^ j) (q x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', RingAut.mul_apply, h, ih, RingAut.mul_apply]

private theorem weightedFrob_intertwining (q : B →+* C) (σ : B ≃+* B) (τ : C ≃+* C)
    (h : ∀ x : B, q (σ x) = τ (q x)) (u : Bˣ) (j : ℕ) (x : B) :
    q ((weightedFrob σ u : B → B)^[j] x) =
      (weightedFrob τ (Units.map q.toMonoidHom u) : C → C)^[j] (q x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change q (u.val * σ _) = q u.val * τ _
    rw [map_mul, h, ih]

private theorem weightedFrob_iterate_mul_left (σ : B ≃+* B) (u : Bˣ) (j : ℕ) (a b : B) :
    (weightedFrob σ u : B → B)^[j] (a * b) =
      (σ ^ j) a * (weightedFrob σ u : B → B)^[j] b := by
  rw [weightedFrob_iterate, weightedFrob_iterate, map_mul, mul_left_comm]

private theorem sum_iterate_fixed (T : B →+ B) (d : ℕ) (x : B)
    (h : (T : B → B)^[d] x = x) :
    T (∑ j ∈ Finset.range d, (T : B → B)^[j] x) =
      ∑ j ∈ Finset.range d, (T : B → B)^[j] x := by
  rcases d with _ | r
  · simp
  · rw [map_sum]
    simp_rw [← Function.iterate_succ_apply']
    rw [Finset.sum_range_succ, h, Finset.sum_range_succ']
    rfl

/-- Hilbert 90 for a finite commutative algebra with a genuine
semilinear finite-field Frobenius. -/
theorem finiteAlgebra_hilbert90 {k L : Type*} [Field k] [Fintype k] [Field L]
    [Finite L] [Algebra k L] [Finite C] [Algebra L C] (τ : C ≃+* C) (u : Cˣ)
    (hτ : τ ^ Module.finrank k L = 1)
    (hu : twistedNorm (coeffUnitsAut τ) (Module.finrank k L) u = 1)
    (hs : ∀ a : L, τ (algebraMap L C a) =
      algebraMap L C (FiniteField.frobeniusAlgEquivOfAlgebraic k L a)) :
    ∃ b : Cˣ, τ b.val = u.val * b.val := by
  let : Finite Cˣ := Finite.of_injective Units.val Units.val_injective
  let T := weightedFrob τ u⁻¹
  have hT (a : L) (x : C) : T (a • x) =
      (FiniteField.frobeniusAlgEquivOfAlgebraic k L a) • T x := by
    change u.inv * τ (a • x) = _ • (u.inv * τ x)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hs, mul_left_comm]
  have hp := weightedFrob_period τ (Module.finrank k L) hτ u⁻¹ (norm_inverse_one τ _ u hu)
  have hspan := span_fixed_eq_top_of_finiteField_frobenius T hT hp
  have heq : {x : C | T x = x} = {x | τ x = u.val * x} :=
    Set.ext (weightedFrob_inv_fixed_iff τ u)
  rw [heq] at hspan
  have hOrder : (u.val : C) ^ orderOf u = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val (pow_orderOf_eq_one u)
  exact exists_unit_of_span_semilinear_solutions τ.toRingHom u.val _ (orderOf_pos u) hOrder hspan

/-- Lift a unit through a surjective nilpotent-kernel reduction. -/
theorem unit_of_isUnit_residue (q : B →+* C) (hq : Function.Surjective q)
    (hker : ∀ x, q x = 0 → IsNilpotent x) {a : B} (ha : IsUnit (q a)) : IsUnit a := by
  let v := ha.unit
  obtain ⟨b, hb⟩ := hq (v⁻¹).val
  have hv : q a * (v⁻¹).val = 1 := by
    calc
      q a * (v⁻¹).val = v.val * (v⁻¹).val := congrArg (· * (v⁻¹).val) ha.unit_spec.symm
      _ = _ := Units.mul_inv v
  have hz : q (a * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hb, hv, sub_self]
  have h := (hker _ hz).isUnit_one_add
  rw [add_comm, sub_add_cancel] at h
  exact isUnit_of_mul_isUnit_left h

/-- Trace-one cyclic descent, applied to a chosen residual solution. -/
theorem lift_weighted_hilbert90 (q : B →+* C) (hq : Function.Surjective q)
    (hker : ∀ x, q x = 0 → IsNilpotent x) (σ : B ≃+* B) (τ : C ≃+* C)
    (h : ∀ x : B, q (σ x) = τ (q x)) (d : ℕ) (hσ : σ ^ d = 1)
    (t : B) (ht : ∑ j ∈ Finset.range d, (σ ^ j) t = 1) (u : Bˣ)
    (hu : twistedNorm (coeffUnitsAut σ) d u = 1)
    (ubar : Cˣ) (hubar : ubar = Units.map q.toMonoidHom u)
    (a : Cˣ) (ha : τ a.val = ubar.val * a.val) : ∃ b : Bˣ, σ b.val = u.val * b.val := by
  subst ubar
  let T := weightedFrob σ u⁻¹
  let Tbar := weightedFrob τ (Units.map q.toMonoidHom u⁻¹)
  have haFix : Tbar a.val = a.val := by
    change weightedFrob τ (Units.map q.toMonoidHom u⁻¹) a.val = a.val
    rw [map_inv]
    exact (weightedFrob_inv_fixed_iff τ (Units.map q.toMonoidHom u) a.val).mpr ha
  have haIter (j : ℕ) : (Tbar : C → C)^[j] a.val = a.val :=
    Function.iterate_fixed haFix j
  obtain ⟨b₀, hb₀⟩ := hq a.val
  let b := ∑ j ∈ Finset.range d, (T : B → B)^[j] (t * b₀)
  have hb : T b = b := sum_iterate_fixed T d _ (weightedFrob_period σ d hσ u⁻¹
    (norm_inverse_one σ d u hu) _)
  have hqb : q b = a.val := by
    calc
      q b = ∑ j ∈ Finset.range d, q ((T : B → B)^[j] (t * b₀)) := map_sum _ _ _
      _ = ∑ j ∈ Finset.range d, q ((σ ^ j) t) * a.val := by
        apply Finset.sum_congr rfl
        intro j _
        rw [weightedFrob_intertwining q σ τ h, map_mul, hb₀, weightedFrob_iterate_mul_left,
          haIter j, ringAut_pow_intertwining q σ τ h]
      _ = a.val := by rw [← Finset.sum_mul, ← map_sum, ht, map_one, one_mul]
  have hU : IsUnit b := unit_of_isUnit_residue q hq hker (hqb ▸ a.isUnit)
  refine ⟨hU.unit, ?_⟩
  rw [hU.unit_spec]
  exact (weightedFrob_inv_fixed_iff σ u b).mp hb

end TruthMines.Core.NumberTheory.Automorphic.Shintani
