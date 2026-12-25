module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory.Adjointable
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Compact operators, C*-algebra quotients, and the Calkin algebra

This file establishes:

* **General C*-algebra quotients**: given a unital C*-algebra `A` and a closed two-sided
  `⋆`-ideal `I : ClosedStarIdeal A`, the quotient `CStarQuotient I` (`A ⧸ I`) is a unital
  C*-algebra (Blackadar II.5.4 / Murphy Thm 3.1.4), with the C*-identity proved via
  `CStarAlgebra.increasingApproximateUnit`.
* **Rank-one and compact operators** on right Hilbert `B`-modules (Lance Ch. 1):
  `rankOne x y` (`Θ_{x, y}(z) = x ⬝ ⟨y, z⟩`), the closed two-sided `⋆`-ideal
  `compactClosedStarIdeal B E` of compact operators, the non-unital C*-algebra
  `CompactOps B E` (`𝒦_B(E)`), and the unital C*-algebra `Calkin B E` (`ℒ_B(E) ⧸ 𝒦_B(E)`),
  together with the exact sequence `0 → CompactOps B E → Adjointable B E E → Calkin B E → 0`.
* **Matrix description of compacts on standard modules**: isometric `⋆`-embeddings
  `stdMatEmbed B n : CStarMatrix (Fin n) (Fin n) B →⋆ₙₐ[ℂ] CompactOps B (StdHilbert B)`,
  the isomorphism `matCompactEquiv B n : CStarMatrix (Fin n) (Fin n) B ≃⋆ₐ[ℂ] CompactOps B (StdFinite n B)`,
  strong convergence `StdHilbert.stdProj B n * K → K` and `K * StdHilbert.stdProj B n → K` for `K ∈ 𝒦_B(ℋ_B)`,
  and density of `⋃_n M_n(B)` in `CompactOps B (StdHilbert B)`.

## References

* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, Cambridge University
  Press, 1995, Ch. 1.
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. VI (§13).
* G. J. Murphy, *C*-Algebras and Operator Theory*, Academic Press, 1990, Thm. 3.1.4.
-/

@[expose] public section

open scoped ComplexOrder NNReal BigOperators

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory

/-! ### Quotients of unital C*-algebras by closed two-sided `⋆`-ideals -/

/-- A closed two-sided `⋆`-ideal in a unital C*-algebra `A`. -/
structure ClosedStarIdeal (A : Type*) [CStarAlgebra A] where
  toTwoSidedIdeal : TwoSidedIdeal A
  isClosed : IsClosed (toTwoSidedIdeal : Set A)
  star_mem : ∀ x ∈ toTwoSidedIdeal, star x ∈ toTwoSidedIdeal
  smul_mem : ∀ (c : ℂ) {x}, x ∈ toTwoSidedIdeal → c • x ∈ toTwoSidedIdeal

namespace ClosedStarIdeal

variable {A : Type*} [CStarAlgebra A] (I : ClosedStarIdeal A)

instance : SetLike (ClosedStarIdeal A) A where
  coe I := (I.toTwoSidedIdeal : Set A)
  coe_injective I J h := by
    cases I; cases J; congr
    exact SetLike.coe_injective h

@[simp] lemma mem_toTwoSidedIdeal {x : A} : x ∈ I.toTwoSidedIdeal ↔ x ∈ I := Iff.rfl

lemma zero_mem : (0 : A) ∈ I := I.toTwoSidedIdeal.zero_mem
lemma add_mem {x y : A} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I := I.toTwoSidedIdeal.add_mem hx hy
lemma neg_mem {x : A} (hx : x ∈ I) : -x ∈ I := I.toTwoSidedIdeal.neg_mem hx
lemma sub_mem {x y : A} (hx : x ∈ I) (hy : y ∈ I) : x - y ∈ I := I.toTwoSidedIdeal.sub_mem hx hy
lemma mul_mem_left (a : A) {x : A} (hx : x ∈ I) : a * x ∈ I := I.toTwoSidedIdeal.mul_mem_left a _ hx
lemma mul_mem_right {x : A} (hx : x ∈ I) (a : A) : x * a ∈ I := I.toTwoSidedIdeal.mul_mem_right _ a hx

/-- Underlying additive subgroup of `I`. -/
def toAddSubgroup : AddSubgroup A where
  carrier := (I : Set A)
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  neg_mem' := I.neg_mem

lemma isClosed_toAddSubgroup : IsClosed (I.toAddSubgroup : Set A) := I.isClosed

/-- Underlying subtype viewed as a non-unital C*-algebra. -/
def Carrier : Type _ := {x : A // x ∈ I}

namespace Carrier

variable {I}

instance : Zero (Carrier I) := ⟨⟨0, I.zero_mem⟩⟩
instance : Add (Carrier I) := ⟨fun x y => ⟨x.1 + y.1, I.add_mem x.2 y.2⟩⟩
instance : Neg (Carrier I) := ⟨fun x => ⟨-x.1, I.neg_mem x.2⟩⟩
instance : Sub (Carrier I) := ⟨fun x y => ⟨x.1 - y.1, I.sub_mem x.2 y.2⟩⟩
instance : Mul (Carrier I) := ⟨fun x y => ⟨x.1 * y.1, I.mul_mem_right x.2 y.1⟩⟩
instance : Star (Carrier I) := ⟨fun x => ⟨star x.1, I.star_mem x.1 x.2⟩⟩
instance : SMul ℂ (Carrier I) := ⟨fun c x => ⟨c • x.1, I.smul_mem c x.2⟩⟩

@[ext] lemma ext {x y : Carrier I} (h : x.1 = y.1) : x = y := Subtype.ext h

instance : AddCommGroup (Carrier I) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : NonUnitalRing (Carrier I) :=
  { (inferInstance : AddCommGroup (Carrier I)) with
    mul_assoc := fun _ _ _ => ext (mul_assoc _ _ _)
    left_distrib := fun _ _ _ => ext (left_distrib _ _ _)
    right_distrib := fun _ _ _ => ext (right_distrib _ _ _)
    zero_mul := fun _ => ext (zero_mul _)
    mul_zero := fun _ => ext (mul_zero _) }

instance : Module ℂ (Carrier I) where
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

instance : IsScalarTower ℂ (Carrier I) (Carrier I) := ⟨fun c x y => ext (smul_mul_assoc c x.1 y.1)⟩
instance : SMulCommClass ℂ (Carrier I) (Carrier I) := ⟨fun c x y => ext (mul_smul_comm c x.1 y.1).symm⟩

instance : StarRing (Carrier I) where
  star_involutive x := ext (star_star x.1)
  star_mul x y := ext (star_mul x.1 y.1)
  star_add x y := ext (star_add x.1 y.1)

instance : StarModule ℂ (Carrier I) where
  star_smul c x := ext (star_smul c x.1)

noncomputable instance : NonUnitalNormedRing (Carrier I) :=
  { (NormedAddCommGroup.induced (Carrier I) A
      (AddMonoidHom.mk' (fun x : Carrier I => x.1) fun _ _ => rfl) Subtype.val_injective),
    (inferInstance : NonUnitalRing (Carrier I)) with
    norm_mul_le := fun x y => norm_mul_le x.1 y.1
    dist_eq := fun x y => by
      change dist x.1 y.1 = ‖-x.1 + y.1‖
      rw [dist_eq_norm, ← norm_neg]; congr 1; abel }

noncomputable instance : NormedSpace ℂ (Carrier I) :=
  { (inferInstance : Module ℂ (Carrier I)) with
    norm_smul_le := fun c x => norm_smul_le c x.1 }

instance : CompleteSpace (Carrier I) :=
  I.isClosed.completeSpace_coe

noncomputable instance : CStarRing (Carrier I) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (x := x.1)

noncomputable instance : NonUnitalCStarAlgebra (Carrier I) where

noncomputable instance : PartialOrder (Carrier I) := CStarAlgebra.spectralOrder _
instance : StarOrderedRing (Carrier I) := CStarAlgebra.spectralOrderedRing _

/-- Inclusion `Carrier I →⋆ₙₐ[ℂ] A`. -/
def incl : Carrier I →⋆ₙₐ[ℂ] A where
  toFun := Subtype.val
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

lemma incl_injective : Function.Injective (incl (I := I)) := Subtype.val_injective

end Carrier

end ClosedStarIdeal

/-- The quotient of a unital C*-algebra `A` by a closed two-sided `⋆`-ideal `I`. -/
def CStarQuotient {A : Type*} [CStarAlgebra A] (I : ClosedStarIdeal A) : Type _ :=
  A ⧸ I.toAddSubgroup

namespace CStarQuotient

variable {A : Type*} [CStarAlgebra A] (I : ClosedStarIdeal A)

/-- Quotient projection `A → A ⧸ I`. -/
def mk : A → CStarQuotient I := QuotientAddGroup.mk' I.toAddSubgroup

lemma mk_surjective : Function.Surjective (mk I) := QuotientAddGroup.mk'_surjective _

instance : AddCommGroup (CStarQuotient I) :=
  QuotientAddGroup.Quotient.addCommGroup I.toAddSubgroup

lemma mk_eq_mk_iff {x y : A} : mk I x = mk I y ↔ x - y ∈ I := by
  change (x : A ⧸ I.toAddSubgroup) = (y : A ⧸ I.toAddSubgroup) ↔ x - y ∈ I
  rw [QuotientAddGroup.eq]
  constructor
  · intro h
    have h' : -x + y ∈ I := h
    simpa [sub_eq_add_neg, add_comm] using I.neg_mem h'
  · intro h
    change -x + y ∈ I
    simpa [sub_eq_add_neg, add_comm] using I.neg_mem h

lemma mk_eq_zero_iff {x : A} : mk I x = 0 ↔ x ∈ I := by
  change (x : A ⧸ I.toAddSubgroup) = 0 ↔ x ∈ I
  exact QuotientAddGroup.eq_zero_iff x

instance : One (CStarQuotient I) := ⟨mk I 1⟩

instance : Mul (CStarQuotient I) where
  mul := Quotient.lift₂ (fun x y => mk I (x * y)) fun x₁ y₁ x₂ y₂ h₁ h₂ => by
    apply (mk_eq_mk_iff I).mpr
    have hx : x₁ - x₂ ∈ I := (mk_eq_mk_iff I).mp (Quotient.sound h₁)
    have hy : y₁ - y₂ ∈ I := (mk_eq_mk_iff I).mp (Quotient.sound h₂)
    have heq : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by
      simp [sub_mul, mul_sub]
    rw [heq]
    exact I.add_mem (I.mul_mem_right hx y₁) (I.mul_mem_left x₂ hy)

instance : Star (CStarQuotient I) where
  star := Quotient.lift (fun x => mk I (star x)) fun x y h => by
    apply (mk_eq_mk_iff I).mpr
    have hxy : x - y ∈ I := (mk_eq_mk_iff I).mp (Quotient.sound h)
    simpa [star_sub] using I.star_mem _ hxy

instance : SMul ℂ (CStarQuotient I) where
  smul c := Quotient.lift (fun x => mk I (c • x)) fun x y h => by
    apply (mk_eq_mk_iff I).mpr
    have hxy : x - y ∈ I := (mk_eq_mk_iff I).mp (Quotient.sound h)
    simpa [smul_sub] using I.smul_mem c hxy

@[simp] lemma mk_zero : mk I 0 = 0 := rfl
@[simp] lemma mk_one : mk I 1 = 1 := rfl
@[simp] lemma mk_add (x y : A) : mk I (x + y) = mk I x + mk I y := rfl
@[simp] lemma mk_neg (x : A) : mk I (-x) = -mk I x := rfl
@[simp] lemma mk_sub (x y : A) : mk I (x - y) = mk I x - mk I y := rfl
@[simp] lemma mk_mul (x y : A) : mk I (x * y) = mk I x * mk I y := rfl
@[simp] lemma mk_star (x : A) : mk I (star x) = star (mk I x) := rfl
@[simp] lemma mk_smul (c : ℂ) (x : A) : mk I (c • x) = c • mk I x := rfl

instance : Ring (CStarQuotient I) :=
  { (inferInstance : AddCommGroup (CStarQuotient I)) with
    mul_assoc := fun a b c => by
      obtain ⟨x, rfl⟩ := mk_surjective I a
      obtain ⟨y, rfl⟩ := mk_surjective I b
      obtain ⟨z, rfl⟩ := mk_surjective I c
      simp only [← mk_mul, mul_assoc]
    one_mul := fun a => by obtain ⟨x, rfl⟩ := mk_surjective I a; simp only [← mk_one, ← mk_mul, one_mul]
    mul_one := fun a => by obtain ⟨x, rfl⟩ := mk_surjective I a; simp only [← mk_one, ← mk_mul, mul_one]
    left_distrib := fun a b c => by
      obtain ⟨x, rfl⟩ := mk_surjective I a
      obtain ⟨y, rfl⟩ := mk_surjective I b
      obtain ⟨z, rfl⟩ := mk_surjective I c
      simp only [← mk_add, ← mk_mul, left_distrib]
    right_distrib := fun a b c => by
      obtain ⟨x, rfl⟩ := mk_surjective I a
      obtain ⟨y, rfl⟩ := mk_surjective I b
      obtain ⟨z, rfl⟩ := mk_surjective I c
      simp only [← mk_add, ← mk_mul, right_distrib]
    zero_mul := fun a => by obtain ⟨x, rfl⟩ := mk_surjective I a; simp only [← mk_zero, ← mk_mul, zero_mul]
    mul_zero := fun a => by obtain ⟨x, rfl⟩ := mk_surjective I a; simp only [← mk_zero, ← mk_mul, mul_zero] }

instance : Module ℂ (CStarQuotient I) where
  one_smul a := by obtain ⟨x, rfl⟩ := mk_surjective I a; simp [← mk_smul]
  mul_smul c d a := by obtain ⟨x, rfl⟩ := mk_surjective I a; simp [← mk_smul, mul_smul]
  smul_zero c := by simp [← mk_zero, ← mk_smul]
  smul_add c a b := by
    obtain ⟨x, rfl⟩ := mk_surjective I a; obtain ⟨y, rfl⟩ := mk_surjective I b
    simp [← mk_add, ← mk_smul, smul_add]
  add_smul c d a := by obtain ⟨x, rfl⟩ := mk_surjective I a; simp [← mk_add, ← mk_smul, add_smul]
  zero_smul a := by obtain ⟨x, rfl⟩ := mk_surjective I a; simp [← mk_smul]

instance : Algebra ℂ (CStarQuotient I) where
  algebraMap :=
    { toFun := fun c => mk I (algebraMap ℂ A c)
      map_one' := by simp
      map_mul' := fun c d => by simp [map_mul]
      map_zero' := by simp
      map_add' := fun c d => by simp [map_add] }
  commutes' c a := by
    obtain ⟨x, rfl⟩ := mk_surjective I a
    change mk I (algebraMap ℂ A c * x) = mk I (x * algebraMap ℂ A c)
    rw [Algebra.commutes]
  smul_def' c a := by
    obtain ⟨x, rfl⟩ := mk_surjective I a
    change mk I (c • x) = mk I (algebraMap ℂ A c * x)
    rw [Algebra.smul_def]

instance : StarRing (CStarQuotient I) where
  star_involutive a := by
    obtain ⟨x, rfl⟩ := mk_surjective I a
    change mk I (star (star x)) = mk I x; rw [star_star]
  star_mul a b := by
    obtain ⟨x, rfl⟩ := mk_surjective I a; obtain ⟨y, rfl⟩ := mk_surjective I b
    change mk I (star (x * y)) = mk I (star y * star x); rw [star_mul]
  star_add a b := by
    obtain ⟨x, rfl⟩ := mk_surjective I a; obtain ⟨y, rfl⟩ := mk_surjective I b
    change mk I (star (x + y)) = mk I (star x + star y); rw [star_add]

instance : StarModule ℂ (CStarQuotient I) where
  star_smul c a := by
    obtain ⟨x, rfl⟩ := mk_surjective I a
    change mk I (star (c • x)) = mk I (star c • star x); rw [star_smul]

noncomputable instance : NormedAddCommGroup (CStarQuotient I) := by
  haveI : IsClosed (I.toAddSubgroup : Set A) := I.isClosed
  exact QuotientAddGroup.instNormedAddCommGroup I.toAddSubgroup

lemma norm_mk_le (x : A) : ‖mk I x‖ ≤ ‖x‖ :=
  QuotientAddGroup.norm_mk_le_norm (S := I.toAddSubgroup) (m := x)

lemma exists_norm_mk_lt (a : CStarQuotient I) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : A, mk I x = a ∧ ‖x‖ < ‖a‖ + ε :=
  QuotientAddGroup.exists_norm_mk_lt (S := I.toAddSubgroup) a hε

lemma exists_mem_norm_add_lt (x : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ I, ‖x + y‖ < ‖mk I x‖ + ε := by
  obtain ⟨z, hz, hlt⟩ := exists_norm_mk_lt I (mk I x) hε
  refine ⟨z - x, ?_, by simpa [add_sub_cancel] using hlt⟩
  exact (mk_eq_mk_iff I).mp (by rw [hz])

noncomputable instance : NormedRing (CStarQuotient I) where
  dist_eq := fun a b => by rw [dist_eq_norm, ← norm_neg]; congr 1; abel
  norm_mul_le a b := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := min 1 (ε / (‖a‖ + ‖b‖ + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / (‖a‖ + ‖b‖ + 2) := min_le_right _ _
    obtain ⟨x, rfl, hx⟩ := exists_norm_mk_lt I a hδ
    obtain ⟨y, rfl, hy⟩ := exists_norm_mk_lt I b hδ
    calc ‖mk I x * mk I y‖ = ‖mk I (x * y)‖ := rfl
      _ ≤ ‖x * y‖ := norm_mk_le I (x * y)
      _ ≤ ‖x‖ * ‖y‖ := norm_mul_le x y
      _ ≤ (‖mk I x‖ + δ) * (‖mk I y‖ + δ) := by gcongr
      _ = ‖mk I x‖ * ‖mk I y‖ + δ * (‖mk I x‖ + ‖mk I y‖ + δ) := by ring
      _ ≤ ‖mk I x‖ * ‖mk I y‖ + δ * (‖mk I x‖ + ‖mk I y‖ + 1) := by gcongr
      _ ≤ ‖mk I x‖ * ‖mk I y‖ + (ε / (‖mk I x‖ + ‖mk I y‖ + 2)) * (‖mk I x‖ + ‖mk I y‖ + 2) := by
          gcongr; linarith
      _ = ‖mk I x‖ * ‖mk I y‖ + ε := by rw [div_mul_cancel₀ _ (by positivity)]

noncomputable instance : NormedAlgebra ℂ (CStarQuotient I) where
  norm_smul_le c a := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      by_cases hc : c = 0
      · simp [hc, hε.le]
      · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        obtain ⟨x, rfl, hx⟩ := exists_norm_mk_lt I a (div_pos hε hcpos)
        calc ‖c • mk I x‖ = ‖mk I (c • x)‖ := rfl
          _ ≤ ‖c • x‖ := norm_mk_le I _
          _ = ‖c‖ * ‖x‖ := norm_smul c x
          _ ≤ ‖c‖ * (‖mk I x‖ + ε / ‖c‖) := by gcongr
          _ = ‖c‖ * ‖mk I x‖ + ε := by rw [mul_add, mul_div_cancel₀ _ hcpos.ne']

instance : CompleteSpace (CStarQuotient I) := by
  change CompleteSpace (A ⧸ I.toAddSubgroup)
  exact QuotientAddGroup.completeSpace_left A I.toAddSubgroup

/-- The C*-identity on `A ⧸ I`, proved using an increasing approximate unit of `I`
(Murphy Thm. 3.1.4). -/
noncomputable instance : CStarRing (CStarQuotient I) where
  norm_mul_self_le a := by
    obtain ⟨T, rfl⟩ := mk_surjective I a
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨x, hxI, hxlt⟩ := exists_mem_norm_add_lt I (star T * T) (half_pos hε)
    let x' : ClosedStarIdeal.Carrier I := ⟨x, hxI⟩
    let l := CStarAlgebra.approximateUnit (ClosedStarIdeal.Carrier I)
    have hl : l.IsIncreasingApproximateUnit :=
      CStarAlgebra.increasingApproximateUnit (ClosedStarIdeal.Carrier I)
    have hmul : Filter.Tendsto (fun e : ClosedStarIdeal.Carrier I => x' * e) l (nhds x') :=
      hl.tendsto_mul_left x'
    have hclose : ∀ᶠ e : ClosedStarIdeal.Carrier I in l, ‖x' - x' * e‖ < ε / 2 := by
      have := Metric.tendsto_nhds.mp hmul (ε / 2) (half_pos hε)
      filter_upwards [this] with e he
      simpa [dist_eq_norm, norm_sub_rev] using he
    have hev : ∀ᶠ e : ClosedStarIdeal.Carrier I in l,
        0 ≤ e ∧ ‖e‖ ≤ 1 ∧ ‖x - x * e.1‖ < ε / 2 := by
      filter_upwards [hl.eventually_nonneg, hl.eventually_norm, hclose] with e hnn hn hcl
      exact ⟨hnn, hn, hcl⟩
    obtain ⟨e, he_nn, he_norm, he_close⟩ := hev.exists
    have heA_nn : 0 ≤ e.1 := by
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he_nn
      have hs' : e.1 = star s.1 * s.1 := congrArg Subtype.val hs
      rw [hs']; exact star_mul_self_nonneg _
    have heA_sa : star e.1 = e.1 := heA_nn.isSelfAdjoint.star_eq
    have heA_le_one : e.1 ≤ 1 := by
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg e.1 heA_nn).mp he_norm
    have h1e_nn : 0 ≤ (1 : A) - e.1 := sub_nonneg.mpr heA_le_one
    have h1e_le_one : (1 : A) - e.1 ≤ 1 := sub_le_self 1 heA_nn
    have h1e_norm : ‖(1 : A) - e.1‖ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg (1 - e.1) h1e_nn).mpr h1e_le_one
    have h1e_sa : star ((1 : A) - e.1) = 1 - e.1 := by simp [heA_sa]
    have hmk_eq : mk I (T * (1 - e.1)) = mk I T := by
      apply (mk_eq_mk_iff I).mpr
      have : T * (1 - e.1) - T = -(T * e.1) := by rw [mul_sub, mul_one]; abel
      rw [this]; exact I.neg_mem (I.mul_mem_left T e.2)
    have hq_le : ‖mk I T‖ ≤ ‖T * (1 - e.1)‖ := by rw [← hmk_eq]; exact norm_mk_le I _
    have hsq_eq : ‖T * (1 - e.1)‖ * ‖T * (1 - e.1)‖ =
        ‖(1 - e.1) * (star T * T) * (1 - e.1)‖ := by
      rw [← CStarRing.norm_star_mul_self, star_mul, h1e_sa]
      congr 1; simp only [mul_assoc]
    have hsplit : (1 - e.1) * (star T * T) * (1 - e.1) =
        (1 - e.1) * (star T * T + x) * (1 - e.1) - (1 - e.1) * (x - x * e.1) := by
      simp only [mul_add, add_mul, mul_sub, mul_one, mul_assoc]; abel
    have hterm1 : ‖(1 - e.1) * (star T * T + x) * (1 - e.1)‖ ≤ ‖star T * T + x‖ := by
      calc ‖(1 - e.1) * (star T * T + x) * (1 - e.1)‖
          ≤ ‖(1 - e.1) * (star T * T + x)‖ * ‖1 - e.1‖ := norm_mul_le _ _
        _ ≤ (‖1 - e.1‖ * ‖star T * T + x‖) * ‖1 - e.1‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (1 * ‖star T * T + x‖) * 1 := by gcongr
        _ = ‖star T * T + x‖ := by ring
    have hterm2 : ‖(1 - e.1) * (x - x * e.1)‖ ≤ ‖x - x * e.1‖ := by
      calc ‖(1 - e.1) * (x - x * e.1)‖
          ≤ ‖1 - e.1‖ * ‖x - x * e.1‖ := norm_mul_le _ _
        _ ≤ 1 * ‖x - x * e.1‖ := by gcongr
        _ = ‖x - x * e.1‖ := one_mul _
    calc ‖mk I T‖ * ‖mk I T‖
        ≤ ‖T * (1 - e.1)‖ * ‖T * (1 - e.1)‖ := by gcongr
      _ = ‖(1 - e.1) * (star T * T) * (1 - e.1)‖ := hsq_eq
      _ ≤ ‖(1 - e.1) * (star T * T + x) * (1 - e.1)‖ + ‖(1 - e.1) * (x - x * e.1)‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ ‖star T * T + x‖ + ‖x - x * e.1‖ := add_le_add hterm1 hterm2
      _ ≤ (‖mk I (star T * T)‖ + ε / 2) + ε / 2 := add_le_add hxlt.le he_close.le
      _ = ‖star (mk I T) * mk I T‖ + ε := by simp [← mk_star, ← mk_mul]; ring

/-- `A ⧸ I` is a unital C*-algebra. -/
noncomputable instance : CStarAlgebra (CStarQuotient I) where

/-- Spectral partial order on `A ⧸ I`. -/
noncomputable instance : PartialOrder (CStarQuotient I) := CStarAlgebra.spectralOrder _

instance : StarOrderedRing (CStarQuotient I) := CStarAlgebra.spectralOrderedRing _

/-- The quotient projection as a unital `⋆`-algebra homomorphism `A →⋆ₐ[ℂ] CStarQuotient I`. -/
def mkHom : A →⋆ₐ[ℂ] CStarQuotient I where
  toFun := mk I
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

lemma mkHom_surjective : Function.Surjective (mkHom I) := mk_surjective I

lemma exact_incl_mkHom : Function.Exact (ClosedStarIdeal.Carrier.incl (I := I)) (mkHom I) := by
  intro x
  constructor
  · intro hx
    have hxI : x ∈ I := (mk_eq_zero_iff I).mp hx
    exact ⟨⟨x, hxI⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact (mk_eq_zero_iff I).mpr hy

end CStarQuotient

/-! ### Rank-one operators, compact operators, and the Calkin algebra -/

section Compact

variable {B E F G : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
variable [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]

/-- The rank-one adjointable operator `Θ_{x, y} : F → E`, `z ↦ x ⬝ ⟨y, z⟩_B`. -/
def rankOne (x : E) (y : F) : Adjointable B F E where
  toFun z := rsmul x (innerR B y z)
  adjointFun w := rsmul y (innerR B x w)
  inner_map_left z w := by
    simp only [innerR_rsmul_left, innerR_rsmul_right, star_innerR]

@[simp] lemma rankOne_apply (x : E) (y : F) (z : F) :
    rankOne (B := B) x y z = rsmul x (innerR B y z) := rfl

@[simp] lemma adj_rankOne (x : E) (y : F) :
    (rankOne (B := B) x y).adj = rankOne (B := B) y x := rfl

lemma comp_rankOne (T : Adjointable B E G) (x : E) (y : F) :
    T.comp (rankOne (B := B) x y) = rankOne (B := B) (T x) y :=
  Adjointable.ext fun z => by simp [Adjointable.comp_apply, T.map_rsmul]

lemma rankOne_comp (x : E) (y : F) (S : Adjointable B G F) :
    (rankOne (B := B) x y).comp S = rankOne (B := B) x (S.adj y) :=
  Adjointable.ext fun z => by
    simp only [Adjointable.comp_apply, rankOne_apply]
    congr 1; exact (S.adj.inner_map_left y z).symm

lemma rankOne_add_left (x₁ x₂ : E) (y : F) :
    rankOne (B := B) (x₁ + x₂) y = rankOne x₁ y + rankOne x₂ y :=
  Adjointable.ext fun _z => rsmul_add_left x₁ x₂ _

lemma rankOne_add_right (x : E) (y₁ y₂ : F) :
    rankOne (B := B) x (y₁ + y₂) = rankOne x y₁ + rankOne x y₂ :=
  Adjointable.ext fun z => by simp [rsmul_add_right]

lemma rankOne_smul_left (c : ℂ) (x : E) (y : F) :
    rankOne (B := B) (c • x) y = c • rankOne x y :=
  Adjointable.ext fun _z => rsmul_smul_left c x _

lemma rankOne_smul_right (c : ℂ) (x : E) (y : F) :
    rankOne (B := B) x (c • y) = star c • rankOne x y :=
  Adjointable.ext fun z => by simp [rsmul_smul_right]

lemma rankOne_rsmul_left (x : E) (b : B) (y : F) :
    rankOne (B := B) (rsmul x b) y = rankOne x (rsmul y (star b)) :=
  Adjointable.ext fun z => by simp [rsmul_mul]

lemma norm_rankOne_le [CompleteSpace E] [CompleteSpace F] (x : E) (y : F) :
    ‖rankOne (B := B) x y‖ ≤ ‖x‖ * ‖y‖ :=
  (Adjointable.norm_le_iff (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mpr fun z => by
    calc ‖rsmul x (innerR B y z)‖
        ≤ ‖x‖ * ‖innerR B y z‖ := norm_rsmul_le x _
      _ ≤ ‖x‖ * (‖y‖ * ‖z‖) := by gcongr; exact norm_innerR_le (B := B) y z
      _ = ‖x‖ * ‖y‖ * ‖z‖ := by ring

variable (B E) in
/-- The `ℂ`-submodule of finite-rank operators `span_ℂ { Θ_{x, y} }` in `ℒ_B(E)`. -/
def finiteRankSubmodule [CompleteSpace E] : Submodule ℂ (Adjointable B E E) :=
  Submodule.span ℂ { T | ∃ x y : E, T = rankOne x y }

lemma rankOne_mem_finiteRank [CompleteSpace E] (x y : E) :
    rankOne (B := B) x y ∈ finiteRankSubmodule B E :=
  Submodule.subset_span ⟨x, y, rfl⟩

lemma mul_mem_finiteRank_left [CompleteSpace E] (T : Adjointable B E E)
    {K : Adjointable B E E} (hK : K ∈ finiteRankSubmodule B E) :
    T * K ∈ finiteRankSubmodule B E := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hK
  · rintro _ ⟨x, y, rfl⟩
    change T.comp (rankOne x y) ∈ _
    rw [comp_rankOne]; exact rankOne_mem_finiteRank _ _
  · simp
  · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

lemma mul_mem_finiteRank_right [CompleteSpace E] {K : Adjointable B E E}
    (hK : K ∈ finiteRankSubmodule B E) (T : Adjointable B E E) :
    K * T ∈ finiteRankSubmodule B E := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hK
  · rintro _ ⟨x, y, rfl⟩
    change (rankOne x y).comp T ∈ _
    rw [rankOne_comp]; exact rankOne_mem_finiteRank _ _
  · simp
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

lemma star_mem_finiteRank [CompleteSpace E] {K : Adjointable B E E}
    (hK : K ∈ finiteRankSubmodule B E) : star K ∈ finiteRankSubmodule B E := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hK
  · rintro _ ⟨x, y, rfl⟩
    change (rankOne x y).adj ∈ _
    rw [adj_rankOne]; exact rankOne_mem_finiteRank _ _
  · simp
  · intro a b _ _ ha hb; rw [star_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [star_smul]; exact Submodule.smul_mem _ (star c) ha

variable (B E) in
/-- The closed two-sided `⋆`-ideal `𝒦_B(E)` of compact operators in `ℒ_B(E)` (Lance Ch. 1). -/
noncomputable def compactClosedStarIdeal [CompleteSpace E] : ClosedStarIdeal (Adjointable B E E) :=
  let F : Set (Adjointable B E E) := (finiteRankSubmodule B E : Set (Adjointable B E E))
  let S : Submodule ℂ (Adjointable B E E) := (finiteRankSubmodule B E).topologicalClosure
  let hSclosed : IsClosed (S : Set (Adjointable B E E)) :=
    (finiteRankSubmodule B E).isClosed_topologicalClosure
  have hmem_iff : ∀ x, x ∈ S ↔ x ∈ closure F := fun _ => Iff.rfl
  let I : TwoSidedIdeal (Adjointable B E E) :=
    TwoSidedIdeal.mk' (S : Set (Adjointable B E E)) S.zero_mem
      (fun hx hy => S.add_mem hx hy) (fun hx => S.neg_mem hx)
      (fun {a _} hx => by
        have hsub : (fun x => a * x) '' F ⊆ F := by
          rintro _ ⟨k, hk, rfl⟩; exact mul_mem_finiteRank_left a hk
        exact (closure_minimal (hsub.trans subset_closure) hSclosed)
          (image_closure_subset_closure_image (continuous_const.mul continuous_id)
            ⟨_, (hmem_iff _).mp hx, rfl⟩))
      (fun {_ a} hx => by
        have hsub : (fun x => x * a) '' F ⊆ F := by
          rintro _ ⟨k, hk, rfl⟩; exact mul_mem_finiteRank_right hk a
        exact (closure_minimal (hsub.trans subset_closure) hSclosed)
          (image_closure_subset_closure_image (continuous_id.mul continuous_const)
            ⟨_, (hmem_iff _).mp hx, rfl⟩))
  { toTwoSidedIdeal := I
    isClosed := by
      have heq : (I : Set (Adjointable B E E)) = (S : Set (Adjointable B E E)) := by
        ext x; exact TwoSidedIdeal.mem_mk' ..
      rw [heq]; exact hSclosed
    star_mem := fun x hx => by
      have hx' : x ∈ closure F := (hmem_iff x).mp ((TwoSidedIdeal.mem_mk' ..).mp hx)
      have hsub : star '' F ⊆ F := by
        rintro _ ⟨k, hk, rfl⟩; exact star_mem_finiteRank hk
      exact (TwoSidedIdeal.mem_mk' ..).mpr <|
        (closure_minimal (hsub.trans subset_closure) hSclosed)
          (image_closure_subset_closure_image continuous_star ⟨x, hx', rfl⟩)
    smul_mem := fun c x hx =>
      (TwoSidedIdeal.mem_mk' ..).mpr (S.smul_mem c ((TwoSidedIdeal.mem_mk' ..).mp hx)) }

lemma mem_compact_iff [CompleteSpace E] {T : Adjointable B E E} :
    T ∈ compactClosedStarIdeal B E ↔ T ∈ closure (finiteRankSubmodule B E : Set _) := by
  change T - 0 ∈ (finiteRankSubmodule B E).topologicalClosure ↔ _
  rw [sub_zero]
  rfl

lemma rankOne_mem_compact [CompleteSpace E] (x y : E) :
    rankOne (B := B) x y ∈ compactClosedStarIdeal B E :=
  (mem_compact_iff (B := B) (E := E)).mpr (subset_closure (rankOne_mem_finiteRank x y))

lemma mem_compact_of_tendsto [CompleteSpace E] {u : ℕ → Adjointable B E E}
    {T : Adjointable B E E} (hu : ∀ n, u n ∈ compactClosedStarIdeal B E)
    (ht : Filter.Tendsto u Filter.atTop (nhds T)) : T ∈ compactClosedStarIdeal B E :=
  (compactClosedStarIdeal B E).isClosed.mem_of_tendsto ht (Filter.Eventually.of_forall hu)

variable (B E) in
/-- The non-unital C*-algebra `𝒦_B(E)` of compact operators on `E`. -/
abbrev CompactOps [CompleteSpace E] : Type _ :=
  ClosedStarIdeal.Carrier (compactClosedStarIdeal B E)

variable (B E) in
/-- The canonical inclusion `𝒦_B(E) ↪ ℒ_B(E)`. -/
noncomputable def compactIncl [CompleteSpace E] : CompactOps B E →⋆ₙₐ[ℂ] Adjointable B E E :=
  ClosedStarIdeal.Carrier.incl

lemma compactIncl_injective [CompleteSpace E] : Function.Injective (compactIncl B E) :=
  ClosedStarIdeal.Carrier.incl_injective

variable (B E) in
/-- The Calkin algebra `𝒬_B(E) = ℒ_B(E) ⧸ 𝒦_B(E)` (unital C*-algebra). -/
abbrev Calkin [CompleteSpace E] : Type _ :=
  CStarQuotient (compactClosedStarIdeal B E)

variable (B E) in
/-- Quotient map `ℒ_B(E) →⋆ₐ[ℂ] 𝒬_B(E)`. -/
noncomputable def calkinMk [CompleteSpace E] : Adjointable B E E →⋆ₐ[ℂ] Calkin B E :=
  CStarQuotient.mkHom (compactClosedStarIdeal B E)

lemma calkinMk_surjective [CompleteSpace E] : Function.Surjective (calkinMk B E) :=
  CStarQuotient.mkHom_surjective _

lemma exact_compactIncl_calkinMk [CompleteSpace E] :
    Function.Exact (compactIncl B E) (calkinMk B E) :=
  CStarQuotient.exact_incl_mkHom _

/-- Unitary conjugation preserves compact operators. -/
lemma conj_mem_compact [CompleteSpace E] [CompleteSpace F] (U : AdjointableEquiv B E F)
    {K : Adjointable B E E} (hK : K ∈ compactClosedStarIdeal B E) :
    U.conjStarAlgEquiv K ∈ compactClosedStarIdeal B F := by
  have hfin : ∀ L ∈ finiteRankSubmodule B E, U.conjStarAlgEquiv L ∈ finiteRankSubmodule B F := by
    intro L hL
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hL
    · rintro _ ⟨x, y, rfl⟩
      change (U.toAdjointable.comp (rankOne x y)).comp U.toAdjointable.adj ∈ _
      rw [comp_rankOne, rankOne_comp, Adjointable.adj_adj]
      exact rankOne_mem_finiteRank (U x) (U y)
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hcont : Continuous U.conjStarAlgEquiv := by
    have h1 : Continuous fun L : Adjointable B E E => U.toAdjointable.comp L :=
      Adjointable.continuous_comp.comp (continuous_const.prodMk continuous_id)
    exact Adjointable.continuous_comp.comp (h1.prodMk continuous_const)
  have hsub : U.conjStarAlgEquiv '' (finiteRankSubmodule B E : Set _) ⊆
      (finiteRankSubmodule B F : Set _) := by
    rintro _ ⟨L, hL, rfl⟩; exact hfin L hL
  exact (mem_compact_iff (B := B) (E := F)).mpr <|
    (closure_minimal (hsub.trans subset_closure) isClosed_closure)
      (image_closure_subset_closure_image hcont ⟨K, (mem_compact_iff (B := B) (E := E)).mp hK, rfl⟩)

/-- Left/right conjugation of a compact operator by adjointable operators between different
modules stays compact: `S ∘ K ∘ T ∈ 𝒦_B(F)` for `K ∈ 𝒦_B(E)`. -/
lemma comp_compact_comp_mem [CompleteSpace E] [CompleteSpace F]
    (S : Adjointable B E F) {K : Adjointable B E E} (hK : K ∈ compactClosedStarIdeal B E)
    (T : Adjointable B F E) :
    (S.comp K).comp T ∈ compactClosedStarIdeal B F := by
  have hfin : ∀ L ∈ finiteRankSubmodule B E, (S.comp L).comp T ∈ finiteRankSubmodule B F := by
    intro L hL
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hL
    · rintro _ ⟨x, y, rfl⟩
      rw [comp_rankOne, rankOne_comp]
      exact rankOne_mem_finiteRank (S x) (T.adj y)
    · have h0 : (S.comp 0).comp T = 0 := Adjointable.ext fun _ => by simp [Adjointable.comp_apply]
      rw [h0]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      have : (S.comp (a + b)).comp T = (S.comp a).comp T + (S.comp b).comp T :=
        Adjointable.ext fun z => by simp [Adjointable.comp_apply]
      rw [this]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      have : (S.comp (c • a)).comp T = c • (S.comp a).comp T :=
        Adjointable.ext fun z => by simp [Adjointable.comp_apply]
      rw [this]; exact Submodule.smul_mem _ c ha
  have hcont : Continuous fun L : Adjointable B E E => (S.comp L).comp T :=
    Adjointable.continuous_comp.comp
      ((Adjointable.continuous_comp.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  have hsub : (fun L => (S.comp L).comp T) '' (finiteRankSubmodule B E : Set _) ⊆
      (finiteRankSubmodule B F : Set _) := by
    rintro _ ⟨L, hL, rfl⟩; exact hfin L hL
  exact (mem_compact_iff (B := B) (E := F)).mpr <|
    (closure_minimal (hsub.trans subset_closure) isClosed_closure)
      (image_closure_subset_closure_image hcont ⟨K, (mem_compact_iff (B := B) (E := E)).mp hK, rfl⟩)

end Compact

/-! ### Compact operators on `StdFinite n B` and `StdHilbert B` -/

section StandardCompact

variable (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Standard basis element `e_i ⬝ b` in `StdFinite n B`. -/
def stdFinBasis (n : ℕ) (i : Fin n) (b : B) : StdFinite n B :=
  (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).symm (Pi.single i (MulOpposite.op b))

lemma stdFinBasis_apply (n : ℕ) (i : Fin n) (b : B) (k : Fin n) :
    stdFinBasis B n i b k = if k = i then MulOpposite.op b else 0 := by
  simp [stdFinBasis, Pi.single_apply]

lemma innerR_stdFinBasis_left (n : ℕ) (j : Fin n) (a : B) (v : StdFinite n B) :
    innerR B (stdFinBasis B n j a) v = star a * (v j).unop := by
  simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def, Finset.unop_sum,
    MulOpposite.unop_mul, MulOpposite.unop_star]
  rw [Finset.sum_eq_single j]
  · simp [stdFinBasis_apply]
  · intro k _ hk; simp [stdFinBasis_apply, hk]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma rankOne_stdFinBasis (n : ℕ) (i j : Fin n) (a b : B) :
    rankOne (B := B) (stdFinBasis B n i a) (stdFinBasis B n j b) =
      cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix (Matrix.single i j (a * star b))) := by
  apply Adjointable.ext; intro v; ext k
  apply MulOpposite.unop_injective
  simp only [rankOne_apply, innerR_stdFinBasis_left]
  change MulOpposite.unop (MulOpposite.op (star b * MulOpposite.unop
      ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) v j)) •
      (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) (stdFinBasis B n i a) k) =
    ∑ l : Fin n, (Matrix.single i j (a * star b) k l) *
      MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) v l)
  rw [Finset.sum_eq_single j]
  · have hsf : (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) (stdFinBasis B n i a) k =
        if k = i then MulOpposite.op a else 0 := stdFinBasis_apply B n i a k
    change MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) (stdFinBasis B n i a) k) *
        (star b * MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) v j)) =
      (Matrix.single i j (a * star b) k j) *
        MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) v j)
    rw [hsf, Matrix.single_apply]
    by_cases h : k = i
    · subst h; simp [mul_assoc]
    · simp [h, Ne.symm h]
  · intro l _ hl; simp [Ne.symm hl]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Every matrix operator in `M_n(B)` is compact on `StdFinite n B` (even for non-unital `B`). -/
lemma cstarMatrixToAdjointable_mem_compact (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) B) :
    cstarMatrixToAdjointable B n M ∈ compactClosedStarIdeal B (StdFinite n B) := by
  have hsingle : ∀ (i j : Fin n) (b : B),
      cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix (Matrix.single i j b)) ∈
        compactClosedStarIdeal B (StdFinite n B) := by
    intro i j b
    -- Use the increasing approximate unit of B: b = lim b * e_λ = lim b * star e_λ.
    let l := CStarAlgebra.approximateUnit B
    have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit B
    have htend : Filter.Tendsto (fun e : B =>
        rankOne (B := B) (stdFinBasis B n i b) (stdFinBasis B n j e))
        l (nhds (cstarMatrixToAdjointable B n (CStarMatrix.ofMatrix (Matrix.single i j b)))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hclose := Metric.tendsto_nhds.mp (hl.tendsto_mul_left b) ε hε
      filter_upwards [hl.eventually_isSelfAdjoint, hclose] with e hesa hcl
      rw [dist_eq_norm, rankOne_stdFinBasis, hesa.star_eq, ← map_sub]
      have hnorm : ‖cstarMatrixToAdjointable B n
          (CStarMatrix.ofMatrix (Matrix.single i j (b * e)) -
           CStarMatrix.ofMatrix (Matrix.single i j b))‖ ≤ ‖b * e - b‖ := by
        rw [show CStarMatrix.ofMatrix (Matrix.single i j (b * e)) -
            CStarMatrix.ofMatrix (Matrix.single i j b) =
            CStarMatrix.ofMatrix (Matrix.single i j (b * e - b)) by
          ext r c; simp [Matrix.single_apply]; split_ifs <;> simp]
        refine (Adjointable.norm_le_iff (norm_nonneg _)).mpr fun v => ?_
        have hsq : ‖cstarMatrixToAdjointable B n
            (CStarMatrix.ofMatrix (Matrix.single i j (b * e - b))) v‖ ^ 2 ≤
            (‖b * e - b‖ * ‖v‖) ^ 2 := by
          rw [norm_sq_eq_norm_innerR_self (B := B)]
          have hin : innerR B
              (cstarMatrixToAdjointable B n
                (CStarMatrix.ofMatrix (Matrix.single i j (b * e - b))) v)
              (cstarMatrixToAdjointable B n
                (CStarMatrix.ofMatrix (Matrix.single i j (b * e - b))) v) =
              star (v j).unop * (star (b * e - b) * (b * e - b)) * (v j).unop := by
            simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def, Finset.unop_sum,
              MulOpposite.unop_mul, MulOpposite.unop_star]
            rw [Finset.sum_eq_single i]
            · change star (∑ l : Fin n, Matrix.single i j (b * e - b) i l * (v l).unop) *
                  (∑ l : Fin n, Matrix.single i j (b * e - b) i l * (v l).unop) = _
              rw [Finset.sum_eq_single j]
              · simp [star_mul, mul_assoc]
              · intro l _ hl; simp [Ne.symm hl]
              · intro h; exact absurd (Finset.mem_univ j) h
            · intro k _ hk
              change star (∑ l : Fin n, Matrix.single i j (b * e - b) k l * (v l).unop) *
                  (∑ l : Fin n, Matrix.single i j (b * e - b) k l * (v l).unop) = 0
              simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hin]
          calc ‖star (v j).unop * (star (b * e - b) * (b * e - b)) * (v j).unop‖
              ≤ ‖star (v j).unop * (star (b * e - b) * (b * e - b))‖ * ‖(v j).unop‖ := norm_mul_le _ _
            _ ≤ (‖star (v j).unop‖ * ‖star (b * e - b) * (b * e - b)‖) * ‖(v j).unop‖ := by
                gcongr; exact norm_mul_le _ _
            _ = ‖b * e - b‖ ^ 2 * ‖(v j).unop‖ ^ 2 := by
                rw [norm_star, CStarRing.norm_star_mul_self]; ring
            _ ≤ ‖b * e - b‖ ^ 2 * ‖v‖ ^ 2 := by
                gcongr
                have hle : star (v j).unop * (v j).unop ≤ innerR B v v := by
                  simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
                    Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star]
                  exact Finset.single_le_sum (fun k _ => star_mul_self_nonneg ((v k).unop)) (Finset.mem_univ j)
                have hns : ‖(v j).unop‖ ^ 2 = ‖star (v j).unop * (v j).unop‖ := by
                  rw [CStarRing.norm_star_mul_self, sq]
                have hsq_le : ‖(v j).unop‖ ^ 2 ≤ ‖v‖ ^ 2 := by
                  rw [hns, norm_sq_eq_norm_innerR_self (B := B) v]
                  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg _)
                nlinarith [norm_nonneg (v j).unop, norm_nonneg v]
            _ = (‖b * e - b‖ * ‖v‖) ^ 2 := by ring
        nlinarith [norm_nonneg (cstarMatrixToAdjointable B n
          (CStarMatrix.ofMatrix (Matrix.single i j (b * e - b))) v),
          mul_nonneg (norm_nonneg (b * e - b)) (norm_nonneg v)]
      have hcl' : ‖b * e - b‖ < ε := by simpa [dist_eq_norm] using hcl
      exact hnorm.trans_lt hcl'
    exact (compactClosedStarIdeal B (StdFinite n B)).isClosed.mem_of_tendsto htend
      (Filter.Eventually.of_forall fun e => rankOne_mem_compact _ _)
  have hdecomp : M = ∑ i : Fin n, ∑ j : Fin n, CStarMatrix.ofMatrix (Matrix.single i j (M i j)) := by
    have hmat : (CStarMatrix.ofMatrix.symm M) =
        ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (M i j) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    calc M = CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm M) := (CStarMatrix.ofMatrix.apply_symm_apply M).symm
      _ = CStarMatrix.ofMatrix (∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (M i j)) := by rw [hmat]
      _ = ∑ i : Fin n, ∑ j : Fin n, CStarMatrix.ofMatrix (Matrix.single i j (M i j)) := by
          have hof : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) B),
              CStarMatrix.ofMatrix (∑ x ∈ s, f x) = ∑ x ∈ s, CStarMatrix.ofMatrix (f x) := by
            intro ι s f; classical
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
          rw [hof]; refine Finset.sum_congr rfl fun i _ => hof _ _
  rw [hdecomp, map_sum]
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Adjointable B (StdFinite n B) (StdFinite n B)),
      (∀ i ∈ s, f i ∈ compactClosedStarIdeal B (StdFinite n B)) →
      (∑ i ∈ s, f i) ∈ compactClosedStarIdeal B (StdFinite n B) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => exact (compactClosedStarIdeal B (StdFinite n B)).zero_mem
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (compactClosedStarIdeal B (StdFinite n B)).add_mem
        (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  refine hsum Finset.univ (fun i : Fin n => cstarMatrixToAdjointable B n (∑ j : Fin n, CStarMatrix.ofMatrix (Matrix.single i j (M i j)))) fun i _ => ?_
  rw [map_sum]
  exact hsum Finset.univ _ fun j _ => hsingle i j (M i j)

/-- Isometric `⋆`-homomorphism `M_n(B) →⋆ₙₐ[ℂ] 𝒦_B(Bⁿ)`. -/
noncomputable def cstarMatrixToCompact (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) B →⋆ₙₐ[ℂ] CompactOps B (StdFinite n B) where
  toFun M := ⟨cstarMatrixToAdjointable B n M, cstarMatrixToAdjointable_mem_compact B n M⟩
  map_smul' c M := Subtype.ext (map_smul _ c M)
  map_zero' := Subtype.ext (map_zero _)
  map_add' M N := Subtype.ext (map_add _ M N)
  map_mul' M N := Subtype.ext (map_mul _ M N)
  map_star' M := Subtype.ext (map_star _ M)

lemma cstarMatrixToCompact_injective (n : ℕ) :
    Function.Injective (cstarMatrixToCompact B n) := fun _M _N h =>
  cstarMatrixToAdjointable_injective n (congrArg Subtype.val h)

/-- Every rank-one operator on `StdFinite n B` lies in the range of `cstarMatrixToAdjointable`. -/
lemma rankOne_stdFinite_mem_range (n : ℕ) (x y : StdFinite n B) :
    rankOne (B := B) x y ∈ Set.range (cstarMatrixToAdjointable B n) := by
  refine ⟨CStarMatrix.ofMatrix (fun i j => (x i).unop * star (y j).unop), ?_⟩
  apply Adjointable.ext; intro v; ext i
  apply MulOpposite.unop_injective
  simp only [rankOne_apply, innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
    Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star]
  change ∑ j : Fin n, (MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) x i) *
      star (MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) y j))) *
      MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) v j) =
    MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) x i) *
      ∑ j : Fin n, star (MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) y j)) *
        MulOpposite.unop ((WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)) v j)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- `CStarMatrix (Fin n) (Fin n) B ≃⋆ₐ[ℂ] 𝒦_B(Bⁿ)` (Lance Ch. 1). -/
noncomputable def matCompactEquiv (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) B ≃⋆ₐ[ℂ] CompactOps B (StdFinite n B) := by
  have hsurj : Function.Surjective (cstarMatrixToCompact B n) := by
    intro K
    have hisom : Isometry (cstarMatrixToCompact B n) :=
      NonUnitalStarAlgHom.isometry (cstarMatrixToCompact B n) (cstarMatrixToCompact_injective B n)
    have hclosed : IsClosed (Set.range (cstarMatrixToAdjointable B n)) := by
      have : Set.range (cstarMatrixToAdjointable B n) =
          Subtype.val '' Set.range (cstarMatrixToCompact B n) := by
        ext T; constructor
        · rintro ⟨M, rfl⟩; exact ⟨cstarMatrixToCompact B n M, ⟨M, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨M, rfl⟩, rfl⟩; exact ⟨M, rfl⟩
      rw [this]
      exact (compactClosedStarIdeal B (StdFinite n B)).isClosed.isClosedMap_subtype_val _
        hisom.isClosedEmbedding.isClosed_range
    have hsub : (finiteRankSubmodule B (StdFinite n B) : Set _) ⊆
        Set.range (cstarMatrixToAdjointable B n) := by
      intro L hL
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hL
      · rintro _ ⟨x, y, rfl⟩; exact rankOne_stdFinite_mem_range B n x y
      · exact ⟨0, map_zero _⟩
      · rintro _ _ _ _ ⟨M₁, rfl⟩ ⟨M₂, rfl⟩; exact ⟨M₁ + M₂, map_add _ M₁ M₂⟩
      · rintro c _ _ ⟨M, rfl⟩; exact ⟨c • M, map_smul _ c M⟩
    obtain ⟨M, hM⟩ := closure_minimal hsub hclosed ((mem_compact_iff (B := B) (E := StdFinite n B)).mp K.2)
    exact ⟨M, Subtype.ext hM⟩
  let f := cstarMatrixToCompact B n
  exact { Equiv.ofBijective f ⟨cstarMatrixToCompact_injective B n, hsurj⟩ with
    map_mul' := map_mul f
    map_add' := map_add f
    map_smul' := map_smul f
    map_star' := map_star f }

/-- Isometric `⋆`-embedding `M_n(B) →⋆ₙₐ[ℂ] 𝒦_B(ℋ_B)` via the first `n` coordinates. -/
noncomputable def stdMatEmbed (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) B →⋆ₙₐ[ℂ] CompactOps B (StdHilbert B) where
  toFun M :=
    ⟨((StdHilbert.stdProjRangeEmbed B n).comp (cstarMatrixToAdjointable B n M)).comp
        (StdHilbert.stdProjRangeEmbed B n).adj,
     comp_compact_comp_mem (StdHilbert.stdProjRangeEmbed B n)
       (cstarMatrixToAdjointable_mem_compact B n M) (StdHilbert.stdProjRangeEmbed B n).adj⟩
  map_smul' c M := Subtype.ext <| Adjointable.ext fun x => by
    change StdHilbert.stdProjRangeEmbed B n (cstarMatrixToAdjointable B n (c • M) ((StdHilbert.stdProjRangeEmbed B n).adj x)) =
      c • StdHilbert.stdProjRangeEmbed B n (cstarMatrixToAdjointable B n M ((StdHilbert.stdProjRangeEmbed B n).adj x))
    rw [map_smul, Adjointable.smul_apply, (StdHilbert.stdProjRangeEmbed B n).map_smul]
  map_zero' := Subtype.ext <| Adjointable.ext fun x => by
    change StdHilbert.stdProjRangeEmbed B n (cstarMatrixToAdjointable B n 0 ((StdHilbert.stdProjRangeEmbed B n).adj x)) = 0
    rw [map_zero, Adjointable.zero_apply, (StdHilbert.stdProjRangeEmbed B n).map_zero]
  map_add' M N := Subtype.ext <| Adjointable.ext fun x => by
    change StdHilbert.stdProjRangeEmbed B n (cstarMatrixToAdjointable B n (M + N) ((StdHilbert.stdProjRangeEmbed B n).adj x)) =
      StdHilbert.stdProjRangeEmbed B n (cstarMatrixToAdjointable B n M ((StdHilbert.stdProjRangeEmbed B n).adj x)) +
      StdHilbert.stdProjRangeEmbed B n (cstarMatrixToAdjointable B n N ((StdHilbert.stdProjRangeEmbed B n).adj x))
    rw [map_add, Adjointable.add_apply, (StdHilbert.stdProjRangeEmbed B n).map_add]
  map_mul' M N := Subtype.ext <| Adjointable.ext fun x => by
    have hid : ∀ w : StdFinite n B,
        (StdHilbert.stdProjRangeEmbed B n).adj (StdHilbert.stdProjRangeEmbed B n w) = w :=
      fun w => congrArg (fun T => T w) (StdHilbert.stdProjRangeEmbed_adj_comp_self (B := B) n)
    show StdHilbert.stdProjRangeEmbed B n
        (cstarMatrixToAdjointable B n (M * N) ((StdHilbert.stdProjRangeEmbed B n).adj x)) =
      StdHilbert.stdProjRangeEmbed B n
        (cstarMatrixToAdjointable B n M
          ((StdHilbert.stdProjRangeEmbed B n).adj
            (StdHilbert.stdProjRangeEmbed B n
              (cstarMatrixToAdjointable B n N ((StdHilbert.stdProjRangeEmbed B n).adj x)))))
    rw [hid, map_mul]; rfl
  map_star' M := Subtype.ext <| Adjointable.ext fun x => by
    show ((StdHilbert.stdProjRangeEmbed B n).comp (cstarMatrixToAdjointable B n (star M))).comp
        (StdHilbert.stdProjRangeEmbed B n).adj x =
      (((StdHilbert.stdProjRangeEmbed B n).comp (cstarMatrixToAdjointable B n M)).comp
        (StdHilbert.stdProjRangeEmbed B n).adj).adj x
    rw [map_star, Adjointable.adj_comp, Adjointable.adj_comp, Adjointable.adj_adj]
    rfl

lemma stdMatEmbed_injective (n : ℕ) : Function.Injective (stdMatEmbed B n) := by
  intro M N h
  apply cstarMatrixToAdjointable_injective n
  apply Adjointable.ext; intro v
  have hid : ∀ w : StdFinite n B,
      (StdHilbert.stdProjRangeEmbed B n).adj (StdHilbert.stdProjRangeEmbed B n w) = w :=
    fun w => congrArg (fun T => T w) (StdHilbert.stdProjRangeEmbed_adj_comp_self (B := B) n)
  have hv := congrArg (fun K : CompactOps B (StdHilbert B) =>
    (StdHilbert.stdProjRangeEmbed B n).adj (K.1 (StdHilbert.stdProjRangeEmbed B n v))) h
  change (StdHilbert.stdProjRangeEmbed B n).adj
      (StdHilbert.stdProjRangeEmbed B n
        (cstarMatrixToAdjointable B n M
          ((StdHilbert.stdProjRangeEmbed B n).adj (StdHilbert.stdProjRangeEmbed B n v)))) =
    (StdHilbert.stdProjRangeEmbed B n).adj
      (StdHilbert.stdProjRangeEmbed B n
        (cstarMatrixToAdjointable B n N
          ((StdHilbert.stdProjRangeEmbed B n).adj (StdHilbert.stdProjRangeEmbed B n v)))) at hv
  simpa only [hid] using hv

/-- Strong operator convergence of `StdHilbert.stdProj B n * K → K` in norm for every compact `K ∈ 𝒦_B(ℋ_B)`. -/
theorem tendsto_stdProj_mul_compact (K : CompactOps B (StdHilbert B)) :
    Filter.Tendsto (fun n => StdHilbert.stdProj B n * K.1) Filter.atTop (nhds K.1) := by
  have hrank : ∀ x y : StdHilbert B,
      Filter.Tendsto (fun n => StdHilbert.stdProj B n * rankOne (B := B) x y)
        Filter.atTop (nhds (rankOne (B := B) x y)) := by
    intro x y
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht := Metric.tendsto_atTop.mp (StdHilbert.tendsto_stdProj_apply x)
      (ε / (‖y‖ + 1)) (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := ht
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiff : StdHilbert.stdProj B n * rankOne (B := B) x y - rankOne (B := B) x y =
        rankOne (B := B) (StdHilbert.stdProj B n x - x) y := by
      change (StdHilbert.stdProj B n).comp (rankOne x y) - rankOne x y = _
      rw [comp_rankOne]
      exact Adjointable.ext fun z => (rsmul_sub_left _ _ _).symm
    rw [hdiff]
    calc ‖rankOne (B := B) (StdHilbert.stdProj B n x - x) y‖
        ≤ ‖StdHilbert.stdProj B n x - x‖ * ‖y‖ := norm_rankOne_le _ _
      _ ≤ (ε / (‖y‖ + 1)) * ‖y‖ := by
          gcongr; exact (by simpa [dist_eq_norm] using (hN n hn).le)
      _ < (ε / (‖y‖ + 1)) * (‖y‖ + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hfin : ∀ L ∈ finiteRankSubmodule B (StdHilbert B),
      Filter.Tendsto (fun n => StdHilbert.stdProj B n * L) Filter.atTop (nhds L) := by
    intro L hL
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hL
    · rintro _ ⟨x, y, rfl⟩; exact hrank x y
    · simp
    · intro a b _ _ ha hb; simpa [mul_add] using ha.add hb
    · intro c a _ ha; simpa [mul_smul_comm] using ha.const_smul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hLmem, hLdist⟩ := Metric.mem_closure_iff.mp ((mem_compact_iff (B := B) (E := StdHilbert B)).mp K.2) (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hfin L hLmem) (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hKL : ‖K.1 - L‖ < ε / 3 := by simpa [dist_eq_norm] using hLdist
  have hLn : ‖StdHilbert.stdProj B n * L - L‖ < ε / 3 := by simpa [dist_eq_norm] using hN n hn
  calc ‖StdHilbert.stdProj B n * K.1 - K.1‖
      = ‖StdHilbert.stdProj B n * (K.1 - L) + (StdHilbert.stdProj B n * L - L) + (L - K.1)‖ := by
          congr 1; simp [mul_sub]
    _ ≤ ‖StdHilbert.stdProj B n * (K.1 - L)‖ + ‖StdHilbert.stdProj B n * L - L‖ + ‖L - K.1‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ ‖StdHilbert.stdProj B n‖ * ‖K.1 - L‖ + ‖StdHilbert.stdProj B n * L - L‖ + ‖K.1 - L‖ := by
          rw [norm_sub_rev L K.1]; gcongr; exact norm_mul_le _ _
    _ ≤ 1 * ‖K.1 - L‖ + ‖StdHilbert.stdProj B n * L - L‖ + ‖K.1 - L‖ := by
          gcongr; exact StdHilbert.norm_stdProj_le_one n
    _ < 1 * (ε / 3) + (ε / 3) + (ε / 3) := by linarith
    _ = ε := by ring

theorem tendsto_compact_mul_stdProj (K : CompactOps B (StdHilbert B)) :
    Filter.Tendsto (fun n => K.1 * StdHilbert.stdProj B n) Filter.atTop (nhds K.1) := by
  have h := continuous_star.continuousAt.tendsto.comp (tendsto_stdProj_mul_compact B (star K))
  have hstar : star (star K).1 = K.1 := star_star K.1
  refine (h.congr fun n => ?_).trans_eq (congrArg nhds hstar)
  change star (StdHilbert.stdProj B n * star K.1) = K.1 * StdHilbert.stdProj B n
  rw [star_mul, star_star, (StdHilbert.stdProj_isStarProjection (B := B) n).isSelfAdjoint.star_eq]

/-- `StdHilbert.stdProj B n * K * StdHilbert.stdProj B n` lies in the range of `stdMatEmbed B n` for every
`K ∈ 𝒦_B(ℋ_B)`. -/
lemma exists_stdMatEmbed_eq_proj_mul_proj (n : ℕ) (K : CompactOps B (StdHilbert B)) :
    ∃ M : CStarMatrix (Fin n) (Fin n) B,
      (stdMatEmbed B n M).1 = StdHilbert.stdProj B n * K.1 * StdHilbert.stdProj B n := by
  let S : Adjointable B (StdHilbert B) (StdFinite n B) := (StdHilbert.stdProjRangeEmbed B n).adj
  have hmem : (S.comp K.1).comp S.adj ∈ compactClosedStarIdeal B (StdFinite n B) :=
    comp_compact_comp_mem S K.2 S.adj
  obtain ⟨M, hM⟩ := (matCompactEquiv B n).surjective ⟨(S.comp K.1).comp S.adj, hmem⟩
  refine ⟨M, ?_⟩
  have hM' : cstarMatrixToAdjointable B n M = (S.comp K.1).comp S.adj := congrArg Subtype.val hM
  change ((StdHilbert.stdProjRangeEmbed B n).comp (cstarMatrixToAdjointable B n M)).comp S = StdHilbert.stdProj B n * K.1 * StdHilbert.stdProj B n
  rw [hM']
  have hproj : (StdHilbert.stdProjRangeEmbed B n).comp S = StdHilbert.stdProj B n :=
    StdHilbert.stdProjRangeEmbed_self_comp_adj n
  apply Adjointable.ext; intro x
  have h1 := congrArg (fun T : Adjointable B (StdHilbert B) (StdHilbert B) => T (K.1 (StdHilbert.stdProj B n x))) hproj
  have h2 := congrArg (fun T : Adjointable B (StdHilbert B) (StdHilbert B) => T x) hproj
  simp only [Adjointable.comp_apply, Adjointable.mul_apply, S, Adjointable.adj_adj] at h1 h2 ⊢
  rw [h2, h1]

/-- Finite-rank matrix algebras `⋃_n M_n(B)` are norm-dense in `𝒦_B(ℋ_B)`. -/
theorem dense_stdMatEmbed (K : CompactOps B (StdHilbert B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) B), ‖K.1 - (stdMatEmbed B n M).1‖ < ε := by
  have ht1 := Metric.tendsto_atTop.mp (tendsto_stdProj_mul_compact B K) (ε / 2) (half_pos hε)
  have ht2 := Metric.tendsto_atTop.mp (tendsto_compact_mul_stdProj B K) (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := ht1
  obtain ⟨N₂, hN₂⟩ := ht2
  let n := max N₁ N₂
  obtain ⟨M, hM⟩ := exists_stdMatEmbed_eq_proj_mul_proj B n K
  refine ⟨n, M, ?_⟩
  rw [hM]
  have h1 : ‖StdHilbert.stdProj B n * K.1 - K.1‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_max_left _ _)
  have h2 : ‖K.1 * StdHilbert.stdProj B n - K.1‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_max_right _ _)
  calc ‖K.1 - StdHilbert.stdProj B n * K.1 * StdHilbert.stdProj B n‖
      = ‖(K.1 - StdHilbert.stdProj B n * K.1) + StdHilbert.stdProj B n * (K.1 - K.1 * StdHilbert.stdProj B n)‖ := by
          congr 1; simp [mul_sub, mul_assoc]
    _ ≤ ‖K.1 - StdHilbert.stdProj B n * K.1‖ + ‖StdHilbert.stdProj B n * (K.1 - K.1 * StdHilbert.stdProj B n)‖ :=
          norm_add_le _ _
    _ ≤ ‖StdHilbert.stdProj B n * K.1 - K.1‖ + ‖StdHilbert.stdProj B n‖ * ‖K.1 * StdHilbert.stdProj B n - K.1‖ := by
          have h1' : ‖K.1 - StdHilbert.stdProj B n * K.1‖ = ‖StdHilbert.stdProj B n * K.1 - K.1‖ :=
            norm_sub_rev _ _
          have h2' : ‖StdHilbert.stdProj B n * (K.1 - K.1 * StdHilbert.stdProj B n)‖ ≤
              ‖StdHilbert.stdProj B n‖ * ‖K.1 * StdHilbert.stdProj B n - K.1‖ :=
            (norm_mul_le _ _).trans_eq (by rw [norm_sub_rev K.1 _])
          linarith
    _ ≤ ‖StdHilbert.stdProj B n * K.1 - K.1‖ + 1 * ‖K.1 * StdHilbert.stdProj B n - K.1‖ := by
          gcongr; exact StdHilbert.norm_stdProj_le_one n
    _ < ε / 2 + 1 * (ε / 2) := by linarith
    _ = ε := by ring

/-- Rank-one embedding `b ↦ Θ_{e_0 ⬝ b, e_0}` (extended to non-unital `B` via `stdMatEmbed B 1`). -/
noncomputable def stdCornerCompact : B →⋆ₙₐ[ℂ] CompactOps B (StdHilbert B) :=
  (stdMatEmbed B 1).comp
    { toFun := fun b => CStarMatrix.ofMatrix (fun _ _ => b)
      map_smul' := fun c b => by ext i j; rfl
      map_zero' := by ext i j; rfl
      map_add' := fun a b => by ext i j; rfl
      map_mul' := fun a b => by
        show CStarMatrix.ofMatrix (fun _ _ : Fin 1 => a * b) =
          (CStarMatrix.ofMatrix (fun _ _ : Fin 1 => a) : CStarMatrix (Fin 1) (Fin 1) B) *
            (CStarMatrix.ofMatrix (fun _ _ : Fin 1 => b) : CStarMatrix (Fin 1) (Fin 1) B)
        have : (fun _ _ : Fin 1 => a * b) =
            (Matrix.of fun _ _ : Fin 1 => a) * (Matrix.of fun _ _ : Fin 1 => b) := by
          ext i j; simp [Matrix.mul_apply]
        rw [this]
        rfl
      map_star' := fun b => by ext i j; rfl }

lemma stdCornerCompact_injective : Function.Injective (stdCornerCompact B) := fun a b h => by
  have h1 := stdMatEmbed_injective B 1 h
  have := congrArg (fun M : CStarMatrix (Fin 1) (Fin 1) B => M 0 0) h1
  exact this

end StandardCompact

end TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory
