module

public import TruthMines.Results.RankedTwoGroupSmith.Statement
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Algebra of finite reductions and cardinalities of actual matrix kernels. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators
open AddMonoidAlgebra Matrix

abbrev Coeff (n : ℕ) := ZMod (2 ^ (n + 1))

variable {G : Type*} [AddCommGroup G]

/-- Coefficient coordinates of the actual finite group algebra. -/
def coeffEquivFun (n : ℕ) [Finite G] :
    RingAt n G ≃ (G → Coeff n) :=
  AddMonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite

instance finiteRingAt (n : ℕ) [Finite G] : Finite (RingAt n G) :=
  Finite.of_equiv _ (coeffEquivFun (G := G) n).symm

@[simp] theorem coeffEquivFun_apply (n : ℕ) [Finite G]
    (r : RingAt n G) (g : G) : coeffEquivFun n r g = r.coeff g := rfl

@[simp] theorem coeffEquivFun_symm_apply (n : ℕ) [Finite G]
    (f : G → Coeff n) (g : G) : ((coeffEquivFun n).symm f).coeff g = f g := by
  rw [← coeffEquivFun_apply, Equiv.apply_symm_apply]

theorem ring_sum_coeff_single (n : ℕ) [Fintype G] (r : RingAt n G) :
    r = ∑ g : G, AddMonoidAlgebra.single g (r.coeff g) := by
  ext g
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]

@[simp] theorem residualAug_single (n : ℕ) (g : G) (c : Coeff n) :
    residualAugmentation n G (AddMonoidAlgebra.single g c) =
      (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero n)) (ZMod 2)) c := by
  simp [residualAugmentation]

@[simp] theorem residualAug_diff (n : ℕ) (g : G) :
    residualAugmentation n G (difference n g) = 0 := by
  simp [difference]

@[simp] theorem difference_zero (n : ℕ) :
    difference n (0 : G) = 0 := by
  simp [difference, AddMonoidAlgebra.one_def]

theorem mapTwo_pow_zero (n : ℕ) : (2 : RingAt n G) ^ (n + 1) = 0 := by
  have h : ((2^(n+1) : ℕ) : RingAt n G) = 0 := by
    rw [AddMonoidAlgebra.natCast_def, ZMod.natCast_self, AddMonoidAlgebra.single_zero]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

section Binary

variable [Module (ZMod 2) G]

theorem add_self_zero (g : G) : g + g = 0 := by
  rw [← two_smul (ZMod 2) g, show (2 : ZMod 2) = 0 by decide, zero_smul]

theorem difference_sq (n : ℕ) (g : G) :
    difference n g ^ 2 = -(2 : RingAt n G) * difference n g := by
  let y : RingAt n G := AddMonoidAlgebra.single g 1
  have hy : y ^ 2 = 1 := by
    rw [pow_two]
    simp [y, AddMonoidAlgebra.single_mul_single, add_self_zero,
      AddMonoidAlgebra.one_def]
  change (y - 1) ^ 2 = -2 * (y - 1)
  linear_combination hy

theorem nilpotent_difference (n : ℕ) (g : G) :
    IsNilpotent (difference n g) := by
  refine ⟨2 * (n + 1), ?_⟩
  rw [pow_mul, difference_sq, mul_pow, neg_pow, mapTwo_pow_zero, mul_zero, zero_mul]

theorem residualAug_zero_nilpotent (n : ℕ) [Fintype G] (r : RingAt n G)
    (hr : residualAugmentation n G r = 0) : IsNilpotent r := by
  let s : Coeff n := ∑ g : G, r.coeff g
  let f : RingAt n G := algebraMap (Coeff n) (RingAt n G) s
  have hs : (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero n)) (ZMod 2)) s = 0 := by
    calc
      _ = residualAugmentation n G (∑ g : G, AddMonoidAlgebra.single g (r.coeff g)) := by
        simp [s, map_sum]
      _ = residualAugmentation n G r := congrArg _ (ring_sum_coeff_single n r).symm
      _ = 0 := hr
  have hs' : 2 ∣ s.val := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hs
    exact hs
  obtain ⟨b, hb⟩ := hs'
  have hsb : s = 2 * (b : Coeff n) := by
    rw [← ZMod.natCast_zmod_val s, hb, Nat.cast_mul, Nat.cast_two]
  have hfnil : IsNilpotent f := by
    change IsNilpotent (algebraMap (Coeff n) (RingAt n G) s)
    rw [hsb, map_mul, map_ofNat]
    exact (Commute.all _ _).isNilpotent_mul_right ⟨n + 1, mapTwo_pow_zero (G := G) n⟩
  have hterm (g : G) :
      AddMonoidAlgebra.single g (r.coeff g) =
        algebraMap (Coeff n) (RingAt n G) (r.coeff g) * difference n g +
          algebraMap (Coeff n) (RingAt n G) (r.coeff g) := by
    simp only [difference, mul_sub, mul_one, sub_add_cancel]
    change _ = AddMonoidAlgebra.single 0 (r.coeff g) * AddMonoidAlgebra.single g 1
    simp [AddMonoidAlgebra.single_mul_single]
  have heq : r = (∑ g : G,
      algebraMap (Coeff n) (RingAt n G) (r.coeff g) * difference n g) + f := by
    calc
      r = ∑ g : G, AddMonoidAlgebra.single g (r.coeff g) :=
        ring_sum_coeff_single n r
      _ = _ := by simp only [hterm, Finset.sum_add_distrib, f, s, map_sum]
  rw [heq]
  refine (Commute.all _ _).isNilpotent_add ?_ hfnil
  exact isNilpotent_sum fun g _ =>
    (Commute.all _ _).isNilpotent_mul_left (nilpotent_difference n g)

theorem unit_of_residualAug_ne_zero (n : ℕ) [Fintype G] (r : RingAt n G)
    (hr : residualAugmentation n G r ≠ 0) : IsUnit r := by
  have h1 : residualAugmentation n G r = 1 := by
    generalize he : residualAugmentation n G r = z at hr ⊢
    have hz0 : z.val ≠ 0 := by
      intro h
      apply hr
      rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero]
    have hz1 : z.val = 1 := by have := ZMod.val_lt z; omega
    rw [← ZMod.natCast_zmod_val z, hz1, Nat.cast_one]
  have hn : IsNilpotent (r - 1) :=
    residualAug_zero_nilpotent n _ (by simp [h1])
  simpa using hn.isUnit_add_one

theorem unit_matrix_of_residual_det (n : ℕ) [Fintype G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (RingAt n G))
    (h : (A.map (residualAugmentation n G)).det ≠ 0) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).mpr
  apply unit_of_residualAug_ne_zero
  simpa [RingHom.map_det] using h

end Binary

section Cardinality

variable {R : Type*} [CommRing R] [Finite R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix kernel cardinality, including a possible zero coefficient ring. -/
def kernelCard (A : Matrix ι ι R) : ℕ :=
  Nat.card {x : ι → R // A *ᵥ x = 0}

theorem card_cokernel_eq_kernel (f : (ι → R) →+ (ι → R)) :
    Nat.card ((ι → R) ⧸ f.range) = Nat.card f.ker := by
  have h := AddSubgroup.card_ker_mul_card_range f
  have h' := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have hp : 0 < Nat.card f.range := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hp (h'.symm.trans h.symm)

theorem cokernelCard_eq_kernelCard {n : ℕ} [Finite G]
    (A : Matrix ι ι (RingAt n G)) : cokernelCard A = kernelCard A := by
  unfold cokernelCard matrixCokernelCard kernelCard
  rw [card_cokernel_eq_kernel]
  rfl

theorem kernelCard_mul_unit_right (A U : Matrix ι ι R) (hU : IsUnit U) :
    kernelCard (A * U) = kernelCard A := by
  obtain ⟨u, rfl⟩ := hU
  apply Nat.card_congr
  let U' : Matrix ι ι R := ↑u⁻¹
  refine
    { toFun := fun x => ⟨(u : Matrix ι ι R) *ᵥ x.val, by
        rw [Matrix.mulVec_mulVec]
        exact x.property⟩
      invFun := fun x => ⟨U' *ᵥ x.val, by
        rw [Matrix.mulVec_mulVec, mul_assoc]
        simp [U', x.property]⟩
      left_inv := fun x => by
        apply Subtype.ext
        change U' *ᵥ ((u : Matrix ι ι R) *ᵥ x.val) = x.val
        rw [Matrix.mulVec_mulVec]
        simp [U']
      right_inv := fun x => by
        apply Subtype.ext
        change (u : Matrix ι ι R) *ᵥ (U' *ᵥ x.val) = x.val
        rw [Matrix.mulVec_mulVec]
        simp [U'] }

theorem kernelCard_unit_mul_left (U A : Matrix ι ι R) (hU : IsUnit U) :
    kernelCard (U * A) = kernelCard A := by
  obtain ⟨u, rfl⟩ := hU
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun x => ?_
  constructor
  · intro h
    have e := congrArg (fun y => (↑u⁻¹ : Matrix ι ι R) *ᵥ y) h
    simpa [Matrix.mulVec_mulVec, ← mul_assoc] using e
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem kernelCard_scaled_mul (c : R) (L A U : Matrix ι ι R)
    (hL : IsUnit L) (hU : IsUnit U) :
    kernelCard (c • (L * A * U)) = kernelCard (c • A) := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, kernelCard_mul_unit_right _ _ hU,
    kernelCard_unit_mul_left _ _ hL]

/-- A block diagonal acts independently on its two actual vector blocks. -/
theorem kernelCard_fromBlocks {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix κ κ R) :
    kernelCard (Matrix.fromBlocks A 0 0 B) = kernelCard A * kernelCard B := by
  unfold kernelCard
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine
    { toFun := fun x =>
        (⟨fun i => x.val (Sum.inl i), ?_⟩, ⟨fun i => x.val (Sum.inr i), ?_⟩)
      invFun := fun x => ⟨Sum.elim x.1.val x.2.val, ?_⟩
      left_inv := fun x => by apply Subtype.ext; funext i; cases i <;> rfl
      right_inv := fun x => by cases x; rfl }
  · funext i
    have e := congrFun x.property (Sum.inl i)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using e
  · funext i
    have e := congrFun x.property (Sum.inr i)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using e
  · funext i
    cases i with
    | inl i =>
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        congrFun x.1.property i
    | inr i =>
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        congrFun x.2.property i

theorem matrixCokernelCard_eq_kernelCard (A : Matrix ι ι R) :
    matrixCokernelCard A = kernelCard A := by
  unfold matrixCokernelCard kernelCard
  rw [card_cokernel_eq_kernel]
  rfl

end Cardinality

section ScalarCardinality

private def scalarMultiplication (n d : ℕ) : Coeff n →+ Coeff n where
  toFun x := (2 : Coeff n) ^ d * x
  map_zero' := mul_zero _
  map_add' := fun x y => mul_add _ x y

private theorem scalarMultiplication_range (n d : ℕ) :
    (scalarMultiplication n d).range =
      AddSubgroup.zmultiples ((2 : Coeff n) ^ d) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(y.val : ℤ), ?_⟩
    simp [scalarMultiplication, zsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  · rintro ⟨z, rfl⟩
    refine ⟨(z : Coeff n), ?_⟩
    simp [scalarMultiplication, zsmul_eq_mul, mul_comm]

theorem scalar_kernel_card (n d : ℕ) :
    Nat.card {x : Coeff n // (2 : Coeff n) ^ d * x = 0} =
      2 ^ min (n + 1) d := by
  have h := AddSubgroup.card_ker_mul_card_range (scalarMultiplication n d)
  rw [scalarMultiplication_range, Nat.card_zmultiples] at h
  have hg : Nat.gcd (2 ^ (n + 1)) (2 ^ d) = 2 ^ min (n + 1) d := by
    rcases le_total (n + 1) d with hd | hd
    · rw [Nat.gcd_eq_left_iff_dvd.mpr (pow_dvd_pow 2 hd), min_eq_left hd]
    · rw [Nat.gcd_eq_right_iff_dvd.mpr (pow_dvd_pow 2 hd), min_eq_right hd]
  have hord : addOrderOf ((2 : Coeff n) ^ d) =
      2 ^ (n + 1) / 2 ^ min (n + 1) d := by
    have hcst : ((2^d : ℕ) : Coeff n) = (2 : Coeff n)^d := by
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [← hcst, ZMod.addOrderOf_coe _ (pow_ne_zero _ (by decide)), hg]
  rw [hord] at h
  have hc : Nat.card (Coeff n) = 2 ^ (n + 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hc] at h
  have hdvd : 2 ^ min (n + 1) d ∣ 2 ^ (n + 1) :=
    pow_dvd_pow 2 (min_le_left _ _)
  have hf : (2 ^ (n + 1) / 2 ^ min (n + 1) d) *
      2 ^ min (n + 1) d = 2 ^ (n + 1) := Nat.div_mul_cancel hdvd
  have hpos : 0 < 2 ^ (n + 1) / 2 ^ min (n + 1) d := by
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hf
    exact (pow_ne_zero (n+1) (by decide : (2:ℕ) ≠ 0)) hf.symm
  change Nat.card (scalarMultiplication n d).ker = _
  apply Nat.eq_of_mul_eq_mul_right hpos
  exact h.trans (by rw [mul_comm]; exact hf.symm)

theorem coeff_powTwo_mul (n d : ℕ) (x : RingAt n G) (g : G) :
    (((2 : RingAt n G) ^ d) * x).coeff g = (2 : Coeff n) ^ d * x.coeff g := by
  have h : (2 : RingAt n G) ^ d =
      AddMonoidAlgebra.single 0 ((2 : Coeff n) ^ d) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (AddMonoidAlgebra.natCast_def (R := Coeff n) (M := G) (2^d))
  rw [h, mul_comm, AddMonoidAlgebra.coeff_mul_single_zero, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem kernelCard_diagonal_powTwo (n : ℕ) [Fintype G] (e : ι → ℕ) :
    kernelCard (Matrix.diagonal fun i => (2 : RingAt n G) ^ e i) =
      2 ^ (Fintype.card G * ∑ i, min (n + 1) (e i)) := by
  let K (i : ι) := {x : Coeff n // (2 : Coeff n) ^ e i * x = 0}
  have hEquiv :
      {x : ι → RingAt n G //
        (Matrix.diagonal fun i => (2 : RingAt n G)^e i) *ᵥ x = 0} ≃
      (∀ i : ι, G → K i) := by
    refine
      { toFun := fun x i g =>
          ⟨(x.val i).coeff g, ?_⟩
        invFun := fun x =>
          ⟨fun i => (coeffEquivFun n).symm fun g => (x i g).val, ?_⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext i
          apply (coeffEquivFun n).injective
          funext g
          simp
        right_inv := fun x => by
          funext i g
          apply Subtype.ext
          change ((coeffEquivFun n).symm _).coeff g = _
          rw [← coeffEquivFun_apply]
          simp }
    · have h := congrArg (fun w : ι → RingAt n G => (w i).coeff g) x.property
      simpa [Matrix.mulVec_diagonal, coeff_powTwo_mul] using h
    · funext i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
      ext g
      rw [coeff_powTwo_mul, ← coeffEquivFun_apply, Equiv.apply_symm_apply,
        AddMonoidAlgebra.coeff_zero]
      exact (x i g).property
  unfold kernelCard
  rw [Nat.card_congr hEquiv, Nat.card_pi]
  have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  calc
    _ = ∏ i : ι, (2 ^ min (n+1) (e i)) ^ Fintype.card G := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Nat.card_fun, hG]
      change (Nat.card {x : Coeff n // (2 : Coeff n)^e i * x = 0}) ^ Fintype.card G = _
      rw [scalar_kernel_card]
    _ = _ := by
      simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.mul_comm _ _

theorem kernelCard_scalar_identity (n : ℕ) [Fintype G] (d : ℕ) :
    kernelCard ((2 : RingAt n G)^d • (1 : Matrix ι ι (RingAt n G))) =
      2 ^ (Fintype.card G * Fintype.card ι * min (n+1) d) := by
  have h : (2 : RingAt n G)^d • (1 : Matrix ι ι (RingAt n G)) =
      Matrix.diagonal (fun _ : ι => (2 : RingAt n G)^d) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [h, kernelCard_diagonal_powTwo]
  simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_assoc]

theorem kernelCard_zero (n : ℕ) [Fintype G] :
    kernelCard (0 : Matrix ι ι (RingAt n G)) =
      2 ^ (Fintype.card G * Fintype.card ι * (n+1)) := by
  have e : (0 : Matrix ι ι (RingAt n G)) =
      (2 : RingAt n G)^(n+1) • (1 : Matrix ι ι (RingAt n G)) := by
    rw [mapTwo_pow_zero, zero_smul]
  rw [e, kernelCard_scalar_identity, min_self]

end ScalarCardinality



end TruthMines.Results.RankedTwoGroupSmith
