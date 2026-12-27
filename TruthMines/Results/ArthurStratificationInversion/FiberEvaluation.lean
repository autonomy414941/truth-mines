-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.MomentBasis
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

/-! Evaluating a finite monogenic ideal fiber with a prescribed additive moment. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial

/-- The additive homomorphism from a residue ring specified by a torsion moment. -/
def cyclicMoment {B : Type*} [AddCommGroup B] (o : ℕ) (m : B) (hm : o • m = 0) :
    ZMod o →+ B :=
  ZMod.lift o ⟨
    { toFun := fun z => z • m
      map_zero' := by simp
      map_add' z w := by simp [add_zsmul] }, by simpa using hm⟩

@[simp] theorem cyclicMoment_intCast {B : Type*} [AddCommGroup B] (o : ℕ)
    (m : B) (hm : o • m = 0) (z : ℤ) :
    cyclicMoment o m hm (z : ZMod o) = z • m := by
  simp [cyclicMoment]

@[simp] theorem cyclicMoment_one {B : Type*} [AddCommGroup B] (o : ℕ)
    (m : B) (hm : o • m = 0) :
    cyclicMoment o m hm 1 = m := by
  simpa using cyclicMoment_intCast o m hm 1

/-- Recover the root-power basis as digit combinations with standard integer representatives. -/
theorem monicRoot_digitCombination_surjective (o : ℕ) [NeZero o]
    (P : (ZMod o)[X]) (hP : P.Monic) :
    Function.Surjective (digitCombination (fun i : Fin P.natDegree => AdjoinRoot.root P ^ i.1) o) := by
  intro y
  let b := AdjoinRoot.powerBasisAux' hP
  let z : Fin P.natDegree → Fin o := fun i => ⟨(b.repr y i).val, ZMod.val_lt _⟩
  refine ⟨z, ?_⟩
  rw [digitCombination, integerCombination_apply]
  calc
    (∑ i : Fin P.natDegree, ((z i).1 : ℤ) • AdjoinRoot.root P ^ i.1) =
        ∑ i : Fin P.natDegree, b.repr y i • b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show b i = AdjoinRoot.root P ^ i.1 from (AdjoinRoot.powerBasis' hP).basis_eq_pow i,
        zsmul_eq_mul, Algebra.smul_def]
      congr 1
      rw [Int.cast_natCast]
      change ((b.repr y i).val : AdjoinRoot P) = algebraMap (ZMod o) (AdjoinRoot P) (b.repr y i)
      rw [← ZMod.natCast_zmod_val (b.repr y i), map_natCast]
      simp
    _ = y := b.sum_repr y

/-- Extensionality of additive maps on the signed standard columns of the residue grid. -/
theorem signedColumns_hom_ext {B : Type*} [AddCommGroup B] (N M : ℕ) [NeZero M]
    (f g : (Fin (N - 1) → ZMod M) →+ B)
    (h : ∀ i, f (signedColumn N M i) = g (signedColumn N M i)) : f = g := by
  apply AddMonoidHom.ext
  intro β
  let z (i : Fin (N - 1)) := ((-1 : ZMod M) ^ ((i : ℕ) + 1) * β i).val
  have hβ : β = ∑ i, z i • signedColumn N M i := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [Pi.smul_apply, signedColumn, Pi.single_eq_same, nsmul_eq_mul, z,
        ZMod.natCast_zmod_val]
      rcases neg_one_pow_eq_or (ZMod M) ((j : ℕ) + 1) with h | h <;> simp [h]
    · intro i _ hij
      simp [signedColumn, Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  rw [hβ, map_sum, map_sum]
  simp only [map_nsmul, h]

/-- A character that factors through a surjective coefficient map is constant on
each fiber, whose cardinality is the cardinality of the kernel. -/
theorem finiteFiberSum_eq {G A : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup A]
    {M : ℕ} [NeZero M] (f : G →+ A) (ell : A →+ ZMod M)
    (hf : Function.Surjective f) (y : A) :
    (∑ β : G, if f β = y then ZMod.stdAddChar (ell (f β)) else 0) =
      (Nat.card f.ker : ℂ) * ZMod.stdAddChar (ell y) := by
  classical
  have he : Nat.card {β : G // f β = y} = Nat.card f.ker :=
    Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hf y)
  have hcard : (Fintype.card {β : G // f β = y} : ℂ) = (Nat.card f.ker : ℂ) := by
    rw [← Nat.card_eq_fintype_card, he]
  calc
    _ = ∑ β : G, (if f β = y then (1 : ℂ) else 0) * ZMod.stdAddChar (ell y) := by
      apply Finset.sum_congr rfl
      intro β _
      by_cases hβ : f β = y <;> simp [hβ]
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_boole, ← hcard, Fintype.card_subtype]

/-- The injective relabeling of a smaller additive character in a larger residue grid. -/
def inflateResidue (o k : ℕ) : ZMod o →+ ZMod (o * k) :=
  cyclicMoment o (k : ZMod (o * k)) (by rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_self])

@[simp] theorem inflateResidue_intCast (o k : ℕ) (z : ℤ) :
    inflateResidue o k (z : ZMod o) = ((k : ℤ) * z : ℤ) := by
  simp [inflateResidue, zsmul_eq_mul, mul_comm]

theorem inflateResidue_stdChar (o k : ℕ) [NeZero o] [NeZero k] [NeZero (o * k)]
    (z : ZMod o) :
    ZMod.stdAddChar (inflateResidue o k z) = ZMod.stdAddChar z := by
  obtain ⟨w, rfl⟩ := ZMod.intCast_surjective z
  rw [inflateResidue_intCast, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have ho : (o : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne o
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

/-- Root-power digit combinations on the actual integer polynomial quotient. -/
def modMonicEquiv (o : ℕ) (P : (ZMod o)[X]) :
    (ℤ[X] ⧸ modMonicIdeal o P) ≃+* AdjoinRoot P :=
  RingHom.quotientKerEquivOfSurjective (modMonicMap_surjective o P)

theorem modMonicEquiv_root (o : ℕ) (P : (ZMod o)[X]) :
    modMonicEquiv o P (Ideal.Quotient.mk (modMonicIdeal o P) X) = AdjoinRoot.root P := by
  change (RingHom.quotientKerEquivOfSurjective (modMonicMap_surjective o P))
    (Ideal.Quotient.mk (RingHom.ker (modMonicMap o P)) X) = _
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  change AdjoinRoot.mk P (X.map (Int.castRingHom (ZMod o))) = _
  rw [Polynomial.map_X]
  rfl

theorem modMonicEquiv_natCast (o : ℕ) (P : (ZMod o)[X]) (z : ℕ) :
    modMonicEquiv o P (z : ℤ[X] ⧸ modMonicIdeal o P) = z := map_natCast _ _

theorem modMonic_char_annihilation (o : ℕ) [NeZero o] (P : (ZMod o)[X]) :
    (o : ℤ[X] ⧸ modMonicIdeal o P) = 0 := by
  apply (modMonicEquiv o P).injective
  rw [map_zero, map_natCast]
  rw [← map_natCast (AdjoinRoot.of P), ZMod.natCast_self, map_zero]

theorem modMonic_digitCombination_surjective (o : ℕ) [NeZero o]
    (P : (ZMod o)[X]) (hP : P.Monic) (hx : IsUnit (AdjoinRoot.root P)) :
    Function.Surjective (digitCombination
      (fun i : Fin P.natDegree => (Ideal.Quotient.mk (modMonicIdeal o P) X) ^ (i.1 + 1)) o) := by
  intro y
  let E := modMonicEquiv o P
  have hpos : Function.Surjective
      (digitCombination (fun i : Fin P.natDegree => AdjoinRoot.root P ^ (i.1 + 1)) o) := by
    intro w
    obtain ⟨z, hz⟩ := monicRoot_digitCombination_surjective o P hP
      (↑hx.unit⁻¹ * w)
    refine ⟨z, ?_⟩
    rw [← show (AdjoinRoot.root P) * (↑hx.unit⁻¹ * w) = w by
      calc
        _ = (↑hx.unit * ↑hx.unit⁻¹) * w := by rw [mul_assoc, hx.unit_spec]
        _ = w := by simp, ← hz]
    simp only [digitCombination, integerCombination_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    ring
  obtain ⟨z, hz⟩ := hpos (E y)
  refine ⟨z, E.injective ?_⟩
  simpa [E, digitCombination, integerCombination_apply, modMonicEquiv_root] using hz

/-- Every candidate monic relation of degree smaller than N and with a unit root
has a nonempty coefficient fiber. -/
theorem modMonic_quotientCoeffMap_surjective (N M o : ℕ) [NeZero o]
    (P : (ZMod o)[X]) (hP : P.Monic) (hx : IsUnit (AdjoinRoot.root P))
    (hN : P.natDegree < N)
    (hM : (M : ℤ[X] ⧸ modMonicIdeal o P) = 0) :
    Function.Surjective (quotientCoeffMap N M (modMonicIdeal o P) hM) := by
  let J := modMonicIdeal o P
  let f := quotientCoeffMap N M J hM
  let v : Fin P.natDegree → Fin (N - 1) → ZMod M :=
    fun i => powerColumn N M (i.1 + 1) (by omega) (by have := i.isLt; omega)
  have hv (i : Fin P.natDegree) :
      f (v i) = (Ideal.Quotient.mk J X) ^ (i.1 + 1) :=
    quotientCoeffMap_powerColumn N M J hM _ _ _
  apply surjective_of_digitCombination_image f v
  simpa only [hv] using modMonic_digitCombination_surjective o P hP hx

/-- The parameterization by the monic relation is injective among polynomials of equal degree. -/
theorem modMonicIdeal_injective_monic (o : ℕ) {P Q : (ZMod o)[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdeg : P.natDegree = Q.natDegree)
    (h : modMonicIdeal o P = modMonicIdeal o Q) : P = Q := by
  obtain ⟨R, hR⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod o))
    ZMod.intCast_surjective P
  have hRP : R ∈ modMonicIdeal o P := by
    change AdjoinRoot.mk P (R.map (Int.castRingHom (ZMod o))) = 0
    rw [hR, AdjoinRoot.mk_self]
  have hRQ : R ∈ modMonicIdeal o Q := h ▸ hRP
  change AdjoinRoot.mk Q (R.map (Int.castRingHom (ZMod o))) = 0 at hRQ
  rw [hR, AdjoinRoot.mk_eq_zero] at hRQ
  exact eq_of_monic_of_dvd_of_natDegree_le hQ hP hRQ hdeg.le

/-- Sum only over an injective parameterization that contains every nonzero summand. -/
theorem sum_of_classified_support {S T : Type*} [Fintype S] [Fintype T]
    (e : T → S) (he : Function.Injective e) (f : S → ℂ)
    (hs : ∀ s, f s ≠ 0 → ∃ t, e t = s) :
    (∑ s, f s) = ∑ t, f (e t) := by
  classical
  calc
    _ = ∑ s ∈ Finset.univ.image e, f s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hmem
      by_contra hn
      obtain ⟨t, rfl⟩ := hs s hn
      exact hmem (Finset.mem_image_of_mem e (Finset.mem_univ t))
    _ = _ := Finset.sum_image (fun a _ b _ hab => he hab)

/-- The ordinary linear functional on the actual power basis. -/
def rootLinearMoment (o : ℕ) (P : (ZMod o)[X]) (hP : P.Monic)
    (m : Fin P.natDegree → ZMod o) : AdjoinRoot P →ₗ[ZMod o] ZMod o :=
  (AdjoinRoot.powerBasisAux' hP).constr (ZMod o) m

theorem rootLinearMoment_pow (o : ℕ) (P : (ZMod o)[X]) (hP : P.Monic)
    (m : Fin P.natDegree → ZMod o) (i : Fin P.natDegree) :
    rootLinearMoment o P hP m (AdjoinRoot.root P ^ i.1) = m i := by
  have hb : (AdjoinRoot.powerBasisAux' hP) i = AdjoinRoot.root P ^ i.1 :=
    (AdjoinRoot.powerBasis' hP).basis_eq_pow i
  rw [← hb]
  exact (AdjoinRoot.powerBasisAux' hP).constr_basis (ZMod o) m i

theorem rootLinearMoment_mul_scalar (o : ℕ) (P : (ZMod o)[X]) (hP : P.Monic)
    (m : Fin P.natDegree → ZMod o) (s : ZMod o) (x : AdjoinRoot P) :
    rootLinearMoment o P hP m (AdjoinRoot.of P s * x) =
      s * rootLinearMoment o P hP m x := by
  rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Inflation of a residue character along a nonzero modulus factor is injective. -/
theorem inflateResidue_injective (o k : ℕ) [NeZero o] [NeZero k] :
    Function.Injective (inflateResidue o k) := by
  intro x y hxy
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective y
  rw [inflateResidue_intCast, inflateResidue_intCast, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at hxy
  have hd : (o : ℤ) ∣ u - v := by
    apply Int.dvd_of_mul_dvd_mul_left (Int.ofNat_ne_zero.mpr (NeZero.ne k))
    rw [mul_comm (k : ℤ) (o : ℤ), mul_sub]
    exact hxy
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hd

end TruthMines.Results.ArthurStratificationInversion
