module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AffineHochschildFormality
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Tensor-word evaluation on the signed Hochschild complex

The unscaled map descends over an arbitrary commutative base at the
chain-term level. On a field it is a chain map to exterior Kähler forms
with zero differential. Over a characteristic-zero field one may divide
the degree-n map by the actual unit n!. This file does not identify the
result with the intrinsic Tor comparison; see the native comparison in
`ExplicitAffineHKR` for that step.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open scoped TensorProduct BigOperators

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar

universe u

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The term of exterior Kähler forms in the explicit comparison. -/
abbrev differentialWordForms (n : ℕ) := ⋀[A]^n Ω[A⁄k]

/-- The universal derivations followed by the exterior product. -/
def differentialWordMultilinear (n : ℕ) :
    MultilinearMap k (fun _ : Fin n => A) (differentialWordForms A n) :=
  ((exteriorPower.ιMulti A n).toMultilinearMap.restrictScalars k).compLinearMap
    (fun _ => (KaehlerDifferential.D k A).toLinearMap)

/-- Factor the multilinear evaluation through the actual finite tensor. -/
def differentialWordTensor (n : ℕ) : interiorPiAlg A n →ₗ[k] differentialWordForms A n :=
  PiTensorProduct.lift (differentialWordMultilinear A n)

/-- The unscaled A-linear word evaluation on the existing signed chain term. -/
def rawDifferentialWordEvaluation (n : ℕ) :
    (classicalHochschildComplex A).X n ⟶ ModuleCat.of A (differentialWordForms A n) :=
  (classicalPiLevelIso A n).hom ≫ (leftTensorActionIso A (interiorPiAlg A n)).symm.toModuleIso.hom ≫
    ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.id : A →ₗ[A] A).smulRight (differentialWordTensor A n)))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the coefficient and finite tensor applies the universal
derivation precisely to the non-coefficient entries. -/
theorem rawDifferentialWordEvaluation_word (n : ℕ) (a : Fin (n + 1) → A) :
    rawDifferentialWordEvaluation A n (hochschildWord A n a) =
      a 0 • exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D k A (a j.succ)) := by
  let v := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : A →ₗ[A] A).smulRight (differentialWordTensor A n))
  change v ((leftTensorActionIso A (interiorPiAlg A n)).symm
    ((classicalPiLevelIso A n).hom (hochschildWord A n a))) = _
  rw [classicalPiLevelIso_word]
  change v (a 0 ⊗ₜ[k] (show interiorPiAlg A n from PiTensorProduct.tprod k (fun j => a j.succ))) = _
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  change a 0 • (PiTensorProduct.lift (differentialWordMultilinear A n))
      (PiTensorProduct.tprod k (fun j => a j.succ)) = _
  simp [differentialWordMultilinear]

section CharacteristicZero

variable {K : Type u} [Field K] [CharZero K] (B : CommAlgCat.{u} K)

/-- The canonical factorial normalization on the actual coefficient forms,
shared by the signed word map and the exponential of the jet class. -/
def inverseFactorialForms (n : ℕ) :
    ModuleCat.of B (differentialWordForms B n) ⟶ ModuleCat.of B (differentialWordForms B n) :=
  let u : Kˣ := Units.mk0 (n.factorial : K) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  ModuleCat.ofHom (algebraMap K B (u⁻¹ : Kˣ) •
    (LinearMap.id : differentialWordForms B n →ₗ[B] differentialWordForms B n))

/-- The factorial-normalized classical Hochschild-to-forms map on a term. -/
def normalizedDifferentialWordEvaluation (n : ℕ) :
    (classicalHochschildComplex B).X n ⟶ ModuleCat.of B (differentialWordForms B n) :=
  rawDifferentialWordEvaluation B n ≫ inverseFactorialForms B n

/-- Literal tensor words have the classical coefficient and factorial. -/
theorem normalizedDifferentialWordEvaluation_word (n : ℕ) (a : Fin (n + 1) → B) :
    normalizedDifferentialWordEvaluation B n (hochschildWord B n a) =
      algebraMap K B ((Nat.factorial n : K)⁻¹) •
        (a 0 • exteriorPower.ιMulti B n (fun j => KaehlerDifferential.D K B (a j.succ))) := by
  change algebraMap K B ((Nat.factorial n : K)⁻¹) •
    rawDifferentialWordEvaluation B n (hochschildWord B n a) = _
  rw [rawDifferentialWordEvaluation_word]

end CharacteristicZero

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ExplicitHKRDetail

namespace FiniteWords

/-- The two consecutive Leibniz contributions have alternating weights. -/
theorem signed_telescoping {G : Type*} [AddCommGroup G] {n : ℕ} (T : Fin (n + 1) → G) :
    (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
      (Fin.lastCases (motive := fun _ => G) 0 T j +
        Fin.cases (motive := fun _ => G) 0 T j)) = 0 := by
  simp only [smul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun j : Fin (n+2) =>
      (-1 : ℤ) ^ j.val • Fin.lastCases (motive := fun _ => G) 0 T j),
    Fin.sum_univ_succ (fun j : Fin (n+2) =>
      (-1 : ℤ) ^ j.val • Fin.cases (motive := fun _ => G) 0 T j)]
  simp only [Fin.val_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.cases_zero,
    Fin.cases_succ, smul_zero, zero_add, add_zero, Fin.val_succ]
  simp_rw [pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
  exact add_neg_cancel _

variable {M : Type*} (op : M → M → M) {n : ℕ} (c : M) (y : Fin (n + 1) → M)

theorem contractFirst_cons :
    Fin.contractNth (0 : Fin (n + 2)) op (Fin.cons c y) =
      Fin.cons (op c (y 0)) (fun j => y j.succ) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    rfl
  | succ j =>
    rw [Fin.contractNth_apply_of_gt _ _ _ _ (by exact Nat.succ_pos j.val)]
    rfl

theorem contractLater_cons (j : Fin n) :
    Fin.contractNth j.succ.castSucc op (Fin.cons c y) =
      Fin.cons c (Fin.contractNth j.castSucc op y) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by exact Nat.succ_pos j.val)]
    rfl
  | succ l =>
    change Fin.contractNth j.succ.castSucc op (Fin.cons c y) l.succ =
      Fin.contractNth j.castSucc op y l
    rcases lt_trichotomy l.val j.val with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (Nat.succ_lt_succ h),
        Fin.contractNth_apply_of_lt _ _ _ _ h, ← Fin.succ_castSucc]
      rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (congrArg Nat.succ h),
        Fin.contractNth_apply_of_eq _ _ _ _ h, ← Fin.succ_castSucc]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (Nat.succ_lt_succ h),
        Fin.contractNth_apply_of_gt _ _ _ _ h]
      rfl

/-- A different omitted neighbor has the same surviving index away from
that adjacent pair. -/
theorem succAbove_adjacent_ne (j l : Fin n) (h : l ≠ j) :
    j.castSucc.succAbove l = j.succ.succAbove l := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by exact hlt),
      Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.lt_succ_of_lt hlt)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_lt hlt),
      Fin.succAbove_of_le_castSucc _ _ (by exact Nat.succ_le_of_lt hlt)]

end FiniteWords

namespace DifferentialFaces

universe u

open CategoryTheory CategoryTheory.Limits HomologicalComplex FiniteWords
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

def omittedDifferential {n : ℕ} (y : Fin (n + 1) → A) (i : Fin (n + 1)) :
    Fin n → Ω[A⁄k] := fun j => KaehlerDifferential.D k A (y (i.succAbove j))

def omittedTerm {n : ℕ} (c : A) (y : Fin (n + 1) → A) (i : Fin (n + 1)) :
    differentialWordForms A n :=
  (c * y i) • exteriorPower.ιMulti A n (omittedDifferential A y i)

/-- Interior bar faces obey the same Leibniz formula before passing from tensor
powers to exterior powers. In particular alternation plays no role here. -/
theorem omitted_middle_multilinear {n : ℕ} {M : Type u} [AddCommGroup M] [Module A M]
    (m : MultilinearMap A (fun _ : Fin n => Ω[A⁄k]) M)
    (c : A) (y : Fin (n + 1) → A) (j : Fin n) :
    c • m (fun i => KaehlerDifferential.D k A (Fin.contractNth j.castSucc (· * ·) y i)) =
      (c * y j.castSucc) • m (omittedDifferential A y j.castSucc) +
      (c * y j.succ) • m (omittedDifferential A y j.succ) := by
  let D := KaehlerDifferential.D k A
  let w := omittedDifferential A y j.castSucc
  let z := omittedDifferential A y j.succ
  have hw : w j = D (y j.succ) := by
    change D (y (j.castSucc.succAbove j)) = _
    rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _)]
  have hz : z j = D (y j.castSucc) := by
    change D (y (j.succ.succAbove j)) = _
    rw [Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.lt_succ_self j.val)]
  have hq : Function.update w j (z j) = z := by
    funext i
    by_cases hh : i = j
    · subst i
      exact Function.update_self j (z j) w
    · rw [Function.update_of_ne hh]
      exact congrArg (fun l => D (y l)) (succAbove_adjacent_ne j i hh)
  have hl : (fun i => D (Fin.contractNth j.castSucc (· * ·) y i)) =
      Function.update w j (y j.castSucc • w j + y j.succ • z j) := by
    funext i
    by_cases hh : i = j
    · subst i
      rw [Function.update_self, Fin.contractNth_apply_of_eq _ _ _ _ rfl, hw, hz]
      exact D.leibniz _ _
    · rw [Function.update_of_ne hh]
      change D (Fin.contractNth j.castSucc (· * ·) y i) = D (y (j.castSucc.succAbove i))
      exact congrArg (fun l => D l)
        (Fin.contractNth_apply_of_ne j.castSucc (· * ·) y i (by
          exact fun he => hh (Fin.ext he.symm)))
  change c • m (fun i => D (Fin.contractNth j.castSucc (· * ·) y i)) =
    (c * y j.castSucc) • m w + (c * y j.succ) • m z
  rw [hl, m.map_update_add, m.map_update_smul, m.map_update_smul, Function.update_eq_self, hq,
    smul_add, smul_smul, smul_smul]

theorem omitted_middle {n : ℕ} (c : A) (y : Fin (n + 1) → A) (j : Fin n) :
    c • exteriorPower.ιMulti A n
      (fun i => KaehlerDifferential.D k A (Fin.contractNth j.castSucc (· * ·) y i)) =
      omittedTerm A c y j.castSucc + omittedTerm A c y j.succ :=
  omitted_middle_multilinear A (exteriorPower.ιMulti A n).toMultilinearMap c y j

theorem word_boundary_vanishes {n : ℕ} (a : Fin (n + 2) → A) :
    rawDifferentialWordEvaluation A n
      ((classicalHochschildComplex A).d (n + 1) n (hochschildWord A (n + 1) a)) = 0 := by
  let c := a 0
  let y : Fin (n + 1) → A := fun i => a i.succ
  have ha : a = Fin.cons c y := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  let T := omittedTerm A c y
  have hf : ∀ j : Fin (n + 2),
      rawDifferentialWordEvaluation A n (hochschildWord A n (standardFaceWord A n j a)) =
        Fin.lastCases 0 T j + Fin.cases 0 T j := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [standardFaceWord, Fin.lastCases_last, Fin.lastCases_last, zero_add]
      rw [show Fin.last (n + 1) = (Fin.last n).succ from (Fin.succ_last n).symm,
        Fin.cases_succ]
      rw [rawDifferentialWordEvaluation_word]
      change (y (Fin.last n) * c) •
        exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D k A (a j.succ.castSucc)) =
          (c * y (Fin.last n)) • exteriorPower.ιMulti A n
            (fun j => KaehlerDifferential.D k A (y ((Fin.last n).succAbove j)))
      rw [mul_comm (y (Fin.last n)) c]
      congr 2
      funext j
      rw [Fin.succAbove_last_apply]
      exact congrArg (KaehlerDifferential.D k A ∘ a) (Fin.succ_castSucc j)
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [standardFaceWord, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
          show (0 : Fin (n + 1)).castSucc = 0 from rfl, Fin.cases_zero, add_zero,
          ha, contractFirst_cons, rawDifferentialWordEvaluation_word]
        change (c * y 0) • exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D k A (y j.succ)) =
          (c * y 0) • exteriorPower.ιMulti A n
            (fun j => KaehlerDifferential.D k A (y ((0 : Fin (n+1)).succAbove j)))
        rw [Fin.succAbove_zero]
      · have hj : Fin.cases 0 T j.succ.castSucc = T j.castSucc := by
          rw [← Fin.succ_castSucc, Fin.cases_succ]
        rw [standardFaceWord, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
          hj, ha, contractLater_cons, rawDifferentialWordEvaluation_word]
        exact (omitted_middle A c y j).trans (add_comm _ _)
  let E : (classicalHochschildComplex A).X n →ₗ[A] differentialWordForms A n :=
    (rawDifferentialWordEvaluation A n).hom
  let w : Fin (n + 2) → (classicalHochschildComplex A).X n :=
    fun i => hochschildWord A n (standardFaceWord A n i a)
  change E ((classicalHochschildComplex A).d (n + 1) n (hochschildWord A (n + 1) a)) = _
  calc
    _ = E (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • w j) :=
      congrArg (fun x : (classicalHochschildComplex A).X n => E x)
        (classicalHochschild_d_word A n a)
    _ = ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • E (w j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_zsmul E ((-1 : ℤ) ^ j.val) (w j))
    _ = ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
      (Fin.lastCases (motive := fun _ => differentialWordForms A n) 0 T j +
        Fin.cases (motive := fun _ => differentialWordForms A n) 0 T j) :=
      Finset.sum_congr rfl (fun j _ => congrArg (((-1 : ℤ) ^ j.val) • ·) (hf j))
    _ = 0 := signed_telescoping T

theorem raw_comp_d_zero (n : ℕ) :
    (classicalHochschildComplex A).d (n + 1) n ≫ rawDifferentialWordEvaluation A n = 0 := by
  apply classicalHochschild_word_ext A (n + 1)
  intro a
  exact word_boundary_vanishes A a

end DifferentialFaces

namespace PermutationIdentities

abbrev signInt {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℤ :=
  (Equiv.Perm.sign σ : ℤ)

theorem cancellation_under_swap {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Equiv.Perm (Fin n) → G) (i j : Fin n) (hij : i ≠ j)
    (h : ∀ σ, f (σ * Equiv.swap i j) = f σ) :
    ∑ σ : Equiv.Perm (Fin n), signInt σ • f σ = 0 := by
  classical
  let τ := Equiv.swap i j
  let g : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun σ => σ * τ
  refine Finset.sum_ninvolution g (fun σ => ?_) (fun σ _ e => ?_) (fun _ => by simp) (fun σ => ?_)
  · have hs : signInt (g σ) = -signInt σ := by
      change (Equiv.Perm.sign (σ * Equiv.swap i j) : ℤ) = _
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
      simp [signInt]
    change signInt σ • f σ + signInt (g σ) • f (g σ) = 0
    rw [hs, show f (g σ) = f σ from h σ, neg_smul, add_neg_cancel]
  · have hx := congrArg (fun p : Equiv.Perm (Fin n) => p i) e
    change σ ((Equiv.swap i j) i) = σ i at hx
    rw [Equiv.swap_apply_left] at hx
    exact hij (σ.injective hx).symm
  · change σ * τ * τ = σ
    have ht : τ * τ = 1 := by
      apply Equiv.ext
      intro l
      change (Equiv.swap i j) ((Equiv.swap i j) l) = l
      exact Equiv.swap_apply_self i j l
    rw [mul_assoc, ht, mul_one]

theorem sum_under_rotate {G : Type*} [AddCommGroup G] {n : ℕ}
    (first last : Equiv.Perm (Fin (n + 1)) → G)
    (h : ∀ σ, last (σ * finRotate (n + 1)) = first σ) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), signInt σ • last σ) =
      (-1 : ℤ) ^ n • (∑ σ : Equiv.Perm (Fin (n + 1)), signInt σ • first σ) := by
  let rot := finRotate (n + 1)
  let g : Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 1)) := Equiv.mulRight rot
  have hs (σ : Equiv.Perm (Fin (n + 1))) :
      signInt (σ * rot) = (-1 : ℤ) ^ n * signInt σ := by
    change (Equiv.Perm.sign (σ * finRotate (n + 1)) : ℤ) = _
    rw [Equiv.Perm.sign_mul, sign_finRotate]
    simp only [Nat.add_sub_cancel, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, signInt]
    exact mul_comm _ _
  calc
    _ = ∑ σ : Equiv.Perm (Fin (n + 1)), signInt (g σ) • last (g σ) :=
      (Equiv.sum_comp g (fun σ => signInt σ • last σ)).symm
    _ = ∑ σ : Equiv.Perm (Fin (n + 1)), (-1 : ℤ) ^ n • (signInt σ • first σ) := by
      apply Finset.sum_congr rfl
      intro σ _
      change signInt (σ * rot) • last (σ * rot) = _
      rw [hs, h, mul_smul]
    _ = _ := (Finset.smul_sum ..).symm

end PermutationIdentities

namespace AntisymmetricWords

universe u
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open FiniteWords PermutationIdentities
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar
open scoped BigOperators

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Swapping the two arguments of an adjacent multiplication leaves the face unchanged. -/
theorem contract_adjacent_swap {n : ℕ} (y : Fin (n + 1) → A) (j : Fin n) :
    Fin.contractNth j.castSucc (· * ·) (y ∘ Equiv.swap j.castSucc j.succ) =
      Fin.contractNth j.castSucc (· * ·) y := by
  funext l
  rcases lt_trichotomy l.val j.val with h | h | h
  · have h1 : l.castSucc ≠ j.castSucc := fun q => Nat.ne_of_lt h (congrArg (fun x : Fin (n + 1) => x.val) q)
    have h2 : l.castSucc ≠ j.succ := fun q =>
      Nat.ne_of_lt (Nat.lt_succ_of_lt h) (congrArg Fin.val q)
    simp only [Fin.contractNth_apply_of_lt j.castSucc (· * ·) _ l h, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have he : l = j := Fin.ext h
    subst l
    simp only [Fin.contractNth_apply_of_eq j.castSucc (· * ·) _ j rfl, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, mul_comm]
  · have h1 : l.succ ≠ j.castSucc := fun q =>
      Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_lt h)) (congrArg Fin.val q)
    have h2 : l.succ ≠ j.succ := fun q => Nat.ne_of_gt (Nat.succ_lt_succ h) (congrArg Fin.val q)
    simp only [Fin.contractNth_apply_of_gt j.castSucc (· * ·) _ l h, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h1 h2]

abbrev classicalTerm (n : ℕ) := (classicalHochschildComplex A).X n

def signedAntisymWord (n : ℕ) (c : A) (y : Fin n → A) : classicalTerm A n :=
  ∑ σ : Equiv.Perm (Fin n), signInt σ •
    (show classicalTerm A n from hochschildWord A n (Fin.cons c (y ∘ σ)))

theorem signInt_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) : signInt σ * signInt σ = 1 := by
  have he : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by
    calc
      _ = Equiv.Perm.sign σ * Equiv.Perm.sign σ⁻¹ :=
        congrArg (Equiv.Perm.sign σ * ·) (Equiv.Perm.sign_inv σ).symm
      _ = 1 := by rw [← Equiv.Perm.sign_mul, mul_inv_cancel, map_one]
  exact congrArg (fun u : ℤˣ => (u : ℤ)) he

theorem rawEvaluation_signedAntisym (n : ℕ) (c : A) (a : Fin n → A) :
    rawDifferentialWordEvaluation A n (signedAntisymWord A n c a) =
      n.factorial • (c • exteriorPower.ιMulti A n
        (fun j => KaehlerDifferential.D k A (a j))) := by
  let E : classicalTerm A n →ₗ[A] differentialWordForms A n := (rawDifferentialWordEvaluation A n).hom
  let m : Ω[A⁄k] [⋀^Fin n]→ₗ[A] differentialWordForms A n := exteriorPower.ιMulti A n
  let w (σ : Equiv.Perm (Fin n)) : classicalTerm A n :=
    hochschildWord A n (Fin.cons c (a ∘ σ))
  let v : Fin n → Ω[A⁄k] := fun j => KaehlerDifferential.D k A (a j)
  change E (∑ σ, signInt σ • w σ) = n.factorial • (c • m v)
  calc
    _ = ∑ σ, signInt σ • E (w σ) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun σ _ => map_zsmul E (signInt σ) (w σ))
    _ = ∑ _σ : Equiv.Perm (Fin n), c • m v := by
      apply Finset.sum_congr rfl
      intro σ _
      have hw : E (w σ) = c • m (v ∘ σ) :=
        rawDifferentialWordEvaluation_word A n (Fin.cons c (a ∘ σ))
      rw [hw, m.map_perm, Units.smul_def]
      change signInt σ • (c • (signInt σ • m v)) = _
      rw [smul_comm (signInt σ) c, smul_smul, signInt_mul_self, one_smul]
    _ = _ := by simp [Fintype.card_perm]

end AntisymmetricWords

namespace NormalizedWords

universe u

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open AntisymmetricWords
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap

variable {K : Type u} [Field K] (B : CommAlgCat.{u} K)

variable [CharZero K]

theorem normalizedEvaluation_signedAntisym (n : ℕ) (c : B) (a : Fin n → B) :
    normalizedDifferentialWordEvaluation B n (signedAntisymWord B n c a) =
      c • exteriorPower.ιMulti B n (fun j => KaehlerDifferential.D K B (a j)) := by
  change algebraMap K B ((Nat.factorial n : K)⁻¹) •
    rawDifferentialWordEvaluation B n (signedAntisymWord B n c a) = _
  rw [rawEvaluation_signedAntisym, ← Nat.cast_smul_eq_nsmul B, smul_smul]
  have h : algebraMap K B ((Nat.factorial n : K)⁻¹) * (Nat.factorial n : B) = 1 := by
    rw [← map_natCast (algebraMap K B), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  rw [h, one_smul]

end NormalizedWords

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ExplicitHKRDetail

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar

universe u

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ExplicitHKRDetail.DifferentialFaces

variable {K : Type u} [Field K] (A : CommAlgCat.{u} K)

/-- Unscaled word differentiation as a chain map to the exterior Kähler terms. -/
def rawFormsChainMap : classicalHochschildComplex A ⟶ affineKahlerFormsComplex A := by
  refine ChainComplex.ofHom (rawDifferentialWordEvaluation A) (fun n => ?_)
  change rawDifferentialWordEvaluation A (n + 1) ≫
    (0 : (affineKahlerFormsComplex A).X (n + 1) ⟶ (affineKahlerFormsComplex A).X n) =
      (classicalHochschildComplex A).d (n + 1) n ≫ rawDifferentialWordEvaluation A n
  exact Limits.comp_zero.trans (raw_comp_d_zero A n).symm

section Field

variable {K : Type u} [Field K] [CharZero K] (B : CommAlgCat.{u} K)

theorem normalized_comp_d_zero (n : ℕ) :
    (classicalHochschildComplex B).d (n + 1) n ≫ normalizedDifferentialWordEvaluation B n = 0 := by
  rw [normalizedDifferentialWordEvaluation, ← Category.assoc, raw_comp_d_zero, zero_comp]

/-- The classical degreewise factorial-normalized word map as a chain map. -/
def explicitHKRChainMap : classicalHochschildComplex B ⟶ affineKahlerFormsComplex B := by
  refine ChainComplex.ofHom (normalizedDifferentialWordEvaluation B) (fun n => ?_)
  change normalizedDifferentialWordEvaluation B (n + 1) ≫
    (0 : ModuleCat.of B (differentialWordForms B (n + 1)) ⟶ ModuleCat.of B (differentialWordForms B n)) =
      (classicalHochschildComplex B).d (n + 1) n ≫ normalizedDifferentialWordEvaluation B n
  exact Limits.comp_zero.trans (normalized_comp_d_zero B n).symm

/-- The normalized chain map on a literal classical Hochschild word. -/
theorem explicitHKRChainMap_f_word (n : ℕ) (a : Fin (n + 1) → B) :
    (explicitHKRChainMap B).f n (hochschildWord B n a) =
      algebraMap K B ((Nat.factorial n : K)⁻¹) •
        (a 0 • exteriorPower.ιMulti B n (fun j => KaehlerDifferential.D K B (a j.succ))) :=
  normalizedDifferentialWordEvaluation_word B n a

end Field

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar
