/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSegreMoments
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorZeroSelfIntersection

/-! # Signed moments of a class on a projective completion

The zero section represents the signed Chern polynomial. Testing this class
against each power of the hyperplane gives the constant coefficient of an
arbitrary projective-bundle class. This is the coefficient used in the
computation of the refined intersection class in Fulton, Proposition 6.1. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative

namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u v

private theorem moments_on_column {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (T : B →+ B) (F : A →+ B) (P : B →+ A) (C : ℕ → A →+ A) (r j : ℕ) (a : A)
    (comm : ∀ i m, C i (P (Columns.rep T m (F a))) = P (Columns.rep T m (F (C i a)))) :
    ∑ i : Fin (r+1), ((-1 : ℤ)^i.val) • C i.val
      (P (Columns.rep T (r-i.val) (Columns.rep T j (F a)))) =
    P (Columns.rep T j (ChernPolynomial.evaluate T F r (fun i ↦ C i a))) := by
  unfold ChernPolynomial.evaluate
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have step (b : A) (m n : ℕ) : Columns.rep T m (Columns.rep T n (F b)) =
      Columns.rep T (m+n) (F b) := by
    simp only [Columns.rep_apply, Function.iterate_add_apply]
  rw [step, step, Nat.add_comm j (r-i.val), comm]

section Completion
variable {K : Type u} [Field K] {X : Scheme.{u}} (E : X.Modules) (r : ℕ)
    (he : HasLocalFrames E r) (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
local notation "π" => VectorTotalSpace.completionProjection E r he
local notation "A" => VectorTotalSpace.augmented E
local notation "hA" => VectorTotalSpace.augmented_hasLocalFrames E r he
local notation "H" => isPolarizedBundle A r hA s
local notation "M" => twist A (r+1) hA 1
local notation "hM" => IsPolarizedBundle.rankOne r K π s M H
local notation "hr" => polarized_pureDimension r K π s M H
local notation "T" => Graded.cap (π ≫ s) hM
local notation "F" => Graded.pull π s (π ≫ s) rfl hr
local notation "P" => Graded.push π s (π ≫ s) rfl
local notation "C" => chowChernFamily E s r he

/-- The signed hyperplane moments on P(E ⊕ O) retain the column with
hyperplane exponent zero and annihilate every other column. All Chern
operators here are on the actual Chow groups of the base. -/
theorem signedCompletionMoments_column (j : ℕ) (a : fieldChowFamily s) :
    letI : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
    letI := noetherianOverField s
    letI : IsProper π := (IsPolarizedBundle.proper_flat r K π s M H).1
    letI : Flat π := (IsPolarizedBundle.proper_flat r K π s M H).2
    letI := noetherianOverField (π ≫ s)
    ∑ i : Fin (r+1), ((-1 : ℤ)^i.val) • C i.val
      (P (Columns.rep T (r-i.val) (Columns.rep T j (F a)))) =
    if j=0 then a else 0 := by
  let : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let := noetherianOverField s
  let : IsProper π := (IsPolarizedBundle.proper_flat r K π s M H).1
  let : Flat π := (IsPolarizedBundle.proper_flat r K π s M H).2
  let := noetherianOverField (π ≫ s)
  have comm (i m : ℕ) : C i (P (Columns.rep T m (F a))) =
      P (Columns.rep T m (F (C i a))) := by
    let E' := (Scheme.Modules.pullback π).obj E
    let hE' := HasLocalFrames.pullback π he
    have ht : Function.Commute (T : _ → _) (chowChernFamily E' (π ≫ s) r hE' i) :=
      lineCap_chowChernFamily (π ≫ s) E' r hE' hM i
    rw [←chowChernFamily_proper π E (π ≫ s) s rfl r he, chowChernFamily_flat π E (π ≫ s) s rfl r he hr]
    simp only [Columns.rep_apply]
    exact congrArg P ((ht.iterate_left m (F a)).symm)
  rw [moments_on_column T F P C r j a comm]
  cases j with
  | zero =>
    simp only [Columns.rep, AddMonoidHom.id_apply, ite_true]
    rw [push_evaluate r π s hM hr H]
    rfl
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [←VectorTotalSpace.completionZero_class E r he s]
    let z := VectorTotalSpace.completionZero E r he
    let ez := (VectorTotalSpace.completionZero_over_assoc E r he s).trans (Category.id_comp s)
    have hz : T (Graded.push z (π ≫ s) s ez a) = 0 := by
      rw [← Graded.push_cap]
      let e := sectionOfQuotient_twist hA
        ((hasLocalFrames_one _).mpr (isRankOneSchemeModule_of_globalFrame (Iso.refl _)))
        (biprod.snd : A ⟶ _)
      rw [Graded.cap_of_globalFrame s (isRankOneSchemeModule_pullback z hM) e.symm,
        AddMonoidHom.zero_apply, map_zero]
    rw [Columns.rep_apply, Function.iterate_succ_apply, hz, Function.iterate_fixed (map_zero T), map_zero]

/-- Restricting an arbitrary cycle class on P(E ⊕ O) to V(E) amounts
to pulling the signed Chern-weighted sum of its hyperplane moments back
to the vector bundle. The statement is in integral Chow homology and
does not require the cycle to meet the marked hyperplane properly. -/
theorem signedCompletionMoments_affine :
    letI : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
    letI := noetherianOverField s
    letI : IsProper π := (IsPolarizedBundle.proper_flat r K π s M H).1
    letI : Flat π := (IsPolarizedBundle.proper_flat r K π s M H).2
    letI := noetherianOverField (π ≫ s)
    let q := VectorTotalSpace.projection E r he
    let o := VectorTotalSpace.affineEmbedding E r he
    let eo : o ≫ π ≫ s = q ≫ s := (Category.assoc ..).symm.trans (VectorTotalSpace.affineEmbedding_over E r he =≫ s)
    letI := noetherianOverField (q ≫ s)
    ∀ y : fieldChowFamily (π ≫ s), Graded.restrict o (π ≫ s) (q ≫ s) eo y =
      Graded.pull q s (q ≫ s) rfl (VectorTotalSpace.pureFibers E r he)
        (∑ i : Fin (r+1), ((-1 : ℤ)^i.val) • C i.val (P (Columns.rep T (r-i.val) y))) := by
  classical
  let : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let := noetherianOverField s
  let : IsProper π := (IsPolarizedBundle.proper_flat r K π s M H).1
  let : Flat π := (IsPolarizedBundle.proper_flat r K π s M H).2
  let := noetherianOverField (π ≫ s)
  let q := VectorTotalSpace.projection E r he
  let o := VectorTotalSpace.affineEmbedding E r he
  let eo : o ≫ π ≫ s = q ≫ s := (Category.assoc ..).symm.trans (VectorTotalSpace.affineEmbedding_over E r he =≫ s)
  let := noetherianOverField (q ≫ s)
  change ∀ y : fieldChowFamily (π ≫ s), _
  intro y
  let R := Graded.restrict o (π ≫ s) (q ≫ s) eo
  let V := Graded.pull q s (q ≫ s) rfl (VectorTotalSpace.pureFibers E r he)
  let D := Graded.cap (q ≫ s) (isRankOneSchemeModule_pullback o hM)
  let coeff : fieldChowFamily (π ≫ s) →+ fieldChowFamily s :=
    ∑ i : Fin (r+1), ((-1 : ℤ)^i.val) • ((C i.val).comp ((P).comp (Columns.rep T (r-i.val))))
  have coeff_apply (z : fieldChowFamily (π ≫ s)) : coeff z =
      ∑ i : Fin (r+1), ((-1 : ℤ)^i.val) • C i.val (P (Columns.rep T (r-i.val) z)) := by
    simp only [coeff, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply, AddMonoidHom.comp_apply]
  have compat : Semiconj R T D := fun b ↦
    (Graded.pull_cap o (π ≫ s) (q ≫ s) eo (pureDimension_openOverField o (π ≫ s)) hM b).symm
  have killed : 0<r → ∀ b, R (T (F b)) = 0 := by
    rintro hrpos b
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    exact VectorTotalSpace.affineEmbedding_restrict_hyperplane_column E s n he b
  have eqcol (j : ℕ) (hj : j ≤ r) (a : fieldChowFamily s) :
      R (Columns.rep T j (F a)) = V (coeff (Columns.rep T j (F a))) := by
    rw [coeff_apply, signedCompletionMoments_column E r he s j a]
    cases j with
    | zero =>
      simp only [Columns.rep, AddMonoidHom.id_apply, ite_true]
      exact VectorTotalSpace.restrict_chow_bundle_pull o π q (VectorTotalSpace.affineEmbedding_over E r he)
        s hr (VectorTotalSpace.pureFibers E r he) a
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, map_zero]
      rw [Columns.rep_apply, Function.iterate_succ_apply, compat.iterate_right j, killed (by omega),
        Function.iterate_fixed (map_zero D)]
  change R y = V _
  rw [←coeff_apply]
  obtain ⟨a,ha⟩ := (familyProjectiveBundle_bijective r K π s hM hr H).2 y
  rw [←ha]
  change R (∑ j : Fin (r+1), T^[r-j.val] (F (a j))) = V (coeff (∑ j : Fin (r+1), T^[r-j.val] (F (a j))))
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Columns.rep_apply] using eqcol (r-j.val) (Nat.sub_le ..) (a j)

end Completion

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
