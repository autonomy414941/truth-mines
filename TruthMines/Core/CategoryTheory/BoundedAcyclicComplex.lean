/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.BoundedBrutalTruncation
public import TruthMines.Core.CategoryTheory.DerivedAcyclicObjects

/-! The bounded acyclic complex theorem for all actual bounded complexes.
The proof uses the genuine degreewise split brutal truncation triangle
and the canonical localization comparison. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex

namespace TruthMines.Core.CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false

/-- Termwise right acyclicity is stable under actual brutal lower
truncation, since each term is either preserved or zero. -/
theorem rightDerivedAcyclic_brutalGE (K : CochainComplex.Plus C) (n : ℤ)
    (h : ∀ j, RightDerivedAcyclic F (K.obj.X j)) (j : ℤ) :
    RightDerivedAcyclic F ((brutalGEPlus K n).obj.X j) := by
  by_cases hj : n ≤ j
  · exact rightDerivedAcyclic_of_iso F (brutalGE_XIso K.obj n j hj).symm (h j)
  · exact rightDerivedAcyclic_of_isZero F
      (CochainComplex.isZero_of_isStrictlyGE (brutalGE K.obj n) n j (by omega))

/-- Termwise right acyclicity is stable under actual brutal upper
truncation. -/
theorem rightDerivedAcyclic_brutalLE (K : CochainComplex.Plus C) (n : ℤ)
    (h : ∀ j, RightDerivedAcyclic F (K.obj.X j)) (j : ℤ) :
    RightDerivedAcyclic F ((brutalLEPlus K n).obj.X j) := by
  by_cases hj : j ≤ n
  · exact rightDerivedAcyclic_of_iso F (brutalLE_XIso K.obj n j hj).symm (h j)
  · exact rightDerivedAcyclic_of_isZero F
      (CochainComplex.isZero_of_isStrictlyLE (brutalLE K.obj n) n j (by omega))

/-- An actually supported single-degree complex computes the right
derived functor when its sole nonzero term is right acyclic. -/
theorem computesRightDerived_concentrated (K : CochainComplex.Plus C) (n : ℤ)
    [K.obj.IsStrictlyGE n] [K.obj.IsStrictlyLE n] (h : RightDerivedAcyclic F (K.obj.X n)) :
    ComputesRightDerived F ((HomotopyCategory.Plus.quotient C).obj K) := by
  obtain ⟨M, ⟨e⟩⟩ := K.obj.exists_iso_single n
  let eX := (HomologicalComplex.eval C (.up ℤ) n).mapIso e ≪≫
    HomologicalComplex.singleObjXSelf (.up ℤ) n M
  have hM := rightDerivedAcyclic_of_iso F eX h
  let Q := HomotopyCategory.quotient C (.up ℤ)
  let eQ := (HomotopyCategory.Plus.quotientCompιIso C).app K ≪≫
    Q.mapIso e ≪≫ eqToIso (HomotopyCategory.quotient_obj_singleFunctors_obj C n M) ≪≫
    ((HomotopyCategory.Plus.singleFunctorCompιIso C n).app M).symm
  exact computesRightDerived_of_iso F
    ((HomotopyCategory.Plus.ι C).preimageIso eQ).symm
    (rightDerivedAcyclic_single F M n hM)

/-- Every actual bounded complex of right acyclic objects computes
the total right derived functor. The integer lower bound and length
are explicit, so the induction includes the empty complex. -/
theorem computesRightDerived_of_bounded (m : ℤ) (l : ℕ) :
    ∀ (K : CochainComplex.Plus C), K.obj.IsStrictlyGE m →
      K.obj.IsStrictlyLE (m+(l : ℤ)-1) →
      (∀ j, RightDerivedAcyclic F (K.obj.X j)) →
      ComputesRightDerived F ((HomotopyCategory.Plus.quotient C).obj K) := by
  induction l with
  | zero =>
    intro K hlo hhi h
    let _ : K.obj.IsStrictlyGE m := hlo
    let _ : K.obj.IsStrictlyLE (m-1) := by simpa using hhi
    have hz : IsZero K := by
      rw [IsZero.iff_id_eq_zero]
      apply (CochainComplex.Plus.ι C).map_injective
      change 𝟙 K.obj = 0
      ext j
      by_cases hj : j < m
      · exact (CochainComplex.isZero_of_isStrictlyGE K.obj m j hj).eq_of_src _ _
      · exact (CochainComplex.isZero_of_isStrictlyLE K.obj (m-1) j (by omega)).eq_of_src _ _
    exact computesRightDerived_of_isZero F ((HomotopyCategory.Plus.quotient C).map_isZero hz)
  | succ l ih =>
    intro K hlo hhi h
    let t := m+(l : ℤ)
    let _ : K.obj.IsStrictlyGE m := hlo
    let _ : K.obj.IsStrictlyLE t := by
      convert hhi using 1
      dsimp [t]
      omega
    let U := brutalGEPlus K t
    let L := brutalLEPlus K (t-1)
    let _ : U.obj.IsStrictlyGE t := by dsimp [U,brutalGEPlus]; infer_instance
    let _ : U.obj.IsStrictlyLE t := by dsimp [U,brutalGEPlus]; infer_instance
    have hU : ComputesRightDerived F ((HomotopyCategory.Plus.quotient C).obj U) :=
      computesRightDerived_concentrated F U t (rightDerivedAcyclic_brutalGE F K t h t)
    have hl : L.obj.IsStrictlyGE m := by dsimp [L,brutalLEPlus]; infer_instance
    have hu : L.obj.IsStrictlyLE (m+(l : ℤ)-1) := by dsimp [L,brutalLEPlus,t]; infer_instance
    have hL := ih L hl hu (rightDerivedAcyclic_brutalLE F K (t-1) h)
    let T := brutalTruncationTrianglePlus K (t-1)
    have h₁ : ComputesRightDerived F T.obj₁ := by
      dsimp [T,brutalTruncationTrianglePlus,brutalTruncationTrianglePlusComplex]
      convert hU using 1; congr 2; omega
    exact computesRightDerived_triangle_middle F T
      (brutalTruncationTrianglePlus_distinguished K (t-1)) h₁ hL

end TruthMines.Core.CategoryTheory
