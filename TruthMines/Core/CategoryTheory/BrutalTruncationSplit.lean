/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! The natural termwise split short exact sequence of brutal
truncations of a cochain complex, using Mathlib's actual stupid
truncation functor. This underlies the bounded-below acyclic
resolution theorem. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex
open ComplexShape

namespace TruthMines.Core.CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : CochainComplex C ℤ) (n : ℤ)

set_option backward.isDefEq.respectTransparency false

/-- The actual brutal lower truncation. -/
abbrev brutalGE : CochainComplex C ℤ := K.stupidTrunc (embeddingUpIntGE n)

/-- The actual brutal upper truncation. -/
abbrev brutalLE : CochainComplex C ℤ := K.stupidTrunc (embeddingUpIntLE n)

/-- In retained degrees the brutal truncation has the original object. -/
def brutalGE_XIso (j : ℤ) (h : n ≤ j) : (brutalGE K n).X j ≅ K.X j :=
  K.stupidTruncXIso (embeddingUpIntGE n)
    (show (embeddingUpIntGE n).f (j-n).toNat = j from by
      simp [embeddingUpIntGE]; omega)

/-- In retained degrees the brutal upper truncation has the original object. -/
def brutalLE_XIso (j : ℤ) (h : j ≤ n) : (brutalLE K n).X j ≅ K.X j :=
  K.stupidTruncXIso (embeddingUpIntLE n)
    (show (embeddingUpIntLE n).f (n-j).toNat = j from by
      simp [embeddingUpIntLE]; omega)

private theorem stupidTrunc_d_eq_aux {ι : Type*} {c : ComplexShape ι}
    (e : c.Embedding (up ℤ)) [e.IsRelIff] {i j : ι} {i' j' : ℤ}
    (hi : e.f i = i') (hj : e.f j = j') :
    (K.stupidTrunc e).d i' j' =
      (K.stupidTruncXIso e hi).hom ≫ K.d i' j' ≫ (K.stupidTruncXIso e hj).inv := by
  subst i'
  subst j'
  rw [show (K.stupidTrunc e).d (e.f i) (e.f j) =
      ((K.restriction e).extend e).d (e.f i) (e.f j) from rfl,
    (K.restriction e).extend_d_eq e rfl rfl]
  simp [stupidTruncXIso]

theorem brutalGE_d_eq (i j : ℤ) (hi : n ≤ i) (hj : n ≤ j) :
    (brutalGE K n).d i j =
      (brutalGE_XIso K n i hi).hom ≫ K.d i j ≫ (brutalGE_XIso K n j hj).inv :=
  stupidTrunc_d_eq_aux K (embeddingUpIntGE n)
    (i := (i-n).toNat) (j := (j-n).toNat) (by simp [embeddingUpIntGE]; omega)
    (by simp [embeddingUpIntGE]; omega)

theorem brutalLE_d_eq (i j : ℤ) (hi : i ≤ n) (hj : j ≤ n) :
    (brutalLE K n).d i j =
      (brutalLE_XIso K n i hi).hom ≫ K.d i j ≫ (brutalLE_XIso K n j hj).inv :=
  stupidTrunc_d_eq_aux K (embeddingUpIntLE n)
    (i := (n-i).toNat) (j := (n-j).toNat) (by simp [embeddingUpIntLE]; omega)
    (by simp [embeddingUpIntLE]; omega)

/-- Inclusion of the actual lower brutal truncation. -/
def brutalGEι : brutalGE K n ⟶ K where
  f j := if h : n ≤ j then (brutalGE_XIso K n j h).hom else 0
  comm' i j hij := by
    by_cases hi : n ≤ i
    · have hj : n ≤ j := by
        simp only [ComplexShape.up_Rel] at hij
        omega
      rw [dite_eq_left hi, dite_eq_left hj, brutalGE_d_eq K n i j hi hj]
      simp
    · exact (CochainComplex.isZero_of_isStrictlyGE (brutalGE K n) n i (by omega)).eq_of_src _ _

/-- Projection to the actual upper brutal truncation. -/
def brutalLEπ : K ⟶ brutalLE K n where
  f j := if h : j ≤ n then (brutalLE_XIso K n j h).inv else 0
  comm' i j hij := by
    by_cases hj : j ≤ n
    · have hi : i ≤ n := by
        simp only [ComplexShape.up_Rel] at hij
        omega
      rw [dite_eq_left hi, dite_eq_left hj, brutalLE_d_eq K n i j hi hj]
      simp
    · exact (CochainComplex.isZero_of_isStrictlyLE (brutalLE K n) n j (by omega)).eq_of_tgt _ _

/-- The actual complementary brutal truncations give a short complex. -/
def brutalTruncationShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (brutalGEι K (n+1)) (brutalLEπ K n) (by
    ext j
    change (brutalGEι K (n+1)).f j ≫ (brutalLEπ K n).f j = 0
    by_cases h : j ≤ n
    · exact (CochainComplex.isZero_of_isStrictlyGE (brutalGE K (n+1)) (n+1) j
        (by omega)).eq_of_src _ _
    · exact (CochainComplex.isZero_of_isStrictlyLE (brutalLE K n) n j
        (by omega)).eq_of_tgt _ _)

/-- The short complex is split in each actual degree, with the
canonical section and retraction of its retained term. -/
def brutalTruncationSplitting (j : ℤ) :
    ((brutalTruncationShortComplex K n).map (HomologicalComplex.eval C (.up ℤ) j)).Splitting := by
  by_cases h : j ≤ n
  · let z := CochainComplex.isZero_of_isStrictlyGE (brutalGE K (n+1)) (n+1) j (by omega)
    refine { r := 0, s := (brutalLE_XIso K n j h).hom, f_r := ?_, s_g := ?_, id := ?_ }
    · exact z.eq_of_src _ _
    · change (brutalLE_XIso K n j h).hom ≫ (brutalLEπ K n).f j = 𝟙 _
      simp [brutalLEπ, h]
    · change (0 : K.X j ⟶ (brutalGE K (n+1)).X j) ≫ (brutalGEι K (n+1)).f j +
        (brutalLEπ K n).f j ≫ (brutalLE_XIso K n j h).hom = 𝟙 (K.X j)
      simp [brutalLEπ, h]
  · let h' : n+1 ≤ j := by omega
    let z := CochainComplex.isZero_of_isStrictlyLE (brutalLE K n) n j (by omega)
    refine { r := (brutalGE_XIso K (n+1) j h').inv, s := 0, f_r := ?_, s_g := ?_, id := ?_ }
    · change (brutalGEι K (n+1)).f j ≫ (brutalGE_XIso K (n+1) j h').inv = 𝟙 _
      simp [brutalGEι, h']
    · exact z.eq_of_src _ _
    · change (brutalGE_XIso K (n+1) j h').inv ≫ (brutalGEι K (n+1)).f j +
        (brutalLEπ K n).f j ≫ (0 : (brutalLE K n).X j ⟶ K.X j) = 𝟙 (K.X j)
      simp [brutalGEι, h']

/-- Complementary brutal truncations give the actual canonical
distinguished triangle in the homotopy category. -/
def brutalTruncationTriangle : Triangle (HomotopyCategory C (.up ℤ)) :=
  CochainComplex.trianglehOfDegreewiseSplit (brutalTruncationShortComplex K n)
    (brutalTruncationSplitting K n)

theorem brutalTruncationTriangle_distinguished :
    brutalTruncationTriangle K n ∈ distTriang _ :=
  CochainComplex.trianglehOfDegreewiseSplit_distinguished _ _

end TruthMines.Core.CategoryTheory
