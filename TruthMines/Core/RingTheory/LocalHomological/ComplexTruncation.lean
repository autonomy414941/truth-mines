module

public import TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
public import TruthMines.Core.CategoryTheory.BrutalTruncationSplit

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape
open TruthMines.Core.CategoryTheory

universe u

variable {R : Type u} [CommRing R]

namespace FiniteComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Transport degreewise finiteness and connective support along an actual
chain isomorphism. -/
def ofIso (K : FiniteComplex R) (L : Cpx R) (e : L ≅ K.obj) : FiniteComplex R where
  obj := L
  finite i := (Module.Finite.equiv_iff
    (HomologicalComplex.Hom.isoApp e i).toLinearEquiv).mpr (K.finite i)
  zero i hi := (K.zero i hi).of_iso ((HomologicalComplex.eval _ _ i).mapIso e)

/-- The finite brutal truncation in homological degrees 0 through n. -/
def cut (K : FiniteComplex R) (n : ℕ) : FiniteComplex R where
  obj := brutalGE K.obj (-(n:ℤ))
  finite i := by
    by_cases h : -(n:ℤ) ≤ i
    · exact (Module.Finite.equiv_iff (brutalGE_XIso K.obj _ i h).toLinearEquiv).mpr inferInstance
    · letI := ModuleCat.subsingleton_of_isZero
        (CochainComplex.isZero_of_isStrictlyGE (brutalGE K.obj (-(n:ℤ))) (-(n:ℤ)) i (by omega))
      infer_instance
  zero i hi := (K.zero i hi).of_iso (brutalGE_XIso K.obj _ i (by omega))

abbrev cutMap (K : FiniteComplex R) (n : ℕ) : (K.cut n).obj ⟶ K.obj :=
  brutalGEι K.obj (-(n:ℤ))

theorem cutMap_isIso (K : FiniteComplex R) (n : ℕ) (i : ℤ) (hi : -(n:ℤ) ≤ i) :
    IsIso ((K.cutMap n).f i) := by
  change IsIso (if h : -(n:ℤ) ≤ i then (brutalGE_XIso K.obj _ i h).hom else 0)
  rw [dite_eq_left hi]
  infer_instance

/-- All degrees outside the single retained degree of a shifted point
complex vanish. -/
theorem single_shift_zero (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (i : ℤ) (hi : i ≠ -(n:ℤ)) : IsZero (((single M).shift n).obj.X i) := by
  apply IsZero.of_iso _ ((single M).obj.shiftFunctorObjXIso (n:ℤ) i _ rfl)
  exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M _ (by omega)

/-- The actual shifted point complex has its module in degree -n. -/
def single_shift_XIso (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    ((single M).shift n).obj.X (-(n:ℤ)) ≅ M :=
  (single M).obj.shiftFunctorObjXIso (n:ℤ) (-(n:ℤ)) 0 (by omega) ≪≫
    HomologicalComplex.singleObjXSelf (.up ℤ) 0 M

/-- A complex supported in one degree is canonically identified with the
actual shifted single complex. -/
def isoSingleOfSupported (K : Cpx R) (M : ModuleCat.{u} R) [Module.Finite R M]
    (n : ℕ) (e : K.X (-(n:ℤ)) ≅ M)
    (hz : ∀ i, i ≠ -(n:ℤ) → IsZero (K.X i)) :
    K ≅ ((single M).shift n).obj := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i =>
    if h : i=-(n:ℤ) then
      K.XIsoOfEq h ≪≫ e ≪≫ (single_shift_XIso M n).symm ≪≫
        ((single M).shift n).obj.XIsoOfEq h.symm
    else (hz i h).iso (single_shift_zero M n i h)) ?_
  intro i j hij
  change i+1=j at hij
  by_cases h : i=-(n:ℤ)
  · exact (single_shift_zero M n j (by omega)).eq_of_tgt _ _
  · exact (hz i h).eq_of_src _ _

/-- Truncating twice at nested cuts agrees with the tighter cut. -/
def nestedCutIso (K : FiniteComplex R) (n : ℕ) :
    brutalGE (K.cut (n+1)).obj (-(n:ℤ)) ≅ (K.cut n).obj := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i =>
    if h : -(n:ℤ) ≤ i then
      brutalGE_XIso (K.cut (n+1)).obj _ i h ≪≫
        brutalGE_XIso K.obj _ i (by omega) ≪≫ (brutalGE_XIso K.obj _ i h).symm
    else
      (CochainComplex.isZero_of_isStrictlyGE (brutalGE (K.cut (n+1)).obj (-(n:ℤ))) (-(n:ℤ)) i (by omega)).iso
        (CochainComplex.isZero_of_isStrictlyGE (brutalGE K.obj (-(n:ℤ))) (-(n:ℤ)) i (by omega))) ?_
  intro i j hij
  change i+1=j at hij
  by_cases h : -(n:ℤ) ≤ i
  · have hj : -(n:ℤ) ≤ j := by omega
    simp only [dite_eq_left h, dite_eq_left hj, Iso.trans_hom, Iso.symm_hom]
    rw [brutalGE_d_eq (K.cut (n+1)).obj _ i j h hj]
    dsimp only [cut]
    rw [brutalGE_d_eq K.obj (-((n+1:ℕ):ℤ)) i j (by omega) (by omega),
      brutalGE_d_eq K.obj (-(n:ℤ)) i j h hj]
    simp
  · exact (CochainComplex.isZero_of_isStrictlyGE (brutalGE (K.cut (n+1)).obj (-(n:ℤ))) (-(n:ℤ)) i (by omega)).eq_of_src _ _

/-- The zeroth brutal truncation is concentrated in degree zero. -/
def cutZeroIso (K : FiniteComplex R) :
    (K.cut 0).obj ≅ ((single (K.obj.X 0)).shift 0).obj := by
  apply isoSingleOfSupported _ _ 0
  · exact brutalGE_XIso K.obj 0 0 (by norm_num)
  · intro i hi
    by_cases h : 0 < i
    · exact (K.zero i h).of_iso (brutalGE_XIso K.obj _ i (by omega))
    · exact CochainComplex.isZero_of_isStrictlyGE (brutalGE K.obj 0) 0 i (by omega)

/-- The quotient of two consecutive cuts is the module in the newly
adjoined degree, with the genuine shift. -/
def cutQuotientIso (K : FiniteComplex R) (n : ℕ) :
    brutalLE (K.cut (n+1)).obj (-((n+1:ℕ):ℤ)) ≅
      ((single (K.obj.X (-((n+1:ℕ):ℤ)))).shift (n+1)).obj := by
  apply isoSingleOfSupported _ _ (n+1)
  · exact brutalLE_XIso _ _ _ (by omega) ≪≫ brutalGE_XIso K.obj _ _ (by omega)
  · intro i hi
    by_cases h : -((n+1:ℕ):ℤ) < i
    · exact CochainComplex.isZero_of_isStrictlyLE _ _ i h
    · exact (CochainComplex.isZero_of_isStrictlyGE (brutalGE K.obj (-((n+1:ℕ):ℤ))) (-((n+1:ℕ):ℤ)) i (by omega)).of_iso
        (brutalLE_XIso (K.cut (n+1)).obj _ i (by omega))

/-- The standard degreewise split sequence of consecutive cuts. Its two
outside objects carry the canonical isomorphisms to the tighter cut and
the shifted single module. -/
def cutSequence (K : FiniteComplex R) (n : ℕ) : ShortComplex (Cpx R) :=
  brutalTruncationShortComplex (K.cut (n+1)).obj (-((n+1:ℕ):ℤ))

def cutSequence_leftIso (K : FiniteComplex R) (n : ℕ) :
    (K.cutSequence n).X₁ ≅ (K.cut n).obj := by
  change brutalGE (K.cut (n+1)).obj (-((n+1:ℕ):ℤ)+1) ≅ _
  rw [show -((n+1:ℕ):ℤ)+1=-(n:ℤ) by omega]
  exact K.nestedCutIso n

def cutSequence_rightIso (K : FiniteComplex R) (n : ℕ) :
    (K.cutSequence n).X₃ ≅
      ((single (K.obj.X (-((n+1:ℕ):ℤ)))).shift (n+1)).obj :=
  K.cutQuotientIso n

def cutSequence_split (K : FiniteComplex R) (n : ℕ) (i : ℤ) :
    ((K.cutSequence n).map (HomologicalComplex.eval _ _ i)).Splitting :=
  brutalTruncationSplitting (K.cut (n+1)).obj (-((n+1:ℕ):ℤ)) i

end FiniteComplex

end TruthMines.Core.RingTheory.LocalHomological
