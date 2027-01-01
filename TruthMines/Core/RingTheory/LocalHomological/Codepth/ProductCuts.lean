module

public import TruthMines.Core.RingTheory.LocalHomological.Codepth.ResolutionCuts
public import TruthMines.Core.RingTheory.LocalHomological.Codepth.Connectors

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- All still unprocessed factors are actual brutal tails. The last
index is the outermost tensor factor, which permits taking means in
exactly the reverse order, without any interchange of infinite means. -/
def tailProduct (X : FiniteMod R) (A : FiniteComplex R) :
    List ℕ → FiniteComplex R
  | [] => A
  | n::ns => tailProduct X (finiteTensor (resolutionTail X n) A) ns

def tailFunctor (X : FiniteMod R) : List ℕ → Cpx R ⥤ Cpx R
  | [] => 𝟭 _
  | n::ns => leftFunctor (resolutionTail X n).obj ⋙ tailFunctor X ns

theorem tailFunctor_obj (X : FiniteMod R) (ns : List ℕ) (A : FiniteComplex R) :
    (tailFunctor X ns).obj A.obj = (tailProduct X A ns).obj := by
  induction ns generalizing A with
  | nil => rfl
  | cons n ns ih => exact ih (finiteTensor (resolutionTail X n) A)

def tailProductIso (X : FiniteMod R) (ns : List ℕ) {A B : FiniteComplex R}
    (e : A.obj ≅ B.obj) : (tailProduct X A ns).obj ≅ (tailProduct X B ns).obj :=
  eqToIso (tailFunctor_obj X ns A).symm ≪≫
    (tailFunctor X ns).mapIso e ≪≫ eqToIso (tailFunctor_obj X ns B)

def tailProductShiftIso (X : FiniteMod R) (ns : List ℕ) (A : FiniteComplex R) (a : ℕ) :
    (tailProduct X (A.shift a) ns).obj ≅ ((tailProduct X A ns).shift a).obj := by
  induction ns generalizing A with
  | nil => exact Iso.refl _
  | cons n ns ih =>
    exact tailProductIso X ns
      (A := finiteTensor (resolutionTail X n) (A.shift a))
      (B := (finiteTensor (resolutionTail X n) A).shift a)
      (CochainComplex.mapBifunctorShift₂Iso _ _ (curriedTensor (ModuleCat R)) (a:ℤ)) ≪≫
      ih (finiteTensor (resolutionTail X n) A)

theorem tailProduct_append (X : FiniteMod R) (A : FiniteComplex R)
    (ns ms : List ℕ) : tailProduct X A (ns++ms) = tailProduct X (tailProduct X A ns) ms := by
  induction ns generalizing A with
  | nil => rfl
  | cons n ns ih => exact ih _

theorem tailProduct_free (X : FiniteMod R) (A : FiniteComplex R)
    (hA : ∀ i, Module.Free R (A.obj.X i)) (ns : List ℕ) (i : ℤ) :
    Module.Free R ((tailProduct X A ns).obj.X i) := by
  induction ns generalizing A with
  | nil => exact hA i
  | cons n ns ih =>
    exact ih (finiteTensor (resolutionTail X n) A)
      (free_tensor _ _ (resolutionTail_free X n) hA)

theorem tailProduct_minimal (X : FiniteMod R) (A : FiniteComplex R)
    (hA : MinimalComplex A.obj) (ns : List ℕ) :
    MinimalComplex (tailProduct X A ns).obj := by
  induction ns generalizing A with
  | nil => exact hA
  | cons n ns ih => exact ih _ (minimalComplex_tensor _ _ (resolutionTail_minimal X n) hA)

abbrev advance (X : FiniteMod R) (A : FiniteComplex R) (n : ℕ) : FiniteComplex R :=
  (finiteTensor (resolutionHead X n) A).shift 1

theorem advance_free (X : FiniteMod R) (A : FiniteComplex R)
    (hA : ∀ i, Module.Free R (A.obj.X i)) (n : ℕ) (i : ℤ) :
    Module.Free R ((advance X A n).obj.X i) :=
  free_tensor _ _ (resolutionHead_free X n) hA (i+1)

theorem advance_minimal (X : FiniteMod R) (A : FiniteComplex R)
    (hA : MinimalComplex A.obj) (n : ℕ) : MinimalComplex (advance X A n).obj :=
  minimalComplex_shift _ (minimalComplex_tensor _ _ (resolutionHead_minimal X n) hA) 1

abbrev middleProduct (X : FiniteMod R) (A : FiniteComplex R) (ns : List ℕ) : FiniteComplex R :=
  tailProduct X (finiteTensor X.freeCpx.toFiniteComplex A) ns

-- Map the genuine degreewise split sequence through the actual tensor
-- functors; replacing one factor by the head never alters any other factor.
/-- Tensor on the left by every remaining tail, preserving each
degreewise splitting. -/
def mapTailSequence (X : FiniteMod R) (S : ShortComplex (Cpx R)) :
    List ℕ → ShortComplex (Cpx R)
  | [] => S
  | n::ns => mapTailSequence X (S.map (leftFunctor (resolutionTail X n).obj)) ns

def mapTailSplit (X : FiniteMod R) (S : ShortComplex (Cpx R))
    (s : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting) (ns : List ℕ) :
    ∀ i, ((mapTailSequence X S ns).map (HomologicalComplex.eval _ _ i)).Splitting := by
  induction ns generalizing S with
  | nil => exact s
  | cons n ns ih =>
    exact ih _ (splitLeft (resolutionTail X n).obj S s)

-- These three equalities are proved from the recursion, not assumed.
theorem mapTailSequence_X₁ (X : FiniteMod R) (S : ShortComplex (Cpx R))
    (A : FiniteComplex R) (h : S.X₁=A.obj) (ns : List ℕ) :
    (mapTailSequence X S ns).X₁=(tailProduct X A ns).obj := by
  induction ns generalizing S A with
  | nil => exact h
  | cons n ns ih => apply ih; exact congrArg (tensor (resolutionTail X n).obj) h

theorem mapTailSequence_X₂ (X : FiniteMod R) (S : ShortComplex (Cpx R))
    (A : FiniteComplex R) (h : S.X₂=A.obj) (ns : List ℕ) :
    (mapTailSequence X S ns).X₂=(tailProduct X A ns).obj := by
  induction ns generalizing S A with
  | nil => exact h
  | cons n ns ih => apply ih; exact congrArg (tensor (resolutionTail X n).obj) h

theorem mapTailSequence_X₃ (X : FiniteMod R) (S : ShortComplex (Cpx R))
    (A : FiniteComplex R) (h : S.X₃=A.obj) (ns : List ℕ) :
    (mapTailSequence X S ns).X₃=(tailProduct X A ns).obj := by
  induction ns generalizing S A with
  | nil => exact h
  | cons n ns ih => apply ih; exact congrArg (tensor (resolutionTail X n).obj) h

abbrev cutSequence (X : FiniteMod R) (A : FiniteComplex R) (n : ℕ) (ns : List ℕ) :=
  mapTailSequence X ((resolutionCutSequence X n).map (rightFunctor A.obj)) ns

def cutSplit (X : FiniteMod R) (A : FiniteComplex R) (n : ℕ) (ns : List ℕ) :=
  mapTailSplit X _ (splitRight A.obj _ (resolutionCutSplit X n)) ns

def cutHeadIso (X : FiniteMod R) (A : FiniteComplex R) (n : ℕ) (ns : List ℕ) :
    (cutSequence X A n ns).X₁ ≅ (tailProduct X (finiteTensor (resolutionHead X n) A) ns).obj :=
  eqToIso (mapTailSequence_X₁ X _ _ rfl ns)

def cutMiddleIso (X : FiniteMod R) (A : FiniteComplex R) (n : ℕ) (ns : List ℕ) :
    (cutSequence X A n ns).X₂ ≅ (middleProduct X A ns).obj :=
  eqToIso (mapTailSequence_X₂ X _ _ rfl ns)

def cutTailIso (X : FiniteMod R) (A : FiniteComplex R) (n : ℕ) (ns : List ℕ) :
    (cutSequence X A n ns).X₃ ≅ (tailProduct X A (n::ns)).obj :=
  eqToIso (mapTailSequence_X₃ X _ _ rfl ns)

def cutTargetIso (X : FiniteMod R) (A : FiniteComplex R) (n : ℕ) (ns : List ℕ) :
    (cutSequence X A n ns).X₁⟦(1:ℤ)⟧ ≅ (tailProduct X (advance X A n) ns).obj :=
  (_root_.CategoryTheory.shiftFunctor _ (1:ℤ)).mapIso (cutHeadIso X A n ns) ≪≫
    (tailProductShiftIso X ns (finiteTensor (resolutionHead X n) A) 1).symm

/-- A genuine connector in the product, with all shift transports. -/
def cutConnector (X : FiniteMod R) (A : FiniteComplex R) (n : ℕ) (ns : List ℕ) :
    (tailProduct X A (n::ns)).obj ⟶ (tailProduct X (advance X A n) ns).obj :=
  (cutTailIso X A n ns).inv ≫ connector (cutSequence X A n ns) (cutSplit X A n ns) ≫
    (cutTargetIso X A n ns).hom

theorem cutConnector_maximal (X : FiniteMod R) (A : FiniteComplex R)
    (hA : MinimalComplex A.obj) (n : ℕ) (ns : List ℕ) (i : ℤ) :
    MaximalImage ((cutConnector X A n ns).f i) := by
  simp only [cutConnector, HomologicalComplex.comp_f]
  apply maximalImage_precomp
  apply maximalImage_comp
  apply connector_maximal
  let e := cutMiddleIso X A n ns
  have h := tailProduct_minimal X (finiteTensor X.freeCpx.toFiniteComplex A)
    (minimalComplex_tensor _ _ (minimalComplex_resolution X) hA) ns
  intro i j
  have he : (cutSequence X A n ns).X₂.d i j =
      e.hom.f i ≫ (middleProduct X A ns).obj.d i j ≫ e.inv.f j := by
    rw [e.hom.comm_assoc, ← HomologicalComplex.comp_f, e.hom_inv_id,
      HomologicalComplex.id_f, Category.comp_id]
  rw [he]
  exact maximalImage_precomp _ (maximalImage_comp (h i j) _)

end TruthMines.Core.RingTheory.LocalHomological.Codepth
