module

public import TruthMines.Core.RingTheory.LocalHomological.HomologyBasics
public import TruthMines.Core.RingTheory.LocalHomological.ProfileRecurrence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape Finset
open ComplexTensor HomologyBasics

universe u

variable {R : Type u} [CommRing R]

/-- Numerical length functions on actual finite connective complexes.
The laws used in iterating the average are listed explicitly; below they
will be established for genuine Koszul homology and preserved at every
iteration. These are internal proof data, not hypotheses of the result. -/
structure LengthTheory (R : Type u) [CommRing R] where
  value : ℤ → FiniteComplex R → ℝ
  nonneg (i : ℤ) (K : FiniteComplex R) : 0 ≤ value i K
  negative (i : ℤ) (K : FiniteComplex R) (hi : i<0) : value i K=0
  iso (i : ℤ) (K L : FiniteComplex R) (e : K.obj ≅ L.obj) : value i K=value i L
  shift (i : ℤ) (K : FiniteComplex R) (a : ℕ) : value i (K.shift a)=value (i-a) K
  sum {I : Type} [Fintype I] (i : ℤ) (K : I → FiniteComplex R) :
    value i (FiniteComplex.sum K)=∑ j, value i (K j)
  localIso (i : ℤ) (K L : FiniteComplex R) (f : K.obj ⟶ L.obj)
    (hf : ∀ j, -i-1≤j → IsIso (f.f j)) : value i K=value i L
  acyclic (i : ℤ) (K : FiniteComplex R) (hK : ∀ j, IsZero (K.obj.homology j)) :
    value i K=0
  triangle (i : ℤ) (K L M : FiniteComplex R)
    (f : K.obj ⟶ L.obj) (g : L.obj ⟶ M.obj) (h : f≫g=0)
    (s : ∀ j, ((ShortComplex.mk f g h).map (HomologicalComplex.eval _ _ j)).Splitting) :
    value i L ≤ value i K+value i M ∧
      value i K ≤ value (i+1) M+value i L ∧
      value i M ≤ value i L+value (i-1) K
  splitAdd (i : ℤ) (K L M : FiniteComplex R)
    (f : K.obj ⟶ L.obj) (g : L.obj ⟶ M.obj) (h : f≫g=0)
    (s : (ShortComplex.mk f g h).Splitting) :
    value i L = value i K+value i M

namespace LengthTheory

variable (F : LengthTheory R)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Quasi-isomorphism invariance follows from the actual acyclic cone and
its degreewise split sequence, without asserting that the underlying
complexes are chain-isomorphic. -/
theorem quasiIso (i : ℤ) (K L : FiniteComplex R) (f : K.obj ⟶ L.obj) [QuasiIso f] :
    F.value i K = F.value i L := by
  let M := FiniteComplex.cone f
  let S := FiniteComplex.coneSequence f
  have h := F.triangle i L M (K.shift 1) S.f S.g S.zero (FiniteComplex.coneSequence_split f)
  have h' := F.triangle (i+1) L M (K.shift 1) S.f S.g S.zero (FiniteComplex.coneSequence_split f)
  have hz : ∀ j, F.value j M=0 := fun j =>
    F.acyclic j M (FiniteComplex.cone_acyclic f)
  have h₁ := h.2.1
  have h₂ := h'.2.2
  rw [F.shift, hz] at h₁ h₂
  have hi : i+1-(1:ℕ)=i := by omega
  have hi' : i+1-1=i := by omega
  simp only [Nat.cast_one, hi', zero_add,add_zero] at h₁ h₂
  exact le_antisymm h₂ h₁

/-- Tensoring a free point factor gives its number of copies, in the
genuine shifted degree. -/
theorem freePoint (P : FiniteFreeComplex R) (W : FiniteComplex R) (i : ℤ) (j : ℕ) :
    F.value i (finiteTensor ((FiniteComplex.single (P.obj.X (-(j:ℤ)))).shift j) W) =
      (P.rank j : ℝ)*F.value (i-j) W := by
  let A := FiniteComplex.single (FiniteComplex.freeModule R (P.rank j))
  let B := FiniteComplex.single (P.obj.X (-(j:ℤ)))
  let e := (_root_.CategoryTheory.shiftFunctor (Cpx R) (j:ℤ)).mapIso
    ((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).mapIso (P.termIso j))
  rw [F.iso i (finiteTensor (B.shift j) W) (finiteTensor (A.shift j) W)
      ((rightFunctor W.obj).mapIso e),
    F.iso i (finiteTensor (A.shift j) W) ((finiteTensor A W).shift j)
      (CochainComplex.mapBifunctorShift₁Iso A.obj W.obj (curriedTensor (ModuleCat R)) (j:ℤ)),
    F.shift,
    F.iso (i-j) (finiteTensor A W) (FiniteComplex.sum (fun _ : Fin (P.rank j) => W))
      (freeSingleTensorIso W (P.rank j)), F.sum]
  simp

/-- Finite filtration by true terms of a free complex bounds the length
on a tensor product. The zeroth cut starts with a point factor, and each
later cut adjoins its genuine shifted free term. -/
theorem cutBound (P : FiniteFreeComplex R) (W : FiniteComplex R) (i : ℤ) (n : ℕ) :
    F.value i (finiteTensor (P.toFiniteComplex.cut n) W) ≤
      ∑ j ∈ range (n+1), (P.rank j : ℝ)*F.value (i-j) W := by
  let K := P.toFiniteComplex
  induction n with
  | zero =>
    rw [F.iso i (finiteTensor (K.cut 0) W)
      (finiteTensor ((FiniteComplex.single (P.obj.X 0)).shift 0) W)
      ((rightFunctor W.obj).mapIso K.cutZeroIso)]
    simpa using (F.freePoint P W i 0).le
  | succ n ih =>
    let S := K.cutSequence n
    let A := FiniteComplex.ofIso (K.cut n) S.X₁ (K.cutSequence_leftIso n)
    let C := FiniteComplex.ofIso
      ((FiniteComplex.single (P.obj.X (-((n+1:ℕ):ℤ)))).shift (n+1))
      S.X₃ (K.cutSequence_rightIso n)
    let T := S.map (rightFunctor W.obj)
    have h := (F.triangle i (finiteTensor A W) (finiteTensor (K.cut (n+1)) W)
      (finiteTensor C W) T.f T.g T.zero
      (splitRight W.obj S (K.cutSequence_split n))).1
    rw [F.iso i (finiteTensor A W) (finiteTensor (K.cut n) W)
      ((rightFunctor W.obj).mapIso (K.cutSequence_leftIso n)),
      F.iso i (finiteTensor C W)
        (finiteTensor ((FiniteComplex.single (P.obj.X (-((n+1:ℕ):ℤ)))).shift (n+1)) W)
        ((rightFunctor W.obj).mapIso (K.cutSequence_rightIso n)),
      F.freePoint] at h
    rw [sum_range_succ]
    exact h.trans (add_le_add ih le_rfl)

/-- Only the cut through the incoming differential at degree i+1 is
needed in homological degree i; its last point contribution vanishes
by connectiveness. -/
theorem tensorBound (P : FiniteFreeComplex R) (W : FiniteComplex R) (i : ℕ) :
    F.value i (finiteTensor P.toFiniteComplex W) ≤
      ∑ j ∈ range (i+1), (P.rank j : ℝ)*F.value ((i:ℤ)-j) W := by
  let K := P.toFiniteComplex
  have h := F.cutBound P W (i:ℤ) (i+1)
  have he := F.localIso (i:ℤ) (finiteTensor (K.cut (i+1)) W) (finiteTensor K W)
    (map (K.cutMap (i+1)) (𝟙 W.obj))
    (fun j hj => localIsoRight W _ (-((i+1:ℕ):ℤ)) (K.cutMap_isIso (i+1)) j (by omega))
  rw [he, sum_range_succ, F.negative ((i:ℤ)-((i+1:ℕ):ℤ)) W (by omega), mul_zero, add_zero] at h
  exact h

end LengthTheory

end TruthMines.Core.RingTheory.LocalHomological
