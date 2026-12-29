module

public import TruthMines.Core.RingTheory.LocalHomological.LengthTheory
public import TruthMines.Core.RingTheory.LocalHomological.MinimalResolution
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing Finset
open ComplexTensor
open TruthMines.Core.CategoryTheory
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem zeroDifferential_of_iso {K L : Cpx R} (e : K ≅ L)
    (h : ∀ i j, L.d i j=0) (i j : ℤ) : K.d i j=0 := by
  apply (cancel_mono (e.hom.f j)).1
  rw [← e.hom.comm, h, comp_zero, zero_comp]

namespace FiniteComplex

theorem cut_zero_d (K : FiniteComplex R) (hK : ∀ i j, K.obj.d i j=0) (n : ℕ) (i j : ℤ) :
    (K.cut n).obj.d i j=0 := by
  by_cases hi : -(n:ℤ) ≤ i
  · by_cases hj : -(n:ℤ) ≤ j
    · exact (brutalGE_d_eq K.obj (-(n:ℤ)) i j hi hj).trans (by simp [hK])
    · exact (CochainComplex.isZero_of_isStrictlyGE (brutalGE K.obj (-(n:ℤ))) (-(n:ℤ)) j (by omega)).eq_of_tgt _ _
  · exact (CochainComplex.isZero_of_isStrictlyGE (brutalGE K.obj (-(n:ℤ))) (-(n:ℤ)) i (by omega)).eq_of_src _ _

theorem single_shift_d_zero (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (i j : ℤ) : ((single M).shift n).obj.d i j=0 := by
  simp [shift, single, CochainComplex.shiftFunctor_obj_d']

/-- A degreewise splitting becomes an actual chain splitting when all
three differentials vanish. -/
def splitOfZeroD (S : ShortComplex (Cpx R))
    (s : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting)
    (hA : ∀ i j, S.X₁.d i j=0)
    (hB : ∀ i j, S.X₂.d i j=0)
    (hC : ∀ i j, S.X₃.d i j=0) : S.Splitting where
  r := { f := fun i => (s i).r, comm' := by intros; rw [hA,hB,comp_zero,zero_comp] }
  s := { f := fun i => (s i).s, comm' := by intros; rw [hB,hC,comp_zero,zero_comp] }
  f_r := HomologicalComplex.hom_ext _ _ (fun i => (s i).f_r)
  s_g := HomologicalComplex.hom_ext _ _ (fun i => (s i).s_g)
  id := HomologicalComplex.hom_ext _ _ (fun i => (s i).id)

def cutSequence_globalSplit (K : FiniteComplex R) (hK : ∀ i j, K.obj.d i j=0) (n : ℕ) :
    (K.cutSequence n).Splitting :=
  splitOfZeroD (K.cutSequence n) (K.cutSequence_split n)
    (zeroDifferential_of_iso (K.cutSequence_leftIso n) (K.cut_zero_d hK n))
    (K.cut_zero_d hK (n+1))
    (zeroDifferential_of_iso (K.cutSequence_rightIso n) (single_shift_d_zero _ (n+1)))

end FiniteComplex

namespace LengthTheory

variable (F : LengthTheory R)

/-- For a zero-differential complex the true finite cut filtration splits,
so the filtration estimate becomes an equality. -/
theorem zeroDifferential_cut (K : FiniteComplex R) (hK : ∀ i j, K.obj.d i j=0)
    (i : ℤ) (n : ℕ) :
    F.value i (K.cut n) = ∑ j ∈ range (n+1),
      F.value (i-j) (FiniteComplex.single (K.obj.X (-(j:ℤ)))) := by
  induction n with
  | zero =>
    rw [F.iso i (K.cut 0) ((FiniteComplex.single (K.obj.X 0)).shift 0) K.cutZeroIso, F.shift]
    simp
  | succ n ih =>
    let S := K.cutSequence n
    let A := FiniteComplex.ofIso (K.cut n) S.X₁ (K.cutSequence_leftIso n)
    let C := FiniteComplex.ofIso ((FiniteComplex.single (K.obj.X (-((n+1:ℕ):ℤ)))).shift (n+1))
        S.X₃ (K.cutSequence_rightIso n)
    have h := F.splitAdd i A (K.cut (n+1)) C S.f S.g S.zero (K.cutSequence_globalSplit hK n)
    rw [F.iso i A (K.cut n) (K.cutSequence_leftIso n),
      F.iso i C ((FiniteComplex.single (K.obj.X (-((n+1:ℕ):ℤ)))).shift (n+1))
        (K.cutSequence_rightIso n), F.shift, ih] at h
    rw [sum_range_succ]
    exact h

theorem zeroDifferential_value (K : FiniteComplex R) (hK : ∀ i j, K.obj.d i j=0) (i : ℕ) :
    F.value i K = ∑ j ∈ range (i+1),
      F.value ((i:ℤ)-j) (FiniteComplex.single (K.obj.X (-(j:ℤ)))) := by
  have h := F.zeroDifferential_cut K hK (i:ℤ) (i+1)
  rw [F.localIso (i:ℤ) (K.cut (i+1)) K (K.cutMap (i+1))
    (fun j hj => K.cutMap_isIso (i+1) j (by omega)),
    sum_range_succ, F.negative ((i:ℤ)-((i+1:ℕ):ℤ)) (FiniteComplex.single (K.obj.X (-((i+1:ℕ):ℤ)))) (by omega), add_zero] at h
  exact h

end LengthTheory

end TruthMines.Core.RingTheory.LocalHomological
