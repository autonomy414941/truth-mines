module

public import TruthMines.Core.RingTheory.LocalHomological.Codepth.MinimalComplex
public import TruthMines.Core.RingTheory.LocalHomological.ComplexTruncation

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Preadditive _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
open TruthMines.Core.CategoryTheory

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The tail in homological degrees at least n. -/
def resolutionTail (X : FiniteMod R) (n : ℕ) : FiniteComplex R where
  obj := brutalLE X.freeCpx.obj (-(n:ℤ))
  finite i := by
    by_cases hi : i ≤ -(n:ℤ)
    · exact (Module.Finite.equiv_iff (brutalLE_XIso X.freeCpx.obj _ i hi).toLinearEquiv).mpr
        inferInstance
    · letI := ModuleCat.subsingleton_of_isZero
        (CochainComplex.isZero_of_isStrictlyLE (brutalLE X.freeCpx.obj (-(n:ℤ)))
          (-(n:ℤ)) i (by omega))
      infer_instance
  zero i hi := CochainComplex.isZero_of_isStrictlyLE (brutalLE X.freeCpx.obj (-(n:ℤ))) (-(n:ℤ)) i (by omega)

/-- Finite head through homological degree n-1, without an off-by-one
at n=0; the head is then the zero complex. -/
def resolutionHead (X : FiniteMod R) (n : ℕ) : FiniteComplex R where
  obj := brutalGE X.freeCpx.obj (-(n:ℤ)+1)
  finite i := by
    by_cases hi : -(n:ℤ)+1≤ i
    · exact (Module.Finite.equiv_iff (brutalGE_XIso X.freeCpx.obj _ i hi).toLinearEquiv).mpr
        inferInstance
    · letI := ModuleCat.subsingleton_of_isZero
        (CochainComplex.isZero_of_isStrictlyGE (brutalGE X.freeCpx.obj (-(n:ℤ)+1))
          (-(n:ℤ)+1) i (by omega))
      infer_instance
  zero i hi := (X.freeCpx.zero i hi).of_iso (brutalGE_XIso X.freeCpx.obj _ i (by omega))

-- The actual sequence is head → resolution → tail.
abbrev resolutionCutSequence (X : FiniteMod R) (n : ℕ) : ShortComplex (Cpx R) :=
  brutalTruncationShortComplex X.freeCpx.obj (-(n:ℤ))

def resolutionCutSplit (X : FiniteMod R) (n : ℕ) (i : ℤ) :
    ((resolutionCutSequence X n).map (HomologicalComplex.eval _ _ i)).Splitting :=
  brutalTruncationSplitting X.freeCpx.obj (-(n:ℤ)) i

theorem resolutionTail_minimal (X : FiniteMod R) (n : ℕ) :
    MinimalComplex (resolutionTail X n).obj :=
  minimalComplex_brutalLE _ (minimalComplex_resolution X) _

theorem resolutionHead_minimal (X : FiniteMod R) (n : ℕ) :
    MinimalComplex (resolutionHead X n).obj :=
  minimalComplex_brutalGE _ (minimalComplex_resolution X) _

theorem resolutionTail_free (X : FiniteMod R) (n : ℕ) (i : ℤ) :
    Module.Free R ((resolutionTail X n).obj.X i) := by
  by_cases hi : i ≤ -(n:ℤ)
  · letI := freeComplex_term X.freeCpx i
    exact Module.Free.of_equiv (brutalLE_XIso X.freeCpx.obj _ i hi).toLinearEquiv.symm
  · exact free_of_zero _ (CochainComplex.isZero_of_isStrictlyLE (brutalLE X.freeCpx.obj (-(n:ℤ))) (-(n:ℤ)) i (by omega))

theorem resolutionHead_free (X : FiniteMod R) (n : ℕ) (i : ℤ) :
    Module.Free R ((resolutionHead X n).obj.X i) := by
  by_cases hi : -(n:ℤ)+1≤ i
  · letI := freeComplex_term X.freeCpx i
    exact Module.Free.of_equiv (brutalGE_XIso X.freeCpx.obj _ i hi).toLinearEquiv.symm
  · exact free_of_zero _ (CochainComplex.isZero_of_isStrictlyGE (brutalGE X.freeCpx.obj (-(n:ℤ)+1)) (-(n:ℤ)+1) i (by omega))

/-- Restrict the tail to its actual shifted syzygy resolution. The
bidegree n shift has the usual cochain sign; the term isomorphism is
multiplied by (-1)^(n*i). -/
def termTailIsoAt (X : FiniteMod R) (n : ℕ) (i : ℤ) (hi : i ≤ -(n:ℤ))
    (j : ℕ) (hj : -((n+j:ℕ):ℤ)=i) :
    (resolutionTail X n).obj.X i ≅ ((syzygyComplex X n).shift n).obj.X i := by
  have hj' : -(j:ℤ)=i+n := by omega
  exact ((n:ℤ)*i).negOnePow •
    (brutalLE_XIso X.freeCpx.obj _ i hi ≪≫
      (X.complex.extendXIso embeddingDownNat (show embeddingDownNat.f (n+j)=i from hj)) ≪≫
      eqToIso (congrArg FiniteMod.free (X.syzygy_add n j)) ≪≫
      ((X.syzygy n).complex.extendXIso embeddingDownNat
        (show embeddingDownNat.f j=i+n from hj')).symm)

def termTailIso (X : FiniteMod R) (n : ℕ) (i : ℤ) (hi : i ≤ -(n:ℤ)) :
    (resolutionTail X n).obj.X i ≅ ((syzygyComplex X n).shift n).obj.X i :=
  termTailIsoAt X n i hi (-(i+n)).toNat (by omega)

private theorem diff_transport {A B : FiniteMod R} (h : A=B) :
    A.diff 0 ≫ eqToHom (congrArg FiniteMod.free h) =
      eqToHom (congrArg FiniteMod.free (congrArg FiniteMod.next h)) ≫ B.diff 0 := by
  subst B
  simp

@[reassoc] theorem diff_syzygy (X : FiniteMod R) (n j : ℕ) :
    X.diff (n+j) ≫ eqToHom (congrArg FiniteMod.free (X.syzygy_add n j)) =
      eqToHom (congrArg FiniteMod.free (X.syzygy_add n (j+1))) ≫ (X.syzygy n).diff j := by
  exact diff_transport (X.syzygy_add n j)

/-- The signed cochain isomorphism between the genuine brutal tail and
the shifted minimal syzygy resolution. -/
def tailIso (X : FiniteMod R) (n : ℕ) :
    (resolutionTail X n).obj ≅ ((syzygyComplex X n).shift n).obj := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i =>
    if h : i ≤ -(n:ℤ) then termTailIso X n i h else
      (CochainComplex.isZero_of_isStrictlyLE (brutalLE X.freeCpx.obj (-(n:ℤ))) (-(n:ℤ)) i (by omega)).iso
        ((syzygyComplex X n).zero (i+n) (by omega))) ?_
  intro i k hik
  change i+1=k at hik
  by_cases hi : i ≤ -(n:ℤ)
  · by_cases hk : k ≤ -(n:ℤ)
    · symm

      simp only [dite_eq_left hi, dite_eq_left hk]
      let j := (-(k+(n:ℤ))).toNat
      have hj : (-(i+(n:ℤ))).toNat=j+1 := by dsimp [j]; omega
      have hki : embeddingDownNat.f (n+j)=k := by
        change -((n+j:ℕ):ℤ)=k
        dsimp [j]; omega
      have hii : embeddingDownNat.f (n+j+1)=i := by
        change -((n+j+1:ℕ):ℤ)=i
        dsimp [j]; omega
      have hk' : embeddingDownNat.f j=k+n := by
        change -(j:ℤ)=k+n
        dsimp [j]; omega
      have hi' : embeddingDownNat.f (j+1)=i+n := by
        change -((j+1:ℕ):ℤ)=i+n
        dsimp [j]; omega
      have he : termTailIso X n i hi = termTailIsoAt X n i hi (j+1) hii := by
        unfold termTailIso
        congr 1
      rw [he]
      simp only [termTailIso, termTailIsoAt, smul_iso_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
      rw [show (resolutionTail X n).obj.d i k =
        (brutalLE_XIso X.freeCpx.obj _ i hi).hom ≫ X.freeCpx.obj.d i k ≫
          (brutalLE_XIso X.freeCpx.obj _ k hk).inv from brutalLE_d_eq _ _ _ _ hi hk]
      change _ = _ ≫ (((syzygyComplex X n).obj⟦(n:ℤ)⟧).d i k)
      rw [CochainComplex.shiftFunctor_obj_d']
      change _ = _ ≫ ((n:ℤ).negOnePow • (X.syzygy n).freeCpx.obj.d (i+n) (k+n))
      simp only [Linear.comp_units_smul, Linear.units_smul_comp, smul_smul, Category.assoc]
      rw [show (n:ℤ)*k=(n:ℤ)*i+n by rw [← hik]; ring, Int.negOnePow_add]
      rw [show X.freeCpx.obj.d i k = (X.complex.extend embeddingDownNat).d i k from rfl,
        HomologicalComplex.extend_d_eq _ _ hii hki,
        show (X.syzygy n).freeCpx.obj.d (i+n) (k+n) =
          ((X.syzygy n).complex.extend embeddingDownNat).d (i+n) (k+n) from rfl,
        HomologicalComplex.extend_d_eq _ _ hi' hk']
      rw [FiniteMod.complex_d_succ, FiniteMod.complex_d_succ]
      simp only [Iso.inv_hom_id_assoc, Category.assoc]
      -- Both middle differential expressions are identified by naturality.
      simp only [Iso.inv_hom_id_assoc, Category.assoc, ← diff_syzygy_assoc, mul_comm]
    · exact ((syzygyComplex X n).zero (k+n) (by omega)).eq_of_tgt _ _
  · exact (CochainComplex.isZero_of_isStrictlyLE (brutalLE X.freeCpx.obj (-(n:ℤ)))
      (-(n:ℤ)) i (by omega)).eq_of_src _ _

end TruthMines.Core.RingTheory.LocalHomological.Codepth
