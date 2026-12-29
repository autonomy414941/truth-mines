module

public import TruthMines.Results.LocalBettiGrowth.MinimalCover
public import TruthMines.Results.LocalBettiGrowth.Statement
public import TruthMines.Core.RingTheory.LocalHomological.MinimalResolution

@[expose] public noncomputable section

namespace TruthMines.Results.LocalBettiGrowth

universe u

/-- Compatibility abbreviation for finite native modules with their
minimal free resolutions in Core. -/
abbrev FiniteMod (R : Type u) [CommRing R] := TruthMines.Core.RingTheory.LocalHomological.FiniteMod R

namespace FiniteMod

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Module IsLocalRing TensorProduct
open scoped TensorProduct

variable {R : Type u} [CommRing R]

abbrev mk (obj : ModuleCat.{u} R) (finite : Module.Finite R obj) : FiniteMod R := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.mk obj finite
abbrev obj (X : FiniteMod R) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.obj X
abbrev finite (X : FiniteMod R) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.finite X

variable [IsLocalRing R] [IsNoetherianRing R]

abbrev free (X : FiniteMod R) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.free X

abbrev cover (X : FiniteMod R) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.cover X

theorem cover_surjective (X : FiniteMod R) :
    Function.Surjective X.cover.hom :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.cover_surjective X

abbrev next (X : FiniteMod R) : FiniteMod R := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.next X

abbrev incl (X : FiniteMod R) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.incl X

theorem incl_cover (X : FiniteMod R) : X.incl ≫ X.cover = 0 :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.incl_cover X

theorem incl_injective (X : FiniteMod R) : Function.Injective X.incl.hom :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.incl_injective X

abbrev syzygy (X : FiniteMod R) : ℕ → FiniteMod R := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.syzygy X

@[simp] theorem syzygy_zero (X : FiniteMod R) : X.syzygy 0 = X :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.syzygy_zero X

@[simp] theorem syzygy_succ (X : FiniteMod R) (n : ℕ) :
    X.syzygy (n+1) = (X.syzygy n).next :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.syzygy_succ X n

theorem syzygy_add (X : FiniteMod R) (n m : ℕ) :
    X.syzygy (n+m) = (X.syzygy n).syzygy m :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.syzygy_add X n m

abbrev rank (X : FiniteMod R) (n : ℕ) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.rank X n

abbrev term (X : FiniteMod R) (n : ℕ) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.term X n

abbrev diff (X : FiniteMod R) (n : ℕ) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.diff X n

theorem diff_sq (X : FiniteMod R) (n : ℕ) :
    X.diff (n+1) ≫ X.diff n = 0 :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.diff_sq X n

abbrev complex (X : FiniteMod R) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.complex X

@[simp] theorem complex_d_succ (X : FiniteMod R) (n : ℕ) :
    X.complex.d (n+1) n = X.diff n :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.complex_d_succ X n

@[simp] theorem complex_d_other (X : FiniteMod R) {i j : ℕ} (h : i ≠ j+1) :
    X.complex.d i j = 0 :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.complex_d_other X h

theorem diff_zero_cover (X : FiniteMod R) : X.diff 0 ≫ X.cover = 0 :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.diff_zero_cover X

theorem exact_zero_cover (X : FiniteMod R) :
    Function.Exact (X.diff 0).hom X.cover.hom :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.exact_zero_cover X

abbrev resolution (X : FiniteMod R) := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.resolution X

abbrev residueTensor := TruthMines.Core.RingTheory.LocalHomological.FiniteMod.residueTensor (R := R)

theorem residueTensor_incl_zero (X : FiniteMod R) :
    (residueTensor (R := R)).map X.incl = 0 :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.residueTensor_incl_zero X

theorem residueTensor_diff_zero (X : FiniteMod R) (n : ℕ) :
    (residueTensor (R := R)).map (X.diff n) = 0 :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.residueTensor_diff_zero X n

theorem residueComplex_d_zero (X : FiniteMod R) (i j : ℕ) :
    (((residueTensor (R := R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      X.complex).d i j = 0 :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.residueComplex_d_zero X i j

theorem tor_length (X : FiniteMod R) (n : ℕ) :
    Module.length R
      (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ResidueField R))).obj X.obj) =
      (X.rank n : ℕ∞) :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.tor_length X n

theorem rank_zero_succ (X : FiniteMod R) (n : ℕ) (h : X.rank n=0) :
    X.rank (n+1)=0 :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.rank_zero_succ X n h

theorem rank_zero_tail (X : FiniteMod R) (N : ℕ) (h : X.rank N=0) :
    ∀ n≥N, X.rank n=0 :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.rank_zero_tail X N h

theorem bettiLength_eq_rank (X : FiniteMod R) (n : ℕ) :
    bettiLength R X.obj n = (X.rank n : ℕ∞) :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.bettiLength_eq_rank X n

theorem betti_eq_rank (X : FiniteMod R) (n : ℕ) :
    betti R X.obj n = X.rank n :=
  TruthMines.Core.RingTheory.LocalHomological.FiniteMod.betti_eq_rank X n

export TruthMines.Core.RingTheory.LocalHomological.FiniteMod (exact_diff exact_augmentation torTermIso complex_exact_succ residueTensor_cover_mono)

end FiniteMod

end TruthMines.Results.LocalBettiGrowth
