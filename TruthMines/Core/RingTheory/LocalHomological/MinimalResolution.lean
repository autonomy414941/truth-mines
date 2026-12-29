module

public import TruthMines.Core.RingTheory.LocalHomological.MinimalCover
public import TruthMines.Core.RingTheory.LocalHomological.Betti
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Module IsLocalRing TensorProduct
open scoped TensorProduct

universe u

/-- Mathlib's full subcategory of finitely generated modules, used as the
input to the native local minimal-resolution construction. -/
abbrev FiniteMod (R : Type u) [CommRing R] := FGModuleCat.{u} R

namespace FiniteMod

variable {R : Type u} [CommRing R]

/-- The underlying native bundled module. -/
abbrev obj (X : FiniteMod R) : ModuleCat.{u} R :=
  (show FGModuleCat.{u} R from X).obj

/-- Construct the finite module using Mathlib's existing full subcategory. -/
abbrev mk (M : ModuleCat.{u} R) (h : Module.Finite R M) : FiniteMod R :=
  ⟨M, h⟩

/-- The actual finiteness property of the underlying module. -/
abbrev finite (X : FiniteMod R) : Module.Finite R X.obj :=
  (show FGModuleCat.{u} R from X).property

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The finite free source of the minimal cover. -/
abbrev free (X : FiniteMod R) : ModuleCat.{u} R :=
  ModuleCat.of R (Fin (coverRank R X.obj) →₀ R)

/-- Its augmentation. -/
def cover (X : FiniteMod R) : X.free ⟶ X.obj :=
  ModuleCat.ofHom (coverMap R X.obj)

theorem cover_surjective (X : FiniteMod R) :
    Function.Surjective X.cover.hom := coverMap_surjective R X.obj

instance (X : FiniteMod R) : Epi X.cover :=
  (ModuleCat.epi_iff_surjective _).mpr X.cover_surjective

/-- The actual kernel of the minimal cover, finite by Noetherianity. -/
def next (X : FiniteMod R) : FiniteMod R :=
  FiniteMod.mk (ModuleCat.of R (LinearMap.ker X.cover.hom)) inferInstance

/-- Its inclusion into the free source. -/
def incl (X : FiniteMod R) : X.next.obj ⟶ X.free :=
  ModuleCat.ofHom (LinearMap.ker X.cover.hom).subtype

theorem incl_cover (X : FiniteMod R) : X.incl ≫ X.cover = 0 := by
  ext x
  exact x.property

theorem incl_injective (X : FiniteMod R) : Function.Injective X.incl.hom :=
  Subtype.val_injective

/-- The native iterated syzygies, starting at X itself. -/
abbrev syzygy (X : FiniteMod R) : ℕ → FiniteMod R
  | 0 => X
  | n+1 => (syzygy X n).next

@[simp] theorem syzygy_zero (X : FiniteMod R) : X.syzygy 0 = X := rfl

@[simp] theorem syzygy_succ (X : FiniteMod R) (n : ℕ) :
    X.syzygy (n+1) = (X.syzygy n).next := rfl

theorem syzygy_add (X : FiniteMod R) (n m : ℕ) :
    X.syzygy (n+m) = (X.syzygy n).syzygy m := by
  induction m with
  | zero => rfl
  | succ m hm =>
    rw [Nat.add_succ, syzygy_succ, hm, syzygy_succ]

abbrev rank (X : FiniteMod R) (n : ℕ) : ℕ := coverRank R (X.syzygy n).obj

abbrev term (X : FiniteMod R) (n : ℕ) : ModuleCat.{u} R := (X.syzygy n).free

/-- The genuine differential of the recursively constructed free resolution. -/
def diff (X : FiniteMod R) (n : ℕ) : X.term (n+1) ⟶ X.term n :=
  (X.syzygy (n+1)).cover ≫ (X.syzygy n).incl

theorem diff_sq (X : FiniteMod R) (n : ℕ) :
    X.diff (n+1) ≫ X.diff n = 0 := by
  change ((X.syzygy (n+1)).next.cover ≫ (X.syzygy (n+1)).incl) ≫
    ((X.syzygy n).next.cover ≫ (X.syzygy n).incl) = 0
  simp only [Category.assoc, ← Category.assoc (X.syzygy (n+1)).incl,
    incl_cover, zero_comp, comp_zero]

abbrev complex (X : FiniteMod R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of X.term X.diff X.diff_sq

@[simp] theorem complex_d_succ (X : FiniteMod R) (n : ℕ) :
    X.complex.d (n+1) n = X.diff n :=
  ChainComplex.of_d X.term X.diff n

@[simp] theorem complex_d_other (X : FiniteMod R) {i j : ℕ} (h : i ≠ j+1) :
    X.complex.d i j = 0 := ChainComplex.of_d_ne X.term X.diff h

theorem exact_diff (X : FiniteMod R) (n : ℕ) :
    Function.Exact (X.diff (n+1)).hom (X.diff n).hom := by
  intro y
  constructor
  · intro hy
    have hy' : (X.syzygy (n+1)).cover y = 0 := by
      apply (X.syzygy n).incl_injective
      change (X.syzygy n).incl ((X.syzygy (n+1)).cover y) =
        (X.syzygy n).incl 0
      rw [map_zero]
      exact hy
    obtain ⟨z,hz⟩ := (X.syzygy (n+2)).cover_surjective ⟨y,hy'⟩
    refine ⟨z, ?_⟩
    exact congrArg Subtype.val hz
  · rintro ⟨z,rfl⟩
    have h := congrArg (fun g : X.term (n+2) ⟶ X.term n => g z) (X.diff_sq n)
    exact h

theorem diff_zero_cover (X : FiniteMod R) : X.diff 0 ≫ X.cover = 0 := by
  change (X.next.cover ≫ X.incl) ≫ X.cover = 0
  rw [Category.assoc, X.incl_cover, comp_zero]

theorem exact_zero_cover (X : FiniteMod R) :
    Function.Exact (X.diff 0).hom X.cover.hom := by
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz⟩ := (X.syzygy 1).cover_surjective ⟨y,hy⟩
    exact ⟨z,congrArg Subtype.val hz⟩
  · rintro ⟨z,rfl⟩
    exact congrArg (fun g : X.term 1 ⟶ X.obj => g z) X.diff_zero_cover

theorem complex_exact_succ (X : FiniteMod R) (n : ℕ) :
    X.complex.ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ x : X.term (n+1), X.complex.d (n+1) n x = 0 →
    ∃ y : X.term (n+1+1), X.complex.d (n+1+1) (n+1) y = x
  intro x hx
  change (X.complex.d (n+1) n).hom x = 0 at hx
  rw [complex_d_succ] at hx
  obtain ⟨y,hy⟩ := (X.exact_diff n x).1 hx
  exact ⟨y, by
    change (X.complex.d (n+1+1) (n+1)).hom y = x
    rw [complex_d_succ]
    exact hy⟩

theorem exact_augmentation (X : FiniteMod R) :
    (ShortComplex.mk ((X.complex).d 1 0) X.cover
      (by rw [show (1 : ℕ) = 0+1 by rfl, complex_d_succ]; exact X.diff_zero_cover)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  exact fun x hx => by
    obtain ⟨y, hy⟩ := (X.exact_zero_cover x).1 hx
    exact ⟨y, by
      change (X.complex.d (0+1) 0).hom y = x
      rw [complex_d_succ]
      exact hy⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual projective resolution supplied to the native left-derived
functor comparison. -/
def resolution (X : FiniteMod R) : ProjectiveResolution X.obj where
  complex := X.complex
  projective n := by
    change Projective (ModuleCat.of R (Fin (X.rank n) →₀ R))
    infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨X.cover, by rw [show (1 : ℕ) = 0+1 by rfl, complex_d_succ]; exact X.diff_zero_cover⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨X.exact_augmentation, inferInstance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [complex]) (by
            simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using
              (ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := X.complex) X.cover
                (by rw [show (1 : ℕ) = 0+1 by rfl, complex_d_succ]; exact X.diff_zero_cover)).symm)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact X.complex_exact_succ n
      · exact ChainComplex.exactAt_succ_single_obj _ _ ⟩

/-- The genuine residue tensor functor on modules. -/
abbrev residueTensor : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R (ResidueField R))

theorem residueTensor_cover_mono (X : FiniteMod R) :
    Mono ((residueTensor (R := R)).map X.cover) := by
  apply (ModuleCat.mono_iff_injective _).2
  exact (coverMap_baseChange_bijective R X.obj).1

/-- Minimality forces every differential to be zero on taking the residue
tensor, including in arbitrary characteristic. -/
theorem residueTensor_incl_zero (X : FiniteMod R) :
    (residueTensor (R := R)).map X.incl = 0 := by
  letI := residueTensor_cover_mono X
  apply (cancel_mono ((residueTensor (R := R)).map X.cover)).1
  rw [← Functor.map_comp, X.incl_cover, Functor.map_zero, zero_comp]

theorem residueTensor_diff_zero (X : FiniteMod R) (n : ℕ) :
    (residueTensor (R := R)).map (X.diff n) = 0 := by
  change (residueTensor (R := R)).map ((X.syzygy n).next.cover ≫ (X.syzygy n).incl) = 0
  rw [Functor.map_comp, residueTensor_incl_zero, comp_zero]

/-- The residue tensor of the whole minimal resolution has zero
differentials. -/
theorem residueComplex_d_zero (X : FiniteMod R) (i j : ℕ) :
    (((residueTensor (R := R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      X.complex).d i j = 0 := by
  change (residueTensor (R := R)).map (X.complex.d i j) = 0
  by_cases h : i = j+1
  · subst h
    rw [complex_d_succ]
    exact X.residueTensor_diff_zero j
  · rw [complex_d_other X h, Functor.map_zero]

/-- Native Tor is computed by the actual zero-differential residue complex
of this minimal resolution. -/
def torTermIso (X : FiniteMod R) (n : ℕ) :
    (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ResidueField R))).obj X.obj) ≅
      (residueTensor (R := R)).obj (X.term n) := by
  let K := ((residueTensor (R := R)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj X.resolution.complex
  refine (X.resolution.isoLeftDerivedObj (residueTensor (R := R)) n) ≪≫ ?_
  change (K.sc n).homology ≅ (K.sc n).X₂
  exact (ShortComplex.LeftHomologyData.ofZeros (K.sc n)
    (X.residueComplex_d_zero _ _) (X.residueComplex_d_zero _ _)).homologyIso

/-- All minimal Betti ranks agree with the finite actual Tor lengths, so no
conversion of infinite length to zero is involved. -/
theorem tor_length (X : FiniteMod R) (n : ℕ) :
    Module.length R
      (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ResidueField R))).obj X.obj) =
      (X.rank n : ℕ∞) := by
  let k := ResidueField R
  let F := Fin (X.rank n) →₀ R
  let e := X.torTermIso n
  have he := (e.toLinearEquiv).length_eq
  rw [he]
  change Module.length R (k ⊗[R] F) = _
  rw [Module.length_eq_of_surjective (R := k) (S := R) (by exact residue_surjective),
    Module.length_eq_finrank, Module.finrank_tensorProduct, Module.finrank_self,
    Module.finrank_finsupp_self, one_mul, Fintype.card_fin]

/-- Once a minimal free rank vanishes, all later free ranks vanish,
by Nakayama and the actual kernel construction. -/
theorem rank_zero_succ (X : FiniteMod R) (n : ℕ) (h : X.rank n=0) :
    X.rank (n+1)=0 := by
  let Y := X.syzygy n
  have hY : coverRank R Y.obj=0 := h
  haveI : Subsingleton (Fin (coverRank R Y.obj) →₀ R) := by
    rw [hY]
    infer_instance
  haveI : Subsingleton Y.next.obj := by
    change Subsingleton (LinearMap.ker Y.cover.hom)
    infer_instance
  exact (coverRank_zero_iff R Y.next.obj).2 inferInstance

theorem rank_zero_tail (X : FiniteMod R) (N : ℕ) (h : X.rank N=0) :
    ∀ n≥N, X.rank n=0 := by
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => exact h
  | succ j ih =>
    exact X.rank_zero_succ (N+j) (ih (by omega))

/-- The native Tor-length Betti sequence is finite and equals the rank
of the chosen minimal resolution in each degree. -/
theorem bettiLength_eq_rank (X : FiniteMod R) (n : ℕ) :
    bettiLength R X.obj n = (X.rank n : ℕ∞) :=
  X.tor_length n

theorem betti_eq_rank (X : FiniteMod R) (n : ℕ) :
    betti R X.obj n = X.rank n := by
  simp only [betti, X.bettiLength_eq_rank, ENat.toNat_natCast]

end FiniteMod

end TruthMines.Core.RingTheory.LocalHomological
