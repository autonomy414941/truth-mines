module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CovectorBaseChange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulConormal
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Augmenting a native Koszul complex to its quotient module

The first differential maps onto the defining ideal. Positive exactness
then suffices for an ordinary projective resolution, without requiring a
noetherian ring or a free generator module.
-/

@[expose] public section

noncomputable section

open CategoryTheory TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable {D B V : Type u} [CommRing D] [CommRing B] [AddCommGroup V] [Module D V]

/-- The quotient module with the original coefficient action. -/
abbrev quotientModule (g : D →+* B) : ModuleCat.{u} D :=
  (ModuleCat.restrictScalars g).obj (ModuleCat.of B B)

/-- The augmentation from exterior degree zero to the quotient. -/
def covectorAugmentation (g : D →+* B) (f : V →ₗ[D] D) :
    (covectorComplex f).X 0 ⟶ quotientModule g := by
  change ModuleCat.of D (⋀[D]^0 V) ⟶ quotientModule g
  exact ModuleCat.ofHom (X := ModuleCat.of D (⋀[D]^0 V)) (Y := quotientModule g)
    { toFun := fun x => (show quotientModule g from g (exteriorPower.zeroEquiv D V x))
      map_add' := by
        intro x y
        change g (exteriorPower.zeroEquiv D V
          ((show (⋀[D]^0 V) from x) + (show (⋀[D]^0 V) from y))) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun a x => by
        change g (exteriorPower.zeroEquiv D V (a • (show (⋀[D]^0 V) from x))) =
          g a * g (exteriorPower.zeroEquiv D V x)
        rw [map_smul, smul_eq_mul, map_mul] }

@[simp] theorem covectorAugmentation_apply (g : D →+* B) (f : V →ₗ[D] D)
    (x : ⋀[D]^0 V) :
    covectorAugmentation g f x = g (exteriorPower.zeroEquiv D V x) := rfl

theorem covectorAugmentation_d (g : D →+* B) (f : V →ₗ[D] D)
    (h : ∀ v, g (f v) = 0) :
    (covectorComplex f).d 1 0 ≫ covectorAugmentation g f = 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, covectorComplex_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (⋀[D]^1 V) at x
  change g (exteriorPower.zeroEquiv D V (contract f 0 x)) = 0
  rw [zeroEquiv_contract_one, h]

theorem covectorAugmentation_exact (g : D →+* B) (f : V →ₗ[D] D)
    (h : LinearMap.range f = RingHom.ker g) :
    Function.Exact (contract f 0) (covectorAugmentation g f) := by
  intro x
  change g (exteriorPower.zeroEquiv D V x) = 0 ↔ x ∈ Set.range (contract f 0)
  constructor
  · intro hx
    have hh : exteriorPower.zeroEquiv D V x ∈ LinearMap.range f := h.symm ▸ hx
    obtain ⟨v, hv⟩ := hh
    refine ⟨(exteriorPower.oneEquiv D V).symm v, ?_⟩
    apply (exteriorPower.zeroEquiv D V).injective
    rw [zeroEquiv_contract_one, LinearEquiv.apply_symm_apply, hv]
  · rintro ⟨v, rfl⟩
    rw [zeroEquiv_contract_one]
    exact (h ▸ LinearMap.mem_range_self f _ : _ ∈ RingHom.ker g)

theorem covectorAugmentation_surjective (g : D →+* B) (f : V →ₗ[D] D)
    (hg : Function.Surjective g) : Function.Surjective (covectorAugmentation g f) := by
  intro x
  obtain ⟨b, hb⟩ := hg (show B from x)
  exact ⟨(exteriorPower.zeroEquiv D V).symm b, by
    rw [covectorAugmentation_apply, LinearEquiv.apply_symm_apply, hb]⟩

private theorem covectorAugmentation_shortExact (g : D →+* B) (f : V →ₗ[D] D)
    (hI : LinearMap.range f = RingHom.ker g) (h : ∀ v, g (f v) = 0) :
    (ShortComplex.mk ((covectorComplex f).d 1 0) (covectorAugmentation g f)
      (covectorAugmentation_d g f h)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((covectorComplex f).d 1 0) (covectorAugmentation g f)
  rw [show (1 : ℕ) = 0 + 1 from rfl, covectorComplex_d]
  exact covectorAugmentation_exact g f hI

/-- A positively exact Koszul complex augmented to its degree-zero
quotient is a projective resolution if the generators are projective. -/
def covectorResolution (g : D →+* B) (f : V →ₗ[D] D) [Module.Projective D V]
    (hg : Function.Surjective g) (hI : LinearMap.range f = RingHom.ker g)
    (hex : ∀ n, Function.Exact (contract f (n + 1)) (contract f n)) :
    ProjectiveResolution (quotientModule g) where
  complex := covectorComplex f
  projective n := by
    change Projective (ModuleCat.of D (⋀[D]^n V))
    let : Module.Projective D (⋀[D]^n V) := exteriorPower_projective D V n
    infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨covectorAugmentation g f, covectorAugmentation_d g f
      (fun v => (hI ▸ LinearMap.mem_range_self f v : _ ∈ RingHom.ker g))⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        let h : ∀ v, g (f v) = 0 :=
          fun v => (hI ▸ LinearMap.mem_range_self f v : _ ∈ RingHom.ker g)
        exact (ShortComplex.exact_and_epi_g_iff_of_iso
          (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
            (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
              ChainComplex.toSingle₀Equiv_symm_apply_f_zero]))).2
          ⟨covectorAugmentation_shortExact g f hI h,
            (ModuleCat.epi_iff_surjective _).mpr (covectorAugmentation_surjective g f hg)⟩
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
          ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
        change Function.Exact ((covectorComplex f).d ((n + 1) + 1) (n + 1))
          ((covectorComplex f).d (n + 1) n)
        rw [covectorComplex_d, covectorComplex_d]
        exact hex n
      · exact ChainComplex.exactAt_succ_single_obj _ n⟩

/-- A positively resolved quotient known to have this Koszul complex
has precisely the covector image as its defining ideal. -/
theorem range_of_covector_resolution (g : D →+* B) (f : V →ₗ[D] D)
    (P : ProjectiveResolution (quotientModule g)) (e : P.complex ≅ covectorComplex f) :
    LinearMap.range f = RingHom.ker g := by
  let e₁ : P.complex.X 1 ≃ₗ[D] (⋀[D]^1 V) :=
    (HomologicalComplex.Hom.isoApp e 1).toLinearEquiv
  let e₀ : P.complex.X 0 ≃ₗ[D] (⋀[D]^0 V) :=
    (HomologicalComplex.Hom.isoApp e 0).toLinearEquiv
  let l : (⋀[D]^0 V) →ₗ[D] quotientModule g := (P.π.f 0).hom.comp e₀.symm.toLinearMap
  have hp : Function.Exact (P.complex.d 1 0).hom (P.π.f 0).hom := by
    have hh := P.exact₀
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hh
    exact hh
  have hex : Function.Exact (contract f 0) l := by
    refine (Function.Exact.iff_of_ladder_linearEquiv
      (e₁ := e₁) (e₂ := e₀) (e₃ := LinearEquiv.refl _ _) ?_ ?_).mpr hp
    · apply LinearMap.ext
      intro x
      have hh := e.hom.comm 1 0
      rw [show (1 : ℕ) = 0 + 1 from rfl, covectorComplex_d] at hh
      exact congrArg (fun t : P.complex.X 1 ⟶ (covectorComplex f).X 0 => t x) hh
    · apply LinearMap.ext
      intro x
      change (P.π.f 0) (e₀.symm (e₀ x)) = (P.π.f 0) x
      rw [e₀.symm_apply_apply]
  have hsurj : Function.Surjective l := by
    have hp' : Function.Surjective (P.π.f 0) := (ModuleCat.epi_iff_surjective _).mp inferInstance
    exact hp'.comp e₀.symm.surjective
  let z := (exteriorPower.zeroEquiv D V).symm 1
  let b : B := l z
  have hb (x : ⋀[D]^0 V) : (show B from l x) = g (exteriorPower.zeroEquiv D V x) * b := by
    have hx : x = (exteriorPower.zeroEquiv D V x) • z := by
      apply (exteriorPower.zeroEquiv D V).injective
      simp [z]
    conv_lhs => rw [hx]
    exact map_smul l _ _
  obtain ⟨y, hy⟩ := hsurj (show quotientModule g from (1 : B))
  have hu : IsUnit b := isUnit_iff_exists.mpr
    ⟨g (exteriorPower.zeroEquiv D V y), by rw [mul_comm, ← hb, hy], by rw [← hb, hy]⟩
  ext x : 1
  constructor
  · rintro ⟨v, rfl⟩
    let y := (exteriorPower.oneEquiv D V).symm v
    have hy' : l (contract f 0 y) = 0 := (hex _).mpr ⟨y, rfl⟩
    change (show B from l (contract f 0 y)) = 0 at hy'
    rw [hb, zeroEquiv_contract_one, LinearEquiv.apply_symm_apply] at hy'
    exact hu.mul_right_cancel (by simpa using hy')
  · intro hx
    let z' := (exteriorPower.zeroEquiv D V).symm x
    have hz : l z' = 0 := by
      change (show B from l z') = 0
      rw [hb, LinearEquiv.apply_symm_apply, RingHom.mem_ker.mp hx, zero_mul]
    rcases (hex z').mp hz with ⟨v, hv⟩
    refine ⟨exteriorPower.oneEquiv D V v, ?_⟩
    rw [← zeroEquiv_contract_one, hv, LinearEquiv.apply_symm_apply]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
