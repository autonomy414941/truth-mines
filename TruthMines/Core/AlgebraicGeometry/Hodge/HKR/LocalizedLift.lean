module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SmoothDiagonalLift
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.EnvelopeLocalization
public import Mathlib.RingTheory.Localization.Algebra

/-!
# The lifted global covector on an open containing the diagonal

After inverting the denominator produced by the determinant trick,
the global projective covector generates the kernel of the actual
multiplication map, not just its reduction modulo the ideal square.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

section CoefficientExtension

variable {D U V : Type u} [CommRing D] [CommRing U] [Algebra D U]
  [AddCommGroup V] [Module D V]

/-- The image ideal of the extended covector is the extension of its image ideal. -/
theorem range_extendCovector (f : V →ₗ[D] D) :
    LinearMap.range (extendCovector U f) =
      Ideal.map (algebraMap D U) (LinearMap.range f : Ideal D) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [extendCovector_tmul, mul_comm]
      exact Ideal.mul_mem_left _ u
        (Ideal.mem_map_of_mem _ (LinearMap.mem_range_self f v))
    | add x y hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  · change Ideal.map (algebraMap D U) (LinearMap.range f : Ideal D) ≤
      (LinearMap.range (extendCovector U f) : Ideal U)
    rw [Ideal.map_le_iff_le_comap]
    rintro _ ⟨v, rfl⟩
    exact ⟨1 ⊗ₜ[D] v, by rw [extendCovector_tmul, mul_one]⟩

end CoefficientExtension

section LocalizedKernel

variable {D B : Type u} [CommRing D] [CommRing B] (g : D →+* B)
  (s : D) (hs : IsUnit (g s))

/-- The kernel extends under a principal localization whose denominator
already acts as a unit on the target. -/
theorem ker_away_lift :
    RingHom.ker (IsLocalization.Away.lift (S := Localization.Away s) s hs) =
      Ideal.map (algebraMap D (Localization.Away s)) (RingHom.ker g) := by
  ext u
  obtain ⟨x, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) u
  rw [RingHom.mem_ker, IsLocalization.mk'_mem_map_algebraMap_iff]
  let ρ := IsLocalization.Away.lift (S := Localization.Away s) s hs
  have hu (y : Submonoid.powers s) : IsUnit (g y) := by
    obtain ⟨n, hn⟩ := y.2
    rw [← hn, map_pow]
    exact hs.pow n
  have hcomp (y : D) : ρ (algebraMap D (Localization.Away s) y) = g y :=
    IsLocalization.Away.lift_eq s hs y
  have hρ : ρ (IsLocalization.mk' (Localization.Away s) x t) * g t = g x := by
    simpa only [map_mul, hcomp] using
      congrArg ρ (IsLocalization.mk'_spec (Localization.Away s) x t)
  constructor
  · intro hx
    refine ⟨1, (Submonoid.powers s).one_mem, ?_⟩
    rw [one_mul, RingHom.mem_ker]
    change ρ (IsLocalization.mk' (Localization.Away s) x t) = 0 at hx
    rw [← hρ, hx, zero_mul]
  · rintro ⟨y, hys, hy⟩
    have hx : g x = 0 := by
      rw [RingHom.mem_ker, map_mul] at hy
      exact (hu ⟨y, hys⟩).mul_left_cancel (by simpa using hy)
    exact (hu t).mul_right_cancel (by simpa [hx] using hρ)

end LocalizedKernel

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

theorem diagonalDenominator_maps_one {s : Envelope R A}
    (hs : s - 1 ∈ KaehlerDifferential.ideal R A) :
    multiplication R A s = 1 := by
  change multiplication R A (s - 1) = 0 at hs
  simpa only [map_sub, map_one, sub_eq_zero] using hs

/-- The multiplication map on the principal open containing the diagonal. -/
abbrev liftedMultiplication (s : Envelope R A)
    (hs : s - 1 ∈ KaehlerDifferential.ideal R A) : Localization.Away s →+* A :=
  IsLocalization.Away.lift (g := multiplication R A) s
    (by rw [diagonalDenominator_maps_one R A hs]; exact isUnit_one)

@[simp] theorem liftedMultiplication_comp (s : Envelope R A)
    (hs : s - 1 ∈ KaehlerDifferential.ideal R A) :
    (liftedMultiplication R A s hs).comp (algebraMap (Envelope R A) (Localization.Away s)) =
      multiplication R A :=
  IsLocalization.Away.lift_comp _ _

theorem liftedMultiplication_surjective (s : Envelope R A)
    (hs : s - 1 ∈ KaehlerDifferential.ideal R A) :
    Function.Surjective (liftedMultiplication R A s hs) := by
  intro x
  obtain ⟨y, rfl⟩ := multiplication_surjective R A x
  exact ⟨algebraMap (Envelope R A) (Localization.Away s) y,
    RingHom.congr_fun (liftedMultiplication_comp R A s hs) y⟩

variable [Algebra.FormallySmooth R A]

theorem localizedDiagonalLift_range (s : Envelope R A)
    (hs : s - 1 ∈ KaehlerDifferential.ideal R A)
    (hgen : ∀ x ∈ KaehlerDifferential.ideal R A, s * x ∈ LinearMap.range (diagonalLift R A)) :
    LinearMap.range (extendCovector (Localization.Away s) (diagonalLift R A)) =
      RingHom.ker (liftedMultiplication R A s hs) := by
  rw [range_extendCovector]
  unfold liftedMultiplication
  rw [ker_away_lift]
  let I := KaehlerDifferential.ideal R A
  let J : Ideal (Envelope R A) := LinearMap.range (diagonalLift R A)
  let ρ := algebraMap (Envelope R A) (Localization.Away s)
  change J.map ρ = I.map ρ
  apply le_antisymm (Ideal.map_mono (diagonalLift_range_le R A))
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change ρ x ∈ J.map ρ
  apply ((J.map ρ).unit_mul_mem_iff_mem (IsLocalization.Away.algebraMap_isUnit s)).mp
  rw [← map_mul]
  exact Ideal.mem_map_of_mem _ (hgen x hx)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
