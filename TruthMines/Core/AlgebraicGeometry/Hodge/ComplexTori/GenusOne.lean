module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Periods
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Converse
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Countable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Genus-one periods

Promote the existing period-pair and exponential membership interface
from the BSD regulator to a Mathlib integer submodule, and connect it to
the normalized Riemann period lattice for one complex coordinate.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Complex
open scoped Matrix BigOperators

noncomputable section

/-- The explicit integer combinations used by genus-one uniformization are
exactly the elements of the native integer span. -/
private theorem mem_span_pair_complex_iff {a b z : ℂ} :
    z ∈ Submodule.span ℤ ({a, b} : Set ℂ) ↔
      ∃ m n : ℤ, z = (m : ℂ) * a + (n : ℂ) * b := by
  rw [Submodule.mem_span_pair]
  simp [Algebra.smul_def, eq_comm]

@[expose] public section

/-- The integer span of the two periods. The carrier formula is kept in
coefficient form to preserve the existing genus-one client interface. -/
def pairPeriodLattice (a b : ℂ) : Submodule ℤ ℂ :=
  (Submodule.span ℤ ({a, b} : Set ℂ)).copy
    {z : ℂ | ∃ m n : ℤ, z = (m : ℂ) * a + (n : ℂ) * b}
    (by
      ext z
      exact mem_span_pair_complex_iff.symm)

end

/-- The coefficient carrier agrees with the native span of the pair. -/
public theorem pairPeriodLattice_eq_span (a b : ℂ) :
    pairPeriodLattice a b = Submodule.span ℤ ({a, b} : Set ℂ) :=
  Submodule.copy_eq _ _ _

/-- The integer span of a period pair is countable, by the countability
of a span of a countable family over the countable ring of integers. -/
public theorem countable_pairPeriodLattice (a b : ℂ) :
    (pairPeriodLattice a b : Set ℂ).Countable := by
  rw [pairPeriodLattice_eq_span]
  let v : Bool → ℂ := fun t ↦ if t then a else b
  have hr : Set.range v = ({a, b} : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      cases t <;> simp [v]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨true, by simp [v]⟩
      · exact ⟨false, by simp [v]⟩
  rw [← hr]
  exact Set.countable_coe_iff.mp
    (inferInstance : Countable (Submodule.span ℤ (Set.range v)))

private def scaleEval (a : ℂ) : (Fin 1 → ℂ) →ₗ[ℂ] ℂ :=
  a • LinearMap.proj (0 : Fin 1)

private theorem scaleEval_apply (a : ℂ) (x : Fin 1 → ℂ) :
    scaleEval a x = a * x 0 := by
  simp [scaleEval]

private def onePeriod (τ : ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => τ

/-- Scaling evaluation of the normalized one-dimensional period lattice
gives the actual two-generator lattice. -/
public theorem map_periodLattice_fin_one (a τ : ℂ) :
    (periodLattice (fun _ _ => τ : Matrix (Fin 1) (Fin 1) ℂ)).map
        ((a • (LinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →ₗ[ℂ] ℂ)).restrictScalars ℤ) =
      pairPeriodLattice a (a * τ) := by
  rw [pairPeriodLattice_eq_span]
  let f := (scaleEval a).restrictScalars ℤ
  change (periodLattice (onePeriod τ)).map f = _
  rw [periodLattice, Submodule.map_span, Set.image_union]
  simp only [← Set.range_comp]
  have h₁ : f ∘ (fun i : Fin 1 => Pi.single i (1 : ℂ)) = fun _ => a := by
    funext i
    fin_cases i
    simp [f, scaleEval_apply]
  have h₂ : f ∘ (fun j i : Fin 1 => onePeriod τ i j) = fun _ => a * τ := by
    funext i
    simp [f, onePeriod, scaleEval_apply]
  rw [h₁, h₂]
  simp
  exact congrArg (Submodule.span ℤ) (Set.pair_comm _ _)

private theorem onePeriod_im_posDef (τ : UpperHalfPlane) :
    ((onePeriod (τ : ℂ)).map Complex.im).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.2
  refine ⟨?_, ?_⟩
  · ext i j
    change (starRingEnd ℝ) (τ : ℂ).im = (τ : ℂ).im
    simp
  · intro x hx
    have hx₀ : x 0 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i
      exact h
    change 0 < dotProduct x (((onePeriod (τ : ℂ)).map Complex.im) *ᵥ x)
    simp [Matrix.mulVec, dotProduct, onePeriod]
    calc
      0 < (x 0 * x 0) * (τ : ℂ).im := mul_pos (mul_self_pos.2 hx₀) τ.im_pos
      _ = x 0 * ((τ : ℂ).im * x 0) := by ring

private def scaleEvalEquiv (a : ℂ) (ha : a ≠ 0) : (Fin 1 → ℂ) ≃ₗ[ℂ] ℂ :=
  { scaleEval a with
    invFun := fun z _ => a⁻¹ * z
    left_inv := by
      intro x
      funext i
      fin_cases i
      simp [scaleEval_apply, ha]
    right_inv := by
      intro z
      simp [scaleEval_apply, ha] }

/-- Closedness of the genus-one period lattice via the full lattice theorem,
rather than bounding integer coordinates individually. -/
public theorem isClosed_pairPeriodLattice (a : ℂ) (ha : a ≠ 0) (τ : UpperHalfPlane) :
    IsClosed (pairPeriodLattice a (a * (τ : ℂ)) : Set ℂ) := by
  let M := onePeriod (τ : ℂ)
  have hS : M.IsSymm := rfl
  have hY := onePeriod_im_posDef τ
  obtain ⟨hD, _⟩ := riemannPeriodConverse M hS hY
  let _ := hD
  have hC : IsClosed ((periodLattice M : Submodule ℤ (Fin 1 → ℂ)) : Set (Fin 1 → ℂ)) :=
    (periodLattice M).toAddSubgroup.isClosed_of_discreteTopology
  let e := (scaleEvalEquiv a ha).toContinuousLinearEquiv.toHomeomorph
  rw [← map_periodLattice_fin_one a (τ : ℂ)]
  change IsClosed (e '' ((periodLattice M : Submodule ℤ (Fin 1 → ℂ)) : Set (Fin 1 → ℂ)))
  exact e.isClosed_image.2 hC

/-- A continuous function periodic under the genuine genus-one period pair
has compact range. Use the normalized full lattice and Mathlib's existing
compact-range theorem, without reducing individual real coordinates. -/
public theorem isCompact_range_of_periodic_pairPeriodLattice {F : Type*}
    [TopologicalSpace F] (a : ℂ) (ha : a ≠ 0) (τ : UpperHalfPlane)
    (f : ℂ → F) (hf : Continuous f)
    (hper : ∀ z w, w ∈ pairPeriodLattice a (a * (τ : ℂ)) → f (z + w) = f z) :
    IsCompact (Set.range f) := by
  let M := onePeriod (τ : ℂ)
  have hS : M.IsSymm := rfl
  have hY := onePeriod_im_posDef τ
  obtain ⟨hD, hL, _⟩ := riemannPeriodConverse M hS hY
  let _ := hD
  let _ := hL
  let e := scaleEvalEquiv a ha
  have hperiod : ∀ z w, w ∈ periodLattice M → (f ∘ e) (z + w) = (f ∘ e) z := by
    intro z w hw
    change f (e (z + w)) = f (e z)
    rw [map_add]
    apply hper
    rw [← map_periodLattice_fin_one a (τ : ℂ)]
    exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
  have hc := IsZLattice.isCompact_range_of_periodic (periodLattice M) (f ∘ e)
    (hf.comp e.toLinearMap.continuous_of_finiteDimensional) hperiod
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ] at hc
  exact hc

/-- The existing exponential membership criterion for a genus-one period pair,
phrased using the genuine integer span. The first period can be any nonzero
complex scalar. -/
public theorem mem_pairPeriodLattice_iff_exp {a : ℂ} (ha : a ≠ 0) (τ z : ℂ) :
    z ∈ pairPeriodLattice a (a * τ) ↔
      ∃ m : ℤ, (cexp (2 * Real.pi * I * τ)) ^ m * cexp (2 * Real.pi * I * z / a) = 1 := by
  rw [pairPeriodLattice_eq_span, mem_span_pair_complex_iff]
  have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨m₁, m₂, rfl⟩
    refine ⟨-m₂, ?_⟩
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    have hexp : ((-m₂ : ℤ) : ℂ) * (2 * Real.pi * I * τ) +
        2 * Real.pi * I * ((m₁ : ℂ) * a + (m₂ : ℂ) * (a * τ)) / a =
        (m₁ : ℂ) * (2 * Real.pi * I) := by
      push_cast; field_simp [ha]; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  · rintro ⟨m, hm⟩
    rw [← Complex.exp_int_mul, ← Complex.exp_add, Complex.exp_eq_one_iff] at hm
    obtain ⟨k, hk⟩ := hm
    refine ⟨k, -m, ?_⟩
    have hdiv : (m : ℂ) * τ + z / a = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc 2 * Real.pi * I * ((m : ℂ) * τ + z / a)
          = (m : ℂ) * (2 * Real.pi * I * τ) + 2 * Real.pi * I * z / a := by ring
        _ = (k : ℂ) * (2 * Real.pi * I) := hk
        _ = 2 * Real.pi * I * (k : ℂ) := by ring
    have hmul := congrArg (· * a) hdiv
    rw [add_mul, div_mul_cancel₀ _ ha] at hmul
    push_cast
    linear_combination hmul


end
end TruthMines.Core.AlgebraicGeometry.Hodge
