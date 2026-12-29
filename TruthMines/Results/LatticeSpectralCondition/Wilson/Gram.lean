module

public import TruthMines.Results.LatticeSpectralCondition.ReflectedForm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Matrix positivity for reflected integrals
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open MeasureTheory
open scoped ComplexOrder

/-- Testing all finite complex linear combinations gives both the
Hermitian symmetry and the nonnegative Finsupp form. -/
theorem positive_of_form {ι : Type} (M : Matrix ι ι ℂ)
    (h : ∀ {κ : Type} (s : Finset κ) (f : κ → ι) (a : κ → ℂ),
      0 ≤ ∑ j ∈ s, ∑ k ∈ s, star (a j) * M (f j) (f k) * a k) :
    M.PosSemidef := by
  refine ⟨?_, fun x => h x.support id x⟩
  have hd (i : ι) : (M i i).im = 0 := by
    simpa using (Complex.nonneg_iff.mp
      (h ({()} : Finset Unit) (fun _ => i) (fun _ => 1))).2.symm
  have he (i j : ι) (c : ℂ) :=
    (Complex.nonneg_iff.mp (h Finset.univ ![i,j] ![(1 : ℂ),c])).2
  apply Matrix.ext
  intro i j
  have h1 := he i j 1
  have h2 := he i j Complex.I
  simp [Fin.sum_univ_two, hd] at h1 h2
  rw [Matrix.conjTranspose_apply]
  apply Complex.ext <;> simp <;> linarith

variable {ι X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Promote positivity for linear combinations to a positive kernel on labels. -/
theorem matrix_of_integrals (M : Matrix ι ι ℂ) (F : ι → C(X, ℂ))
    {θ T : X → X} (hθ : Continuous θ) (hT : Continuous T)
    (he : ∀ i j, M i j = ∫ u, star (F i (θ u)) * F j (T u) ∂μ)
    (h : ∀ {κ : Type} (s : Finset κ) (f : κ → ι) (a : κ → ℂ),
      let G := ∑ j ∈ s, a j • F (f j)
      0 ≤ ∫ u, star (G (θ u)) * G (T u) ∂μ) : M.PosSemidef := by
  apply positive_of_form
  intro κ s f a
  let b (j k : κ) (u : X) := star (a j) * (star (F (f j) (θ u)) * F (f k) (T u)) * a k
  have hb (j k : κ) : Integrable (b j k) μ := by
    have hc : Continuous (b j k) := (continuous_const.mul
      (((F (f j)).continuous.comp hθ).star.mul ((F (f k)).continuous.comp hT))).mul
        continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let G := ∑ j ∈ s, a j • F (f j)
  have hu (u : X) : star (G (θ u)) * G (T u) = ∑ j ∈ s, ∑ k ∈ s, b j k u := by
    simp only [G, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    unfold b
    ring
  have hg : 0 ≤ ∫ u, star (G (θ u)) * G (T u) ∂μ := h s f a
  simp_rw [hu] at hg
  rw [integral_finsetSum s (fun j _ => integrable_finsetSum s fun k _ => hb j k)] at hg
  have hu' (j : κ) : (∫ u, ∑ k ∈ s, b j k u ∂μ) =
      ∑ k ∈ s, star (a j) * M (f j) (f k) * a k := by
    rw [integral_finsetSum s (fun k _ => hb j k)]
    exact Finset.sum_congr rfl fun k _ => by
      unfold b
      rw [integral_mul_const, integral_const_mul, he]
  simpa only [hu'] using hg

end TruthMines.LatticeSpectralCondition.Wilson
