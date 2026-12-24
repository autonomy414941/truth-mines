module

public import TruthMines.LatticeSpectralCondition.ReflectedForm
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BoundedOrbit

/-!
# Translations on the reflected lattice form
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Kernel

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder

variable {ι : Type*} {F : Correlation ι}

/-- Move a finite linear combination of tests forward and parallel to the slice. -/
def slide (d : Index) : Tests ι →ₗ[ℂ] Tests ι :=
  Finsupp.lmapDomain ℂ ℂ (fun x => (x.1, d + x.2))

theorem slide_single (d : Index) (x : Slot ι) (c : ℂ) :
    slide d (Finsupp.single x c) = Finsupp.single (x.1, d + x.2) c := by
  rw [slide, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem slide_zero (p : Tests ι) : slide 0 p = p := by
  induction p using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add _ _ hp hq => rw [map_add, hp, hq]
  | single x c => rw [slide_single, zero_add]

theorem slide_add (a b : Index) (p : Tests ι) : slide (a+b) p = slide a (slide b p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hp hq => rw [map_add, hp, hq, map_add, map_add]
  | single x c => simp only [slide_single, add_assoc]

theorem slide_iterate (d : Index) (p : Tests ι) (n : ℕ) :
    (slide d)^[n] p = slide (n • d) p := by
  induction n with
  | zero => rw [zero_smul, slide_zero, Function.iterate_zero_apply]
  | succ n ih => rw [Function.iterate_succ_apply', ih, succ_nsmul', slide_add]

theorem pairing_slide (M : Matrix (Slot ι) (Slot ι) ℂ) (a b : Index) (p q : Tests ι) :
    pairing M (slide a p) (slide b q) =
      pairing (M.submatrix (fun x => (x.1, a + x.2)) (fun x => (x.1, b + x.2))) p q := by
  simp only [slide, pairing, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_mapDomain, Function.comp_def]
  rfl

/-- Each forward step can be moved across the form by reversing the spatial part. -/
theorem slide_adjoint (n : ℕ) (a : Fin 3 → ℤ) (p q : Tests ι) :
    pairing (gram F 0) (slide (n,a) p) q = pairing (gram F 0) p (slide (n,-a) q) := by
  calc
    _ = pairing (gram F 0) (slide (n,a) p) (slide 0 q) := by rw [slide_zero]
    _ = pairing (gram F 0) (slide 0 p) (slide (n,-a) q) := by
      rw [pairing_slide, pairing_slide]
      congr 1
      ext x y
      simp only [Matrix.submatrix_apply, gram, Matrix.of_apply, Prod.fst_add, Prod.snd_add,
        zero_add, add_zero]
      congr 1 <;> abel
    _ = _ := by rw [slide_zero]

theorem slide_positive (h : Positive F) (p : Tests ι) :
    0 ≤ pairing (gram F 0) (slide (1,0) p) p := by
  have he : pairing (gram F 0) (slide (1,0) p) (slide 0 p) = pairing (gram F 1) p p := by
    rw [pairing_slide]
    congr 1
    ext x y
    simp [gram]
    congr 1
    omega
  rw [slide_zero] at he
  rw [he, pairing_sum]
  exact h.shifted.2 p

namespace Positive

variable (h : Positive F)

/-- Translation on the nonseparated pre-Hilbert space. -/
def move (d : Index) : FormDomain h.form →ₗ[ℂ] FormDomain h.form := slide d

def raw : FormDomain h.form →ₗ[ℂ] Tests ι := LinearMap.id

def vec : Tests ι →ₗ[ℂ] FormDomain h.form := LinearMap.id

theorem inner_vec (p q : Tests ι) : inner ℂ (h.vec p) (h.vec q) = pairing (gram F 0) p q := rfl

theorem spatial_isometry (a : Fin 3 → ℤ) (p : FormDomain h.form) :
    ‖h.move (0,a) p‖ = ‖p‖ := by
  have he : inner ℂ (h.move (0,a) p) (h.move (0,a) p) = inner ℂ p p := by
    change pairing (gram F 0) (slide (0,a) (h.raw p)) (slide (0,a) (h.raw p)) =
      pairing (gram F 0) (h.raw p) (h.raw p)
    rw [slide_adjoint, ← slide_add, show ((0,-a) : Index) + (0,a) = 0 from
      Prod.ext (zero_add _) (neg_add_cancel _), slide_zero]
  have hh : ‖h.move (0,a) p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), he]
  exact le_antisymm (le_of_sq_le_sq hh.le (norm_nonneg _))
    (le_of_sq_le_sq hh.ge (norm_nonneg _))

theorem orbit_bound (p : Tests ι) :
    ∃ B : ℝ, ∀ d : Index, ‖h.vec (slide d p)‖ ≤ B := by
  induction p using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, fun d => ?_⟩
    rw [map_zero, map_zero, norm_zero]
  | add p q hp hq =>
    obtain ⟨B, hB⟩ := hp
    obtain ⟨C, hC⟩ := hq
    refine ⟨B+C, fun d => ?_⟩
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hB d) (hC d))
  | single x c =>
    obtain ⟨B, hB⟩ := h.bounded x.1
    refine ⟨Real.sqrt (‖c‖ * B * ‖c‖), fun d => ?_⟩
    rw [slide_single]
    apply Real.le_sqrt_of_sq_le
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [inner_vec, pairing_single]
    change (star c * gram F 0 _ _ * c).re ≤ _
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    simp only [gram, Matrix.of_apply, sub_self]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
      (norm_nonneg _)

theorem move_contracts (d : Index) (p : FormDomain h.form) : ‖h.move d p‖ ≤ ‖p‖ := by
  obtain ⟨n,a⟩ := d
  have he : h.move (n,a) p = h.move (n,0) (h.move (0,a) p) := by
    change slide (n,a) (h.raw p) = slide (n,0) (slide (0,a) (h.raw p))
    rw [← slide_add]
    simp
  rw [he, ← h.spatial_isometry a p]
  apply norm_apply_le_of_symmetric_bounded_orbit
  · intro x y
    have hx := slide_adjoint (F := F) n 0 (h.raw x) (h.raw y)
    rw [neg_zero] at hx
    exact hx
  · obtain ⟨B, hB⟩ := h.orbit_bound (h.raw (h.move (0,a) p))
    refine ⟨B, fun m => ?_⟩
    change ‖h.vec ((slide (n,0))^[m] (h.raw (h.move (0,a) p)))‖ ≤ B
    rw [slide_iterate]
    exact hB _

end Positive

end TruthMines.LatticeSpectralCondition.Kernel
