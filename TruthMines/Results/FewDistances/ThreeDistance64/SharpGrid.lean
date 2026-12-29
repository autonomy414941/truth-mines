module

public import TruthMines.Results.FewDistances.ThreeDistance64.MetricReduction
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases

/-! # The three-coordinate maximum norm grid attains sixty-four -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

private def gridPoint (a : Fin 3 → Fin 4) (i : Fin 3) : ℝ := (a i).val

private theorem gridPoint_injective : Function.Injective gridPoint := by
  intro a b h
  funext i
  apply Fin.ext
  have he : ((a i).val : ℝ) = (b i).val := congrFun h i
  exact_mod_cast he

private theorem grid_coord_distance (a b : Fin 4) :
    InPalette 2 3 |(a.val : ℝ)-b.val| := by
  fin_cases a <;> fin_cases b <;> norm_num [InPalette]

private theorem grid_norm_difference (a b : Fin 3 → Fin 4) :
    InPalette 2 3 ‖gridPoint a - gridPoint b‖ := by
  let z := gridPoint a - gridPoint b
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => ‖z i‖) Finset.univ_nonempty
  have he : ‖z‖ = ‖z j‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (z j))).2 (fun i => hj i (Finset.mem_univ i)))
    (norm_le_pi_norm z j)
  change InPalette 2 3 ‖z‖
  rw [he, Real.norm_eq_abs]
  exact grid_coord_distance (a j) (b j)

/-- The maximum norm on three coordinates admits sixty-four marks with
at most three positive distances. -/
theorem grid64_witness :
    ∃ S : Finset (Fin 3 → ℝ), S.card = 64 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y ∈ ({1,2,3} : Finset ℝ) := by
  classical
  let S := Finset.univ.image gridPoint
  have hS : S.card = 64 := by
    rw [show S = Finset.univ.image gridPoint from rfl,
      Finset.card_image_of_injective _ gridPoint_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  refine ⟨S,hS,?_⟩
  intro x hx y hy hxy
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
  rw [dist_eq_norm]
  rcases grid_norm_difference a b with h | h | h | h
  · exact (hxy (sub_eq_zero.mp (norm_eq_zero.mp h))).elim
  · simp [h]
  · simp [h]
  · simp [h]

end TruthMines.FewDistances.ThreeDistance64
