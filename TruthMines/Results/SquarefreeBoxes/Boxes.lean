module

public import TruthMines.Results.SquarefreeBoxes.Statement
public import TruthMines.Results.SquarefreeBoxes.FibreBound
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! # Cubes of integral tuples and the size of an exceptional locus -/

@[expose] public section

open Finset MvPolynomial
open scoped Classical NNRat
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] {N : ℕ}

@[simp] lemma mem_cube {x : α → ℕ} : x ∈ cube α N ↔ ∀ i, x i < N := by
  simp [cube]

@[simp] lemma card_cube : #(cube α N) = N ^ Fintype.card α := by
  simp [cube]

theorem zeros_bound {p : MvPolynomial α ℚ} (hp : p ≠ 0) (hn : 0 < N)
    (s : Finset (α → ℕ)) (hs : ∀ x ∈ s, x ∈ cube α N ∧ aeval (point x) p = 0) :
    #s * N ≤ p.totalDegree * N ^ Fintype.card α := by
  let n := Fintype.card α
  let e := Fintype.equivFin α
  let q := rename e p
  let S := (range N).image (fun j : ℕ => (j : ℚ))
  have hS : #S = N := by
    rw [show S = _ from rfl, card_image_of_injective _ Nat.cast_injective, card_range]
  have hq : q ≠ 0 := (rename_injective _ e.injective).ne hp |>.trans_eq (map_zero _)
  let r := (Fintype.piFinset (fun _ : Fin n => S)).filter fun y => eval y q = 0
  have hr : #r * N ≤ q.totalDegree * N ^ n := by
    have hz := schwartz_zippel_totalDegree hq S
    rw [hS, div_le_div_iff₀ (by positivity) (by positivity)] at hz
    exact_mod_cast hz
  have hle : #s ≤ #r := by
    apply card_le_card_of_injOn (fun x : α → ℕ => point x ∘ e.symm)
    · intro x hx
      obtain ⟨hb,he⟩ := hs x hx
      change point x ∘ e.symm ∈ r
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · exact mem_image.mpr ⟨_,mem_range.mpr (mem_cube.mp hb (e.symm i)),rfl⟩
      · rw [aeval_eq_eval] at he
        simpa [q,eval_rename,Function.comp_def] using he
    · intro x _ y _ he
      funext i
      simpa [Function.comp_def, point] using congrFun he (e i)
  exact (Nat.mul_le_mul_right _ hle).trans (hr.trans
    (Nat.mul_le_mul_right _ (totalDegree_rename_le _ _)))

end SquarefreeBoxes
