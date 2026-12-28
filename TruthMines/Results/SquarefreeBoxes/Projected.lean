module

public import TruthMines.Results.SquarefreeBoxes.Exceptional

/-! # The uniform bound after projecting to the base -/

@[expose] public section

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {τ : Type} [Fintype τ]

lemma sum_cost (q : MvPolynomial τ ℚ) (hq : q ≠ 0) {A ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hn : 0 < N) :
    (∑ t ∈ cube τ N, (A * (N : ℝ)^(1+ε) +
      if aeval (point t) q = 0 then (N : ℝ)^2 else 0)) ≤
      (A + q.totalDegree) * (N : ℝ)^Fintype.card τ * (N : ℝ)^(1+ε) := by
  let s := (cube τ N).filter fun t => aeval (point t) q = 0
  have he := zeros_bound hq hn s fun t ht => mem_filter.mp ht
  have he' : (#s : ℝ) * N ≤ q.totalDegree * (N : ℝ)^Fintype.card τ := by exact_mod_cast he
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_cube, Nat.cast_pow]
  have h := mul_le_mul he' (pow_side hn hε) (Nat.cast_nonneg _) (by positivity)
  change _ + (#s : ℝ) * (N : ℝ)^2 ≤ _
  linarith only [h]

theorem Prepared.projected {p : Poly τ} (h : Prepared p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ Z : ℝ, 0 < Z → Z ≤ N →
    ∀ s : Finset (Option τ → ℕ),
      (∀ x ∈ s, x ∈ cube (Option τ) N ∧ Large (fibre p (x ∘ some)) Z (x none)) →
      Z * #s ≤ C * (N : ℝ)^Fintype.card τ * (N : ℝ)^(1+ε) := by
  obtain ⟨q,A,hq,hA,h⟩ := h.almost_all hε
  refine ⟨A + q.totalDegree, by positivity, ?_⟩
  intro N hN Z hZ hZN s hs
  refine le_trans ?_ (sum_cost q hq hε hN)
  refine count_by s _ Z _ (fun x t => x ∘ some = t) ?_ ?_
  · intro x hx
    exact ⟨_,mem_cube.mpr (fun i => mem_cube.mp (hs x hx).1 (some i)),rfl⟩
  intro t ht r hr he
  let f (x : Option τ → ℕ) := x none
  have hi : Set.InjOn f r := by
    intro x hx y hy hxy
    funext j
    cases j with
    | none => exact hxy
    | some i => exact congrFun ((he x hx).trans (he y hy).symm) i
  rw [← card_image_of_injOn hi]
  apply h N hN t ht Z hZ hZN
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hb,hl⟩ := hs x (hr hx)
  rw [he x hx] at hl
  exact ⟨mem_cube.mp hb none, hl⟩

end SquarefreeBoxes
