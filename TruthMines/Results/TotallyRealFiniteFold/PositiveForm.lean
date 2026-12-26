module

public import TruthMines.Results.TotallyRealFiniteFold.PositiveCone
public import Mathlib.NumberTheory.SumFourSquares

/-!
# A finite-fold test for total nonnegativity

Each natural coefficient in the integral cone can be written as four
squares. The inverse of the balancing unit can be absorbed into each
variable. Positive definiteness at every place bounds every witness.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]

theorem finite_bounds (B : InfinitePlace K → ℝ) :
    {x : 𝓞 K | ∀ v, |ev v x| ≤ B v}.Finite := by
  obtain ⟨C, _, hc⟩ := upper B
  exact (finite_box K C).subset fun _ h v => (h v).trans (hc v)

/-- An integral diagonal form on a totally real field
has only finitely many solutions if it is definite at every embedding. -/
theorem finite_form {ι : Type*} [Fintype ι] {b : ι → 𝓞 K}
    (hb : ∀ i, Positive (b i)) (x : 𝓞 K) :
    {z : ι → 𝓞 K | x = ∑ i, b i * z i ^ 2}.Finite := by
  apply (Set.Finite.pi' (fun i => finite_bounds (fun v => Real.sqrt (ev v x / ev v (b i))))).subset
  intro z hz i v
  apply Real.abs_le_sqrt
  rw [le_div_iff₀ (hb i v), mul_comm, show x = _ from hz, map_sum]
  simp only [map_mul, map_pow]
  exact Finset.single_le_sum (f := fun j => ev v (b j) * ev v (z j) ^ 2)
    (fun j _ => mul_nonneg (hb j v).le (sq_nonneg _)) (Finset.mem_univ _)

private lemma four (n : ℕ) : ∃ t : Fin 4 → ℕ, ∑ i, t i ^ 2 = n := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨![a,b,c,d], by rw [Fin.sum_univ_four]; exact h⟩

/-- A fixed diagonal form represents exactly zero and the totally positive
integers of a totally real number field, with finite fibers. -/
theorem positive_form (K : Type u) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ (ι : Type u) (_ : Fintype ι) (w : ι → 𝓞 K),
      ∀ x : 𝓞 K, (Nonneg x ↔ ∃ z : ι → 𝓞 K, x = ∑ i, w i * z i ^ 2) ∧
        {z : ι → 𝓞 K | x = ∑ i, w i * z i ^ 2}.Finite := by
  obtain ⟨ι, inst, b, hb, hcone⟩ := integral_cone K
  let w : ι × Fin 4 → 𝓞 K := fun p => b p.1
  refine ⟨ι × Fin 4, inferInstance, w, fun x => ⟨⟨?_, ?_⟩, finite_form (b := w) (fun i => hb i.1) x⟩⟩
  · intro hx
    by_cases hz : x = 0
    · exact ⟨0, by simp [hz]⟩
    obtain ⟨u, n, hn⟩ := hcone x (hx.positive hz)
    choose t ht using fun i => four (n i)
    refine ⟨fun p => (t p.1 p.2 : 𝓞 K) * (u⁻¹).val, ?_⟩
    calc
      x = (u.val ^ 2 * x) * (u⁻¹).val ^ 2 := by
        rw [mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]
      _ = _ := by
        rw [hn, Finset.sum_mul, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [← ht]
        simp only [Nat.cast_sum, Nat.cast_pow, Finset.sum_mul, w]
        exact Finset.sum_congr rfl fun j _ => by ring
  · rintro ⟨z, rfl⟩ v
    rw [map_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [map_mul, map_pow]
    exact mul_nonneg (hb i.1 v).le (sq_nonneg _)

end TruthMines.Results.TotallyRealFiniteFold
