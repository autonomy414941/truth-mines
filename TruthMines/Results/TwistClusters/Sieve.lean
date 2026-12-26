module

public import TruthMines.Results.TwistClusters.Budget
public import TruthMines.Results.TwistClusters.Vector
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid.LogWindow

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # The primitive large sieve for arbitrary selected twists -/

open TruthMines.Core.NumberTheory.Analytic.LargeSieve

variable {d : ℕ} {F : Family d} {S : Finset Twist} {Q : ℝ}

private abbrev Row := Σ q : ℕ, DirichletCharacter ℂ q

private def row (x : Twist) : Row := ⟨x.q,x.χ⟩

private theorem row_inj : Function.Injective row := by
  rintro ⟨q,hq,χ,hχ⟩ ⟨r,hr,ψ,hψ⟩ h
  simp only [row, Sigma.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  cases eq_of_heq h
  rfl

private theorem subset_sum (hQ : 0 ≤ Q) (hb : Budget F S Q) (f : Row → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ x ∈ S, f (row x)) ≤ ∑ q ∈ Icc 1 ⌊Q⌋₊, ((q : ℝ) / q.totient) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, f ⟨q,χ⟩ := by
  let T (q : ℕ) := univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  have hs : S.image row ⊆ (Icc 1 ⌊Q⌋₊).sigma T := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨x.pos,(Nat.le_floor_iff hQ).mpr (hb x hx).2⟩,
      mem_filter.mpr ⟨mem_univ _,x.primitive⟩⟩
  rw [← sum_image (f := f) row_inj.injOn]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i)).trans ?_
  rw [sum_sigma]
  refine sum_le_sum fun q hq => le_mul_of_one_le_left (sum_nonneg fun _ _ => hf _) ?_
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hq).1
  exact (one_le_div hp).mpr (by exact_mod_cast Nat.totient_le q)

theorem sieve (hQ : 0 ≤ Q) (hb : Budget F S Q) (N : ℕ) (a : ℕ → ℂ) :
    ‖vec S (fun x => ∑ n ∈ Icc 1 N, a n * x.χ n)‖^2 ≤
      ((N:ℝ) - 1 + Q^2) * ∑ n ∈ Icc 1 N, ‖a n‖^2 := by
  rw [vec_sq]
  refine (subset_sum hQ hb (fun i => ‖∑ n ∈ Icc 1 N, a n * i.2 n‖^2)
    (fun _ => sq_nonneg _)).trans ?_
  refine (Hybrid.packed_sieve_of_bound (Icc 1 N) 1 N ⌊Q⌋₊ (fun n hn => ?_) a
    (fun q => q/q.totient) (multiplicative_large_sieve _ _ _ _)).trans ?_
  · obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    exact ⟨h₁,by omega⟩
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le hQ) 2)) (sum_nonneg fun _ _ => sq_nonneg _)

theorem Budget.card (hb : Budget F S Q) (hQ : 0 ≤ Q) : (S.card : ℝ) ≤ Q^2 := by
  have h := sieve hQ hb 1 (fun _ => 1)
  simpa [vec_sq] using h

end TruthMines.Results.TwistClusters
