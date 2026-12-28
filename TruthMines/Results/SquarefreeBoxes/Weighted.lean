module

public import TruthMines.Results.SquarefreeBoxes.Incidences
public import TruthMines.Core.NumberTheory.PowerFree.MomentBounds

/-!
# A first moment truncated at the side of the cube

We order the pairs of a point and a square modulus by the size of the
modulus. A moment just above one absorbs the cost of summing the ranks.
-/

@[expose] public section

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α]

def Weighted (F : MvPolynomial α ℤ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
    ∑ m ∈ s, min (m : ℝ) (N : ℝ) * actual F N m ≤ C * (N : ℝ)^Fintype.card α * (N : ℝ)^ε

theorem weighted_restriction (F : MvPolynomial α ℤ) (k : ℕ)
    {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 0 < N → ∀ r ⊆ cube α N, SetTail F r N k C (ε/2/2) →
    ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
      ∑ m ∈ s, min (m : ℝ) (N : ℝ) * #(onSet F r m) ≤ B * (N : ℝ)^k * (N : ℝ)^ε := by
  let d := (k : ℝ)
  let p := (d+ε) / (d+ε/2)
  have hd : 0 < d+ε/2 := by unfold d; positivity
  have hp : 1 < p := (one_lt_div hd).mpr (by linarith)
  obtain ⟨A,hA,h⟩ := pair_tail F k hC (half_pos he)
  have hs' := TruthMines.Core.NumberTheory.PowerFree.series_pos hp
  refine ⟨A^p * TruthMines.Core.NumberTheory.PowerFree.series p,by positivity,?_⟩
  intro N hN r hr ht s hs
  have hn : (0 : ℝ) < N := by positivity
  have hm := TruthMines.Core.NumberTheory.PowerFree.moment_of_distribution (trunc (α := α) N)
    (fun i => by unfold trunc; positivity) hp (by positivity : 0 ≤ A * (N : ℝ)^(d+ε/2))
    (s.sigma (onSet F r)) (h N hN r hr ht s hs)
  have hu : ∑ m ∈ s, min (m : ℝ) (N : ℝ) * #(onSet F r m) =
      ∑ i ∈ s.sigma (onSet F r), trunc N i := by
    rw [sum_sigma]
    simp [trunc,mul_comm]
  rw [hu]
  refine le_trans (sum_le_sum (fun i hi => self_le_rpow_of_one_le ?_ hp.le)) (hm.trans_eq ?_)
  · have hh := Nat.pos_of_ne_zero (hs _ (mem_sigma.mp hi).1).ne_zero
    exact le_min (by exact_mod_cast hh) (by exact_mod_cast hN)
  · have heq : (d+ε/2)*p = d+ε := mul_div_cancel₀ _ hd.ne'
    rw [mul_rpow hA.le (by positivity), ← rpow_mul hn.le, heq, rpow_add hn, show d =
      (k : ℝ) from rfl, rpow_natCast]
    ring

theorem weighted [Nonempty α] {F : MvPolynomial α ℤ}
    (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) {ε : ℝ} (he : 0 < ε) :
    Weighted F ε := by
  obtain ⟨C,hC,h⟩ := cube_tail hF (half_pos (half_pos he))
  obtain ⟨B,hB,hb⟩ := weighted_restriction F (Fintype.card α) hC he
  exact ⟨B,hB,fun N hN => hb N hN _ Subset.rfl (h N hN)⟩

end SquarefreeBoxes
