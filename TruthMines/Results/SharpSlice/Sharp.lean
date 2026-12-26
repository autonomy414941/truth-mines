module

public import TruthMines.Results.SharpSlice.Lower
public import TruthMines.Results.SharpSlice.Upper
public import TruthMines.Results.SharpSlice.Statement
import Mathlib.FieldTheory.Finite.Extension

/-! The d/2 factor in slice-rank descent is sharp over each finite field. -/

@[expose] public section

namespace TruthMines.Results.SharpSlice
open Module TruthMines.Core.Algebra.SliceRank
noncomputable section

variable {F : Type} [Field F] [Fintype F] {d n L : ℕ} [NeZero d]

/-- The same order-d scalar tensor works for algebraically closed extensions
and for all finite extensions of degree divisible by L. -/
theorem examples_proof (F : Type) [Field F] [Fintype F] (hp : L = d*n) (hd : 2 ≤ d) (hn : 0 < n) :
    ∃ T : (Fin d → CyclicCover.Input L) → F,
      L^2 ≤ d*L + sliceRank T ∧
      (∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosed E],
        sliceRank (change E T) ≤ L*(2*n+1)) ∧
      (∀ (E : Type) [Field E] [Algebra F E] [Finite E],
        L ∣ finrank F E → sliceRank (change E T) ≤ L*(2*n+1)) := by
  let : NeZero L := ⟨by rw [hp]; positivity⟩
  let : Fact (ringChar F).Prime := ⟨(FiniteField.card F (ringChar F)).choose_spec.1⟩
  let K := FiniteField.Extension F (ringChar F) L
  let : Fintype K := Fintype.ofFinite K
  have hL : finrank F K = L := FiniteField.finrank_extension F (ringChar F) L
  let b := finBasisOfFinrankEq F K hL
  obtain ⟨c,hc⟩ := lower hL b hp hd
  refine ⟨project (CyclicCover.tensor d n b) c,hc,?_,?_⟩
  · intro E _ _ _
    exact upper hL b IsAlgClosed.lift hp hd c
  · intro E _ _ _ hm
    obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
      (show finrank F K ∣ finrank F E by rwa [hL])
    exact upper hL b φ hp hd c

omit [NeZero d] in
private theorem choose_size (hd : 2 ≤ d) {c : ℝ} (hc : 0 ≤ c) (h : 2*c < d) :
    ∃ n : ℕ, 0 < n ∧ c * ((d:ℝ)*n * (2*(n:ℝ)+1)) + d*(d*(n:ℝ)) < ((d:ℝ)*n)^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (((d:ℝ)+c)/(d-2*c))
  rw [div_lt_iff₀ (by linarith : 0 < (d:ℝ)-2*c)] at hn
  have hp : 0 < n := by
    by_contra! hh
    rw [show n = 0 by omega] at hn
    simp at hn
    linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨n,hp,?_⟩
  linarith only [mul_lt_mul_of_pos_left hn (show 0 < (d:ℝ)*n by positivity)]

/-- No smaller nonnegative real constant than d/2 works, even for one
prescribed finite field F and one prescribed algebraic closure. -/
theorem sharp_proof (F : Type) [Field F] [Fintype F] (E : Type) [Field E] [Algebra F E]
    [IsAlgClosed E] (hd : 2 ≤ d) {c : ℝ} (hc : 0 ≤ c) (h : 2*c < d) :
    ∃ (n : ℕ) (T : (Fin d → CyclicCover.Input (d*n)) → F),
      c * sliceRank (change E T) < sliceRank T := by
  obtain ⟨n,hn,hh⟩ := choose_size hd hc h
  obtain ⟨T,hl,hr,_⟩ := examples_proof F (rfl : d*n = d*n) hd hn
  have hv := hr E
  have hu : (sliceRank (change E T) : ℝ) ≤ d*(n:ℝ) * (2*n+1) := by exact_mod_cast hv
  have hb : ((d:ℝ)*n)^2 ≤ d*(d*(n:ℝ)) + sliceRank T := by exact_mod_cast hl
  exact ⟨n,T,by linarith only [mul_le_mul_of_nonneg_left hu hc,hb,hh]⟩

end
end TruthMines.Results.SharpSlice
