module

public import TruthMines.Results.CyclicCover.GroundCount
public import TruthMines.Results.CyclicCover.SplitCount

/-! Rank estimates along the two sequences of extension degrees. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Finset Module
open scoped Classical
noncomputable section

variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Field E] [Fintype E] [Algebra F E] {s n L : ℕ}

private theorem same_card {X : Type} (a b : Fintype X) :
    @Fintype.card X a = @Fintype.card X b := congrArg (@Fintype.card X) (Subsingleton.elim a b)

private theorem input_log (E : Type) [Field E] [Fintype E] (s L : ℕ)
    (ft : Fintype (Fin s → Input L → E)) :
    Real.log (@Fintype.card _ ft) = s * (L:ℝ)^2 * Real.log (Fintype.card E) := by
  have hh : @Fintype.card _ ft = Fintype.card E ^ (s*L^2) := by
    refine Eq.trans ?_ (count_input E s L)
    exact same_card _ _
  rw [hh,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_pow]

private theorem ar_count (T : Output s n L → (Fin s → Input L) → E) [NeZero s] :
    analyticRank T =
      ((s * (L:ℝ)^2) * Real.log (Fintype.card E) -
        Real.log (Fintype.card {x : Fin s → Input L → E // ∀ o, contract T x o = 0})) /
          Real.log (Fintype.card E) := by
  let : Nonempty {x : Fin s → Input L → E // ∀ o, contract T x o = 0} :=
    ⟨0, by simp [contract, zero_pow (NeZero.ne s)]⟩
  simp only [analyticRank,bias]
  rw [Real.log_div (by positivity) (by positivity),neg_sub,input_log E s L]
  refine congrArg (fun z : ℕ => (_ - Real.log z) / _) ?_
  exact same_card _ _

theorem ar_nonsplit (E : Type) [Field E] [Fintype E] [Algebra F E]
    (hL : finrank F K = L) (b : Basis (Fin L) F K) (hp : L = s*n) (hs : 2 ≤ s)
    (hm : Nat.Coprime L (finrank F E)) :
    (L:ℝ)^2 - s*L ≤ analyticRank (extend E (tensor s n b)) := by
  let : NeZero s := ⟨by omega⟩
  let T := extend E (tensor s n b)
  let Z := {x : Fin s → Input L → E // ∀ o, contract T x o = 0}
  let : Nonempty Z := ⟨0, by simp [contract, zero_pow (NeZero.ne s)]⟩
  let q := Fintype.card E
  have hq : (1:ℝ) < q := by exact_mod_cast Fintype.one_lt_card
  have hc : Fintype.card Z ≤ q^(s*L) * q^(s*L^2 - L^2) :=
    (ground_count E hL b hp hm).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Fintype.one_lt_card _))
  have hl := Real.log_le_log (show (0:ℝ) < Fintype.card Z by positivity)
    (show (Fintype.card Z:ℝ) ≤ (q:ℝ)^(s*L) * (q:ℝ)^(s*L^2 - L^2) by exact_mod_cast hc)
  have he : L^2 ≤ s*L^2 := Nat.le_mul_of_pos_left _ (by omega)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_sub he] at hl
  push_cast at hl
  rw [ar_count, le_div_iff₀ (Real.log_pos hq)]
  linarith only [hl]

theorem ar_split (E : Type) [Field E] [Fintype E] [Algebra F E]
    (hL : finrank F K = L) (b : Basis (Fin L) F K) (hp : L = s*n) (hs : 2 ≤ s)
    (hm : L ∣ finrank F E) :
    analyticRank (extend E (tensor s n b)) ≤ L*(2*(n:ℝ)+1) := by
  let : NeZero s := ⟨by omega⟩
  let T := extend E (tensor s n b)
  let Z := {x : Fin s → Input L → E // ∀ o, contract T x o = 0}
  let q := Fintype.card E
  have hq : (1:ℝ) < q := by exact_mod_cast Fintype.one_lt_card
  have hc := split_count E hL b hp hs hm
  have hl := Real.log_le_log (show (0:ℝ) < (q:ℝ)^(s*L^2 - L*(2*n+1)) by positivity)
    (show (q:ℝ)^(s*L^2 - L*(2*n+1)) ≤ Fintype.card Z by exact_mod_cast hc)
  have he : L*(2*n+1) ≤ s*L^2 := by
    have hh := free_cost (initial n (s := s) (L := L))
    rw [initial_cost hp hs] at hh
    omega
  rw [Real.log_pow,Nat.cast_sub he] at hl
  push_cast at hl
  rw [ar_count, div_le_iff₀ (Real.log_pos hq)]
  linarith only [hl]

end
end TruthMines.Results.CyclicCover
