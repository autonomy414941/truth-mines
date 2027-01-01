module

public import TruthMines.Results.BetaDistance.Statement
public import TruthMines.Results.BetaDistance.Orbit
public import TruthMines.Results.BetaDistance.Recurrence
public import TruthMines.Results.BetaDistance.Coding
public import TruthMines.Results.ContinuedFractions.Disjoint

/-!
# Superlogarithmic Hamming distance in every real algebraic base

The filter, the linear complexity constant and the logarithmic
distance budget are fixed. The competitor can be chosen anew
for every length. Only factors inside that finite word are counted.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.BetaExpansions TruthMines.Cobham
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open Filter Real Finset
open scoped Classical Topology

open TruthMines.Core.Combinatorics.Words

variable {β x : ℝ} {S : Finset ℕ} {q : ℕ → ℤ}

private theorem distance_of_product {E : IntermediateField qbar ℂ} (hE : ProductField E)
    (ha : IsAlgebraic ℚ β) (hβ : 1 < β) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : IsAlgebraic E (x : ℂ)) (hp : ¬ HasPeriodicTail (greedy β x))
    (hq : ∑ k ∈ S, (q k : ℝ) * β^k ≠ 0) (B : ℕ) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ w, PrefixBound w N B →
      C * log N < (distance (signal S q (greedy β x)) w N : ℝ) := by
  by_contra h
  obtain ⟨K,hK,b,he,hne,hlt⟩ := reciprocal_base ha hβ
  have hd := greedy_finite hβ hx
  let F := Set.range (block (greedy β x) (S.sup id))
  let : Fintype F := (finite_blocks hd _).fintype
  let a (i : ℕ) : F := ⟨_,Set.mem_range_self i⟩
  obtain ⟨i,j,hij,he',hr⟩ := orbit_pair (f := fun z => (z : K)) (y := response S q β x)
    hE (inv_ne_zero hne) hlt (signal_finite S q hd) (by
      intro i
      rw [map_intCast,map_inv₀,he]
      exact response_step hβ S q x i)
    (response_bound hβ hx S q) (response_algebraic ha hz S q) a h
  exact hp (periodic_of_response hβ hq hij (congrArg Subtype.val he') hr)

/-- For every nonzero integer filter Q, every comparison
word with at most Bm distinct factors of each length m has more than
C log N discrepancies against the first N filtered digits, eventually
and uniformly in the word. Take Q = 1 to compare the raw digits. -/
theorem distance_growth (ha : IsAlgebraic ℚ β) (hβ : 1 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : IsAlgebraic Curves.periodField (x : ℂ) ∨ IsAlgebraic EFunctions.eExtension (x : ℂ))
    (hp : ¬ HasPeriodicTail (greedy β x))
    (hq : ∃ k ∈ S, q k ≠ 0) (B : ℕ) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ w, PrefixBound w N B →
      C * log N < (distance (signal S q (greedy β x)) w N : ℝ) := by
  obtain ⟨M,P,W,f,hP,h⟩ := recover (greedy_finite hβ hx) hq
  apply distance_of_code f _ B C
  have hlt : M < M+P := Nat.lt_add_of_pos_right hP
  let a (k : ℕ) : ℤ := if k = M then 1 else -1
  have he : (fun i => f (block (signal S q (greedy β x)) W i)) =
      signal {M,M+P} a (greedy β x) := by
    funext i
    rw [h,signal,sum_pair hlt.ne]
    simp [a,hP.ne',sub_eq_add_neg]
  have ha' : ∑ k ∈ ({M,M+P} : Finset ℕ), (a k : ℝ) * β^k ≠ 0 := by
    rw [sum_pair hlt.ne]
    simpa [a,hP.ne',sub_eq_add_neg] using sub_ne_zero.mpr (pow_lt_pow_right₀ hβ hlt).ne
  rw [he]
  rcases hz with hz | hz
  · exact distance_of_product ContinuedFractions.curve_product ha hβ hx hz hp ha'
  · exact distance_of_product EFunctions.product_field ha hβ hx hz hp ha'

private theorem zero_bound (N : ℕ) : PrefixBound (fun _ => 0) N 1 := by
  intro m hm
  rw [one_mul]
  refine le_trans (card_le_one.mpr ?_) hm
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  rfl

private theorem adjacent (d : ℕ → ℤ) {N : ℕ} (hN : 0 < N) :
    distance (signal {0,1} (fun k => if k = 0 then 1 else -1) d) (fun _ => 0) N ≤
      changes d N + 1 := by
  have he (i) : signal {0,1} (fun k => if k = 0 then 1 else -1) d i = d i - d (i+1) := by
    simp [signal,sub_eq_add_neg]
  cases N with
  | zero => omega
  | succ n =>
    simp only [distance,he,ne_eq,sub_eq_zero,changes,Nat.add_sub_cancel,range_add_one,filter_insert]
    split
    · exact card_insert_le ..
    · omega

/-- Every nonperiodic expansion covered by the theorem has
superlogarithmically many digit changes. -/
theorem changes_growth (ha : IsAlgebraic ℚ β) (hβ : 1 < β) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : IsAlgebraic Curves.periodField (x : ℂ) ∨ IsAlgebraic EFunctions.eExtension (x : ℂ))
    (hp : ¬ HasPeriodicTail (greedy β x)) :
    Tendsto (fun N : ℕ => (changes (greedy β x) N : ℝ) / log N) atTop atTop := by
  let q (k : ℕ) : ℤ := if k = 0 then 1 else -1
  have hq : ∃ k ∈ ({0,1} : Finset ℕ), q k ≠ 0 := ⟨0,by simp,by simp [q]⟩
  refine tendsto_atTop.mpr fun C => ?_
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [distance_growth ha hβ hx hz hp hq 1 (C+1),
    hl.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with N hn hl hp
  have he := (hn _ (zero_bound N)).trans_le
    (Nat.cast_le.mpr (adjacent _ hp))
  rw [le_div_iff₀ (zero_lt_one.trans_le hl)]
  push_cast at he
  linarith

end TruthMines.BetaDistance
