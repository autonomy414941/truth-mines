module

public import TruthMines.RandomTranslateCoverage.Parameters
public import TruthMines.RandomTranslateCoverage.Slice
public import TruthMines.RandomTranslateCoverage.Representatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp coverage by translates of a random set

The random source is uniform on the exact slice. The quantifiers inside
`HasCoverageProfile` allow all the shifts to be chosen after seeing the entire source.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace RandomTranslateCoverage

variable {N : ℕ} [NeZero N]

/-- At each integral budget up to C times the counting bound, the optimal
uncovered fraction is within relative error ε of exp(-k b / N) from below.
The upper bound uses at most b translates, with repetitions allowed and then discarded. -/
def HasCoverageProfile (A : Finset (ZMod N)) (C ε : ℝ) : Prop :=
  ∀ b : ℕ, (A.card : ℝ) * b ≤ C * N →
    (∀ B : Finset (ZMod N), B.card ≤ b →
       (1 - ε) * Real.exp (-((A.card : ℝ) * b / N)) ≤ holes A B) ∧
    ∃ B : Finset (ZMod N), B.card ≤ b ∧
       holes A B ≤ Real.exp (-((A.card : ℝ) * b / N))

private lemma remove_penalty {y x u d e ρ ε : ℝ}
    (hu : u ≤ d) (he : 0 ≤ e)
    (h : e ≤ Real.exp (x + u) * (y + ρ))
    (herr : 1 - ε ≤ Real.exp (-d) * e - Real.exp x * ρ) :
    (1 - ε) * Real.exp (-x) ≤ y := by
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-u)).le
  rw [← mul_assoc, ← Real.exp_add, show -u + (x + u) = x by ring] at hh
  have hcmp := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hu)) he
  have ht : 1 - ε ≤ Real.exp x * y := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm y]
  exact ht

/-- Finite transfer to the exact coverage profile from the three simultaneous
block estimates. The representative map is used in the proof only. There
is no restriction on the sets B in the conclusion. -/
theorem profile_of_estimates (rep : Finset (ZMod N) → Finset (ZMod N))
    {T : ℕ} {a ρ g ξ χ η cap C ε : ℝ}
    (hrep : ∀ B : Finset (ZMod N), B.card ≤ T → (rep B).card = B.card)
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hs : 0 ≤ ξ + χ) (hη : 0 ≤ η)
    (qs : List (Finset (ZMod N))) (hsize : SmallBlocks T g a ρ qs)
    (hcap : ((rows qs).card + a) * T / N ≤ cap)
    (hbudget : ∀ b : ℕ, ((rows qs).card : ℝ) * b ≤ C * N → b ≤ T)
    (he : ε ≤ 1)
    (hest : BlockEstimates rep T g ξ χ η qs (fun _ => 1) 0)
    (herr : 1 - ε ≤ Real.exp (-(a * T / N)) *
      (1 - Real.exp cap * (η + qs.length * (ξ + χ))) - Real.exp C * ρ) :
    HasCoverageProfile (rows qs) C ε := by
  intro b hb
  refine ⟨?_, exists_good_shifts _ b⟩
  intro B hB
  have hn := NeZero.pos N
  have ht := hB.trans (hbudget b hb)
  have hc : ((rows qs).card : ℝ) * B.card / N ≤ C := by
    rw [div_le_iff₀ (by positivity)]
    apply le_trans _ hb
    gcongr
  have h := backward_bound rep (cap := cap) hrep ha hρ hs hη qs hsize (fun _ => 1) 0
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by rwa [zero_add]) hest B ht
  rw [Real.exp_zero, one_mul, penalty, loss_one, add_mul, add_div] at h
  have hpos : 0 ≤ 1 - Real.exp cap * (η + qs.length * (ξ + χ)) := by
    have hh := mul_nonneg (Real.exp_pos C).le hρ
    by_contra! hneg
    linarith [mul_neg_of_pos_of_neg (Real.exp_pos (-(a * T / N))) hneg]
  refine le_trans (b := (1 - ε) * Real.exp (-(((rows qs).card : ℝ) * B.card / N))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr he)
    gcongr
  · have hh := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) hρ
    exact remove_penalty (d := a * T / N) (by gcongr) hpos h
      (herr.trans (sub_le_sub_left hh _))

/-- Uniform probability on the k-element subsets, used only for k ≤ N. -/
noncomputable def profileProbability (N : ℕ) [NeZero N] (k : ℕ) (C ε : ℝ) : ℝ := by
  classical
  let Ω := (univ : Finset (ZMod N)).powersetCard k
  exact ((Ω.filter (fun A => HasCoverageProfile A C ε)).card : ℝ) / Ω.card

open Real Filter

/-- A source admits an ordering and a division into small blocks with the
simultaneous events (5)–(7) for a prescribed map of representatives. -/
def AdmitsBlocks (rep : Finset (ZMod N) → Finset (ZMod N)) (k : ℕ) (C : ℝ)
    (A : Finset (ZMod N)) : Prop :=
  let L := log k
  let h := log L
  let ξ := tolerance C h
  ∃ qs : List (Finset (ZMod N)), rows qs = A ∧
    (qs.length : ℝ) ≤ 2 * exp C * h ^ 7 ∧ PartitionBound k C h qs ∧
    BlockEstimates rep ⌊C * N / k⌋₊ (k / L) ξ (2 * ξ) (2 * qs.length * ξ) qs (fun _ => 1) 0

/-- Specialize the deterministic argument to the logarithmic range in (1). -/
theorem profile_of_blocks {k : ℕ} {C : ℝ}
    (hk : 0 < k) (hN : k ^ 2 ≤ N) (hC : 1 ≤ C) (hh : 32 ≤ log (log k))
    (hr : N * exp (2 * C) * log (log k) ^ 20 ≤ (k : ℝ) ^ 2 * log k)
    (rep : Finset (ZMod N) → Finset (ZMod N))
    (hrep : ∀ B : Finset (ZMod N), B.card ≤ ⌊C * N / k⌋₊ → (rep B).card = B.card)
    (A : Finset (ZMod N)) (hc : A.card = k) (hw : AdmitsBlocks rep k C A) :
    HasCoverageProfile A C (1 / log (log k)) := by
  let T := ⌊C * N / k⌋₊
  let h := log (log k)
  obtain ⟨qs, rfl, hm, hp, he⟩ := hw
  have hn := NeZero.pos N
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hh' : 0 < h := by dsimp [h]; linarith
  have hC' : 0 < C := by linarith
  have ht : (k : ℝ) * T / N ≤ C := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ hk').mp (Nat.floor_le (by positivity))
  obtain ⟨hl, hexp⟩ := range_bounds hk' (by exact_mod_cast hN) hC hh hr
  have hCH : 2 * C ≤ h := (le_log_iff_exp_le
    ((exp_pos _).trans_le hexp)).mpr hexp
  obtain ⟨hd, hcap⟩ := numerical_budget hh hCH ht
  have hsmall := smallBlocks_of_partition hk' hC hh hl (by linarith) ht qs hp
    (by rw [hc])
  have hξ : 0 < tolerance C h := by unfold tolerance; positivity
  refine profile_of_estimates rep (cap := C + 1 / 2) hrep (by positivity) (by positivity)
    (show 0 ≤ tolerance C h + 2 * tolerance C h by positivity)
    (show (0 : ℝ) ≤ 2 * qs.length * tolerance C h by positivity) qs hsmall ?_ ?_ ?_ he ?_
  · rw [hc]
    exact hcap
  · intro b hb
    rw [hc, mul_comm] at hb
    exact Nat.le_floor ((le_div_iff₀ hk').mpr hb)
  · change 1 / h ≤ 1
    rw [div_le_one hh']
    dsimp [h]
    linarith
  · exact relative_error_bound (C := C) hh hd (total_error_bound hh (by positivity) hm)

/-- Joint probability estimate. The representative map must be fixed
before sampling the source. Count injective failures in the full product
space, so exterior rows may be fixed while keeping the hidden rows independent. -/
def SimultaneousBlockProbability : Prop :=
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ N : ℕ, ∀ [NeZero N], k ^ 2 ≤ N →
      ∀ C : ℝ, 1 ≤ C →
      let h := log (log k)
      N * exp (2 * C) * h ^ 20 ≤ (k : ℝ) ^ 2 * log k →
      ∀ rep : Finset (ZMod N) → Finset (ZMod N), Approximates k rep →
        2 * h * (distinctFailures k (AdmitsBlocks rep k C)).card ≤ (N : ℝ) ^ k

/-- Simultaneous sharp coverage up to a growing budget, including sources
below square-root size. All logarithms are natural. -/
theorem profile_probability_of_block_probability (hprobability : SimultaneousBlockProbability) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ N : ℕ, ∀ [NeZero N], k ^ 2 ≤ N →
      ∀ C : ℝ, 1 ≤ C →
      let h := Real.log (Real.log k)
      N * Real.exp (2 * C) * h ^ 20 ≤ (k : ℝ) ^ 2 * Real.log k →
      1 - 1 / h ≤ profileProbability N k C (1 / h) := by
  classical
  obtain ⟨k₀, h₀⟩ := hprobability
  have hh : ∀ᶠ k : ℕ in atTop, 32 ≤ log (log k) :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop _)
  obtain ⟨k₁, h₁⟩ := eventually_atTop.mp (hh.and eventually_approximates)
  refine ⟨max (max k₀ k₁) 1, ?_⟩
  intro k hk N _ hN C hC h hr
  obtain ⟨⟨h0, h1⟩, h2⟩ := (and_congr_left' (max_le_iff)).mp (max_le_iff.mp hk)
  obtain ⟨hhk, happrox⟩ := h₁ k h1
  have hpos : 0 < log (log k) := lt_of_lt_of_le (by norm_num) hhk
  have hk' : (0 : ℝ) < k := by exact_mod_cast h2
  have hn : (N : ℝ) ≤ (k : ℝ) ^ 3 := by
    have hlow : (N : ℝ) ≤ N * exp (2 * C) * h ^ 20 := by
      have hh' : 1 ≤ h := by dsimp [h]; linarith
      exact (le_mul_of_one_le_right (by positivity : 0 ≤ (N : ℝ))
        (one_le_exp_iff.mpr (by linarith : 0 ≤ 2 * C))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh'))
    rw [pow_succ]
    exact (hlow.trans hr).trans
      (mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hk']) (sq_nonneg _))
  obtain ⟨rep, hrep⟩ := happrox N hn
  have hprob := h₀ k h0 N hN C hC hr rep hrep
  apply (exact_slice _ hpos hN hprob).trans
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro A hA
  obtain ⟨hΩ, he⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨hΩ, profile_of_blocks h2 hN hC hhk hr rep (fun B _ => hrep.1 B) A
    (mem_powersetCard.mp hΩ).2 he⟩

end RandomTranslateCoverage
