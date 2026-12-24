module

public import Mathlib.Analysis.Subadditive
public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.Basic
public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.BridgeDecomposition

/-!
# The connective constant of the honeycomb lattice

The theorem of Duminil-Copin and Smirnov says that on the honeycomb lattice the number
`sawCount honeycomb v n` of self-avoiding walks with `n` steps grows like `√(2 + √2) ^ n`: this is
the connective constant (`tendsto_sawCount_honeycomb`). The value was predicted by Nienhuis. By
Fekete's lemma, `√(2 + √2) ^ n` is also a lower bound for every `n` (`pow_le_sawCount_honeycomb`).

As a consequence, the critical probability of bond percolation on the honeycomb lattice is at least
`1 / √(2 + √2)` (`inv_sqrt_le_criticalProbability_honeycomb`).

References: H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice
equals √(2+√2)*, Ann. of Math. 175 (2012) 1653–1665, Theorem 1; B. Nienhuis, *Exact critical point
and critical exponents of O(n) models in two dimensions*, Phys. Rev. Lett. 49 (1982) 1062–1065.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.SelfAvoidingWalk

open Real HoneycombVertex Finset Filter
open scoped Topology ENNReal

/-- The walk on the honeycomb lattice with labels `l`, from its last vertex to its first one. -/
def labelWalk (v : HoneycombVertex) : (l : List (Fin 3)) → honeycomb.Walk (walkEnd v l) v
  | [] => .nil
  | i :: l => .cons (honeycomb_adj.2 ⟨i, (step_step i _).symm⟩) (labelWalk v l)

theorem support_labelWalk (v : HoneycombVertex) (l : List (Fin 3)) :
    (labelWalk v l).support = trail v l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [labelWalk, SimpleGraph.Walk.support_cons, ih]; rfl

theorem trail_injective (v : HoneycombVertex) : Function.Injective (trail v) := by
  intro l m h
  induction l generalizing m with
  | nil =>
    have := congrArg List.length h
    rw [length_trail, length_trail] at this
    exact (List.length_eq_zero_iff.1 (by simpa using this.symm)).symm
  | cons i l ih =>
    cases m with
    | nil => simpa [length_trail] using congrArg List.length h
    | cons j m =>
      rw [trail, trail, List.cons.injEq] at h
      obtain rfl := ih h.2
      rw [step_left_injective h.1]

theorem exists_labelWalk_eq {v w : HoneycombVertex} (p : honeycomb.Walk w v) :
    ∃ l, trail v l = p.support := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | @cons u w' v h p ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨i, hi⟩ := honeycomb_adj.1 h
    have : walkEnd v l = w' := by
      obtain ⟨t, ht⟩ := trail_eq_cons v l
      have h₁ := hl
      rw [ht, ← SimpleGraph.Walk.cons_tail_support] at h₁
      exact (List.cons.inj h₁).1
    have h₂ : step i w' = u := by rw [hi, step_step]
    exact ⟨i :: l, by rw [SimpleGraph.Walk.support_cons, trail, this, h₂, hl]⟩

/-- On the honeycomb lattice, self-avoiding walks from any vertex are lists of labels. -/
theorem sawCount_honeycomb (v : HoneycombVertex) (n : ℕ) :
    sawCount honeycomb v n = wordCount IsSelfAvoiding n := by
  classical
  rw [sawCount, wordCount, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun l _ ↦ ⟨walkEnd v l, (labelWalk v l).reverse⟩) ?_ ?_ ?_
  · intro l hl
    simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hl ⊢
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_reverse_iff, SimpleGraph.Walk.isPath_def, support_labelWalk,
        nodup_trail_iff]
      exact hl.2
    · have := (labelWalk v l).length_support
      rw [support_labelWalk, length_trail] at this
      rw [SimpleGraph.Walk.length_reverse]
      omega
  · intro l m _ _ h
    refine trail_injective v ?_
    have h₁ : ∀ p q : (w : HoneycombVertex) × honeycomb.Walk v w, p = q →
        p.2.support = q.2.support := by rintro p _ rfl; rfl
    have h₂ := h₁ _ _ h
    simp only [SimpleGraph.Walk.support_reverse, support_labelWalk, List.reverse_inj] at h₂
    exact h₂
  · rintro ⟨w, p⟩ ⟨hp, hn⟩
    obtain ⟨l, hl⟩ := exists_labelWalk_eq p.reverse
    have hw : walkEnd v l = w := by
      obtain ⟨t, ht⟩ := trail_eq_cons v l
      have h₁ := hl
      rw [ht, ← SimpleGraph.Walk.cons_tail_support] at h₁
      exact (List.cons.inj h₁).1
    subst hw
    refine ⟨l, ?_, ?_⟩
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_words]
      constructor
      · have := p.reverse.length_support
        rw [← hl, length_trail, SimpleGraph.Walk.length_reverse, hn] at this
        omega
      · rw [← nodup_trail_iff v, hl, ← SimpleGraph.Walk.isPath_def,
          SimpleGraph.Walk.isPath_reverse_iff]
        exact hp
    · congr 1
      rw [← SimpleGraph.Walk.reverse_reverse p]
      congr 1
      refine SimpleGraph.Walk.ext_support ?_
      rw [support_labelWalk, hl]

/-- Self-avoiding walks can be cut, so their number is submultiplicative. -/
theorem submultiplicative_wordCount :
    Submultiplicative fun n ↦ (wordCount IsSelfAvoiding n : ℝ) := by
  classical
  intro m n
  rw [← Nat.cast_mul, Nat.cast_le, wordCount, wordCount, wordCount, ← card_product]
  refine card_le_card_of_injOn (fun l ↦ (l.take m, l.drop m)) (fun l hl ↦ ?_) fun l _ l' _ h ↦ ?_
  · simp only [coe_filter, mem_words, Set.mem_ofPred_eq, coe_product, Set.mem_prod,
      List.length_take, List.length_drop] at hl ⊢
    have h := hl.2
    rw [← List.take_append_drop m l] at h
    exact ⟨⟨by omega, h.of_append.1⟩, by omega, h.of_append.2⟩
  · have h₁ : l.take m = l'.take m := (Prod.ext_iff.1 h).1
    have h₂ : l.drop m = l'.drop m := (Prod.ext_iff.1 h).2
    rw [← List.take_append_drop m l, h₁, h₂, List.take_append_drop]

theorem tendsto_wordCount :
    Tendsto (fun n ↦ (wordCount IsSelfAvoiding n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 √(2 + √2)) ∧
      submultiplicative_wordCount.lim = √(2 + √2) := by
  have h₀ (n : ℕ) : (0 : ℝ) ≤ wordCount IsSelfAvoiding n := Nat.cast_nonneg _
  have hlim := submultiplicative_wordCount.tendsto_lim h₀
  suffices h : submultiplicative_wordCount.lim = √(2 + √2) from ⟨h ▸ hlim, h⟩
  have hx := criticalFugacity_pos
  have hinv : √(2 + √2) = criticalFugacity⁻¹ := by rw [criticalFugacity, inv_inv]
  have hterm (y : ℝ) (hy : 0 ≤ y) (n : ℕ) : (wordCount IsSelfAvoiding n : ℝ≥0∞) *
      ENNReal.ofReal y ^ n = ENNReal.ofReal (wordCount IsSelfAvoiding n * y ^ n) := by
    rw [ENNReal.ofReal_mul (h₀ n), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hy]
  rw [hinv]
  apply le_antisymm
  · -- the series converges below the critical fugacity
    refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    have ha₀ : 0 < a := (inv_pos.2 hx).trans ha
    have hq₁ : (a * criticalFugacity)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ ((inv_lt_iff_one_lt_mul₀ hx).1 ha)
    have h₁ := walkSum_isSelfAvoiding_ne_top (q := (a * criticalFugacity)⁻¹) (by positivity) hq₁
    rw [critical, ← ENNReal.ofReal_mul (by positivity),
      show (a * criticalFugacity)⁻¹ * criticalFugacity = a⁻¹ by field_simp, walkSum_eq_tsum] at h₁
    have h₂ := (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h₁).eventually_le_const zero_lt_one
    refine le_of_tendsto hlim ?_
    filter_upwards [h₂, eventually_ne_atTop 0] with n hn hn₀
    rw [hterm _ (by positivity), ENNReal.ofReal_le_one, inv_pow, ← div_eq_mul_inv,
      div_le_one (by positivity)] at hn
    calc (wordCount IsSelfAvoiding n : ℝ) ^ (n : ℝ)⁻¹ ≤ (a ^ n) ^ (n : ℝ)⁻¹ :=
          Real.rpow_le_rpow (h₀ n) hn (by positivity)
      _ = a := Real.pow_rpow_inv_natCast ha₀.le hn₀
  · -- the series diverges at the critical fugacity
    by_contra! hlt
    obtain ⟨r, hr₁, hr₂⟩ := exists_between hlt
    have hr₀ : 0 ≤ r := (ge_of_tendsto' hlim fun n ↦ by positivity).trans hr₁.le
    have hr₃ : r * criticalFugacity < 1 := by
      have := mul_lt_mul_of_pos_right hr₂ hx
      rwa [inv_mul_cancel₀ hx.ne'] at this
    have h₁ := walkSum_isSelfAvoiding_eq_top
    rw [walkSum_eq_tsum, critical, tsum_congr (hterm _ hx.le)] at h₁
    refine absurd h₁ (Summable.tsum_ofReal_ne_top ?_)
    refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ (r * criticalFugacity) ^ n)
      (summable_geometric_of_lt_one (by positivity) hr₃) ?_
    filter_upwards [hlim.eventually_lt_const hr₁, eventually_ne_atTop 0] with n hn hn₀
    rw [Real.norm_of_nonneg (by positivity), mul_pow]
    gcongr
    rw [← Real.rpow_inv_natCast_pow (h₀ n) hn₀]
    exact pow_le_pow_left₀ (by positivity) hn.le n

/-- **The connective constant of the honeycomb lattice** (Duminil-Copin and Smirnov): the number
`c n` of self-avoiding walks with `n` steps from a vertex satisfies `c n ^ (1 / n) → √(2 + √2)`. -/
theorem tendsto_sawCount_honeycomb (v : HoneycombVertex) :
    Tendsto (fun n ↦ (sawCount honeycomb v n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 √(2 + √2)) := by
  simp only [sawCount_honeycomb]
  exact tendsto_wordCount.1

/-- There are at least `√(2 + √2) ^ n` self-avoiding walks with `n` steps on the honeycomb
lattice. -/
theorem pow_le_sawCount_honeycomb (v : HoneycombVertex) (n : ℕ) :
    √(2 + √2) ^ n ≤ sawCount honeycomb v n := by
  have h₀ (n : ℕ) : (0 : ℝ) ≤ wordCount IsSelfAvoiding n := Nat.cast_nonneg _
  rw [sawCount_honeycomb]
  rcases eq_or_ne n 0 with rfl | hn
  · have : wordCount IsSelfAvoiding 0 = 1 := by
      simp [wordCount, words, filter_singleton, isSelfAvoiding_nil]
    simp [this]
  · rw [← Real.rpow_inv_natCast_pow (h₀ n) hn, ← tendsto_wordCount.2]
    exact pow_le_pow_left₀ (tendsto_wordCount.2 ▸ by positivity)
      (submultiplicative_wordCount.lim_le_rpow h₀ hn) n

/-- The critical probability of bond percolation on the honeycomb lattice is at least
`1 / √(2 + √2)`. -/
theorem inv_sqrt_le_criticalProbability_honeycomb (v : HoneycombVertex) :
    (√(2 + √2))⁻¹ ≤ criticalProbability honeycomb v := by
  have (v : HoneycombVertex) : Finite (honeycomb.neighborSet v) :=
    (Set.finite_range fun i ↦ step i v).subset fun w hw ↦ by
      obtain ⟨i, hi⟩ := honeycomb_adj.1 hw
      exact ⟨i, hi.symm⟩
  have : honeycomb.LocallyFinite := fun v ↦ Fintype.ofFinite _
  refine inv_le_criticalProbability ?_ (tendsto_sawCount_honeycomb v)
  rw [Real.one_le_sqrt]
  linarith [Real.sqrt_nonneg 2]

end TruthMines.Core.Probability.StatMech.SelfAvoidingWalk
