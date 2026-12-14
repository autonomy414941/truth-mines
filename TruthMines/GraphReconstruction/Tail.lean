import TruthMines.GraphReconstruction.Edits
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-!
# A lower tail bound for comparisons on disjoint edges

No independence of the edges is required. We pair each graph with the
graph obtained by toggling one edge of a comparison. The other comparisons
on this grid cannot see the edit. A uniform bound on the ratio of the two
weights suffices to obtain exponential decay.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace GraphReconstruction

variable {V : Type*} {m q : ℕ} {x y : Fin m → V}

/-- Change the status of the unordered pair a,b. -/
def toggle (a b : V) (G : SimpleGraph V) : SimpleGraph V :=
  fromEdgeSet {e | e ∈ G.edgeSet ↔ e ≠ s(a, b)}

theorem toggle_other {a b u v : V} (G : SimpleGraph V) (h : s(u, v) ≠ s(a, b)) :
    (toggle a b G).Adj u v ↔ G.Adj u v := by
  simp only [toggle, fromEdgeSet_adj, Set.mem_ofPred, mem_edgeSet, ne_eq, h, not_false_eq_true, iff_true]
  exact ⟨And.left, fun ha => ⟨ha, ha.ne⟩⟩

theorem toggle_self {a b : V} (G : SimpleGraph V) (h : a ≠ b) :
    (toggle a b G).Adj a b ↔ ¬G.Adj a b := by
  simp [toggle, fromEdgeSet_adj, h]

theorem toggle_involutive (a b : V) : Function.Involutive (toggle a b) := by
  intro G
  apply SimpleGraph.ext
  funext u v
  apply propext
  by_cases hu : u = v
  · subst u; simp
  simp only [toggle, fromEdgeSet_adj, Set.mem_ofPred, mem_edgeSet, hu, ne_eq, not_false_eq_true,
    and_true]
  tauto

/-- A nonnegative weight with bounded ratios across one-edge changes.
For a probability mass this is equivalent to requiring that, conditional
on all other pairs, each status has probability at least 1/(q+1) whenever
the conditioning event has positive mass. -/
def BoundedOdds (w : SimpleGraph V → ℝ) (q : ℕ) : Prop :=
  (∀ G, 0 ≤ w G) ∧ ∀ a b, a ≠ b → ∀ G, w G ≤ q * w (toggle a b G)

def decay (q : ℕ) : ℝ := (4 * q : ℝ) / (4 * q + 1)

theorem decay_nonneg (q : ℕ) : 0 ≤ decay q := by unfold decay; positivity

private theorem decay_pow (hq : 1 ≤ q) {k N : ℕ} (h : 4 * q * k ≤ N) :
    (2 : ℝ) ^ k * decay q ^ N ≤ 1 := by
  have hp : (0 : ℝ) < 4 * q := by positivity
  have h1 : decay q ≤ 1 := by
    unfold decay
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : (2 : ℝ) ≤ (1 + (4 * q : ℝ)⁻¹) ^ (4 * q) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [inv_nonneg.mpr hp.le]) _)
    push_cast
    rw [mul_inv_cancel₀ hp.ne']
    norm_num
  have he : (1 + (4 * q : ℝ)⁻¹) * decay q = 1 := by
    unfold decay
    rw [← mul_div_assoc, add_mul, inv_mul_cancel₀ hp.ne', one_mul, div_self (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ k * decay q ^ (4 * q * k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (decay_nonneg q) h1 h) (by positivity)
    _ = (2 * decay q ^ (4 * q)) ^ k := by rw [pow_mul, mul_pow]
    _ ≤ 1 := by
      refine pow_le_one₀ (mul_nonneg (by norm_num) (pow_nonneg (decay_nonneg _) _)) ?_
      apply le_trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (decay_nonneg q) _))
      rw [← mul_pow, he, one_pow]

private theorem decay_pair (hq : 1 ≤ q) {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ q * b) :
    a + b / 2 ≤ decay q * (a + b) := by
  unfold decay
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith [mul_le_mul_of_nonneg_right hq' hb]

variable [Fintype V] {w : SimpleGraph V → ℝ}

private def penalty (x y : Fin m → V) (t : Fin m × V) (G : SimpleGraph V) : ℝ :=
  if mismatch x y t G then 1 / 2 else 1

omit [Fintype V] in
private theorem penalty_nonneg (x y : Fin m → V) (t : Fin m × V) (G : SimpleGraph V) :
    0 ≤ penalty x y t G := by unfold penalty; split <;> norm_num

private theorem toggle_here (hp : DisjointPairs x y)
    {t : Fin m × V} (ht : t ∈ grid x y) (G : SimpleGraph V) :
    mismatch x y t (toggle t.2 (x t.1) G) ↔ ¬mismatch x y t G := by
  have hne : t.2 ≠ x t.1 := fun h => outside_grid ht (h.symm ▸ mem_endpoints_left x y t.1)
  have he : s(t.2, y t.1) ≠ s(t.2, x t.1) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact hp.2.2 _ _ h.2.symm
    · exact hne h.1
  unfold mismatch
  rw [toggle_self G hne, toggle_other G he]
  tauto

private theorem toggle_elsewhere (hp : DisjointPairs x y)
    {t u : Fin m × V} (hu : u ∈ grid x y) (hne : u ≠ t) (G : SimpleGraph V) :
    penalty x y u (toggle t.2 (x t.1) G) = penalty x y u G := by
  have h1 : s(u.2, x u.1) ≠ s(t.2, x t.1) :=
    fun h => hne (grid_inj hp hu (.inl rfl) (.inl rfl) h)
  have h2 : s(u.2, y u.1) ≠ s(t.2, x t.1) :=
    fun h => hne (grid_inj hp hu (.inr rfl) (.inl rfl) h)
  unfold penalty
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  simp only [mismatch, toggle_other G h1, toggle_other G h2]

private theorem penalty_sum (hw : BoundedOdds w q) (hq : 1 ≤ q) (hp : DisjointPairs x y)
    (S : Finset (Fin m × V)) (hs : S ⊆ grid x y) :
    (∑ G, w G * ∏ t ∈ S, penalty x y t G) ≤ decay q ^ S.card * ∑ G, w G := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    have htg := hs (mem_insert_self _ _)
    have hsub := (subset_insert t S).trans hs
    let e := (toggle_involutive t.2 (x t.1)).toPerm _
    let F (G : SimpleGraph V) := w G * ∏ u ∈ S, penalty x y u G
    let L (G : SimpleGraph V) := w G * ∏ u ∈ insert t S, penalty x y u G
    have hne : t.2 ≠ x t.1 := fun h => outside_grid htg (h.symm ▸ mem_endpoints_left x y _)
    have hf (G) : 0 ≤ F G := mul_nonneg (hw.1 _) (prod_nonneg fun _ _ => penalty_nonneg _ _ _ _)
    have hratio (G) : F G ≤ q * F (e G) := by
      have heq : (∏ u ∈ S, penalty x y u (e G)) = ∏ u ∈ S, penalty x y u G :=
        prod_congr rfl fun u hu => toggle_elsewhere hp (hsub hu) (by rintro rfl; exact ht hu) G
      unfold F
      rw [heq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw.2 _ _ hne G)
        (prod_nonneg fun _ _ => penalty_nonneg _ _ _ _)
    have hl (G) : L G = if mismatch x y t G then F G / 2 else F G := by
      unfold L F
      rw [prod_insert ht, penalty]
      split <;> ring
    have hpair (G) : L G + L (e G) ≤ decay q * (F G + F (e G)) := by
      have heq : mismatch x y t (e G) ↔ ¬mismatch x y t G := toggle_here hp htg G
      rw [hl, hl, heq]
      by_cases hg : mismatch x y t G
      · rw [ite_eq_left hg, ite_eq_right (not_not.mpr hg), add_comm, add_comm (F G)]
        have hh := hratio (e G)
        rw [show e (e G) = G from toggle_involutive _ _ G] at hh
        exact decay_pair hq (hf G) hh
      · rw [ite_eq_right hg, ite_eq_left hg]
        exact decay_pair hq (hf (e G)) (hratio G)
    have hsum := sum_le_sum (s := univ) (fun G _ => hpair G)
    rw [sum_add_distrib, Equiv.sum_comp e, ← mul_sum, sum_add_distrib, Equiv.sum_comp e] at hsum
    refine le_trans (show ∑ G, L G ≤ decay q * ∑ G, F G by linarith only [hsum]) ?_
    rw [card_insert_of_notMem ht, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hsub) (decay_nonneg _)

variable {W : Finset (Sym2 V)}

private theorem scaled_penalty {G : SimpleGraph V} {d : ℕ} (h : (mismatches x y W G).card ≤ d) :
    1 ≤ (2 : ℝ) ^ d * ∏ t ∈ live (grid x y) (testEdges x y) W, penalty x y t G := by
  have he : (∏ t ∈ live (grid x y) (testEdges x y) W, penalty x y t G) = ((1 : ℝ) / 2) ^ (mismatches x y W G).card := by
    unfold penalty
    rw [← prod_filter, prod_const]
    rfl
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h) (by positivity))
  rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow]

private theorem fixed_mask_tail (hw : BoundedOdds w q) (hq : 1 ≤ q) (hp : DisjointPairs x y)
    (W : Finset (Sym2 V)) (d : ℕ) :
    (∑ G with (mismatches x y W G).card ≤ d, w G) ≤
      2 ^ d * (decay q ^ (live (grid x y) (testEdges x y) W).card * ∑ G, w G) := by
  let T := live (grid x y) (testEdges x y) W
  let F (G : SimpleGraph V) := w G * ∏ t ∈ T, penalty x y t G
  have hle : (∑ G with (mismatches x y W G).card ≤ d, w G) ≤ 2 ^ d * ∑ G, F G := by
    rw [sum_filter, mul_sum]
    refine sum_le_sum fun G _ => ?_
    unfold F
    split
    next h =>
      have hh := mul_le_mul_of_nonneg_left (scaled_penalty h) (hw.1 G)
      rwa [mul_one, mul_left_comm] at hh
    next =>
      exact mul_nonneg (by positivity) (mul_nonneg (hw.1 _)
        (prod_nonneg fun _ _ => penalty_nonneg _ _ _ _))
  have hs : T ⊆ grid x y := fun _ h => (mem_live.mp h).1
  exact hle.trans (mul_le_mul_of_nonneg_left (penalty_sum hw hq hp T hs) (by positivity))

/-- Lower tail for a fixed list of disjoint pairs, allowing the adversary
to overwrite the random set of locations W for free. The hypothesis on W
bounds the mean of a power of its number of surviving comparisons. -/
theorem mismatch_tail {Ω : Type*} [Fintype Ω] (W : Ω → Finset (Sym2 V))
    (hw : BoundedOdds w q) (hq : 1 ≤ q) (hp : DisjointPairs x y) {Q k d : ℕ}
    (hQ : 1 ≤ Q) (hsize : 4 * Q * (k + d) ≤ (grid x y).card)
    (hmask : (∑ z, decay q ^ (live (grid x y) (testEdges x y) (W z)).card) ≤
      Fintype.card Ω * decay Q ^ (grid x y).card) :
    (2 : ℝ) ^ k * (∑ a : Ω × SimpleGraph V with (mismatches x y (W a.1) a.2).card ≤ d, w a.2)
      ≤ ∑ a : Ω × SimpleGraph V, w a.2 := by
  have hmass : 0 ≤ ∑ G, w G := sum_nonneg fun _ _ => hw.1 _
  rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← sum_filter]
  rw [sum_const, nsmul_eq_mul, card_univ]
  calc
    _ ≤ (2 : ℝ) ^ k * ∑ z, 2 ^ d *
          (decay q ^ (live (grid x y) (testEdges x y) (W z)).card * ∑ G, w G) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
        fixed_mask_tail hw hq hp (W z) d) (by positivity)
    _ = (2 : ℝ) ^ (k + d) *
          ((∑ z, decay q ^ (live (grid x y) (testEdges x y) (W z)).card) * ∑ G, w G) := by
      rw [← mul_sum, ← sum_mul, pow_add, mul_assoc]
    _ ≤ 2 ^ (k + d) * (Fintype.card Ω * decay Q ^ (grid x y).card * ∑ G, w G) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmask hmass) (by positivity)
    _ = (2 ^ (k + d) * decay Q ^ (grid x y).card) * (Fintype.card Ω * ∑ G, w G) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (decay_pow hQ hsize)

end GraphReconstruction
