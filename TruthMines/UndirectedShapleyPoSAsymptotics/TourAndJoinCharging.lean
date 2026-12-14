import TruthMines.UndirectedShapleyPoSAsymptotics.MulticastForestAndScale
import TruthMines.UndirectedShapleyPoSAsymptotics.BridgeAbsorption
import TruthMines.UndirectedShapleyPoSAsymptotics.GuardedDynamics
import TruthMines.UndirectedShapleyPoSAsymptotics.ActivationAndBounds

/-!
# Terminal-Shortcut Dyadic Rearrangement and Full-Range `[0, 2 c(E)]` Steiner Join Absorption

This module connects our multi-source constant-`1` homogenization machinery (`Homogenization.lean`,
`GuardedDynamics.lean`) and `25`-player group bridge absorption (`BridgeAbsorption.lean`) directly
to the multi-scale disjoint-interval saturation hypothesis `hsat` of `MultiScaleCharging.lean` and
closes the `[0, 2 c(E)]` Steiner ear `1 -> 2` join dichotomy:

1. **Antitonicity of `H_m / m` and Dyadic Class Rearrangement (`harmonicSum_div_antitone`,
   `sum_antitone_le_sum_range`, `weighted_harmonic_rearrangement_le`,
   `homogenization_dyadic_class_budget_le`,
   `multicast_homogenization_interval_saturation_of_drop`)**:
   Along a terminal-to-terminal shortcut tour `Q_0, ..., Q_{k-1}` of `T★`, grouping connector walks
   by dyadic class `cls(h) = β` (`walkEdgeCost(Q_h) ≤ 256 ^ (β + 1)`) and applying the greedy
   rearrangement inequality for the decreasing sequence `m ↦ H_m / m` (`1 ≤ m`) bounds the
   homogenization cost gap `C_{a_0}(σ) - C_{a_k}(σ)` at any `IsEoptLocalMin` state by
   `∑_{β < B} 256 ^ (β + 1) * (H_{n_{I, β}}) ^ 2` (with leading factor `1`, vs. factor `4` in
   Freeman–Haney–Panigrahi 2016). Consequently, any payment drop `≥ 256 ^ α / 64` across an
   interval of classes `< α - 1` immediately yields the exact `hsat` saturation certificate
   required by `MultiScaleCharging.lean`.

2. **Full-Range `[0, 2 c(E)]` Steiner Ear `1 -> 2` Join Absorption Dichotomy
   (`join_move_pre_deviation_cost_gt`, `single_neighbor_loadTwo_assisted_absorb`,
   `steiner_join_full_range_potential_drop_dichotomy`)**:
   Whenever a second-branch player `p₁ ≠ x₀` makes an improving join move along a zero-load bridge
   `B₁` onto a load-`1` Steiner ear `E_v` followed by suffix `P_w` (`σ' = update σ p₁ p_join`),
   `p₁`'s pre-join payment satisfies
   `C_{p₁}(σ) > walkEdgeCost(B₁) + (1 / 2) * walkEdgeCost(E_v) + walkSharedPay(σ', P_w)`:
   - **Small-bridge regime (`walkEdgeCost(B₁) ≤ (1 / 5) * walkEdgeCost(E_v)`)**: in `σ'`, `B₁` has
     load `1` and `E_v` has load `2`, so *a single neighbor* `q ∉ {x₀, p₁}` pays `(1 / 2) c(B₁) +
     (1 / 3) c(E_v) ≤ (13 / 30) c(E_v) < (1 / 2) c(E_v)` and strictly reduces `rosenthalPotential`
     even when fewer than `25` terminals reside in the local tour interval.
   - **Intermediate-bridge regime (`(1 / 5) * walkEdgeCost(E_v) ≤ walkEdgeCost(B₁) ≤
     2 * walkEdgeCost(E_v)`)**: `C_{p₁}(σ)` exceeds `(7 / 10) * walkEdgeCost(E_v) +
     walkSharedPay(σ', P_w)`, giving a `> (1 / 5) c(E_v)` margin above the `(1 / 2) c(E_v)`
     threshold of `groupBridgeAbsorb_potential_lt_of_le_two_mul_ear` (`BridgeAbsorption.lean`).
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-! ## 1. Antitonicity of `H_m / m` and Dyadic Class Rearrangement -/

lemma harmonicSum_succ_div_le {m : ℕ} (hm : 1 ≤ m) :
    harmonicSum (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ harmonicSum m / (m : ℝ) := by
  have hm_pos_nat : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hH_ge_one : (1 : ℝ) ≤ harmonicSum m := harmonicSum_pos_of_pos hm_pos_nat
  rw [div_le_div_iff₀ hm1_pos hm_pos]
  have hsucc : harmonicSum (m + 1) = harmonicSum m + 1 / ((m + 1 : ℕ) : ℝ) := rfl
  rw [hsucc]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hdiv_le : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hexp :
      (harmonicSum m + 1 / ((m : ℝ) + 1)) * (m : ℝ) =
        harmonicSum m * (m : ℝ) + (m : ℝ) / ((m : ℝ) + 1) := by
    ring
  have hrhs :
      harmonicSum m * ((m : ℝ) + 1) = harmonicSum m * (m : ℝ) + harmonicSum m := by
    ring
  linarith

/-- The sequence `m ↦ H_m / m` is decreasing (antitone) for `1 ≤ a ≤ b`. -/
theorem harmonicSum_div_antitone {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    harmonicSum b / (b : ℝ) ≤ harmonicSum a / (a : ℝ) := by
  induction hab with
  | refl => exact le_rfl
  | @step k hak ih =>
    have hk1 : 1 ≤ k := le_trans ha hak
    exact (harmonicSum_succ_div_le hk1).trans ih

/-- Greedy rearrangement inequality on `ℕ`: for any antitone function `f : ℕ → ℝ` and any finite
subset `F : Finset ℕ`, `∑ h ∈ F, f h ≤ ∑ r ∈ range F.card, f r`. -/
lemma sum_antitone_le_sum_range {f : ℕ → ℝ}
    (hf_anti : ∀ ⦃x y : ℕ⦄, x ≤ y → f y ≤ f x) (F : Finset ℕ) :
    (∑ h ∈ F, f h) ≤ ∑ r ∈ range F.card, f r := by
  suffices haux : ∀ (n : ℕ) (S : Finset ℕ), S.card = n → (∑ h ∈ S, f h) ≤ ∑ r ∈ range n, f r from
    haux F.card F rfl
  intro n
  induction n with
  | zero =>
    intro S hcard
    rw [card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro S hcard
    have hne : S.Nonempty := card_pos.mp (by omega)
    let m := S.max' hne
    have hm : m ∈ S := max'_mem S hne
    let S' := S.erase m
    have hcard' : S'.card = k := by
      dsimp only [S']
      rw [card_erase_of_mem hm, hcard]
      rfl
    have hsub : S ⊆ range (m + 1) := by
      intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (le_max' S x hx))
    have hk_le_m : k ≤ m := by
      have hc := card_le_card hsub
      rw [hcard, card_range] at hc
      omega
    have hfm : f m ≤ f k := hf_anti hk_le_m
    have hih := ih S' hcard'
    rw [← insert_erase hm, sum_insert (notMem_erase m S), sum_range_succ]
    linarith

/-- For any subset of tour indices `F : Finset ℕ`, the harmonic homogenization weights satisfy
`∑_{h ∈ F} H_{h+1} / (h + 1) ≤ (H_{|F|})²`. -/
theorem weighted_harmonic_rearrangement_le (F : Finset ℕ) :
    (∑ h ∈ F, harmonicSum (h + 1) / ((h : ℝ) + 1)) ≤ (harmonicSum F.card) ^ 2 := by
  let f : ℕ → ℝ := fun h ↦ harmonicSum (h + 1) / ((h : ℝ) + 1)
  have hf_anti : ∀ ⦃x y : ℕ⦄, x ≤ y → f y ≤ f x := by
    intro x y hxy
    dsimp only [f]
    have hx1 : 1 ≤ x + 1 := Nat.succ_le_succ (Nat.zero_le x)
    have hxy1 : x + 1 ≤ y + 1 := Nat.add_le_add_right hxy 1
    have h := harmonicSum_div_antitone hx1 hxy1
    push_cast at h
    exact h
  calc (∑ h ∈ F, harmonicSum (h + 1) / ((h : ℝ) + 1))
      = ∑ h ∈ F, f h := rfl
    _ ≤ ∑ r ∈ range F.card, f r := sum_antitone_le_sum_range hf_anti F
    _ = ∑ r ∈ range F.card, harmonicSum (r + 1) / ((r : ℝ) + 1) := rfl
    _ ≤ (harmonicSum F.card) ^ 2 := sum_harmonicSum_div_le_sq F.card

/-- **Terminal-Shortcut Dyadic Homogenization Budget Bound (Constant `1`)**:
At any `IsEoptLocalMin E_opt σ` state in a multicast segment (`∀ h, G.dst (a h) = G.dst (a (h+1))`),
grouping the connector walks `Qsrc 0, ..., Qsrc (k - 1)` in `supp(σ) ∪ E_opt` by dyadic class
`cls h < B` (`walkEdgeCost(Qsrc h) ≤ 256 ^ (cls h + 1)`) yields
`C_{a_0}(σ) - C_{a_k}(σ) ≤ ∑_{β < B} 256 ^ (β + 1) * (H_{n_β})²`. -/
theorem homogenization_dyadic_class_budget_le
    (G : ShapleyNetworkGame V Player) {E_opt : Set (Sym2 V)} {σ : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player) (hdst : ∀ h : ℕ, G.dst (a h) = G.dst (a (h + 1)))
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (k B : ℕ)
    (hinj : ∀ ⦃i j : ℕ⦄, i ≤ k → j ≤ k → a i = a j → i = j)
    (hconn : ∀ h < k,
      ∀ e ∈ (Qsrc h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (cls : ℕ → ℕ)
    (hcls_lt : ∀ h < k, cls h < B)
    (hcls_cost : ∀ h < k, G.walkEdgeCost (Qsrc h) ≤ (256 : ℝ) ^ (cls h + 1)) :
    G.playerCost σ (a 0) - G.playerCost σ (a k) ≤
      ∑ β ∈ range B,
        (256 : ℝ) ^ (β + 1) *
          (harmonicSum (((range k).filter fun h ↦ cls h = β).card)) ^ 2 := by
  have hconn_pair :
      ∀ h < k,
        (∀ e ∈ (Qsrc h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt) ∧
        (∀ e ∈ (G.commonSinkWalk a hdst h).edges,
          (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt) := by
    intro h hhk
    refine ⟨hconn h hhk, ?_⟩
    intro e he
    rw [G.commonSinkWalk_edges_empty] at he
    simp at he
  have hhom :=
    G.isEoptLocalMin_homogenization_bound hmin a Qsrc (G.commonSinkWalk a hdst) k hinj hconn_pair
  have hsimp_rhs :
      (∑ h ∈ range k,
          (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
            (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (G.commonSinkWalk a hdst h))) =
        ∑ h ∈ range k, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qsrc h) := by
    apply sum_congr rfl
    intro h _
    rw [G.walkEdgeCost_commonSinkWalk, add_zero]
  rw [hsimp_rhs] at hhom
  let fib : ℕ → Finset ℕ := fun β ↦ (range k).filter fun h ↦ cls h = β
  have hbi : (range B).biUnion fib = range k := by
    ext h
    simp only [mem_biUnion, mem_range, fib, mem_filter]
    constructor
    · rintro ⟨_, _, hhk, _⟩
      exact hhk
    · intro hhk
      exact ⟨cls h, hcls_lt h hhk, hhk, rfl⟩
  have hpw_disj : Set.PairwiseDisjoint (↑(range B) : Set ℕ) fib := by
    intro β₁ _ β₂ _ hne
    change Disjoint (fib β₁) (fib β₂)
    rw [Finset.disjoint_left]
    intro h h₁ h₂
    have hc₁ : cls h = β₁ := (mem_filter.mp h₁).2
    have hc₂ : cls h = β₂ := (mem_filter.mp h₂).2
    exact hne (hc₁.symm.trans hc₂)
  have hpartition :
      (∑ h ∈ range k, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qsrc h)) =
        ∑ β ∈ range B,
          ∑ h ∈ fib β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qsrc h) := by
    conv_lhs => rw [← hbi]
    exact sum_biUnion hpw_disj
  have hfib_le :
      ∀ β ∈ range B,
        (∑ h ∈ fib β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qsrc h)) ≤
          (256 : ℝ) ^ (β + 1) * (harmonicSum (fib β).card) ^ 2 := by
    intro β _
    calc (∑ h ∈ fib β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qsrc h))
        ≤ ∑ h ∈ fib β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * (256 : ℝ) ^ (β + 1) := by
          apply sum_le_sum
          intro h hh
          rcases mem_filter.mp hh with ⟨hhk, hcb⟩
          have hw_nn : 0 ≤ harmonicSum (h + 1) / ((h : ℝ) + 1) :=
            div_nonneg (harmonicSum_nonneg _) (by positivity)
          have hcost_h := hcls_cost h (mem_range.mp hhk)
          rw [hcb] at hcost_h
          exact mul_le_mul_of_nonneg_left hcost_h hw_nn
      _ = (256 : ℝ) ^ (β + 1) * ∑ h ∈ fib β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro h _
          ring
      _ ≤ (256 : ℝ) ^ (β + 1) * (harmonicSum (fib β).card) ^ 2 :=
          mul_le_mul_of_nonneg_left (weighted_harmonic_rearrangement_le (fib β)) (by positivity)
  exact hhom.trans (hpartition.trans_le (sum_le_sum hfib_le))

/-- **Saturation Certificate Corollary (`hsat` of `MultiScaleCharging.lean`)**:
Whenever player `a 0`'s payment exceeds player `a k`'s payment by at least `256 ^ α / 64` at an
`IsEoptLocalMin` state along a multicast shortcut segment whose connector walks all have dyadic
class `< α - 1`, the interval `range k` satisfies the exact Case-2 saturation hypothesis `hsat` of
`MultiScaleCharging.lean`. -/
theorem multicast_homogenization_interval_saturation_of_drop
    (G : ShapleyNetworkGame V Player) {E_opt : Set (Sym2 V)} {σ : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player) (hdst : ∀ h : ℕ, G.dst (a h) = G.dst (a (h + 1)))
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (k α : ℕ)
    (hinj : ∀ ⦃i j : ℕ⦄, i ≤ k → j ≤ k → a i = a j → i = j)
    (hconn : ∀ h < k,
      ∀ e ∈ (Qsrc h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (cls : ℕ → ℕ)
    (hcls_lt : ∀ h < k, cls h < α - 1)
    (hcls_cost : ∀ h < k, G.walkEdgeCost (Qsrc h) ≤ (256 : ℝ) ^ (cls h + 1))
    (hdrop : (256 : ℝ) ^ α / 64 ≤ G.playerCost σ (a 0) - G.playerCost σ (a k)) :
    (256 : ℝ) ^ α / 64 ≤
      ∑ β ∈ range (α - 1),
        (256 : ℝ) ^ (β + 1) *
          (harmonicSum (((range k).filter fun h ↦ cls h = β).card)) ^ 2 :=
  hdrop.trans
    (G.homogenization_dyadic_class_budget_le hmin a hdst Qsrc k (α - 1)
      hinj hconn cls hcls_lt hcls_cost)

/-! ## 2. Full-Range `[0, 2 c(E)]` Steiner Ear `1 -> 2` Join Absorption Dichotomy -/

lemma edgeLoad_update_add_one_of_notMem
    (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (p₁ : Player) (p_join : G.graph.Path (G.src p₁) (G.dst p₁)) {e : Sym2 V}
    (hnot : e ∉ G.pathEdgeFinset (σ p₁)) (hmem : e ∈ G.pathEdgeFinset p_join) :
    G.edgeLoad (Function.update σ p₁ p_join) e = G.edgeLoad σ e + 1 := by
  have h1 := G.edgeLoad_eq_edgeLoadOther_add (Function.update σ p₁ p_join) p₁ e
  have h2 := G.edgeLoad_eq_edgeLoadOther_add σ p₁ e
  have hoth := G.edgeLoadOther_update σ p₁ p_join e
  have hmem' : e ∈ G.pathEdgeFinset ((Function.update σ p₁ p_join) p₁) := by
    rwa [Function.update_self]
  rw [hoth] at h1
  simp only [hmem', hnot, ↓reduceIte, add_zero] at h1 h2
  omega

/-- **Pre-Join Payment Lower Bound at a `1 -> 2` Steiner Join Event**:
Suppose `B₁` (`z₀ → v`, load `0` in `σ`), `E_v` (`v → w`, load `1` in `σ`, unused by `p₁`), and
`P_w` (`w → dst p₁`) are pairwise edge-disjoint subwalks of `p_join`, and player `p₁`'s unilateral
deviation `σ' = Function.update σ p₁ p_join` reduces `rosenthalPotential`. Then
`walkEdgeCost B₁ + (1 / 2) * walkEdgeCost E_v + walkSharedPay σ' P_w < G.playerCost σ p₁`. -/
theorem join_move_pre_deviation_cost_gt
    (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    {p₁ : Player} (p_join : G.graph.Path (G.src p₁) (G.dst p₁))
    (hpot : G.rosenthalPotential (Function.update σ p₁ p_join) < G.rosenthalPotential σ)
    {z₀ v w : V}
    (B₁ : G.graph.Walk z₀ v) (E_v : G.graph.Walk v w) (P_w : G.graph.Walk w (G.dst p₁))
    (hB_sub : B₁.edges.toFinset ⊆ G.pathEdgeFinset p_join)
    (hE_sub : E_v.edges.toFinset ⊆ G.pathEdgeFinset p_join)
    (hP_sub : P_w.edges.toFinset ⊆ G.pathEdgeFinset p_join)
    (hdisj_BE : Disjoint B₁.edges.toFinset E_v.edges.toFinset)
    (hdisj_BP : Disjoint B₁.edges.toFinset P_w.edges.toFinset)
    (hdisj_EP : Disjoint E_v.edges.toFinset P_w.edges.toFinset)
    (hB_zero : ∀ e ∈ B₁.edges.toFinset, G.edgeLoad σ e = 0)
    (hE_one : ∀ e ∈ E_v.edges.toFinset, G.edgeLoad σ e = 1)
    (hE_not_p₁ : ∀ e ∈ E_v.edges.toFinset, e ∉ G.pathEdgeFinset (σ p₁)) :
    G.walkEdgeCost B₁ + (1 / 2 : ℝ) * G.walkEdgeCost E_v +
        G.walkSharedPay (Function.update σ p₁ p_join) P_w <
      G.playerCost σ p₁ := by
  let σ' := Function.update σ p₁ p_join
  have hdiff := G.rosenthalPotential_update_sub σ p₁ p_join
  have hlt_cost : G.playerCost σ' p₁ < G.playerCost σ p₁ := by linarith
  have hσ'_p₁ : σ' p₁ = p_join := Function.update_self p₁ p_join σ
  have hunion_sub :
      (B₁.edges.toFinset ∪ E_v.edges.toFinset) ∪ P_w.edges.toFinset ⊆
        G.pathEdgeFinset (σ' p₁) := by
    rw [hσ'_p₁]
    exact union_subset (union_subset hB_sub hE_sub) hP_sub
  have hdisj_BE_P :
      Disjoint (B₁.edges.toFinset ∪ E_v.edges.toFinset) P_w.edges.toFinset :=
    disjoint_union_left.mpr ⟨hdisj_BP, hdisj_EP⟩
  have hsum_le :
      (∑ e ∈ B₁.edges.toFinset, G.cost e / (G.edgeLoad σ' e : ℝ)) +
        (∑ e ∈ E_v.edges.toFinset, G.cost e / (G.edgeLoad σ' e : ℝ)) +
        (∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ' e : ℝ)) ≤
      G.playerCost σ' p₁ := by
    unfold playerCost
    have h1 :
        (∑ e ∈ (B₁.edges.toFinset ∪ E_v.edges.toFinset) ∪ P_w.edges.toFinset,
            G.cost e / (G.edgeLoad σ' e : ℝ)) ≤
          ∑ e ∈ G.pathEdgeFinset (σ' p₁), G.cost e / (G.edgeLoad σ' e : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hunion_sub
        (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg (G.edgeLoad σ' e)))
    rw [sum_union hdisj_BE_P, sum_union hdisj_BE] at h1
    exact h1
  have hload_B : ∀ e ∈ B₁.edges.toFinset, G.edgeLoad σ' e = 1 := by
    intro e he
    have hz := hB_zero e he
    have hnot : e ∉ G.pathEdgeFinset (σ p₁) := fun hm ↦ by
      have hpos := G.edgeLoad_pos_of_mem hm
      omega
    have hup := G.edgeLoad_update_add_one_of_notMem σ p₁ p_join hnot (hB_sub he)
    change G.edgeLoad σ' e = G.edgeLoad σ e + 1 at hup
    omega
  have hload_E : ∀ e ∈ E_v.edges.toFinset, G.edgeLoad σ' e = 2 := by
    intro e he
    have ho := hE_one e he
    have hup := G.edgeLoad_update_add_one_of_notMem σ p₁ p_join (hE_not_p₁ e he) (hE_sub he)
    change G.edgeLoad σ' e = G.edgeLoad σ e + 1 at hup
    omega
  have hB_eq :
      (∑ e ∈ B₁.edges.toFinset, G.cost e / (G.edgeLoad σ' e : ℝ)) = G.walkEdgeCost B₁ := by
    unfold walkEdgeCost
    apply sum_congr rfl
    intro e he
    rw [hload_B e he]
    simp
  have hE_eq :
      (∑ e ∈ E_v.edges.toFinset, G.cost e / (G.edgeLoad σ' e : ℝ)) =
        (1 / 2 : ℝ) * G.walkEdgeCost E_v := by
    unfold walkEdgeCost
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    rw [hload_E e he]
    norm_num
    ring
  have hP_eq :
      (∑ e ∈ P_w.edges.toFinset, G.cost e / (G.edgeLoad σ' e : ℝ)) =
        G.walkSharedPay σ' P_w := rfl
  linarith

/-- **Single-Neighbor Load-`2`-Assisted Bridge Absorption (`c(B₁) ≤ (1 / 5) c(E_v)`)**:
Once `B₁` has load `1` and `E_v` has load `2` in profile `σ'` (with `P_w ⊆ σ' p₁` and
`walkEdgeCost B₁ ≤ (1 / 5) * walkEdgeCost E_v`), *a single neighbor* `q` (`B₁, E_v` disjoint from
`σ' q`) rerouting via `(Q_q · B₁ · E_v · P_w).toPath` strictly reduces `rosenthalPotential`
whenever `walkSharedPay σ' P_w + walkEdgeCost Q_q + (13 / 30) * walkEdgeCost E_v < playerCost σ' q`
— requiring only `1` neighbor rather than `25`. -/
theorem single_neighbor_loadTwo_assisted_absorb
    (G : ShapleyNetworkGame V Player) (σ' : G.Profile)
    {p₁ q : Player} (hdst : G.dst q = G.dst p₁)
    {z₀ v w : V}
    (Q_q : G.graph.Walk (G.src q) z₀)
    (B₁ : G.graph.Walk z₀ v) (E_v : G.graph.Walk v w) (P_w : G.graph.Walk w (G.dst p₁))
    (hP_sub : P_w.edges.toFinset ⊆ G.pathEdgeFinset (σ' p₁))
    (hB_one : ∀ e ∈ B₁.edges.toFinset, G.edgeLoad σ' e = 1)
    (hE_two : ∀ e ∈ E_v.edges.toFinset, G.edgeLoad σ' e = 2)
    (hB_not_q : ∀ e ∈ B₁.edges.toFinset, e ∉ G.pathEdgeFinset (σ' q))
    (hE_not_q : ∀ e ∈ E_v.edges.toFinset, e ∉ G.pathEdgeFinset (σ' q))
    (hB_small : G.walkEdgeCost B₁ ≤ (1 / 5 : ℝ) * G.walkEdgeCost E_v)
    (hpay_q :
      G.walkSharedPay σ' P_w + G.walkEdgeCost Q_q + (13 / 30 : ℝ) * G.walkEdgeCost E_v <
        G.playerCost σ' q) :
    let p_q' : G.graph.Path (G.src q) (G.dst q) :=
      (Q_q.append (B₁.append (E_v.append (G.castDstWalk hdst.symm P_w)))).toPath
    G.rosenthalPotential (Function.update σ' q p_q') < G.rosenthalPotential σ' := by
  intro p_q'
  have hsub_pq :
      G.pathEdgeFinset p_q' ⊆
        ((Q_q.edges.toFinset ∪ B₁.edges.toFinset) ∪ E_v.edges.toFinset) ∪ P_w.edges.toFinset := by
    intro e he
    have h1 :
        e ∈ (Q_q.append (B₁.append (E_v.append (G.castDstWalk hdst.symm P_w)))).edges :=
      Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_q' e).mp he)
    simp only [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at h1
    rcases h1 with hQ | hB | hE | hP
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr hQ)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hB)))
    · exact mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hE))
    · exact mem_union_right _ (List.mem_toFinset.mpr hP)
  have hsum_union_mp :
      ∀ X Y : Finset (Sym2 V),
        (∑ e ∈ X ∪ Y, G.marginalPrice σ' q e) ≤
          (∑ e ∈ X, G.marginalPrice σ' q e) + ∑ e ∈ Y, G.marginalPrice σ' q e := by
    intro X Y
    have hun : X ∪ Y = X ∪ (Y \ X) := union_sdiff_self_eq_union.symm
    rw [hun, sum_union disjoint_sdiff_self_right]
    have hs : (∑ e ∈ Y \ X, G.marginalPrice σ' q e) ≤ ∑ e ∈ Y, G.marginalPrice σ' q e :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ G.marginalPrice_nonneg σ' q e)
    linarith
  have hQ_le : (∑ e ∈ Q_q.edges.toFinset, G.marginalPrice σ' q e) ≤ G.walkEdgeCost Q_q :=
    sum_le_sum fun e _ ↦ G.marginalPrice_le_cost σ' q e
  have hB_le :
      (∑ e ∈ B₁.edges.toFinset, G.marginalPrice σ' q e) = (1 / 2 : ℝ) * G.walkEdgeCost B₁ := by
    unfold walkEdgeCost
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    have hnot := hB_not_q e he
    have hl := hB_one e he
    unfold marginalPrice
    simp only [hnot, ↓reduceIte, hl]
    norm_num
    ring
  have hE_le :
      (∑ e ∈ E_v.edges.toFinset, G.marginalPrice σ' q e) = (1 / 3 : ℝ) * G.walkEdgeCost E_v := by
    unfold walkEdgeCost
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    have hnot := hE_not_q e he
    have hl := hE_two e he
    unfold marginalPrice
    simp only [hnot, ↓reduceIte, hl]
    norm_num
    ring
  have hP_le : (∑ e ∈ P_w.edges.toFinset, G.marginalPrice σ' q e) ≤ G.walkSharedPay σ' P_w := by
    unfold walkSharedPay
    apply sum_le_sum
    intro e he
    have hmem : e ∈ G.pathEdgeFinset (σ' p₁) := hP_sub he
    have hle := G.marginalPrice_le_of_mem q hmem
    have hmp : G.marginalPrice σ' p₁ e = G.cost e / (G.edgeLoad σ' e : ℝ) := by
      unfold marginalPrice
      simp [hmem]
    exact hle.trans_eq hmp
  have hnew_cost :
      G.playerCost (Function.update σ' q p_q') q ≤
        G.walkEdgeCost Q_q + (1 / 2 : ℝ) * G.walkEdgeCost B₁ +
          (1 / 3 : ℝ) * G.walkEdgeCost E_v + G.walkSharedPay σ' P_w := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    have h1 :
        (∑ e ∈ G.pathEdgeFinset p_q', G.marginalPrice σ' q e) ≤
          ∑ e ∈ ((Q_q.edges.toFinset ∪ B₁.edges.toFinset) ∪ E_v.edges.toFinset) ∪
              P_w.edges.toFinset,
            G.marginalPrice σ' q e :=
      sum_le_sum_of_subset_of_nonneg hsub_pq (fun e _ _ ↦ G.marginalPrice_nonneg σ' q e)
    have h2 := hsum_union_mp ((Q_q.edges.toFinset ∪ B₁.edges.toFinset) ∪ E_v.edges.toFinset)
      P_w.edges.toFinset
    have h3 := hsum_union_mp (Q_q.edges.toFinset ∪ B₁.edges.toFinset) E_v.edges.toFinset
    have h4 := hsum_union_mp Q_q.edges.toFinset B₁.edges.toFinset
    linarith
  have h13_30 :
      (1 / 2 : ℝ) * G.walkEdgeCost B₁ + (1 / 3 : ℝ) * G.walkEdgeCost E_v ≤
        (13 / 30 : ℝ) * G.walkEdgeCost E_v := by
    linarith
  have hpot_diff := G.rosenthalPotential_update_sub σ' q p_q'
  linarith

/-- **Full-Range `[0, 2 c(E_v)]` Steiner Join Potential-Drop Dichotomy**:
Across the *entire* non-contracting bridge regime `walkEdgeCost B₁ ≤ 2 * walkEdgeCost E_v`:
- Either `walkEdgeCost B₁ ≤ (1 / 5) * walkEdgeCost E_v`, where a *single* homogenized neighbor `q₀`
  after the `1 -> 2` join (`σ' = update σ p₁ p_join`) strictly reduces `rosenthalPotential σ'`;
- Or `(1 / 5) * walkEdgeCost E_v < walkEdgeCost B₁ ≤ 2 * walkEdgeCost E_v`, where `p₁`'s improving
  join certifies `C_{p₁}(σ) > (7 / 10) * walkEdgeCost E_v + walkSharedPay σ' P_w` and `25`
  homogenized neighbors strictly reduce `rosenthalPotential σ` via `groupBridgeAbsorbProfile`. -/
theorem steiner_join_full_range_potential_drop_dichotomy
    (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    {x₀ p₁ : Player}
    (p_join : G.graph.Path (G.src p₁) (G.dst p₁))
    (hpot_join : G.rosenthalPotential (Function.update σ p₁ p_join) < G.rosenthalPotential σ)
    {z₀ v w : V}
    (B₁ : G.graph.Walk z₀ v) (E_v : G.graph.Walk v w)
    (P_w_x₀ : G.graph.Walk w (G.dst x₀)) (P_w_p₁ : G.graph.Walk w (G.dst p₁))
    (hB_sub : B₁.edges.toFinset ⊆ G.pathEdgeFinset p_join)
    (hE_sub_join : E_v.edges.toFinset ⊆ G.pathEdgeFinset p_join)
    (hP_sub_join : P_w_p₁.edges.toFinset ⊆ G.pathEdgeFinset p_join)
    (hE_sub_x₀ : E_v.edges.toFinset ⊆ G.pathEdgeFinset (σ x₀))
    (hP_sub_x₀ : P_w_x₀.edges.toFinset ⊆ G.pathEdgeFinset (σ x₀))
    (hdisj_BE : Disjoint B₁.edges.toFinset E_v.edges.toFinset)
    (hdisj_BP : Disjoint B₁.edges.toFinset P_w_p₁.edges.toFinset)
    (hdisj_EP : Disjoint E_v.edges.toFinset P_w_p₁.edges.toFinset)
    (hB_zero : ∀ e ∈ B₁.edges.toFinset, G.edgeLoad σ e = 0)
    (hE_one : ∀ e ∈ E_v.edges.toFinset, G.edgeLoad σ e = 1)
    (hE_not_p₁ : ∀ e ∈ E_v.edges.toFinset, e ∉ G.pathEdgeFinset (σ p₁))
    (hE_pos : 0 < G.walkEdgeCost E_v)
    (hB_le_two : G.walkEdgeCost B₁ ≤ 2 * G.walkEdgeCost E_v)
    -- Small-bridge witness `q₀` (post-join state `σ' = update σ p₁ p_join`)
    (q₀ : Player) (hdst_q₀ : G.dst q₀ = G.dst p₁)
    (Q_q₀ : G.graph.Walk (G.src q₀) z₀)
    (hB_not_q₀ : ∀ e ∈ B₁.edges.toFinset, e ∉ G.pathEdgeFinset ((Function.update σ p₁ p_join) q₀))
    (hE_not_q₀ : ∀ e ∈ E_v.edges.toFinset, e ∉ G.pathEdgeFinset ((Function.update σ p₁ p_join) q₀))
    (hpay_q₀ :
      G.walkEdgeCost B₁ ≤ (1 / 5 : ℝ) * G.walkEdgeCost E_v →
        G.walkSharedPay (Function.update σ p₁ p_join) P_w_p₁ + G.walkEdgeCost Q_q₀ +
            (13 / 30 : ℝ) * G.walkEdgeCost E_v <
          G.playerCost (Function.update σ p₁ p_join) q₀)
    -- Intermediate-bridge 25-neighbor witness `q : ℕ → Player` (pre-join state `σ`)
    (q : ℕ → Player) (hdst_q : ∀ j < 25, G.dst (q j) = G.dst x₀)
    (Q : ∀ j : ℕ, G.graph.Walk (G.src (q j)) z₀)
    (hinj_q : ∀ ⦃x y : ℕ⦄, x < 25 → y < 25 → q x = q y → x = y)
    (hne_x₀ : ∀ j < 25, q j ≠ x₀)
    (hpay_25 :
      (1 / 5 : ℝ) * G.walkEdgeCost E_v < G.walkEdgeCost B₁ →
        ∀ j < 25,
          G.walkSharedPay σ P_w_x₀ + G.walkEdgeCost (Q j) +
              (1 / 2 : ℝ) * G.walkEdgeCost E_v ≤
            G.playerCost σ (q j)) :
    let σ' := Function.update σ p₁ p_join
    (G.walkEdgeCost B₁ ≤ (1 / 5 : ℝ) * G.walkEdgeCost E_v ∧
      ∃ p_q₀' : G.graph.Path (G.src q₀) (G.dst q₀),
        G.rosenthalPotential (Function.update σ' q₀ p_q₀') < G.rosenthalPotential σ') ∨
    ((1 / 5 : ℝ) * G.walkEdgeCost E_v < G.walkEdgeCost B₁ ∧
      (7 / 10 : ℝ) * G.walkEdgeCost E_v +
          G.walkSharedPay σ' P_w_p₁ < G.playerCost σ p₁ ∧
      G.rosenthalPotential (G.groupBridgeAbsorbProfile σ E_v P_w_x₀ B₁ 25 q hdst_q Q) <
        G.rosenthalPotential σ) := by
  intro σ'
  have hpre :=
    G.join_move_pre_deviation_cost_gt σ p_join hpot_join B₁ E_v P_w_p₁
      hB_sub hE_sub_join hP_sub_join hdisj_BE hdisj_BP hdisj_EP
      hB_zero hE_one hE_not_p₁
  by_cases hsmall : G.walkEdgeCost B₁ ≤ (1 / 5 : ℝ) * G.walkEdgeCost E_v
  · left
    refine ⟨hsmall, ?_⟩
    have hσ'_p₁ : σ' p₁ = p_join := Function.update_self p₁ p_join σ
    have hP_sub' : P_w_p₁.edges.toFinset ⊆ G.pathEdgeFinset (σ' p₁) := by
      rw [hσ'_p₁]
      exact hP_sub_join
    have hload_B' : ∀ e ∈ B₁.edges.toFinset, G.edgeLoad σ' e = 1 := by
      intro e he
      have hz := hB_zero e he
      have hnot : e ∉ G.pathEdgeFinset (σ p₁) := fun hm ↦ by
        have hpos := G.edgeLoad_pos_of_mem hm
        omega
      have hup := G.edgeLoad_update_add_one_of_notMem σ p₁ p_join hnot (hB_sub he)
      change G.edgeLoad σ' e = G.edgeLoad σ e + 1 at hup
      omega
    have hload_E' : ∀ e ∈ E_v.edges.toFinset, G.edgeLoad σ' e = 2 := by
      intro e he
      have ho := hE_one e he
      have hup := G.edgeLoad_update_add_one_of_notMem σ p₁ p_join (hE_not_p₁ e he) (hE_sub_join he)
      change G.edgeLoad σ' e = G.edgeLoad σ e + 1 at hup
      omega
    exact ⟨_, G.single_neighbor_loadTwo_assisted_absorb σ' hdst_q₀ Q_q₀ B₁ E_v P_w_p₁
      hP_sub' hload_B' hload_E' hB_not_q₀ hE_not_q₀ hsmall (hpay_q₀ hsmall)⟩
  · right
    have hgt : (1 / 5 : ℝ) * G.walkEdgeCost E_v < G.walkEdgeCost B₁ := lt_of_not_ge hsmall
    have h7_10 :
        (7 / 10 : ℝ) * G.walkEdgeCost E_v + G.walkSharedPay σ' P_w_p₁ <
          G.playerCost σ p₁ := by
      linarith
    have h25 :=
      G.groupBridgeAbsorb_potential_lt_of_le_two_mul_ear σ E_v P_w_x₀ B₁ q hdst_q Q
        hinj_q hne_x₀ hE_sub_x₀ hP_sub_x₀ hE_one hE_pos hB_le_two (hpay_25 hgt)
    exact ⟨hgt, h7_10, h25⟩

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
