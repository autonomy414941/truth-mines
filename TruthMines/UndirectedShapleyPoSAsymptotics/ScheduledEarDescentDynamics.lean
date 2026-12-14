/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.MonotoneEarMetricAndScheduledAbsorb

/-!
# Ear-Isolated Frozen Homogenization and Load-`1` to Full-Ball (`K + 1 ≥ 26`) Scheduled Transition

Completes the general-graph 3-phase potential-descent step connecting single-ear load-`0 → 1`
activation (`exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash`) to full-ball
absorption or solo deletion without intermediate partial-load (`2 ≤ load ≤ 25`) leakage onto a
newly activated external critical ear:

1. **Ear-Isolated Base-Confined Frozen Minimization (`BaseConfinedExcept`, `IsBaseFrozenLocalMin`,
   `exists_isBaseFrozenLocalMin_preserving_soleUser`)**:
   After player `i_freeze` activates a zero-load ear `W_mid` (`W_mid ∩ E_base = ∅`) from `σ` to
   `σ_act = update σ i_freeze p_u'`, minimizing Rosenthal potential over profiles `τ` holding
   `τ i_freeze = σ_act i_freeze` and confining every other player `p ≠ i_freeze` to the
   **pre-activation** safe edge set `E_base = supp(σ) ∪ E_opt` prevents any player `p ≠ i_freeze`
   from leaking onto `W_mid` during homogenization (`∀ e ∈ W_mid, edgeLoad σ_fr e = 1`), while
   monotonically decreasing `rosenthalPotential` (`Φ(σ_fr) ≤ Φ(σ_act) < Φ(σ)`).

2. **Base-Frozen Harmonic-Ball Homogenization (`prefixRerouteProfile_baseConfinedExcept`,
   `isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le`)**:
   Because `prefixReroutePath` routes `b 0, …, b r` exclusively along `E_opt`-connectors and the
   target path `σ_fr (b (r + 1))` where `b (r + 1) ≠ i_freeze`, every prefix rerouting inside
   `[j₁ + 1, j₁ + K]` (`K < n`) automatically respects `BaseConfinedExcept E_base i_freeze` and
   homogenizes `[j₁ + 1, j₁ + K]` to width `≤ 256^α / 32`.

3. **Leak-Free Load-`1 → {0, ≥ K + 1}` Scheduled Full-Ball Transition
   (`scheduled_postActivation_abandon_or_fullBall_absorb`)**:
   Directly from any post-activation state `σ_act` where `i = a (j₁ % n)` is the sole user of a
   disjoint from-`E_base` close segment `W_mid` (`(256 : ℝ)^α ≤ walkEdgeCost W_mid`, `α ≥ 2`,
   `25 ≤ K < n`, `IsValidHarmonicRange Ref cls α j₁ (j₁ + K)`), base-frozen homogenization followed
   by the solo-abandon / full-`K`-absorb dichotomy transitions strictly downhill in `Φ` either to a
   profile where **all edges of `W_mid` return to load `0`**, or to a profile where `Φ` drops by
   more than `(1 / 2) * K * walkEdgeCost W_mid` across the entire `K`-player ball.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section EarIsolatedScheduledTransition

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Profile `τ` keeps `i_freeze`'s path identical to `σ₀ i_freeze` while confining every other
player `p ≠ i_freeze` strictly to `E_base`. -/
def BaseConfinedExcept (E_base : Set (Sym2 V)) (i_freeze : Player) (σ₀ τ : G.Profile) : Prop :=
  τ i_freeze = σ₀ i_freeze ∧
    ∀ p : Player, p ≠ i_freeze → ∀ e ∈ G.pathEdgeFinset (τ p), e ∈ E_base

/-- Local minimum of `rosenthalPotential` over all profiles `τ` satisfying
`BaseConfinedExcept E_base i_freeze σ τ`. -/
def IsBaseFrozenLocalMin (E_base : Set (Sym2 V)) (i_freeze : Player) (σ : G.Profile) : Prop :=
  (∀ p : Player, p ≠ i_freeze → ∀ e ∈ G.pathEdgeFinset (σ p), e ∈ E_base) ∧
    ∀ τ : G.Profile, G.BaseConfinedExcept E_base i_freeze σ τ →
      G.rosenthalPotential σ ≤ G.rosenthalPotential τ

/-- **Leak-Free Base-Frozen Potential Minimization**:
Starting from any profile `σ_act` in which every `p ≠ i_freeze` uses only edges in `E_base`,
minimizing `rosenthalPotential` subject to `BaseConfinedExcept E_base i_freeze σ_act` produces a
profile `σ_fr` such that:
1. `σ_fr i_freeze = σ_act i_freeze`,
2. `G.IsBaseFrozenLocalMin E_base i_freeze σ_fr`,
3. `G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act`, and
4. **every edge `e ∈ pathEdgeFinset (σ_act i_freeze)` outside `E_base` retains exact load `1` in `σ_fr`**. -/
theorem exists_isBaseFrozenLocalMin_preserving_soleUser
    (E_base : Set (Sym2 V)) (i_freeze : Player) (σ_act : G.Profile)
    (hact_base : ∀ p : Player, p ≠ i_freeze → ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base) :
    ∃ σ_fr : G.Profile,
      G.BaseConfinedExcept E_base i_freeze σ_act σ_fr ∧
      G.IsBaseFrozenLocalMin E_base i_freeze σ_fr ∧
      G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act ∧
      (∀ e ∈ G.pathEdgeFinset (σ_act i_freeze), e ∉ E_base → G.edgeLoad σ_fr e = 1) := by
  let S_adm : Finset G.Profile :=
    univ.filter fun τ : G.Profile ↦ G.BaseConfinedExcept E_base i_freeze σ_act τ
  have hself : G.BaseConfinedExcept E_base i_freeze σ_act σ_act := ⟨rfl, hact_base⟩
  obtain ⟨σ_fr, hmem, hmin⟩ :=
    exists_min_image S_adm G.rosenthalPotential ⟨σ_act, mem_filter.mpr ⟨mem_univ _, hself⟩⟩
  have hbc : G.BaseConfinedExcept E_base i_freeze σ_act σ_fr := (mem_filter.mp hmem).2
  refine ⟨σ_fr, hbc, ⟨hbc.2, ?_⟩, hmin σ_act (mem_filter.mpr ⟨mem_univ _, hself⟩), ?_⟩
  · intro τ hτ
    have htrans : G.BaseConfinedExcept E_base i_freeze σ_act τ :=
      ⟨hτ.1.trans hbc.1, hτ.2⟩
    exact hmin τ (mem_filter.mpr ⟨mem_univ _, htrans⟩)
  · intro e hei hnot_base
    have hset : (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ_fr p)) = {i_freeze} := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      by_cases hpi : p = i_freeze
      · subst hpi
        simp [hbc.1, hei]
      · simp only [hpi, iff_false]
        intro hep
        exact hnot_base (hbc.2 p hpi e hep)
    unfold ShapleyNetworkGame.edgeLoad
    rw [hset, card_singleton]

/-- Whenever `∀ t ≤ m, b t ≠ i_freeze` (`m ≥ 1`) and all connector edges of `Qsrc`, `Qdst` (`h < m`)
lie in `E_base`, `prefixRerouteProfile σ b Qsrc Qdst m` preserves `BaseConfinedExcept E_base i_freeze σ`
for any `σ` whose non-`i_freeze` players are confined to `E_base`. -/
lemma prefixRerouteProfile_baseConfinedExcept
    {E_base : Set (Sym2 V)} {i_freeze : Player} {σ : G.Profile}
    (hσ_base : ∀ p : Player, p ≠ i_freeze → ∀ e ∈ G.pathEdgeFinset (σ p), e ∈ E_base)
    (b : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (b h)) (G.src (b (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (b h)) (G.dst (b (h + 1))))
    (m : ℕ) (hb_ne : ∀ t ≤ m, b t ≠ i_freeze)
    (hQ_base : ∀ h < m,
      (∀ e ∈ (Qsrc h).edges, e ∈ E_base) ∧ (∀ e ∈ (Qdst h).edges, e ∈ E_base)) :
    G.BaseConfinedExcept E_base i_freeze σ (G.prefixRerouteProfile σ b Qsrc Qdst m) := by
  refine ⟨G.prefixRerouteProfile_of_forall_ne σ b Qsrc Qdst m (fun j hj ↦ hb_ne j hj.le), ?_⟩
  intro p hpi e he
  by_cases hex : ∃ j < m, b j = p
  · unfold prefixRerouteProfile at he
    simp only [hex, ↓reduceDIte] at he
    have cast_mem : ∀ {p' : Player} (j' : ℕ) (h1 : j' ≤ m) (h2 : b j' = p'),
        e ∈ G.pathEdgeFinset (h2 ▸ G.prefixReroutePath σ b Qsrc Qdst j' m h1) →
          e ∈ G.pathEdgeFinset (G.prefixReroutePath σ b Qsrc Qdst j' m h1) := by
      rintro p' j' h1 rfl hmem; exact hmem
    have he' := cast_mem (Nat.find hex) (Nat.find_spec hex).1.le (Nat.find_spec hex).2 he
    rcases G.mem_pathEdgeFinset_prefixReroutePath σ b Qsrc Qdst
        (Nat.find hex) m (Nat.find_spec hex).1.le he' with htarget | ⟨h, _, hhm, hQ⟩
    · exact hσ_base (b m) (hb_ne m le_rfl) e htarget
    · exact hQ.elim (fun hs ↦ (hQ_base h hhm).1 e hs) (fun hd ↦ (hQ_base h hhm).2 e hd)
  · unfold prefixRerouteProfile at he
    simp only [hex, ↓reduceDIte] at he
    exact hσ_base p hpi e he

/-- Sharp constant-`1` homogenization bound along any player chain `b 0, …, b k` avoiding
`i_freeze` (`∀ t ≤ k, b t ≠ i_freeze`) at any `IsBaseFrozenLocalMin E_base i_freeze σ` profile. -/
lemma isBaseFrozenLocalMin_homogenization_bound
    {E_base : Set (Sym2 V)} {i_freeze : Player} {σ : G.Profile}
    (hmin : G.IsBaseFrozenLocalMin E_base i_freeze σ)
    (b : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (b h)) (G.src (b (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (b h)) (G.dst (b (h + 1))))
    (k : ℕ)
    (hb_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b x = b y → x = y)
    (hb_ne : ∀ t ≤ k, b t ≠ i_freeze)
    (hQ_base : ∀ h < k,
      (∀ e ∈ (Qsrc h).edges, e ∈ E_base) ∧ (∀ e ∈ (Qdst h).edges, e ∈ E_base)) :
    G.playerCost σ (b 0) - G.playerCost σ (b k) ≤
      ∑ h ∈ range k,
        (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
          (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
  have hbase := G.multiSource_homogenization_bound σ b Qsrc Qdst k hb_inj
  have hnonpos :
      (∑ r ∈ range k,
          homogWeight k r *
            (G.rosenthalPotential σ -
              G.rosenthalPotential (G.prefixRerouteProfile σ b Qsrc Qdst (r + 1)))) ≤ 0 := by
    apply sum_nonpos
    intro r hr
    have hrk : r + 1 ≤ k := Nat.succ_le_of_lt (mem_range.mp hr)
    have hbc_r :=
      G.prefixRerouteProfile_baseConfinedExcept hmin.1 b Qsrc Qdst (r + 1)
        (fun t ht ↦ hb_ne t (ht.trans hrk))
        (fun h hh ↦ hQ_base h (lt_of_lt_of_le hh hrk))
    exact mul_nonpos_of_nonneg_of_nonpos (homogWeight_nonneg k r)
      (sub_nonpos.mpr (hmin.2 _ hbc_r))
  linarith

/-- Two-sided payment homogenization `|C(a_mod j_L) - C(a_mod j_R)| ≤ 256^α / 32` across any valid
harmonic subrange `[j_L, j_R]` (`j_R ≤ 2 * n`, `j_R - j_L < n`) disjoint from `i_freeze` at any
`IsBaseFrozenLocalMin E_base i_freeze σ` profile when all tour connectors lie in `E_base`. -/
theorem isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    {E_base : Set (Sym2 V)} {i_freeze : Player} {σ : G.Profile}
    (hmin : G.IsBaseFrozenLocalMin E_base i_freeze σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j_L j_R : ℕ} (hj_R : j_R ≤ 2 * Fintype.card Player)
    (hspan : j_R - j_L < Fintype.card Player)
    (hne_freeze : ∀ t ≤ j_R - j_L, a ((j_L + t) % Fintype.card Player) ≠ i_freeze)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j_L j_R) :
    let n := Fintype.card Player
    |G.playerCost σ (a (j_L % n)) - G.playerCost σ (a (j_R % n))| ≤
      (256 : ℝ) ^ α / 32 := by
  let n := Fintype.card Player
  let m := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  have hj_LR : j_L ≤ j_R := hval.1
  let k := j_R - j_L
  have hj_R_eq : j_L + k = j_R := Nat.add_sub_of_le hj_LR
  have hbud_half :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  have hinj_seg : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k →
      a ((j_L + x) % n) = a ((j_L + y) % n) → x = y := by
    intro x y hx hy heq
    have hmod_eq : (j_L + x) % n = (j_L + y) % n :=
      hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hxk : x < n := lt_of_le_of_lt hx hspan
    have hyk : y < n := lt_of_le_of_lt hy hspan
    have hdx := (Nat.div_add_mod (j_L + x) n).symm
    have hdy := (Nat.div_add_mod (j_L + y) n).symm
    rw [hmod_eq] at hdx
    rcases lt_trichotomy ((j_L + x) / n) ((j_L + y) / n) with hlt | heq_q | hgt
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hm; omega
    · rw [heq_q] at hdx; omega
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hm; omega
  have hone_dir :
      ∀ (b : ℕ → Player)
        (Qb : ∀ h : ℕ, G.graph.Walk (G.src (b h)) (G.src (b (h + 1))))
        (idx : ℕ → ℕ),
        (∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b x = b y → x = y) →
        (∀ t ≤ k, b t ≠ i_freeze) →
        (∀ h < k, ∀ e ∈ (Qb h).edges, e ∈ E_base) →
        (∀ h < k, G.walkEdgeCost (Qb h) ≤ c_step (idx h)) →
        (∀ h < k, idx h ∈ Ico j_L j_R) →
        (∀ ⦃h₁ h₂ : ℕ⦄, h₁ < k → h₂ < k → idx h₁ = idx h₂ → h₁ = h₂) →
        G.playerCost σ (b 0) - G.playerCost σ (b k) ≤ (256 : ℝ) ^ α / 32 := by
    intro b Qb idx hb_inj hb_ne hQb_base hQb_cost hidx_mem hidx_inj
    let Qdst_b : ∀ h : ℕ, G.graph.Walk (G.dst (b h)) (G.dst (b (h + 1))) :=
      G.commonSinkWalk b (fun h ↦ (hmulticast (b h)).trans (hmulticast (b (h + 1))).symm)
    have hhom :=
      G.isBaseFrozenLocalMin_homogenization_bound hmin b Qb Qdst_b k hb_inj hb_ne
        (fun h hh ↦ ⟨hQb_base h hh, by simp [Qdst_b, G.commonSinkWalk_edges_empty]⟩)
    let F_act := (range k).filter fun h ↦ idx h ∈ Ref
    have hsum_filt :
        (∑ h ∈ range k,
            (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
              (G.walkEdgeCost (Qb h) + G.walkEdgeCost (Qdst_b h))) ≤
          ∑ h ∈ F_act,
            (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h) := by
      have hsplit :
          (∑ h ∈ range k,
              (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
                (G.walkEdgeCost (Qb h) + G.walkEdgeCost (Qdst_b h))) =
            ∑ h ∈ range k,
              if idx h ∈ Ref then
                (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qb h)
              else 0 := by
        refine sum_congr rfl fun h hh ↦ ?_
        have hlt_k : h < k := mem_range.mp hh
        rw [show G.walkEdgeCost (Qdst_b h) = 0 from G.walkEdgeCost_commonSinkWalk _ _ h, add_zero]
        by_cases href : idx h ∈ Ref
        · simp [href]
        · simp only [href, ↓reduceIte]
          have hidx_lt_m : idx h < m := lt_of_lt_of_le (mem_Ico.mp (hidx_mem h hlt_k)).2 hj_R
          have hnot_pos : ¬ (0 < c_step (idx h)) := fun hp ↦
            href (mem_filter.mpr ⟨mem_range.mpr hidx_lt_m, hp⟩)
          have hc0 : c_step (idx h) = 0 :=
            le_antisymm (le_of_not_gt hnot_pos) (hc_nn (idx h) hidx_lt_m)
          have hwe0 : G.walkEdgeCost (Qb h) = 0 :=
            le_antisymm ((hQb_cost h hlt_k).trans_eq hc0) (G.walkEdgeCost_nonneg _)
          rw [hwe0, mul_zero]
      rw [hsplit, ← sum_filter]
      refine sum_le_sum fun h hh ↦ ?_
      have hlt_k : h < k := mem_range.mp (mem_of_mem_filter _ hh)
      exact mul_le_mul_of_nonneg_left (hQb_cost h hlt_k)
        (div_nonneg (harmonicSum_nonneg _) (by positivity))
    have hmaps : ∀ h ∈ F_act, cls (idx h) ∈ range (α - 1) := by
      intro h hh
      rcases mem_filter.mp hh with ⟨hrk, href⟩
      have hico := hidx_mem h (mem_range.mp hrk)
      have hcls2 : cls (idx h) + 2 ≤ α := hval.2.1 (idx h) (mem_inter.mpr ⟨hico, href⟩)
      exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to hmaps
      (fun h ↦ (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h))] at hsum_filt
    have hfib_le :
        (∑ β ∈ range (α - 1),
            ∑ h ∈ F_act.filter (fun x ↦ cls (idx x) = β),
              (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h)) ≤
          ∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      refine sum_le_sum fun β _ ↦ ?_
      let F_β := F_act.filter fun x ↦ cls (idx x) = β
      have h1 :
          (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h)) ≤
            ∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * (256 : ℝ) ^ (β + 1) := by
        refine sum_le_sum fun h hh ↦ ?_
        rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨_, href⟩
        rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
        have hone_c : 1 ≤ c_step (idx h) := hc_one (idx h) (mem_range.mp hrm) hpos_c
        have hlt_256 := (dyadicClass256_spec hone_c).2
        change c_step (idx h) < (256 : ℝ) ^ (cls (idx h) + 1) at hlt_256
        rw [hcls_eq] at hlt_256
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256)
          (div_nonneg (harmonicSum_nonneg _) (by positivity))
      rw [← sum_mul] at h1
      have hrearr := weighted_harmonic_rearrangement_le F_β
      have hcard_le :
          F_β.card ≤ (((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card := by
        have himg_sub :
            F_β.image idx ⊆ ((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β := by
          intro s hs
          obtain ⟨h, hh, rfl⟩ := mem_image.mp hs
          rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
          rcases mem_filter.mp hFact with ⟨hrk, href⟩
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨hidx_mem h (mem_range.mp hrk), href⟩, hcls_eq⟩
        have hinj_on : Set.InjOn idx (↑F_β : Set ℕ) := by
          intro h₁ hh₁ h₂ hh₂ heq
          have hk₁ := mem_range.mp (mem_of_mem_filter _ (mem_of_mem_filter _ hh₁))
          have hk₂ := mem_range.mp (mem_of_mem_filter _ (mem_of_mem_filter _ hh₂))
          exact hidx_inj hk₁ hk₂ heq
        rw [← card_image_of_injOn hinj_on]
        exact card_le_card himg_sub
      have hH_le :
          (harmonicSum F_β.card) ^ 2 ≤
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
        have hm := harmonicSum_mono hcard_le
        have hnn := harmonicSum_nonneg F_β.card
        nlinarith
      calc (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h))
          ≤ (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1))) * (256 : ℝ) ^ (β + 1) := h1
        _ ≤ (harmonicSum F_β.card) ^ 2 * (256 : ℝ) ^ (β + 1) :=
            mul_le_mul_of_nonneg_right hrearr (by positivity)
        _ = (256 : ℝ) ^ (β + 1) * (harmonicSum F_β.card) ^ 2 := mul_comm _ _
        _ ≤ (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · let b_rev : ℕ → Player := fun t ↦ a ((j_L + (k - min t k)) % n)
    let idx_rev : ℕ → ℕ := fun h ↦ j_L + (k - 1 - h)
    let Qb_rev : ∀ h : ℕ, G.graph.Walk (G.src (b_rev h)) (G.src (b_rev (h + 1))) := fun h ↦
      if hh : h < k then
        have h1 : j_L + (k - min h k) = idx_rev h + 1 := by
          dsimp only [idx_rev]; rw [Nat.min_eq_left (Nat.le_of_lt hh)]; omega
        have h2 : j_L + (k - min (h + 1) k) = idx_rev h := by
          dsimp only [idx_rev]; rw [Nat.min_eq_left (Nat.succ_le_of_lt hh)]; omega
        G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h2.symm)
          ((G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h1.symm)
            (Q_step (idx_rev h)))).reverse
      else
        have h1 : min h k = k := Nat.min_eq_right (Nat.le_of_not_lt hh)
        have h2 : min (h + 1) k = k := Nat.min_eq_right (by omega)
        G.castDstWalk (by dsimp only [b_rev]; rw [h1, h2]) Walk.nil
    have hbrev_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b_rev x = b_rev y → x = y := by
      intro x y hx hy heq
      dsimp only [b_rev] at heq
      rw [Nat.min_eq_left hx, Nat.min_eq_left hy] at heq
      have hsub_eq := hinj_seg (Nat.sub_le k x) (Nat.sub_le k y) heq
      omega
    have hbrev_ne : ∀ t ≤ k, b_rev t ≠ i_freeze := by
      intro t ht
      dsimp only [b_rev]
      rw [Nat.min_eq_left ht]
      exact hne_freeze (k - t) (Nat.sub_le k t)
    have hQb_rev_base : ∀ h < k, ∀ e ∈ (Qb_rev h).edges, e ∈ E_base := by
      intro h hh e he
      dsimp only [Qb_rev] at he
      rw [dite_eq_left_of_eq_true (eq_true hh), G.castDstWalk_edges, Walk.edges_reverse,
        G.castDstWalk_edges, List.mem_reverse] at he
      exact hQ_base (idx_rev h) (by dsimp only [idx_rev]; omega) e he
    have hQb_rev_cost : ∀ h < k, G.walkEdgeCost (Qb_rev h) ≤ c_step (idx_rev h) := by
      intro h hh
      have hedg : (Qb_rev h).edges.toFinset = (Q_step (idx_rev h)).edges.toFinset := by
        ext e
        simp only [List.mem_toFinset, Qb_rev, dite_eq_left_of_eq_true (eq_true hh),
          G.castDstWalk_edges, Walk.edges_reverse, List.mem_reverse]
      have heq_ec : G.walkEdgeCost (Qb_rev h) = G.walkEdgeCost (Q_step (idx_rev h)) := by
        unfold walkEdgeCost; rw [hedg]
      rw [heq_ec]
      exact hQ_cost (idx_rev h) (by dsimp only [idx_rev]; omega)
    have hrev := hone_dir b_rev Qb_rev idx_rev hbrev_inj hbrev_ne hQb_rev_base hQb_rev_cost
      (fun h hh ↦ mem_Ico.mpr ⟨by dsimp only [idx_rev]; omega, by dsimp only [idx_rev]; omega⟩)
      (fun h₁ h₂ hh₁ hh₂ heq ↦ by dsimp only [idx_rev] at heq; omega)
    have hb0 : b_rev 0 = a (j_R % n) := by
      dsimp only [b_rev]; rw [Nat.zero_min, Nat.sub_zero, hj_R_eq]
    have hbk : b_rev k = a (j_L % n) := by
      dsimp only [b_rev]; rw [Nat.min_self, Nat.sub_self, Nat.add_zero]
    rw [hb0, hbk] at hrev
    linarith
  · let b_fwd : ℕ → Player := fun t ↦ a ((j_L + min t k) % n)
    let idx_fwd : ℕ → ℕ := fun h ↦ j_L + h
    let Qb_fwd : ∀ h : ℕ, G.graph.Walk (G.src (b_fwd h)) (G.src (b_fwd (h + 1))) := fun h ↦
      if hh : h < k then
        have h1 : j_L + min h k = idx_fwd h := by
          dsimp only [idx_fwd]; rw [Nat.min_eq_left (Nat.le_of_lt hh)]
        have h2 : j_L + min (h + 1) k = idx_fwd h + 1 := by
          dsimp only [idx_fwd]; rw [Nat.min_eq_left (Nat.succ_le_of_lt hh)]; omega
        G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h2.symm)
          ((G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h1.symm)
            (Q_step (idx_fwd h)).reverse)).reverse
      else
        have h1 : min h k = k := Nat.min_eq_right (Nat.le_of_not_lt hh)
        have h2 : min (h + 1) k = k := Nat.min_eq_right (by omega)
        G.castDstWalk (by dsimp only [b_fwd]; rw [h1, h2]) Walk.nil
    have hbfwd_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b_fwd x = b_fwd y → x = y := by
      intro x y hx hy heq
      dsimp only [b_fwd] at heq
      rw [Nat.min_eq_left hx, Nat.min_eq_left hy] at heq
      exact hinj_seg hx hy heq
    have hbfwd_ne : ∀ t ≤ k, b_fwd t ≠ i_freeze := by
      intro t ht
      dsimp only [b_fwd]
      rw [Nat.min_eq_left ht]
      exact hne_freeze t ht
    have hQb_fwd_base : ∀ h < k, ∀ e ∈ (Qb_fwd h).edges, e ∈ E_base := by
      intro h hh e he
      dsimp only [Qb_fwd] at he
      rw [dite_eq_left_of_eq_true (eq_true hh), G.castDstWalk_edges, Walk.edges_reverse,
        G.castDstWalk_edges, Walk.edges_reverse, List.reverse_reverse] at he
      exact hQ_base (idx_fwd h) (by dsimp only [idx_fwd]; omega) e he
    have hQb_fwd_cost : ∀ h < k, G.walkEdgeCost (Qb_fwd h) ≤ c_step (idx_fwd h) := by
      intro h hh
      have hedg : (Qb_fwd h).edges.toFinset = (Q_step (idx_fwd h)).edges.toFinset := by
        ext e
        simp only [List.mem_toFinset, Qb_fwd, dite_eq_left_of_eq_true (eq_true hh),
          G.castDstWalk_edges, Walk.edges_reverse, List.reverse_reverse]
      have heq_ec : G.walkEdgeCost (Qb_fwd h) = G.walkEdgeCost (Q_step (idx_fwd h)) := by
        unfold walkEdgeCost; rw [hedg]
      rw [heq_ec]
      exact hQ_cost (idx_fwd h) (by dsimp only [idx_fwd]; omega)
    have hfwd := hone_dir b_fwd Qb_fwd idx_fwd hbfwd_inj hbfwd_ne hQb_fwd_base hQb_fwd_cost
      (fun h hh ↦ mem_Ico.mpr ⟨by dsimp only [idx_fwd]; omega, by dsimp only [idx_fwd]; omega⟩)
      (fun h₁ h₂ _ _ heq ↦ by dsimp only [idx_fwd] at heq; omega)
    have hb0 : b_fwd 0 = a (j_L % n) := by
      dsimp only [b_fwd]; rw [Nat.zero_min, Nat.add_zero]
    have hbk : b_fwd k = a (j_R % n) := by
      dsimp only [b_fwd]; rw [Nat.min_self, hj_R_eq]
    rwa [hb0, hbk] at hfwd

/-- **Leak-Free Post-Activation Scheduled Full-Ball Transition (`load 1 → 0` or `ΔΦ < -(1 / 2) K c(W_mid)`)**:
Starting directly from ANY post-activation state `σ_act` where `i = a (j₁ % n)` traverses edge-disjoint
`(W_pre, W_mid, P_suf)` with `(256 : ℝ)^α ≤ walkEdgeCost W_mid` (`2 ≤ α`),
`walkEdgeCost W_pre ≤ 2 * walkEdgeCost W_mid`, every other player `p ≠ i` and all tour connectors
`Q_step s` are confined to `E_base`, and every external edge `e ∈ W_mid` outside `E_base` has load `1`
(specifically, assuming `∀ e ∈ W_mid.edges.toFinset, e ∉ E_base`), base-frozen homogenization
followed by the solo-abandon / full-`K`-absorb move (`25 ≤ K < n`, `j₁ + K ≤ 2 * n`,
`IsValidHarmonicRange Ref cls α j₁ (j₁ + K)`) transitions strictly downhill in `rosenthalPotential`
either:
1. to a completely `E_base`-confined profile `τ_ab` (`∀ p, pathEdgeFinset (τ_ab p) ⊆ E_base`, so
   **every** edge of `W_mid` returns to load `0`) with `Φ(τ_ab) < Φ(σ_act)`, **or**
2. to a profile `τ_abs` supported in `E_base ∪ pathEdgeFinset (σ_act i)` with
   `Φ(τ_abs) - Φ(σ_act) < -(1 / 2) * (K : ℝ) * walkEdgeCost W_mid`. -/
theorem scheduled_postActivation_abandon_or_fullBall_absorb
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_base : Set (Sym2 V)} {σ_act : G.Profile}
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ K : ℕ} (hα : 2 ≤ α) (hK25 : 25 ≤ K) (hK_lt : K < Fintype.card Player)
    (hjK : j₁ + K ≤ 2 * Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + K))
    (hact_base : ∀ p : Player, p ≠ a (j₁ % Fintype.card Player) →
      ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base)
    {w v_head : V}
    (W_pre : G.graph.Walk (G.src (a (j₁ % Fintype.card Player))) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst (a (j₁ % Fintype.card Player))))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hdisj_mid_suf : Disjoint W_mid.edges.toFinset P_suf.edges.toFinset)
    (hWmid_not_base : ∀ e ∈ W_mid.edges.toFinset, e ∉ E_base)
    (hmid_cls : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid)
    (hpre_le : G.walkEdgeCost W_pre ≤ 2 * G.walkEdgeCost W_mid) :
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
    (∃ τ_abs : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
        e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player)))) ∧
      G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
        -(1 / 2 : ℝ) * (K : ℝ) * G.walkEdgeCost W_mid) := by
  let n := Fintype.card Player
  have hcard : 0 < n := by omega
  let m := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let i : Player := a (j₁ % n)
  -- Step 1: Run leak-free base-frozen minimization from `σ_act` to `σ_fr`!
  obtain ⟨hbc_fr, hmin_fr, hpot_fr_le, hsole_fr⟩ :=
    (G.exists_isBaseFrozenLocalMin_preserving_soleUser E_base i σ_act hact_base).choose_spec
  let σ_fr := (G.exists_isBaseFrozenLocalMin_preserving_soleUser E_base i σ_act hact_base).choose
  change G.BaseConfinedExcept E_base i σ_act σ_fr at hbc_fr
  change G.IsBaseFrozenLocalMin E_base i σ_fr at hmin_fr
  change G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act at hpot_fr_le
  change ∀ e ∈ G.pathEdgeFinset (σ_act i), e ∉ E_base → G.edgeLoad σ_fr e = 1 at hsole_fr
  have hload1_fr : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad σ_fr e = 1 :=
    fun e he ↦ hsole_fr e (hWmid_i he) (hWmid_not_base e he)
  have hWpre_fr : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWpre_i
  have hWmid_fr : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWmid_i
  have hPsuf_fr : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hPsuf_i
  let q : ℕ → Player := fun t ↦ a (((j₁ + t) + 1) % n)
  have hdst : ∀ t < K, G.dst (q t) = G.dst i :=
    fun t _ ↦ (hmulticast (q t)).trans (hmulticast i).symm
  have hmod_inj :
      ∀ ⦃x y : ℕ⦄, x ≤ K → y ≤ K →
        a ((j₁ + x) % n) = a ((j₁ + y) % n) → x = y := by
    intro x y hx hy heq
    have hmod_eq : (j₁ + x) % n = (j₁ + y) % n :=
      hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hxn : x < n := lt_of_le_of_lt hx hK_lt
    have hyn : y < n := lt_of_le_of_lt hy hK_lt
    have hdx := (Nat.div_add_mod (j₁ + x) n).symm
    have hdy := (Nat.div_add_mod (j₁ + y) n).symm
    rw [hmod_eq] at hdx
    rcases lt_trichotomy ((j₁ + x) / n) ((j₁ + y) / n) with hlt | heq_q | hgt
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hm; omega
    · rw [heq_q] at hdx; omega
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hm; omega
  have hq_inj : ∀ ⦃x y : ℕ⦄, x < K → y < K → q x = q y → x = y := by
    intro x y hx hy heq
    dsimp only [q] at heq
    rw [Nat.add_assoc, Nat.add_assoc] at heq
    have h1 := hmod_inj (by omega : x + 1 ≤ K) (by omega : y + 1 ≤ K) heq
    omega
  have hq_ne_i : ∀ t < K, q t ≠ i := by
    intro t ht heq
    dsimp only [q, i] at heq
    rw [Nat.add_assoc, show j₁ % n = (j₁ + 0) % n by simp] at heq
    have h1 := hmod_inj (by omega : t + 1 ≤ K) (by omega : 0 ≤ K) heq
    omega
  let q₀ : Player := a ((j₁ + 1) % n)
  have hq0_eq : q 0 = q₀ := by
    change a (((j₁ + 0) + 1) % n) = a ((j₁ + 1) % n)
    rw [Nat.add_zero]
  have hq₀_ne_i : q₀ ≠ i := by
    rw [← hq0_eq]; exact hq_ne_i 0 (by omega)
  have hdst_q₀ : G.dst q₀ = G.dst i := (hmulticast q₀).trans (hmulticast i).symm
  let p_ab : G.graph.Path (G.src i) (G.dst i) :=
    ((Q_step j₁).append (G.castDstWalk hdst_q₀ (σ_fr q₀).1)).toPath
  let τ_ab : G.Profile := Function.update σ_fr i p_ab
  have hτ_ab_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      dsimp only [τ_ab] at he; rw [Function.update_self] at he
      have hs := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hs
      rcases hs with hQ | hq₀
      · exact hQ_base j₁ (by omega) e hQ
      · exact hbc_fr.2 q₀ hq₀_ne_i e ((G.mem_pathEdgeFinset (σ_fr q₀) e).mpr hq₀)
    · dsimp only [τ_ab] at he; rw [Function.update_of_ne hpi] at he
      exact hbc_fr.2 p hpi e he
  by_cases hab_imp : G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr
  · left
    refine ⟨τ_ab, hτ_ab_base, ?_, lt_of_lt_of_le hab_imp hpot_fr_le⟩
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hep
    exact hWmid_not_base e he (hτ_ab_base p e hep)
  · right
    push Not at hab_imp
    have hpc_i_le_ab : G.playerCost σ_fr i ≤ G.playerCost τ_ab i := by
      have hex := G.rosenthalPotential_update_sub σ_fr i p_ab
      change G.rosenthalPotential τ_ab - G.rosenthalPotential σ_fr =
        G.playerCost τ_ab i - G.playerCost σ_fr i at hex
      linarith
    have hpc_ab_le :
        G.playerCost τ_ab i ≤ G.walkEdgeCost (Q_step j₁) + G.playerCost σ_fr q₀ := by
      have hsub_ab :
          G.pathEdgeFinset (τ_ab i) ⊆
            (Q_step j₁).edges.toFinset ∪ G.pathEdgeFinset (σ_fr q₀) := by
        dsimp only [τ_ab]; rw [Function.update_self]
        intro e he
        have hs := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
        rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hs
        rcases hs with hQ | hq₀
        · exact mem_union_left _ (List.mem_toFinset.mpr hQ)
        · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ_fr q₀) e).mpr hq₀)
      have hpoint_ab :
          ∀ e ∈ G.pathEdgeFinset (τ_ab i),
            G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤
              (if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0) := by
        intro e he
        have hl_ab_pos : 1 ≤ G.edgeLoad τ_ab e :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, he⟩⟩
        by_cases heq₀ : e ∈ G.pathEdgeFinset (σ_fr q₀)
        · have hl_ge : G.edgeLoad σ_fr e ≤ G.edgeLoad τ_ab e := by
            unfold ShapleyNetworkGame.edgeLoad
            refine card_le_card fun p hp ↦ ?_
            have hep := (mem_filter.mp hp).2
            rw [mem_filter]
            refine ⟨mem_univ p, ?_⟩
            by_cases hpi : p = i
            · rwa [hpi]
            · dsimp only [τ_ab]; rwa [Function.update_of_ne hpi]
          have hl_σ_pos : (0 : ℝ) < (G.edgeLoad σ_fr e : ℝ) :=
            Nat.cast_pos.mpr (card_pos.mpr ⟨q₀, mem_filter.mpr ⟨mem_univ q₀, heq₀⟩⟩)
          have hdiv_le :
              G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
            div_le_div_of_nonneg_left (G.cost_nonneg e) hl_σ_pos (by exact_mod_cast hl_ge)
          have hQ_nn : 0 ≤ (if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) := by
            split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
          simp only [heq₀, ↓reduceIte]
          linarith
        · have heQ : e ∈ (Q_step j₁).edges.toFinset :=
            (mem_union.mp (hsub_ab he)).resolve_right heq₀
          have hdiv1 : G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e := by
            have h1r : (1 : ℝ) ≤ (G.edgeLoad τ_ab e : ℝ) := by exact_mod_cast hl_ab_pos
            calc G.cost e / (G.edgeLoad τ_ab e : ℝ)
                ≤ G.cost e / 1 :=
                  div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1r
              _ = G.cost e := div_one _
          simp only [heQ, heq₀, ↓reduceIte, add_zero]
          exact hdiv1
      unfold ShapleyNetworkGame.playerCost
      calc (∑ e ∈ G.pathEdgeFinset (τ_ab i), G.cost e / (G.edgeLoad τ_ab e : ℝ))
          ≤ ∑ e ∈ G.pathEdgeFinset (τ_ab i),
              ((if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum hpoint_ab
        _ ≤ ∑ e ∈ G.graph.edgeFinset,
              ((if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset _)
              (fun e _ _ ↦ by
                apply add_nonneg
                · split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
                · split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _); exact le_rfl])
        _ = G.walkEdgeCost (Q_step j₁) +
              ∑ e ∈ G.pathEdgeFinset (σ_fr q₀), G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
            rw [sum_add_distrib]
            congr 1
            · unfold ShapleyNetworkGame.walkEdgeCost
              rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr]
              intro e he
              exact G.graph.mem_edgeFinset.mpr
                (Walk.edges_subset_edgeSet _ (List.mem_toFinset.mp he))
            · rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ_fr q₀))]
    have hQj₁_le : G.walkEdgeCost (Q_step j₁) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
      have hj₁_lt_m : j₁ < m := by omega
      have h1 := hQ_cost j₁ hj₁_lt_m
      by_cases hpos_j₁ : 0 < c_step j₁
      · have href_j₁ : j₁ ∈ Ico j₁ (j₁ + K) ∩ Ref :=
          mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩,
            mem_filter.mpr ⟨mem_range.mpr hj₁_lt_m, hpos_j₁⟩⟩
        have hcls_j₁ : cls j₁ + 2 ≤ α := hval.2.1 j₁ href_j₁
        have hone_j₁ : 1 ≤ c_step j₁ := hc_one j₁ hj₁_lt_m hpos_j₁
        have hlt_pow : c_step j₁ < (256 : ℝ) ^ (cls j₁ + 1) := (dyadicClass256_spec hone_j₁).2
        have hpow_le : (256 : ℝ) ^ (cls j₁ + 1) ≤ (256 : ℝ) ^ (α - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          have hα1 : α = (α - 1) + 1 := by omega
          conv_rhs => rw [hα1, pow_succ]
          ring
        linarith
      · have hc0 : c_step j₁ ≤ 0 := le_of_not_gt hpos_j₁
        have hpow_nn : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
        linarith
    have hhom_qt :
        ∀ t ∈ range K,
          G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α := by
      intro t ht
      have ht_lt : t < K := mem_range.mp ht
      have hval_t : IsValidHarmonicRange Ref cls α (j₁ + 1) ((j₁ + 1) + t) :=
        isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ t) (by omega) hval
      have hne_fr : ∀ x ≤ ((j₁ + 1) + t) - (j₁ + 1), a (((j₁ + 1) + x) % n) ≠ i := by
        intro x hx
        have hxK : x < K := by omega
        have heq_qx : a (((j₁ + 1) + x) % n) = q x := by
          dsimp only [q]; congr 2; omega
        rw [heq_qx]
        exact hq_ne_i x hxK
      have habs_t :=
        G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le hmulticast hcard hmin_fr
          a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
          (j_L := j₁ + 1) (j_R := (j₁ + 1) + t) (by omega) (by omega) hne_fr hval_t
      have hq_t_eq : a (((j₁ + 1) + t) % n) = q t := by
        dsimp only [q]; congr 2; omega
      change |G.playerCost σ_fr q₀ - G.playerCost σ_fr (a (((j₁ + 1) + t) % n))| ≤
        (256 : ℝ) ^ α / 32 at habs_t
      rw [hq_t_eq] at habs_t
      linarith [(abs_le.mp habs_t).2]
    let Q_conn : ∀ h : ℕ,
        G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h)
      | 0 => (Q_step j₁).reverse
      | h' + 1 => (Q_step (j₁ + (h' + 1))).reverse
    have hQ_conn_cost :
        ∀ h < K, G.walkEdgeCost (Q_conn h) = G.walkEdgeCost (Q_step (j₁ + h)) := by
      intro h _
      have hrev_ec : ∀ {x y : V} (P : G.graph.Walk x y),
          G.walkEdgeCost P.reverse = G.walkEdgeCost P := by
        intro x y P; unfold walkEdgeCost
        have hs : P.reverse.edges.toFinset = P.edges.toFinset := by
          ext e; simp [Walk.edges_reverse]
        rw [hs]
      cases h with
      | zero => exact hrev_ec (Q_step j₁)
      | succ h' => exact hrev_ec (Q_step (j₁ + (h' + 1)))
    have hQ_conn_base :
        ∀ h < K, ∀ e ∈ (Q_conn h).edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
      intro h hh e he
      have hrev_mem : ∀ {x y : V} (P : G.graph.Walk x y), e ∈ P.reverse.edges → e ∈ P.edges := by
        intro x y P hP; rwa [Walk.edges_reverse, List.mem_reverse] at hP
      cases h with
      | zero => exact Or.inr (hQ_base j₁ (by omega) e (hrev_mem _ he))
      | succ h' => exact Or.inr (hQ_base (j₁ + (h' + 1)) (by omega) e (hrev_mem _ he))
    let τ_abs := G.tourChainBridgeAbsorbProfile σ_fr W_pre W_mid P_suf K q hdst Q_conn
    have hconf_abs : G.EoptConfined E_base σ_fr τ_abs :=
      G.eoptConfined_tourChainBridgeAbsorbProfile E_base σ_fr W_pre W_mid P_suf K q hdst Q_conn
        hWpre_fr hWmid_fr hPsuf_fr hQ_conn_base
    have hτ_abs_supp :
        ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
          e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i) := by
      intro p e he
      rcases hconf_abs p e he with ⟨q', hq'⟩ | hbase_e
      · by_cases hq'i : q' = i
        · subst hq'i; rw [hbc_fr.1] at hq'; exact Or.inr hq'
        · exact Or.inl (hbc_fr.2 q' hq'i e hq')
      · exact Or.inl hbase_e
    have habs :=
      G.rosenthalPotential_tourChainBridgeAbsorb_sub_le σ_fr W_pre W_mid P_suf K q hdst Q_conn
        hq_inj hq_ne_i hWmid_fr hPsuf_fr
    let F_act := (range K).filter fun h ↦ j₁ + h ∈ Ref
    have hconn_filt :
        (∑ h ∈ range K, harmonicSum (K - h) * G.walkEdgeCost (Q_conn h)) ≤
          ∑ h ∈ F_act, harmonicSum (K - h) * c_step (j₁ + h) := by
      have hsplit :
          (∑ h ∈ range K, harmonicSum (K - h) * G.walkEdgeCost (Q_conn h)) =
            ∑ h ∈ range K,
              if j₁ + h ∈ Ref then harmonicSum (K - h) * G.walkEdgeCost (Q_step (j₁ + h))
              else 0 := by
        refine sum_congr rfl fun h hh ↦ ?_
        have hlt : h < K := mem_range.mp hh
        rw [hQ_conn_cost h hlt]
        by_cases href : j₁ + h ∈ Ref
        · simp [href]
        · simp only [href, ↓reduceIte]
          have hlt_m : j₁ + h < m := by omega
          have hnot_pos : ¬ (0 < c_step (j₁ + h)) := fun hp ↦
            href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩)
          have hc0 : c_step (j₁ + h) = 0 :=
            le_antisymm (le_of_not_gt hnot_pos) (hc_nn (j₁ + h) hlt_m)
          have hwe0 : G.walkEdgeCost (Q_step (j₁ + h)) = 0 :=
            le_antisymm ((hQ_cost (j₁ + h) hlt_m).trans_eq hc0) (G.walkEdgeCost_nonneg _)
          rw [hwe0, mul_zero]
      rw [hsplit, ← sum_filter]
      refine sum_le_sum fun h hh ↦ ?_
      have hlt : h < K := mem_range.mp (mem_of_mem_filter _ hh)
      exact mul_le_mul_of_nonneg_left (hQ_cost (j₁ + h) (by omega)) (harmonicSum_nonneg _)
    have hmaps : ∀ h ∈ F_act, cls (j₁ + h) ∈ range (α - 1) := by
      intro h hh
      rcases mem_filter.mp hh with ⟨hrK, href⟩
      have hlt : h < K := mem_range.mp hrK
      have hico : j₁ + h ∈ Ico j₁ (j₁ + K) := mem_Ico.mpr ⟨by omega, by omega⟩
      have hcls2 : cls (j₁ + h) + 2 ≤ α := hval.2.1 (j₁ + h) (mem_inter.mpr ⟨hico, href⟩)
      exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to hmaps (fun h ↦ harmonicSum (K - h) * c_step (j₁ + h))]
      at hconn_filt
    have hconn_fib :
        (∑ β ∈ range (α - 1),
            ∑ h ∈ F_act.filter (fun x ↦ cls (j₁ + x) = β),
              harmonicSum (K - h) * c_step (j₁ + h)) ≤
          (K : ℝ) *
            (∑ β ∈ range (α - 1),
              (256 : ℝ) ^ (β + 1) *
                (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
      rw [mul_sum]
      refine sum_le_sum fun β _ ↦ ?_
      let F_β := F_act.filter fun x ↦ cls (j₁ + x) = β
      have h1 :
          (∑ h ∈ F_β, harmonicSum (K - h) * c_step (j₁ + h)) ≤
            (∑ h ∈ F_β, harmonicSum (K - h)) * (256 : ℝ) ^ (β + 1) := by
        rw [sum_mul]
        refine sum_le_sum fun h hh ↦ ?_
        rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨_, href⟩
        rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
        have hone_c : 1 ≤ c_step (j₁ + h) := hc_one (j₁ + h) (mem_range.mp hrm) hpos_c
        have hlt_256 := (dyadicClass256_spec hone_c).2
        change c_step (j₁ + h) < (256 : ℝ) ^ (cls (j₁ + h) + 1) at hlt_256
        rw [hcls_eq] at hlt_256
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256) (harmonicSum_nonneg _)
      have hFβ_sub : F_β ⊆ range K := (filter_subset _ _).trans (filter_subset _ _)
      have h2 := sum_harmonicSum_sub_le_mul_sq K F_β hFβ_sub
      have hcard_le :
          F_β.card ≤ (((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card := by
        have himg_sub :
            F_β.image (fun x ↦ j₁ + x) ⊆
              ((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β := by
          intro s hs
          rcases mem_image.mp hs with ⟨x, hx, rfl⟩
          rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
          rcases mem_filter.mp hFact with ⟨hrK, href⟩
          have hlt := mem_range.mp hrK
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩, hcls_eq⟩
        have hinj_add : Set.InjOn (fun x ↦ j₁ + x) ↑F_β := by
          intro x₁ _ x₂ _ h; dsimp only at h; omega
        rw [← card_image_of_injOn hinj_add]
        exact card_le_card himg_sub
      have hH_sq_le :
          (harmonicSum F_β.card) ^ 2 ≤
            (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
        have hm := harmonicSum_mono hcard_le
        have hnn := harmonicSum_nonneg F_β.card
        nlinarith
      have hpow_β : (0 : ℝ) ≤ (256 : ℝ) ^ (β + 1) := by positivity
      have hKr_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
      have hle_prod := mul_le_mul_of_nonneg_right
        (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le hKr_nn)) hpow_β
      exact h1.trans (by linarith)
    have hbud_half :
        (∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
          (256 : ℝ) ^ α / 32 := by
      have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
    have hconn_total :
        (∑ h ∈ range K, harmonicSum (K - h) * G.walkEdgeCost (Q_conn h)) ≤
          (K : ℝ) * ((256 : ℝ) ^ α / 32) :=
      hconn_filt.trans (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud_half (by positivity)))
    let S_pay : ℝ := ∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)
    have hpc_i_ge : G.walkEdgeCost W_mid + S_pay ≤ G.playerCost σ_fr i := by
      unfold ShapleyNetworkGame.playerCost
      have hunion_sub : W_mid.edges.toFinset ∪ P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) :=
        union_subset hWmid_fr hPsuf_fr
      have hle :=
        sum_le_sum_of_subset_of_nonneg
          (f := fun e ↦ G.cost e / (G.edgeLoad σ_fr e : ℝ))
          hunion_sub
          (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      rw [sum_union hdisj_mid_suf] at hle
      have hmid_eq :
          (∑ e ∈ W_mid.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) =
            G.walkEdgeCost W_mid := by
        unfold ShapleyNetworkGame.walkEdgeCost
        refine sum_congr rfl fun e he ↦ ?_
        rw [hload1_fr e he, Nat.cast_one, div_one]
      rwa [hmid_eq] at hle
    have hcore_le :
        (∑ t ∈ range K, (S_pay - G.playerCost σ_fr (q t))) ≤
          (K : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
      calc (∑ t ∈ range K, (S_pay - G.playerCost σ_fr (q t)))
          ≤ ∑ _t ∈ range K, (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            refine sum_le_sum fun t ht ↦ ?_
            linarith [hhom_qt t ht, hpc_i_ge]
        _ = (K : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            rw [sum_const, card_range, nsmul_eq_mul]
    have hK_amort := arbitrary_k_ge_25_bridge_amortization hK25
    have hmid_pos : 0 < G.walkEdgeCost W_mid :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (256 : ℝ) ^ α) hmid_cls
    have hKr_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hHK_nn : 0 ≤ harmonicSum K := harmonicSum_nonneg K
    have hpre_term :
        harmonicSum K * G.walkEdgeCost W_pre + (harmonicSum (K + 1) - 1) * G.walkEdgeCost W_mid <
          (K : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) := by
      have h1 : harmonicSum K * G.walkEdgeCost W_pre ≤
          2 * harmonicSum K * G.walkEdgeCost W_mid := by nlinarith
      nlinarith
    have hdrop_fr :
        G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr <
          -(1 / 2 : ℝ) * (K : ℝ) * G.walkEdgeCost W_mid := by
      have hpow_le : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid := hmid_cls
      nlinarith
    exact ⟨τ_abs, hτ_abs_supp, by linarith⟩

end EarIsolatedScheduledTransition

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
