/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.StoppedRootMacroStep

/-!
# Finite Minimum-Cost Closest-Visitor & Stopped-Root Direct-Anchor Equilibrium Trajectory

Iterates `stoppedRoot_directAnchor_macro_step` (`StoppedRootMacroStep`) to a pure Nash equilibrium
`σ T` (`exists_stoppedRoot_directAnchor_trajectory_equilibrium`), preserving:
- cumulative external ear cost `≤ (203 / 11) * socialCost σ₀` across high-load subtree-ear
  cascades (`≤ 1 * socialCost σ₀`), full-game wrap-arounds (`≤ (128 / 11) * socialCost σ₀`),
  and high-multiplicity absorptions (`≤ (64 / 11) * socialCost σ₀`);
- minimum-external-cost critical-ear optimality, closest-visitor optimality, and
  `(L_step t : ℝ) * C_ext < walkEdgeCost P_ab` at every step `1 ≤ t < T`;
- continuous survival `0 < edgeLoad (σ s) e` from each active external edge's last activation
  `t < T` across all `t + 1 ≤ s ≤ T`; and
- post-relaxation stopped-root direct-anchor heavy-chain deletion
  (`HasPostRelaxationStoppedRootDeletion`) on every surviving non-paid scale-`≥ 2` proper-interior step.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section StoppedRootTrajectory

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma exists_last_activation_continuous_survival_srt
    {E_opt : Set (Sym2 V)} {T : ℕ} {σ : ℕ → G.Profile} {E_ext_step : ℕ → Finset (Sym2 V)}
    (h0 : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ 0 p), e ∈ E_opt)
    (hstep : ∀ t < T, ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ (t + 1) p),
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ t q)) ∨ e ∈ E_opt ∨ e ∈ E_ext_step t)
    {e : Sym2 V} (hpos_T : 0 < G.edgeLoad (σ T) e) :
    e ∈ E_opt ∨ ∃ t < T, e ∈ E_ext_step t ∧
      ∀ s : ℕ, t + 1 ≤ s → s ≤ T → 0 < G.edgeLoad (σ s) e := by
  by_cases hopt : e ∈ E_opt
  · exact Or.inl hopt
  · refine Or.inr ?_
    have hz0 : G.edgeLoad (σ 0) e = 0 := by
      unfold ShapleyNetworkGame.edgeLoad
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p _ hep; exact hopt (h0 p e hep)
    have haux : ∀ k ≤ T, 0 < G.edgeLoad (σ k) e →
        ∃ t < k, e ∈ E_ext_step t ∧ ∀ s : ℕ, t + 1 ≤ s → s ≤ k → 0 < G.edgeLoad (σ s) e := by
      intro k
      induction k with
      | zero => intro _ hpos0; rw [hz0] at hpos0; omega
      | succ m ih =>
        intro _ hpos_m1
        rcases Nat.eq_zero_or_pos (G.edgeLoad (σ m) e) with _ | hpos_m
        · obtain ⟨p, hp⟩ := card_pos.mp hpos_m1
          have hep : e ∈ G.pathEdgeFinset (σ (m + 1) p) := (mem_filter.mp hp).2
          rcases hstep m (by omega) p e hep with ⟨_, heq⟩ | hopt' | hext
          · have hq_pos := G.edgeLoad_pos_of_mem heq; omega
          · exact False.elim (hopt hopt')
          · refine ⟨m, Nat.lt_succ_self m, hext, fun s hs_lo hs_hi ↦ ?_⟩
            have hs_eq : s = m + 1 := by omega
            rwa [hs_eq]
        · obtain ⟨t, ht_lt, hext, hsurv⟩ := ih (by omega) hpos_m
          refine ⟨t, Nat.lt_succ_of_lt ht_lt, hext, fun s hs_lo hs_hi ↦ ?_⟩
          rcases lt_or_eq_of_le hs_hi with _ | rfl
          · exact hsurv s hs_lo (by omega)
          · exact hpos_m1
    exact haux T le_rfl hpos_T

/-- **Complete Finite Upgraded Stopped-Root Direct-Anchor Equilibrium Trajectory**:
Starts from `σ₀` (`⊆ E_opt`), relaxes to `IsEoptLocalMin E_opt`, and iterates
`stoppedRoot_directAnchor_macro_step` strictly downward in Rosenthal potential until reaching a
pure Nash equilibrium `σ T`. -/
theorem exists_stoppedRoot_directAnchor_trajectory_equilibrium
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hn2 : 2 ≤ Fintype.card Player)
    (E_opt : Set (Sym2 V))
    (σ₀ : G.Profile)
    (hσ₀_opt : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ₀ p), e ∈ E_opt)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_opt : ∀ e ∈ Q_left.edges, e ∈ E_opt)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_opt : ∀ s < 3 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 3 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 3 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 3 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_end1 : G.walkEdgeCost Q_left ≤ c_step (Fintype.card Player - 1))
    (hQl_end3 : G.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1)) :
    let n := Fintype.card Player
    let m := 3 * n
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
    ∃ (T : ℕ) (σ : ℕ → G.Profile) (j_step L_step M_step : ℕ → ℕ)
      (E_ext_step : ℕ → Finset (Sym2 V))
      (isHighEar isWrap isHighMult : ℕ → Bool),
      1 ≤ T ∧
      σ 0 = σ₀ ∧
      (∀ t < T, G.rosenthalPotential (σ (t + 1)) ≤ G.rosenthalPotential (σ t)) ∧
      G.rosenthalPotential (σ T) ≤ G.rosenthalPotential σ₀ ∧
      G.IsPureNash (σ T) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ T → G.IsEoptLocalMin E_opt (σ t)) ∧
      (∀ t < T, n ≤ j_step t ∧ j_step t < 2 * n) ∧
      (∀ t : ℕ, 1 ≤ t → t < T →
        G.IsCriticalZeroLoadExtEar E_opt (σ t) (E_ext_step t) ∧
        (∀ S' : Finset (Sym2 V), G.IsCriticalZeroLoadExtEar E_opt (σ t) S' →
          (∑ e ∈ E_ext_step t, G.cost e) ≤ ∑ e ∈ S', G.cost e) ∧
        (∃ (z v_m : V) (P_ab : G.graph.Walk z v_m),
          let Vis := univ.filter fun p : Player ↦ z ∈ (σ t p).1.support
          Vis.card = L_step t ∧ a ((j_step t) % n) ∈ Vis ∧
          (∀ (hu : z ∈ (σ t (a ((j_step t) % n))).1.support) (p : Player)
            (hp : z ∈ (σ t p).1.support),
            G.walkCost (((σ t (a ((j_step t) % n))).1).takeUntil z hu) ≤
              G.walkCost (((σ t p).1).takeUntil z hp)) ∧
          (∀ p ∈ Vis, P_ab.edges.toFinset ⊆ G.pathEdgeFinset (σ t p)) ∧
          (L_step t : ℝ) * (∑ e ∈ E_ext_step t, G.cost e) < G.walkEdgeCost P_ab)) ∧
      (∀ t < T, ∀ e ∈ E_ext_step t, G.edgeLoad (σ t) e = 0 ∧ e ∉ E_opt) ∧
      (∀ t < T, ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ (t + 1) p),
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ t q)) ∨ e ∈ E_opt ∨ e ∈ E_ext_step t) ∧
      (∀ e : Sym2 V, 0 < G.edgeLoad (σ T) e →
        e ∈ E_opt ∨ ∃ t < T, e ∈ E_ext_step t ∧
          ∀ s : ℕ, t + 1 ≤ s → s ≤ T → 0 < G.edgeLoad (σ s) e) ∧
      (∀ t < T, (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G.cost e) →
        let α := dyadicClass256 (∑ e ∈ E_ext_step t, G.cost e)
        0 < leftHarmonicStart Ref cls α (j_step t) ∧
          rightHarmonicEnd m Ref cls α (j_step t) < m) ∧
      (∑ t ∈ (range T).filter (fun t ↦ isHighEar t = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ G.socialCost σ₀ ∧
      (∑ t ∈ (range T).filter (fun t ↦ isWrap t = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (128 / 11 : ℝ) * G.socialCost σ₀ ∧
      (∑ t ∈ (range T).filter (fun t ↦ isHighMult t = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (64 / 11 : ℝ) * G.socialCost σ₀ ∧
      (∑ t ∈ (range T).filter (fun t ↦ (isHighEar t || isWrap t || isHighMult t) = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (203 / 11 : ℝ) * G.socialCost σ₀ ∧
      (∀ t < T, isHighEar t = false → isWrap t = false → isHighMult t = false →
        (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G.cost e) →
        (∃ e ∈ E_ext_step t, 0 < G.edgeLoad (σ (t + 1)) e) →
        let C_ext := ∑ e ∈ E_ext_step t, G.cost e
        let α := dyadicClass256 C_ext
        let K_L := j_step t - leftHarmonicStart Ref cls α (j_step t)
        let K_R := rightHarmonicEnd m Ref cls α (j_step t) - j_step t
        1 ≤ t ∧
        ¬ (5 ≤ L_step t ∧ 2 * harmonicSum n ≤ (L_step t : ℝ)) ∧
        K_L + K_R < n ∧
        (1 ≤ K_L + K_R →
          G.HasPostRelaxationStoppedRootDeletion (r := r) E_opt a
            (σ t) (σ (t + 1)) (j_step t) K_L K_R (M_step t) C_ext)) := by
  intro n m Ref cls
  have hcard_pos : 0 < Fintype.card Player := by omega
  have hfrom_min :
      ∀ (rk : ℕ) (σ_cur : G.Profile),
        (univ.filter fun τ : G.Profile ↦
          G.rosenthalPotential τ < G.rosenthalPotential σ_cur).card = rk →
        G.IsEoptLocalMin E_opt σ_cur →
        ∃ (T' : ℕ) (σ' : ℕ → G.Profile) (j' L' M' : ℕ → ℕ)
          (E' : ℕ → Finset (Sym2 V)) (he' hw' hm' : ℕ → Bool),
          σ' 0 = σ_cur ∧
          (∀ t < T', G.rosenthalPotential (σ' (t + 1)) ≤ G.rosenthalPotential (σ' t)) ∧
          G.rosenthalPotential (σ' T') ≤ G.rosenthalPotential σ_cur ∧
          G.IsPureNash (σ' T') ∧
          (∀ t ≤ T', G.IsEoptLocalMin E_opt (σ' t)) ∧
          (∀ t < T', n ≤ j' t ∧ j' t < 2 * n) ∧
          (∀ t < T',
            G.IsCriticalZeroLoadExtEar E_opt (σ' t) (E' t) ∧
            (∀ S' : Finset (Sym2 V), G.IsCriticalZeroLoadExtEar E_opt (σ' t) S' →
              (∑ e ∈ E' t, G.cost e) ≤ ∑ e ∈ S', G.cost e) ∧
            (∃ (z v_m : V) (P_ab : G.graph.Walk z v_m),
              let Vis := univ.filter fun p : Player ↦ z ∈ (σ' t p).1.support
              Vis.card = L' t ∧ a ((j' t) % n) ∈ Vis ∧
              (∀ (hu : z ∈ (σ' t (a ((j' t) % n))).1.support) (p : Player)
                (hp : z ∈ (σ' t p).1.support),
                G.walkCost (((σ' t (a ((j' t) % n))).1).takeUntil z hu) ≤
                  G.walkCost (((σ' t p).1).takeUntil z hp)) ∧
              (∀ p ∈ Vis, P_ab.edges.toFinset ⊆ G.pathEdgeFinset (σ' t p)) ∧
              (L' t : ℝ) * (∑ e ∈ E' t, G.cost e) < G.walkEdgeCost P_ab)) ∧
          (∀ t < T', ∀ e ∈ E' t, G.edgeLoad (σ' t) e = 0 ∧ e ∉ E_opt) ∧
          (∀ t < T', ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ' (t + 1) p),
            (∃ q : Player, e ∈ G.pathEdgeFinset (σ' t q)) ∨ e ∈ E_opt ∨ e ∈ E' t) ∧
          (∀ t < T', (256 : ℝ) ^ 2 ≤ (∑ e ∈ E' t, G.cost e) →
            let α := dyadicClass256 (∑ e ∈ E' t, G.cost e)
            0 < leftHarmonicStart Ref cls α (j' t) ∧
              rightHarmonicEnd m Ref cls α (j' t) < m) ∧
          (∀ t < T', he' t = true →
            5 ≤ L' t ∧ 2 * harmonicSum n ≤ (L' t : ℝ) ∧
            G.rosenthalPotential (σ' (t + 1)) - G.rosenthalPotential (σ' t) ≤
              -((L' t : ℝ) - harmonicSum (L' t)) * (∑ e ∈ E' t, G.cost e)) ∧
          (∀ t < T', hw' t = true →
            G.rosenthalPotential (σ' (t + 1)) - G.rosenthalPotential (σ' t) ≤
              -(11 / 64 : ℝ) * ((n - 1 : ℕ) : ℝ) * (∑ e ∈ E' t, G.cost e)) ∧
          (∀ t < T', hm' t = true →
            harmonicSum n ≤ (M' t : ℝ) ∧
            G.rosenthalPotential (σ' (t + 1)) - G.rosenthalPotential (σ' t) ≤
              -(11 / 64 : ℝ) * (M' t : ℝ) * (∑ e ∈ E' t, G.cost e)) ∧
          (∀ t < T', he' t = false → hw' t = false → hm' t = false →
            (256 : ℝ) ^ 2 ≤ (∑ e ∈ E' t, G.cost e) →
            (∃ e ∈ E' t, 0 < G.edgeLoad (σ' (t + 1)) e) →
            let C_ext := ∑ e ∈ E' t, G.cost e
            let α := dyadicClass256 C_ext
            let K_L := j' t - leftHarmonicStart Ref cls α (j' t)
            let K_R := rightHarmonicEnd m Ref cls α (j' t) - j' t
            ¬ (5 ≤ L' t ∧ 2 * harmonicSum n ≤ (L' t : ℝ)) ∧
            K_L + K_R < n ∧
            (1 ≤ K_L + K_R →
              G.HasPostRelaxationStoppedRootDeletion (r := r) E_opt a
                (σ' t) (σ' (t + 1)) (j' t) K_L K_R (M' t) C_ext)) := by
    intro rk
    induction rk using Nat.strong_induction_on with
    | h rk ih =>
      intro σ_cur hrk hmin_cur
      by_cases hnash : G.IsPureNash σ_cur
      · refine ⟨0, fun _ ↦ σ_cur, fun _ ↦ n, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ ∅,
          fun _ ↦ false, fun _ ↦ false, fun _ ↦ false,
          rfl, fun _ ht ↦ False.elim (by omega), le_rfl, hnash, fun _ _ ↦ hmin_cur,
          fun _ ht ↦ False.elim (by omega), fun _ ht ↦ False.elim (by omega),
          fun _ ht ↦ False.elim (by omega), fun _ ht ↦ False.elim (by omega),
          fun _ ht ↦ False.elim (by omega), fun _ ht ↦ False.elim (by omega),
          fun _ ht ↦ False.elim (by omega), fun _ ht ↦ False.elim (by omega),
          fun _ ht ↦ False.elim (by omega)⟩
      · obtain ⟨σ_next, j₀, L₀, M₀_s, E_ext, he₀, hw₀, hm₀,
          hmin_next, hpot_lt, hj0_lo, hj0_hi, _, hcrit₀, hmin_ear₀, hcl₀, hExt_props, hsupp_next,
          hno_hit, hhe_drop, hhw_drop, hhm_drop, hres_prop⟩ :=
          G.stoppedRoot_directAnchor_macro_step hpos hmulticast hn2 E_opt a hinj hsurj
            Q_left hQl_opt Q_step hQ_opt c_step hc_nn hc_one hQ_cost
            hQl_end1 hQl_end3 hmin_cur hnash
        have hrk_lt :
            (univ.filter fun τ : G.Profile ↦
              G.rosenthalPotential τ < G.rosenthalPotential σ_next).card < rk := by
          rw [← hrk]; apply card_lt_card; rw [ssubset_iff_subset_not_subset]
          refine ⟨fun τ hτ ↦ mem_filter.mpr ⟨mem_univ τ, lt_trans (mem_filter.mp hτ).2 hpot_lt⟩,
            fun hrev ↦ lt_irrefl _ (mem_filter.mp (hrev (mem_filter.mpr ⟨mem_univ σ_next, hpot_lt⟩))).2⟩
        obtain ⟨T', σ', j', L', M', E', he', hw', hm',
          h0', hmono', hlast_le', hnash', hmin_all', hj_bds', hcrit_all', hE_props', hstep_supp',
          hno_hit', hhe', hhw', hhm', hres'⟩ :=
          ih _ hrk_lt σ_next rfl hmin_next
        let σ_c : ℕ → G.Profile | 0 => σ_cur | t + 1 => σ' t
        let j_c : ℕ → ℕ | 0 => j₀ | t + 1 => j' t
        let L_c : ℕ → ℕ | 0 => L₀ | t + 1 => L' t
        let M_c : ℕ → ℕ | 0 => M₀_s | t + 1 => M' t
        let E_c : ℕ → Finset (Sym2 V) | 0 => E_ext | t + 1 => E' t
        let he_c : ℕ → Bool | 0 => he₀ | t + 1 => he' t
        let hw_c : ℕ → Bool | 0 => hw₀ | t + 1 => hw' t
        let hm_c : ℕ → Bool | 0 => hm₀ | t + 1 => hm' t
        refine ⟨T' + 1, σ_c, j_c, L_c, M_c, E_c, he_c, hw_c, hm_c,
          rfl, ?_, le_trans hlast_le' (le_of_lt hpot_lt), hnash', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht; cases t with
          | zero => change G.rosenthalPotential (σ' 0) ≤ _; rw [h0']; exact le_of_lt hpot_lt
          | succ s => exact hmono' s (by omega)
        · intro t ht; cases t with | zero => exact hmin_cur | succ s => exact hmin_all' s (by omega)
        · intro t ht; cases t with | zero => exact ⟨hj0_lo, hj0_hi⟩ | succ s => exact hj_bds' s (by omega)
        · intro t ht; cases t with
          | zero => exact ⟨hcrit₀, hmin_ear₀, hcl₀⟩
          | succ s => exact hcrit_all' s (by omega)
        · intro t ht; cases t with | zero => exact hExt_props | succ s => exact hE_props' s (by omega)
        · intro t ht; cases t with
          | zero => change ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ' 0 p), _; rw [h0']; exact hsupp_next
          | succ s => exact hstep_supp' s (by omega)
        · intro t ht; cases t with | zero => exact hno_hit | succ s => exact hno_hit' s (by omega)
        · intro t ht; cases t with
          | zero =>
            intro htrue; rcases hhe_drop htrue with ⟨_, _, h1, h2, h3⟩
            change 5 ≤ L₀ ∧ 2 * harmonicSum n ≤ (L₀ : ℝ) ∧
              G.rosenthalPotential (σ' 0) - G.rosenthalPotential σ_cur ≤ _
            rw [h0']; exact ⟨h1, h2, h3⟩
          | succ s => exact hhe' s (by omega)
        · intro t ht; cases t with
          | zero =>
            intro htrue; rcases hhw_drop htrue with ⟨_, _, h3⟩
            change G.rosenthalPotential (σ' 0) - G.rosenthalPotential σ_cur ≤ _; rw [h0']; exact h3
          | succ s => exact hhw' s (by omega)
        · intro t ht; cases t with
          | zero =>
            intro htrue; rcases hhm_drop htrue with ⟨_, _, h1, h2⟩
            change harmonicSum n ≤ (M₀_s : ℝ) ∧
              G.rosenthalPotential (σ' 0) - G.rosenthalPotential σ_cur ≤ _; rw [h0']; exact ⟨h1, h2⟩
          | succ s => exact hhm' s (by omega)
        · intro t ht; cases t with
          | zero =>
            intro h1 h2 h3 h256 hex
            dsimp only [E_c, σ_c, j_c, L_c, M_c] at h256 hex ⊢
            rw [h0'] at hex ⊢
            exact hres_prop h1 h2 h3 h256 hex
          | succ s => exact hres' s (by omega)
  obtain ⟨σ_init, hconf_init, hmin_init, hpot_init_le⟩ :=
    G.exists_isEoptLocalMin_confined E_opt σ₀
  obtain ⟨T', σ', j', L', M', E', he', hw', hm',
    h0', hmono', hlast_le', hnash', hmin_all', hj_bds', hcrit_all', hE_props', hstep_supp',
    hno_hit', hhe', hhw', hhm', hres'⟩ :=
    hfrom_min _ σ_init rfl hmin_init
  let T : ℕ := T' + 1
  let σ : ℕ → G.Profile | 0 => σ₀ | t + 1 => σ' t
  let j_step : ℕ → ℕ | 0 => n | t + 1 => j' t
  let L_step : ℕ → ℕ | 0 => 0 | t + 1 => L' t
  let M_step : ℕ → ℕ | 0 => 0 | t + 1 => M' t
  let E_ext_step : ℕ → Finset (Sym2 V) | 0 => ∅ | t + 1 => E' t
  let isHighEar : ℕ → Bool | 0 => false | t + 1 => he' t
  let isWrap : ℕ → Bool | 0 => false | t + 1 => hw' t
  let isHighMult : ℕ → Bool | 0 => false | t + 1 => hm' t
  have hmono_all : ∀ t < T, G.rosenthalPotential (σ (t + 1)) ≤ G.rosenthalPotential (σ t) := by
    intro t ht; cases t with
    | zero => change G.rosenthalPotential (σ' 0) ≤ _; rw [h0']; exact hpot_init_le
    | succ s => exact hmono' s (by omega)
  have hstep_all : ∀ t < T, ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ (t + 1) p),
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ t q)) ∨ e ∈ E_opt ∨ e ∈ E_ext_step t := by
    intro t ht; cases t with
    | zero =>
      intro p e he; change e ∈ G.pathEdgeFinset (σ' 0 p) at he; rw [h0'] at he
      exact (hconf_init p e he).elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    | succ s => exact hstep_supp' s (by omega)
  have hhighEar_le :
      (∑ t ∈ (range T).filter (fun t ↦ isHighEar t = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ G.socialCost σ₀ := by
    have h1 := G.highLoad_subtreeEar_trajectory_cost_le_socialCost hcard_pos T σ hmono_all
      ((range T).filter fun t ↦ isHighEar t = true) (filter_subset _ _)
      L_step (fun t ↦ ∑ e ∈ E_ext_step t, G.cost e)
      (fun t _ ↦ sum_nonneg fun e _ ↦ G.cost_nonneg e)
      (fun t ht ↦ by
        rcases mem_filter.mp ht with ⟨ht_r, htr⟩
        cases t with | zero => cases htr | succ s => exact (hhe' s (by have := mem_range.mp ht_r; omega) htr).1)
      (fun t ht ↦ by
        rcases mem_filter.mp ht with ⟨ht_r, htr⟩
        cases t with | zero => cases htr | succ s => exact (hhe' s (by have := mem_range.mp ht_r; omega) htr).2.1)
      (fun t ht ↦ by
        rcases mem_filter.mp ht with ⟨ht_r, htr⟩
        cases t with | zero => cases htr | succ s => exact (hhe' s (by have := mem_range.mp ht_r; omega) htr).2.2)
    simpa only [σ] using h1
  have hwrap_le :
      (∑ t ∈ (range T).filter (fun t ↦ isWrap t = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (128 / 11 : ℝ) * G.socialCost σ₀ := by
    have h1 := G.fullGame_wrapAround_trajectory_cost_le hn2 T σ hmono_all
      ((range T).filter fun t ↦ isWrap t = true) (filter_subset _ _)
      (fun _ ↦ n - 1) (fun t ↦ ∑ e ∈ E_ext_step t, G.cost e)
      (fun t _ ↦ sum_nonneg fun e _ ↦ G.cost_nonneg e) (fun _ _ ↦ le_rfl)
      (fun t ht ↦ by
        rcases mem_filter.mp ht with ⟨ht_r, htr⟩
        cases t with | zero => cases htr | succ s => exact hhw' s (by have := mem_range.mp ht_r; omega) htr)
    simpa only [σ] using h1
  have hhighMult_le :
      (∑ t ∈ (range T).filter (fun t ↦ isHighMult t = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (64 / 11 : ℝ) * G.socialCost σ₀ := by
    have h1 := G.highMultiplicity_absorption_trajectory_cost_le hcard_pos T σ hmono_all
      ((range T).filter fun t ↦ isHighMult t = true) (filter_subset _ _)
      M_step (fun t ↦ ∑ e ∈ E_ext_step t, G.cost e)
      (fun t _ ↦ sum_nonneg fun e _ ↦ G.cost_nonneg e) (θ := 1) zero_lt_one
      (fun t ht ↦ by
        rcases mem_filter.mp ht with ⟨ht_r, htr⟩
        cases t with
        | zero => cases htr
        | succ s => simpa only [one_mul] using (hhm' s (by have := mem_range.mp ht_r; omega) htr).1)
      (fun t ht ↦ by
        rcases mem_filter.mp ht with ⟨ht_r, htr⟩
        cases t with | zero => cases htr | succ s => exact (hhm' s (by have := mem_range.mp ht_r; omega) htr).2)
    have hrw : (64 / (11 * (1 : ℝ))) = (64 / 11 : ℝ) := by norm_num
    rw [hrw] at h1
    simpa only [σ] using h1
  have hpaid_le :
      (∑ t ∈ (range T).filter (fun t ↦ (isHighEar t || isWrap t || isHighMult t) = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (203 / 11 : ℝ) * G.socialCost σ₀ := by
    let f : ℕ → ℝ := fun t ↦ ∑ e ∈ E_ext_step t, G.cost e
    have hf_nn : ∀ t : ℕ, 0 ≤ f t := fun t ↦ sum_nonneg fun e _ ↦ G.cost_nonneg e
    let S₁ := (range T).filter fun t ↦ isHighEar t = true
    let S₂ := (range T).filter fun t ↦ isWrap t = true
    let S₃ := (range T).filter fun t ↦ isHighMult t = true
    have hsub : (range T).filter (fun t ↦ (isHighEar t || isWrap t || isHighMult t) = true) ⊆
        S₁ ∪ (S₂ ∪ S₃) := by
      intro t ht
      rcases mem_filter.mp ht with ⟨ht_r, hbool⟩
      rw [mem_union, mem_union]
      cases h1 : isHighEar t <;> cases h2 : isWrap t <;> cases h3 : isHighMult t
      · rw [h1, h2, h3] at hbool; cases hbool
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨ht_r, h3⟩))
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨ht_r, h2⟩))
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨ht_r, h2⟩))
      · exact Or.inl (mem_filter.mpr ⟨ht_r, h1⟩)
      · exact Or.inl (mem_filter.mpr ⟨ht_r, h1⟩)
      · exact Or.inl (mem_filter.mpr ⟨ht_r, h1⟩)
      · exact Or.inl (mem_filter.mpr ⟨ht_r, h1⟩)
    have hunion_le : ∀ A B : Finset ℕ, (∑ t ∈ A ∪ B, f t) ≤ (∑ t ∈ A, f t) + ∑ t ∈ B, f t := by
      intro A B
      rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sdiff_subset fun t _ _ ↦ hf_nn t)
    have hu1 := hunion_le S₁ (S₂ ∪ S₃)
    have hu2 := hunion_le S₂ S₃
    have hle0 := sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ ↦ hf_nn t)
    linarith
  refine ⟨T, σ, j_step, L_step, M_step, E_ext_step, isHighEar, isWrap, isHighMult,
    Nat.succ_pos T', rfl, hmono_all, le_trans hlast_le' hpot_init_le, hnash', ?_, ?_, ?_, ?_, hstep_all,
    fun e hpos_e ↦ G.exists_last_activation_continuous_survival_srt hσ₀_opt hstep_all hpos_e,
    ?_, hhighEar_le, hwrap_le, hhighMult_le, hpaid_le, ?_⟩
  · intro t ht1 htT; cases t with | zero => omega | succ s => exact hmin_all' s (by omega)
  · intro t ht; cases t with
    | zero => dsimp only [j_step, n]; exact ⟨le_rfl, by omega⟩
    | succ s => exact hj_bds' s (by omega)
  · intro t ht1 htT; cases t with | zero => omega | succ s => exact hcrit_all' s (by omega)
  · intro t ht; cases t with
    | zero => intro e he; exact False.elim (notMem_empty e he)
    | succ s => exact hE_props' s (by omega)
  · intro t ht; cases t with
    | zero =>
      intro h256
      change (256 : ℝ) ^ 2 ≤ ∑ e ∈ (∅ : Finset (Sym2 V)), G.cost e at h256
      rw [sum_empty] at h256; norm_num at h256
    | succ s => exact hno_hit' s (by omega)
  · intro t ht; cases t with
    | zero =>
      intro _ _ _ h256
      change (256 : ℝ) ^ 2 ≤ ∑ e ∈ (∅ : Finset (Sym2 V)), G.cost e at h256
      rw [sum_empty] at h256; norm_num at h256
    | succ s =>
      intro h1 h2 h3 h256 hex
      rcases hres' s (by omega) h1 h2 h3 h256 hex with ⟨ha, hb, hc⟩
      exact ⟨Nat.succ_pos s, ha, hb, hc⟩

end StoppedRootTrajectory

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
