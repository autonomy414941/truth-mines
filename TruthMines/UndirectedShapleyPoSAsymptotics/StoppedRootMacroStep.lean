/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.StoppedRootDirectAnchorAbsorption

/-!
# Minimum-Cost Closest-Visitor & Stopped-Root Direct-Anchor Hybrid Macro-Step

Combines `isEoptLocalMin_closestVisitor_minExtEar_step` (`ClosestVisitorEarTransfer`) with
high-load subtree-ear cascades (`isHighEar`), full-game wrap-around absorptions (`isWrap`),
high-multiplicity two-wing absorptions (`isHighMult`), and
`scheduled_stoppedRoot_directAnchor_abandon_or_absorb` (`StoppedRootDirectAnchorAbsorption`) into a
single potential-decreasing macro-step (`stoppedRoot_directAnchor_macro_step`) preserving
`IsEoptLocalMin E_opt`, minimum-external-cost critical-ear optimality, closest-visitor optimality,
direct ball-anchor tour routing, and post-relaxation heavy-chain external-edge deletion
(`HasPostRelaxationStoppedRootDeletion`).
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section StoppedRootMacroStep

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Residual-step stopped-root direct-anchor deletion witness preserved across `IsEoptLocalMin E_opt`
relaxation from `τ_abs` into `σ_next`. -/
def HasPostRelaxationStoppedRootDeletion
    {r : V} (E_opt : Set (Sym2 V)) (a : ℕ → Player)
    (σ_cur σ_next : G.Profile) (j₀ K_L K_R M : ℕ) (C_ext : ℝ) : Prop :=
  let n := Fintype.card Player
  let i := a (j₀ % n)
  let K := K_L + K_R
  let q_L : ℕ → Player := fun t ↦ a (((j₀ - 1) - t) % n)
  let q_R : ℕ → Player := fun u ↦ a (((j₀ + u) + 1) % n)
  let q : ℕ → Player := twoWingAnchor q_L q_R K_L
  K ≤ M ∧ (M : ℝ) < harmonicSum n ∧
  ∃ (σ_fr τ_abs : G.Profile) (w_br : ℕ → V),
    G.IsBaseFrozenLocalMin
      ({e : Sym2 V | (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_cur q')) ∨ e ∈ E_opt}) i σ_fr ∧
    G.EoptConfined E_opt τ_abs σ_next ∧
    G.rosenthalPotential σ_next ≤ G.rosenthalPotential τ_abs ∧
    (∀ t < K, ∃ hw : w_br t ∈ (σ_fr (q t)).1.support,
      w_br t ≠ r ∧
      G.IsStoppedRootPrefixValid E_opt σ_fr i C_ext
        (((σ_fr (q t)).1).takeUntil (w_br t) hw)) ∧
    (∀ t < K, (G.nonFrozenVisitors σ_fr i (w_br t)).card ≤ M) ∧
    (∀ t < K, ∀ e ∈ G.pathEdgeFinset (τ_abs (q t)),
      e ∈ E_opt ∨ e ∈ G.pathEdgeFinset (σ_fr i)) ∧
    (∀ (t : ℕ) (_ : t < K) {v₀ u₀ : V}
      (hv₀ : v₀ ∈ (σ_fr (q t)).1.support)
      (hu₀ : u₀ ∈ (((σ_fr (q t)).1).takeUntil v₀ hv₀).support),
      G.IsStoppedRootPrefixValid E_opt σ_fr i C_ext
        (((σ_fr (q t)).1).takeUntil u₀
          (Walk.support_takeUntil_subset_support _ hv₀ hu₀)) →
      (∀ x ∈ ((((σ_fr (q t)).1).takeUntil v₀ hv₀).dropUntil u₀ hu₀).support,
        x ≠ v₀ →
        G.nonFrozenVisitors σ_fr i x = G.nonFrozenVisitors σ_fr i u₀) →
      (1 / 16 : ℝ) * C_ext ≤
        G.walkExtSetCost E_opt ((((σ_fr (q t)).1).takeUntil v₀ hv₀).dropUntil u₀ hu₀) →
      ∃ e_del ∈ ((((σ_fr (q t)).1).takeUntil v₀ hv₀).dropUntil u₀ hu₀).edges.toFinset,
        (e_del ∉ E_opt → e_del ∉ G.pathEdgeFinset (σ_fr i) →
          G.edgeLoad σ_next e_del = 0) ∧
        ((∀ s < K, q s ∈ G.nonFrozenVisitors σ_fr i u₀ →
            ∀ hv_s : v₀ ∈ (σ_fr (q s)).1.support,
              G.walkSharedPay σ_fr (((σ_fr (q s)).1).takeUntil v₀ hv_s) ≤ (1 / 32 : ℝ) * C_ext) →
          e_del ∉ E_opt))

private lemma edgeLoad_eq_zero_of_eoptConfined_srm
    {E_opt : Set (Sym2 V)} {τ σ_n : G.Profile}
    (hconf : G.EoptConfined E_opt τ σ_n) {e : Sym2 V}
    (hnot_opt : e ∉ E_opt) (hzero : G.edgeLoad τ e = 0) :
    G.edgeLoad σ_n e = 0 := by
  unfold ShapleyNetworkGame.edgeLoad at hzero ⊢
  rw [card_eq_zero, filter_eq_empty_iff] at hzero ⊢
  intro p _ hep
  rcases hconf p e hep with ⟨q, heq⟩ | hopt
  · exact hzero (mem_univ q) heq
  · exact hnot_opt hopt

/-- **Upgraded Minimum-Cost Closest-Visitor & Stopped-Root Direct-Anchor Hybrid Macro-Step**:
At any non-Nash `IsEoptLocalMin E_opt σ_cur` profile, selects a minimum-external-cost critical
zero-load external ear `E_ext` and closest branch visitor `u = a (j₀ % n)` (`n ≤ j₀ < 2 * n`), and
transitions strictly downward in Rosenthal potential to `σ_next` (`IsEoptLocalMin E_opt σ_next`),
recording high-load cascade (`isHighEar`), wrap-around (`isWrap`), high-multiplicity (`isHighMult`),
or proper-interior `HasPostRelaxationStoppedRootDeletion`. -/
theorem stoppedRoot_directAnchor_macro_step
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hn2 : 2 ≤ Fintype.card Player)
    (E_opt : Set (Sym2 V))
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
    (hQl_end3 : G.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1))
    {σ_cur : G.Profile}
    (hmin_cur : G.IsEoptLocalMin E_opt σ_cur)
    (hnot_nash : ¬ G.IsPureNash σ_cur) :
    let n := Fintype.card Player
    let m := 3 * n
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
    ∃ (σ_next : G.Profile) (j₀ L_ear M_abs : ℕ) (E_ext : Finset (Sym2 V))
      (isHighEar isWrap isHighMult : Bool),
      let C_ext := ∑ e ∈ E_ext, G.cost e
      G.IsEoptLocalMin E_opt σ_next ∧
      G.rosenthalPotential σ_next < G.rosenthalPotential σ_cur ∧
      n ≤ j₀ ∧ j₀ < 2 * n ∧
      E_ext.Nonempty ∧
      G.IsCriticalZeroLoadExtEar E_opt σ_cur E_ext ∧
      (∀ S' : Finset (Sym2 V), G.IsCriticalZeroLoadExtEar E_opt σ_cur S' →
        C_ext ≤ ∑ e ∈ S', G.cost e) ∧
      (∃ (z v_m : V) (P_ab : G.graph.Walk z v_m),
        let Vis := univ.filter fun p : Player ↦ z ∈ (σ_cur p).1.support
        Vis.card = L_ear ∧ a (j₀ % n) ∈ Vis ∧
        (∀ (hu : z ∈ (σ_cur (a (j₀ % n))).1.support) (p : Player)
          (hp : z ∈ (σ_cur p).1.support),
          G.walkCost (((σ_cur (a (j₀ % n))).1).takeUntil z hu) ≤
            G.walkCost (((σ_cur p).1).takeUntil z hp)) ∧
        (∀ p ∈ Vis, P_ab.edges.toFinset ⊆ G.pathEdgeFinset (σ_cur p)) ∧
        (L_ear : ℝ) * C_ext < G.walkEdgeCost P_ab) ∧
      (∀ e ∈ E_ext, G.edgeLoad σ_cur e = 0 ∧ e ∉ E_opt) ∧
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_next p),
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨ e ∈ E_opt ∨ e ∈ E_ext) ∧
      ((256 : ℝ) ^ 2 ≤ C_ext →
        let α := dyadicClass256 C_ext
        0 < leftHarmonicStart Ref cls α j₀ ∧ rightHarmonicEnd m Ref cls α j₀ < m) ∧
      (isHighEar = true →
        isWrap = false ∧ isHighMult = false ∧
        5 ≤ L_ear ∧ 2 * harmonicSum n ≤ (L_ear : ℝ) ∧
        G.rosenthalPotential σ_next - G.rosenthalPotential σ_cur ≤
          -((L_ear : ℝ) - harmonicSum L_ear) * C_ext) ∧
      (isWrap = true →
        isHighEar = false ∧ isHighMult = false ∧
        G.rosenthalPotential σ_next - G.rosenthalPotential σ_cur ≤
          -(11 / 64 : ℝ) * ((n - 1 : ℕ) : ℝ) * C_ext) ∧
      (isHighMult = true →
        isHighEar = false ∧ isWrap = false ∧
        harmonicSum n ≤ (M_abs : ℝ) ∧
        G.rosenthalPotential σ_next - G.rosenthalPotential σ_cur ≤
          -(11 / 64 : ℝ) * (M_abs : ℝ) * C_ext) ∧
      (isHighEar = false → isWrap = false → isHighMult = false →
        (256 : ℝ) ^ 2 ≤ C_ext →
        (∃ e ∈ E_ext, 0 < G.edgeLoad σ_next e) →
        let α := dyadicClass256 C_ext
        let K_L := j₀ - leftHarmonicStart Ref cls α j₀
        let K_R := rightHarmonicEnd m Ref cls α j₀ - j₀
        ¬ (5 ≤ L_ear ∧ 2 * harmonicSum n ≤ (L_ear : ℝ)) ∧
        K_L + K_R < n ∧
        (1 ≤ K_L + K_R →
          G.HasPostRelaxationStoppedRootDeletion (r := r) E_opt a
            σ_cur σ_next j₀ K_L K_R M_abs C_ext)) := by
  intro n m Ref cls
  have hcard_pos : 0 < n := by dsimp only [n]; omega
  obtain ⟨u, z, w, v_m, hu, E_ear, P_ab, p_u', τ_sub,
    hu_Vis, hVis_pos, hExt_crit, hExt_min, hu_closest,
    _, hEar_zero, hExt_ne, _, hEar_sub_pu, hpu_supp, hpot_act_lt,
    hab_sub, hab_lt, hτsub_supp, hτsub_drop⟩ :=
    G.isEoptLocalMin_closestVisitor_minExtEar_step hpos hmulticast hmin_cur hnot_nash
  let Vis : Finset Player := univ.filter fun p : Player ↦ z ∈ (σ_cur p).1.support
  let L_ear : ℕ := Vis.card
  let σ_act : G.Profile := Function.update σ_cur u p_u'
  let E_base : Set (Sym2 V) :=
    {e : Sym2 V | (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨ e ∈ E_opt}
  let E_ext : Finset (Sym2 V) := E_ear.edges.toFinset.filter fun e ↦ e ∉ E_opt
  let C_ext : ℝ := ∑ e ∈ E_ext, G.cost e
  have hC_nn : 0 ≤ C_ext := sum_nonneg fun e _ ↦ G.cost_nonneg e
  have hC_le_ear : C_ext ≤ G.walkEdgeCost E_ear := by
    unfold ShapleyNetworkGame.walkEdgeCost
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ ↦ G.cost_nonneg e)
  have hExt_props : ∀ e ∈ E_ext, G.edgeLoad σ_cur e = 0 ∧ e ∉ E_opt := fun e he ↦
    ⟨hEar_zero e (List.mem_toFinset.mp (mem_filter.mp he).1), (mem_filter.mp he).2⟩
  have hExt_not_base : ∀ e ∈ E_ext, e ∉ E_base := by
    intro e he hbase
    rcases hExt_props e he with ⟨hz0, hno_opt⟩
    rcases hbase with ⟨q, heq⟩ | hopt
    · have hpos_l := G.edgeLoad_pos_of_mem heq; omega
    · exact hno_opt hopt
  have hact_u_decomp : ∀ e ∈ G.pathEdgeFinset (σ_act u), e ∈ E_base ∨ e ∈ E_ext := by
    intro e he
    dsimp only [σ_act] at he; rw [Function.update_self] at he
    rcases hpu_supp e he with hcur | he_ear
    · exact Or.inl (Or.inl hcur)
    · by_cases hopt : e ∈ E_opt
      · exact Or.inl (Or.inr hopt)
      · exact Or.inr (mem_filter.mpr ⟨he_ear, hopt⟩)
  let k_u := (hsurj u).choose
  have hku_lt : k_u < n := (hsurj u).choose_spec.1
  have hku_eq : a k_u = u := (hsurj u).choose_spec.2
  let j₀ : ℕ := k_u + n
  have hj0_lo : n ≤ j₀ := Nat.le_add_left n k_u
  have hj0_hi : j₀ < 2 * n := by dsimp only [j₀]; omega
  have haj0_eq : a (j₀ % n) = u := by
    dsimp only [j₀]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hku_lt, hku_eq]
  have hab_C_lt : (L_ear : ℝ) * C_ext < G.walkEdgeCost P_ab := by
    have hL_nn : (0 : ℝ) ≤ (L_ear : ℝ) := Nat.cast_nonneg L_ear
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hC_le_ear hL_nn) hab_lt
  have hclosest_pack :
      ∃ (z' v_m' : V) (P_ab' : G.graph.Walk z' v_m'),
        let Vis' := univ.filter fun p : Player ↦ z' ∈ (σ_cur p).1.support
        Vis'.card = L_ear ∧ a (j₀ % n) ∈ Vis' ∧
        (∀ (hu' : z' ∈ (σ_cur (a (j₀ % n))).1.support) (p : Player)
          (hp : z' ∈ (σ_cur p).1.support),
          G.walkCost (((σ_cur (a (j₀ % n))).1).takeUntil z' hu') ≤
            G.walkCost (((σ_cur p).1).takeUntil z' hp)) ∧
        (∀ p ∈ Vis', P_ab'.edges.toFinset ⊆ G.pathEdgeFinset (σ_cur p)) ∧
        (L_ear : ℝ) * C_ext < G.walkEdgeCost P_ab' := by
    refine ⟨z, v_m, P_ab, rfl, by rwa [haj0_eq], ?_, hab_sub, hab_C_lt⟩
    intro hu' p hp
    have hfn : ∀ (x : Player) (hx : x = u) (hx_s : z ∈ (σ_cur x).1.support),
        G.walkCost (((σ_cur x).1).takeUntil z hx_s) =
          G.walkCost (((σ_cur u).1).takeUntil z hu) := by
      intro x hx _; subst hx; rfl
    rw [hfn (a (j₀ % n)) haj0_eq hu']
    exact hu_closest p hp
  have hact_other_base :
      ∀ p : Player, p ≠ a (j₀ % n) → ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base := by
    intro p hp_ne e hep
    rw [haj0_eq] at hp_ne
    dsimp only [σ_act] at hep; rw [Function.update_of_ne hp_ne] at hep
    exact Or.inl ⟨p, hep⟩
  have hExt_sub_act : E_ext ⊆ G.pathEdgeFinset (σ_act (a (j₀ % n))) := by
    rw [haj0_eq]; dsimp only [σ_act]; rw [Function.update_self]
    exact Subset.trans (filter_subset _ _) hEar_sub_pu
  have hQ_base : ∀ s < m, ∀ e ∈ (Q_step s).edges, e ∈ E_base :=
    fun s hs e he ↦ Or.inr (hQ_opt s hs e he)
  have hC_lt_pay : C_ext < G.playerCost σ_cur u := by
    have hbar := G.singleMove_activation_barrier σ_cur u p_u' hpot_act_lt
    have hsub_z : E_ext ⊆ (G.pathEdgeFinset p_u').filter (fun e ↦ G.edgeLoad σ_cur e = 0) :=
      fun e he ↦ mem_filter.mpr ⟨hEar_sub_pu (mem_filter.mp he).1, (hExt_props e he).1⟩
    exact lt_of_le_of_lt
      (sum_le_sum_of_subset_of_nonneg hsub_z (fun e _ _ ↦ G.cost_nonneg e)) hbar
  have hno_hit_boundary :
      (256 : ℝ) ^ 2 ≤ C_ext →
        0 < leftHarmonicStart Ref cls (dyadicClass256 C_ext) j₀ ∧
          rightHarmonicEnd m Ref cls (dyadicClass256 C_ext) j₀ < m := by
    intro hC256
    let α := dyadicClass256 C_ext
    have hα2 : 2 ≤ α := two_le_dyadicClass256 hC256
    have hrend_le_m : rightHarmonicEnd m Ref cls α j₀ ≤ m :=
      (rightHarmonicEnd_mem_and_valid m Ref cls α (by dsimp only [m]; omega)).2.1
    by_contra hbad
    have hor : leftHarmonicStart Ref cls α j₀ = 0 ∨ rightHarmonicEnd m Ref cls α j₀ = m := by
      rcases Nat.eq_zero_or_pos (leftHarmonicStart Ref cls α j₀) with h0 | hpos_l
      · exact Or.inl h0
      · rcases lt_or_eq_of_le hrend_le_m with hlt_r | heq_r
        · exact False.elim (hbad ⟨hpos_l, hlt_r⟩)
        · exact Or.inr heq_r
    have hcap := G.tripledTour_twoSided_wrapAround_playerCost_le hmulticast hcard_pos hmin_cur
      a hinj hsurj Q_left (fun e he ↦ Or.inr (hQl_opt e he))
      Q_step (fun s hs e he ↦ Or.inr (hQ_opt s hs e he))
      c_step hc_nn hc_one hQ_cost hQl_end1 hQl_end3 hα2 hj0_lo hj0_hi hor u
    have hC1 : 1 ≤ C_ext := le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) hC256
    have hpow_le_C : (256 : ℝ) ^ α ≤ C_ext := (dyadicClass256_spec hC1).1
    linarith
  have hconf_from_act :
      ∀ {τ : G.Profile},
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ p),
          e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₀ % n)))) →
        ∀ {σ_n : G.Profile}, G.EoptConfined E_opt τ σ_n →
        ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_n p),
          (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨ e ∈ E_opt ∨ e ∈ E_ext := by
    intro τ hτ σ_n hconf p e he
    rcases hconf p e he with ⟨q, heq⟩ | hopt
    · rcases hτ q e heq with (hcur | hopt') | hact_e
      · exact Or.inl hcur
      · exact Or.inr (Or.inl hopt')
      · rw [haj0_eq] at hact_e
        rcases hact_u_decomp e hact_e with (hcur | hopt') | hext
        · exact Or.inl hcur
        · exact Or.inr (Or.inl hopt')
        · exact Or.inr (Or.inr hext)
    · exact Or.inr (Or.inl hopt)
  have hconf_from_base :
      ∀ {τ_ab σ_n : G.Profile},
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) →
        G.EoptConfined E_opt τ_ab σ_n →
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_n p),
          (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨ e ∈ E_opt ∨ e ∈ E_ext) ∧
        (∀ e ∈ E_ext, G.edgeLoad σ_n e = 0) := by
    intro τ_ab σ_n hτ_base hconf
    have honly_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_n p), e ∈ E_base := fun p e he ↦
      (hconf p e he).elim (fun ⟨q, heq⟩ ↦ hτ_base q e heq) Or.inr
    refine ⟨fun p e he ↦ (honly_base p e he).elim Or.inl (fun h ↦ Or.inr (Or.inl h)),
      fun e he ↦ ?_⟩
    unfold ShapleyNetworkGame.edgeLoad
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hep; exact hExt_not_base e he (honly_base p e hep)
  by_cases hHighEar : 5 ≤ L_ear ∧ 2 * harmonicSum n ≤ (L_ear : ℝ)
  · rcases hHighEar with ⟨hL5, hLHn⟩
    obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt τ_sub
    have hsupp_n : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_next p),
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨ e ∈ E_opt ∨ e ∈ E_ext := by
      intro p e he
      rcases hconf_n p e he with ⟨q, heq⟩ | hopt
      · rcases hτsub_supp q e heq with hcur | he_ear
        · exact Or.inl hcur
        · by_cases hopt' : e ∈ E_opt
          · exact Or.inr (Or.inl hopt')
          · exact Or.inr (Or.inr (mem_filter.mpr ⟨he_ear, hopt'⟩))
      · exact Or.inr (Or.inl hopt)
    have hLH_nn : 0 ≤ (L_ear : ℝ) - harmonicSum L_ear := by
      have hhalf := harmonicSum_le_half_of_five_le hL5
      have hL5_r : (5 : ℝ) ≤ (L_ear : ℝ) := by exact_mod_cast hL5
      linarith
    have hmul_ear := mul_le_mul_of_nonneg_left hC_le_ear hLH_nn
    have hpot_strict : G.rosenthalPotential σ_next < G.rosenthalPotential σ_cur := by
      linarith [hpot_n, hτsub_drop, mul_nonneg hLH_nn hC_nn]
    refine ⟨σ_next, j₀, L_ear, 0, E_ext, true, false, false, hmin_n, hpot_strict,
      hj0_lo, hj0_hi, hExt_ne, hExt_crit, hExt_min, hclosest_pack, hExt_props, hsupp_n,
      hno_hit_boundary, fun _ ↦ ⟨rfl, rfl, hL5, hLHn, by linarith⟩,
      fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h⟩
  · by_cases hC256 : (256 : ℝ) ^ 2 ≤ C_ext
    · let α := dyadicClass256 C_ext
      have hC1 : 1 ≤ C_ext := le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) hC256
      have hExt_cls : (256 : ℝ) ^ α ≤ C_ext := (dyadicClass256_spec hC1).1
      have hj0_le_m : j₀ ≤ m := by dsimp only [m]; omega
      let ℓ := leftHarmonicStart Ref cls α j₀
      let r_end := rightHarmonicEnd m Ref cls α j₀
      have ⟨_, hval_L0⟩ := leftHarmonicStart_le_and_valid Ref cls α j₀
      have ⟨_, _, hval_R0⟩ := rightHarmonicEnd_mem_and_valid m Ref cls α hj0_le_m
      let K_L := j₀ - ℓ
      let K_R := r_end - j₀
      have hKL_le : K_L ≤ j₀ := Nat.sub_le j₀ ℓ
      have hjKR_le : j₀ + K_R ≤ m := by dsimp only [K_R]; omega
      have hval_L : IsValidHarmonicRange Ref cls α (j₀ - K_L) j₀ := by
        have heq : j₀ - K_L = ℓ := by dsimp only [K_L]; omega
        rwa [heq]
      have hval_R : IsValidHarmonicRange Ref cls α j₀ (j₀ + K_R) := by
        have heq : j₀ + K_R = r_end := by dsimp only [K_R]; omega
        rwa [heq]
      by_cases hwrap : n ≤ K_L + K_R
      · have ⟨hKL'_le, hjKR'_le, hK1', hK'_eq, hK'_lt, hval_L', hval_R'⟩ :=
          wrapAround_wing_truncation Ref cls hn2 hKL_le hjKR_le hwrap hval_L hval_R
        rcases G.scheduled_stoppedRoot_directAnchor_abandon_or_absorb hpos hmulticast E_opt E_base
            m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost hKL'_le hjKR'_le hK1' hK'_lt
            hval_L' hval_R' σ_act hact_other_base E_ext hExt_sub_act hExt_not_base hExt_cls with
          ⟨τ_ab, hτ_base, _, hpot_ab⟩ |
          ⟨_, τ_abs, _, M, _, _, _, hK'_le_M, hτ_conf, _, _, _, _, hτ_drop⟩
        · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt τ_ab
          have ⟨hsupp_n, hzero_n⟩ := hconf_from_base hτ_base hconf_n
          refine ⟨σ_next, j₀, L_ear, 0, E_ext, false, false, false, hmin_n,
            lt_of_le_of_lt hpot_n (lt_trans hpot_ab hpot_act_lt),
            hj0_lo, hj0_hi, hExt_ne, hExt_crit, hExt_min, hclosest_pack, hExt_props, hsupp_n,
            hno_hit_boundary,
            fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h,
            fun _ _ _ _ ⟨e, he, hpos_e⟩ ↦ ?_⟩
          rw [hzero_n e he] at hpos_e; omega
        · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt τ_abs
          have hsupp_n := hconf_from_act hτ_conf hconf_n
          have hM_ge : ((n - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hK'_eq ▸ hK'_le_M)
          have hmul_le :
              (11 / 64 : ℝ) * ((n - 1 : ℕ) : ℝ) * C_ext ≤ (11 / 64 : ℝ) * (M : ℝ) * C_ext :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ge (by norm_num)) hC_nn
          have hpot_strict : G.rosenthalPotential σ_next < G.rosenthalPotential σ_cur := by
            linarith [hpot_n, hτ_drop, hpot_act_lt,
              mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 64) (Nat.cast_nonneg M)) hC_nn]
          refine ⟨σ_next, j₀, L_ear, M, E_ext, false, true, false, hmin_n, hpot_strict,
            hj0_lo, hj0_hi, hExt_ne, hExt_crit, hExt_min, hclosest_pack, hExt_props, hsupp_n,
            hno_hit_boundary, fun h ↦ Bool.noConfusion h, fun _ ↦ ⟨rfl, rfl, by linarith⟩,
            fun h ↦ Bool.noConfusion h, fun _ h ↦ Bool.noConfusion h⟩
      · have hK_lt_n : K_L + K_R < n := Nat.lt_of_not_le hwrap
        by_cases hK1 : 1 ≤ K_L + K_R
        · rcases G.scheduled_stoppedRoot_directAnchor_abandon_or_absorb hpos hmulticast E_opt E_base
              m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost hKL_le hjKR_le hK1 hK_lt_n
              hval_L hval_R σ_act hact_other_base E_ext hExt_sub_act hExt_not_base hExt_cls with
            ⟨τ_ab, hτ_base, _, hpot_ab⟩ |
            ⟨σ_fr, τ_abs, w_br, M, hfr_conf, hfr_min, _, hK_le_M, hτ_conf,
              hbr_valid, hbr_mult, hball_dir, hchain_del, hτ_drop⟩
          · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt τ_ab
            have ⟨hsupp_n, hzero_n⟩ := hconf_from_base hτ_base hconf_n
            refine ⟨σ_next, j₀, L_ear, 0, E_ext, false, false, false, hmin_n,
              lt_of_le_of_lt hpot_n (lt_trans hpot_ab hpot_act_lt),
              hj0_lo, hj0_hi, hExt_ne, hExt_crit, hExt_min, hclosest_pack, hExt_props, hsupp_n,
              hno_hit_boundary,
              fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h,
              fun _ _ _ _ ⟨e, he, hpos_e⟩ ↦ ?_⟩
            rw [hzero_n e he] at hpos_e; omega
          · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt τ_abs
            have hsupp_n := hconf_from_act hτ_conf hconf_n
            have hpot_strict : G.rosenthalPotential σ_next < G.rosenthalPotential σ_cur := by
              linarith [hpot_n, hτ_drop, hpot_act_lt,
                mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 64) (Nat.cast_nonneg M)) hC_nn]
            by_cases hHM : harmonicSum n ≤ (M : ℝ)
            · refine ⟨σ_next, j₀, L_ear, M, E_ext, false, false, true, hmin_n, hpot_strict,
                hj0_lo, hj0_hi, hExt_ne, hExt_crit, hExt_min, hclosest_pack, hExt_props, hsupp_n,
                hno_hit_boundary, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h,
                fun _ ↦ ⟨rfl, rfl, hHM, by linarith⟩,
                fun _ _ h ↦ Bool.noConfusion h⟩
            · refine ⟨σ_next, j₀, L_ear, M, E_ext, false, false, false, hmin_n, hpot_strict,
                hj0_lo, hj0_hi, hExt_ne, hExt_crit, hExt_min, hclosest_pack, hExt_props, hsupp_n,
                hno_hit_boundary,
                fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h,
                fun _ _ _ _ _ ↦ ⟨hHighEar, hK_lt_n, fun _ ↦ ?_⟩⟩
              refine ⟨hK_le_M, lt_of_not_ge hHM, σ_fr, τ_abs, w_br, hfr_min, hconf_n, hpot_n,
                hbr_valid, hbr_mult, ?_, ?_⟩
              · intro t ht e he
                rcases hball_dir t ht e he with ⟨s, hsm, hes⟩ | hact_e
                · exact Or.inl (hQ_opt s hsm e (List.mem_toFinset.mp hes))
                · rw [← hfr_conf.1] at hact_e; exact Or.inr hact_e
              · intro t ht v₀ u₀ hv₀ hu₀ hu₀_val hconst hheavy
                obtain ⟨e_del, he_W, he_zero_fn, he_not_opt_fn⟩ :=
                  hchain_del t ht hv₀ hu₀ hu₀_val hconst hheavy
                refine ⟨e_del, he_W, fun hno_opt hno_fri ↦ ?_, he_not_opt_fn⟩
                rw [hfr_conf.1] at hno_fri
                exact G.edgeLoad_eq_zero_of_eoptConfined_srm hconf_n hno_opt
                  (he_zero_fn
                    (fun s hsm hmem ↦ hno_opt (hQ_opt s hsm _ (List.mem_toFinset.mp hmem)))
                    hno_fri)
        · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt σ_act
          have hact_self : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_act p),
              e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₀ % n))) := by
            intro p e he
            by_cases hp : p = a (j₀ % n)
            · subst hp; exact Or.inr he
            · exact Or.inl (hact_other_base p hp e he)
          exact ⟨σ_next, j₀, L_ear, 0, E_ext, false, false, false, hmin_n,
            lt_of_le_of_lt hpot_n hpot_act_lt,
            hj0_lo, hj0_hi, hExt_ne, hExt_crit, hExt_min, hclosest_pack, hExt_props,
            hconf_from_act hact_self hconf_n, hno_hit_boundary,
            fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h,
            fun _ _ _ _ _ ↦ ⟨hHighEar, hK_lt_n, fun h1 ↦ False.elim (hK1 h1)⟩⟩
    · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt σ_act
      have hact_self : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_act p),
          e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₀ % n))) := by
        intro p e he
        by_cases hp : p = a (j₀ % n)
        · subst hp; exact Or.inr he
        · exact Or.inl (hact_other_base p hp e he)
      exact ⟨σ_next, j₀, L_ear, 0, E_ext, false, false, false, hmin_n,
        lt_of_le_of_lt hpot_n hpot_act_lt,
        hj0_lo, hj0_hi, hExt_ne, hExt_crit, hExt_min, hclosest_pack, hExt_props,
        hconf_from_act hact_self hconf_n, fun h ↦ False.elim (hC256 h),
        fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h,
        fun _ _ _ h _ ↦ False.elim (hC256 h)⟩

end StoppedRootMacroStep

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
