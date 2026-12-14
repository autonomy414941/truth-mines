import TruthMines.UndirectedShapleyPoSAsymptotics.ActivationAndBounds

/-!
# Reachable Priority Potential Descent and Homogenized First-Activation Provenance

Unifies non-global equilibrium selection, full pure Nash stability, constant-`1` Steiner-connector
homogenization, and single-player load-`0 → 1` external edge activation on a *single* reachable
witness `σ_star`:

1. **`EoptConfined` and `IsEoptLocalMin`**: A move `σ → τ` is `E_opt`-confined if
   `supp(τ) ⊆ supp(σ) ∪ E_opt`. Any local potential minimum `σ` with respect to `E_opt`-confined
   moves automatically satisfies the sharp constant-`1` multi-source homogenization bound
   (`isEoptLocalMin_homogenization_bound`) along every connector chain in `supp(σ) ∪ E_opt`, as
   well as potential stability against all `E_opt`-supported group reroutes.
2. **`PriorityStep`**: Strictly potential-decreasing local dynamics that prioritizes
   `E_opt`-confined descent (Phase A, adding zero edges outside `E_opt`) and permits a unilateral
   single-player external deviation `τ = Function.update σ i p'` (Phase B) *only* when `σ` is
   already `IsEoptLocalMin E_opt σ`.
3. **`exists_priority_trajectory_equilibrium` & `priority_chain_first_activation`**: Starting from
   any profile `σ₀` (such as an optimal forest/tree with `E_opt = supp(σ₀)`), finite potential
   descent constructs an explicit trajectory `traj : List G.Profile` from `σ₀` to a terminal
   profile `σ_star` that is *simultaneously* a full pure Nash equilibrium of `G` (`G.IsPureNash`)
   and `IsEoptLocalMin E_opt σ_star`, while every external edge `e ∉ E_opt` used in `σ_star` has an
   explicit first-activation step `traj[t] → traj[t + 1]` along `traj` from an already-homogenized
   profile `traj[t]` at load `1` with solo activation cost strictly below `G.playerCost traj[t] i`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-! ## 1. `E_opt`-Confined Moves and Local Potential Minimality -/

/-- Transition `σ → τ` uses only edges already active in `σ` or belonging to the reference edge set
`E_opt` (typically `supp(σ_opt)`). -/
def EoptConfined (E_opt : Set (Sym2 V)) (σ τ : G.Profile) : Prop :=
  ∀ (p : Player), ∀ e ∈ G.pathEdgeFinset (τ p),
    (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt

/-- `σ` is a local minimum of `rosenthalPotential` with respect to all `E_opt`-confined profiles. -/
def IsEoptLocalMin (E_opt : Set (Sym2 V)) (σ : G.Profile) : Prop :=
  ∀ τ : G.Profile, G.EoptConfined E_opt σ τ →
    G.rosenthalPotential σ ≤ G.rosenthalPotential τ

lemma eoptConfined_prefixRerouteProfile
    (E_opt : Set (Sym2 V)) (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (m : ℕ)
    (hconn : ∀ h < m,
      (∀ e ∈ (Qsrc h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt) ∧
      (∀ e ∈ (Qdst h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)) :
    G.EoptConfined E_opt σ (G.prefixRerouteProfile σ a Qsrc Qdst m) := by
  intro p e he
  rcases G.prefixRerouteProfile_support_subset σ a Qsrc Qdst m p he with
    hq | ⟨h, hhm, hqs | hqd⟩
  · exact Or.inl hq
  · exact (hconn h hhm).1 e hqs
  · exact (hconn h hhm).2 e hqd

/-- Every `E_opt`-locally minimal profile `σ` satisfies the sharp constant-`1` multi-source
Steiner-connector homogenization bound along any connector chain in `supp(σ) ∪ E_opt`. -/
theorem isEoptLocalMin_homogenization_bound
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (k : ℕ) (hinj : ∀ ⦃i j : ℕ⦄, i ≤ k → j ≤ k → a i = a j → i = j)
    (hconn : ∀ h < k,
      (∀ e ∈ (Qsrc h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt) ∧
      (∀ e ∈ (Qdst h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)) :
    G.playerCost σ (a 0) - G.playerCost σ (a k) ≤
      ∑ h ∈ range k,
        (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
          (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
  have hbase := G.multiSource_homogenization_bound σ a Qsrc Qdst k hinj
  have hnonpos :
      (∑ r ∈ range k,
          homogWeight k r *
            (G.rosenthalPotential σ -
              G.rosenthalPotential (G.prefixRerouteProfile σ a Qsrc Qdst (r + 1)))) ≤ 0 := by
    apply sum_nonpos
    intro r hr
    have hrk : r + 1 ≤ k := Nat.succ_le_of_lt (mem_range.mp hr)
    have hconf : G.EoptConfined E_opt σ (G.prefixRerouteProfile σ a Qsrc Qdst (r + 1)) :=
      G.eoptConfined_prefixRerouteProfile E_opt σ a Qsrc Qdst (r + 1)
        (fun h hhr ↦ hconn h (Nat.lt_of_lt_of_le hhr hrk))
    have hle := hmin _ hconf
    exact mul_nonpos_of_nonneg_of_nonpos (homogWeight_nonneg k r) (by linarith)
  linarith

/-! ## 2. Priority Potential-Descent Dynamics -/

/-- Priority potential-decreasing step:
- Phase A (`EoptConfined`): any potential-decreasing move inside `supp(σ) ∪ E_opt`;
- Phase B (guarded single-player activation): a unilateral potential-decreasing move
  `τ = Function.update σ i p'` allowed *only* when `σ` is already `IsEoptLocalMin E_opt σ`. -/
def PriorityStep (E_opt : Set (Sym2 V)) (σ τ : G.Profile) : Prop :=
  G.rosenthalPotential τ < G.rosenthalPotential σ ∧
    (G.EoptConfined E_opt σ τ ∨
      (G.IsEoptLocalMin E_opt σ ∧
        ∃ (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)),
          τ = Function.update σ i p'))

lemma priorityStep_potential_lt {E_opt : Set (Sym2 V)} {σ τ : G.Profile}
    (hstep : G.PriorityStep E_opt σ τ) :
    G.rosenthalPotential τ < G.rosenthalPotential σ :=
  hstep.1

/-- A profile `σ` has no outgoing `PriorityStep` if and only if it is *both* `E_opt`-locally
minimal and a full pure Nash equilibrium of `G`. -/
theorem no_priorityStep_iff (E_opt : Set (Sym2 V)) (σ : G.Profile) :
    (∀ τ : G.Profile, ¬ G.PriorityStep E_opt σ τ) ↔
      (G.IsEoptLocalMin E_opt σ ∧ G.IsPureNash σ) := by
  constructor
  · intro hno
    have hlocal : G.IsEoptLocalMin E_opt σ := by
      intro τ hconf
      by_contra hlt
      push Not at hlt
      exact hno τ ⟨hlt, Or.inl hconf⟩
    refine ⟨hlocal, fun i p' ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hpot := G.rosenthalPotential_update_sub σ i p'
    have hpot_lt : G.rosenthalPotential (Function.update σ i p') < G.rosenthalPotential σ := by
      linarith
    exact hno (Function.update σ i p') ⟨hpot_lt, Or.inr ⟨hlocal, i, p', rfl⟩⟩
  · rintro ⟨hlocal, hnash⟩ τ ⟨hlt, hconf | ⟨_, i, p', rfl⟩⟩
    · have hge := hlocal τ hconf
      linarith
    · have hge := hnash i p'
      have hpot := G.rosenthalPotential_update_sub σ i p'
      linarith

/-- Indexed chain predicate for a finite `PriorityStep` trajectory `traj : List G.Profile`. -/
def IsPriorityChain (E_opt : Set (Sym2 V)) (traj : List G.Profile) : Prop :=
  ∀ (t : ℕ) (ht : t + 1 < traj.length),
    G.PriorityStep E_opt (traj[t]'(Nat.lt_of_succ_lt ht)) (traj[t + 1]'ht)

lemma isPriorityChain_potential_le {E_opt : Set (Sym2 V)} :
    ∀ {traj : List G.Profile} (hne : traj ≠ []),
      G.IsPriorityChain E_opt traj →
        G.rosenthalPotential (traj.getLast hne) ≤ G.rosenthalPotential (traj.head hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => le_rfl
  | σ :: τ :: tail, _, hchain => by
      have h01 : G.PriorityStep E_opt σ τ := hchain 0 (by simp)
      have hrest : G.IsPriorityChain E_opt (τ :: tail) := by
        intro t ht
        have ht' : (t + 1) + 1 < (σ :: τ :: tail).length := by
          simp only [List.length_cons] at ht ⊢
          omega
        exact hchain (t + 1) ht'
      have ih := isPriorityChain_potential_le (List.cons_ne_nil τ tail) hrest
      have hlast : (σ :: τ :: tail).getLast (List.cons_ne_nil σ _) =
          (τ :: tail).getLast (List.cons_ne_nil τ tail) :=
        List.getLast_cons (List.cons_ne_nil τ tail)
      rw [hlast]
      change G.rosenthalPotential ((τ :: tail).getLast (List.cons_ne_nil τ tail)) ≤
        G.rosenthalPotential σ
      have hhead : (τ :: tail).head (List.cons_ne_nil τ tail) = τ := rfl
      rw [hhead] at ih
      exact ih.trans h01.1.le

/-- **Existence of a Reachable Full Pure Nash & Homogenized Equilibrium via `PriorityStep`**:
From *any* initial profile `σ₀` and reference edge set `E_opt`, there exists a nonempty trajectory
`traj : List G.Profile` starting at `σ₀` and ending at `σ_star` such that every step is a
`PriorityStep E_opt`, `Φ(σ_star) ≤ Φ(σ₀)`, `G.IsEoptLocalMin E_opt σ_star` (homogenized with
constant `1` along all `supp(σ_star) ∪ E_opt` chains and group-reroute stable on `E_opt`), and
`G.IsPureNash σ_star` (a true pure Nash equilibrium in the full game `G`). -/
theorem exists_priority_trajectory_equilibrium
    (E_opt : Set (Sym2 V)) (σ₀ : G.Profile) :
    ∃ (traj : List G.Profile) (hne : traj ≠ []),
      traj.head hne = σ₀ ∧
      G.IsPriorityChain E_opt traj ∧
      G.rosenthalPotential (traj.getLast hne) ≤ G.rosenthalPotential σ₀ ∧
      G.IsEoptLocalMin E_opt (traj.getLast hne) ∧
      G.IsPureNash (traj.getLast hne) := by
  classical
  let _ : Fintype G.Profile := Fintype.ofFinite G.Profile
  let belowCount : G.Profile → ℕ := fun σ ↦
    (univ.filter fun ρ : G.Profile ↦ G.rosenthalPotential ρ < G.rosenthalPotential σ).card
  have hdesc :
      ∀ (n : ℕ) (σ : G.Profile), belowCount σ = n →
        ∃ (traj : List G.Profile) (hne : traj ≠ []),
          traj.head hne = σ ∧
          G.IsPriorityChain E_opt traj ∧
          G.IsEoptLocalMin E_opt (traj.getLast hne) ∧
          G.IsPureNash (traj.getLast hne) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro σ hbn
      by_cases hex : ∃ τ : G.Profile, G.PriorityStep E_opt σ τ
      · obtain ⟨τ, hstep⟩ := hex
        have hlt_card : belowCount τ < n := by
          rw [← hbn]
          apply card_lt_card
          rw [ssubset_iff_subset_not_subset]
          refine ⟨fun ρ hρ ↦ ?_, ?_⟩
          · rw [mem_filter] at hρ ⊢
            exact ⟨mem_univ ρ, hρ.2.trans hstep.1⟩
          · intro hsub
            have hτ_in : τ ∈ univ.filter (fun ρ : G.Profile ↦
                G.rosenthalPotential ρ < G.rosenthalPotential σ) :=
              mem_filter.mpr ⟨mem_univ τ, hstep.1⟩
            have hτ_out := (mem_filter.mp (hsub hτ_in)).2
            exact lt_irrefl _ hτ_out
        obtain ⟨rest, hrest_ne, hrest_head, hrest_chain, hrest_min, hrest_nash⟩ :=
          ih (belowCount τ) hlt_card τ rfl
        cases rest with
        | nil => exact absurd rfl hrest_ne
        | cons τ' tail =>
          have hτ_eq : τ' = τ := hrest_head
          subst hτ_eq
          let traj := σ :: τ' :: tail
          have hne : traj ≠ [] := List.cons_ne_nil σ _
          have hchain : G.IsPriorityChain E_opt traj := by
            intro t ht
            cases t with
            | zero => exact hstep
            | succ k =>
              have hk : k + 1 < (τ' :: tail).length := by
                simp only [traj, List.length_cons] at ht ⊢
                omega
              exact hrest_chain k hk
          have hlast_eq : traj.getLast hne = (τ' :: tail).getLast hrest_ne :=
            List.getLast_cons hrest_ne
          refine ⟨traj, hne, rfl, hchain, ?_, ?_⟩
          · rwa [hlast_eq]
          · rwa [hlast_eq]
      · push Not at hex
        obtain ⟨hlocal, hnash⟩ := (G.no_priorityStep_iff E_opt σ).mp hex
        refine ⟨[σ], List.cons_ne_nil σ [], rfl, ?_, hlocal, hnash⟩
        intro t ht
        simp at ht
  obtain ⟨traj, hne, hhead, hchain, hmin, hnash⟩ := hdesc (belowCount σ₀) σ₀ rfl
  have hpot : G.rosenthalPotential (traj.getLast hne) ≤ G.rosenthalPotential σ₀ := by
    have h1 := G.isPriorityChain_potential_le hne hchain
    rwa [hhead] at h1
  exact ⟨traj, hne, hhead, hchain, hpot, hmin, hnash⟩

/-! ## 3. First- and Last-Activation Provenance Along `PriorityStep` Trajectories -/

/-- Any single `PriorityStep E_opt σ τ` that activates an external edge `e ∉ E_opt` from load `0`
to positive load must be a Phase-B unilateral move from an `E_opt`-locally minimal profile `σ`,
setting `G.edgeLoad τ e = 1` and paying the full cost of all newly activated edges out of
`G.playerCost σ i`. -/
lemma priorityStep_zero_to_pos
    {E_opt : Set (Sym2 V)} {σ τ : G.Profile} {e : Sym2 V}
    (hstep : G.PriorityStep E_opt σ τ)
    (he_not_opt : e ∉ E_opt)
    (hzero_σ : G.edgeLoad σ e = 0)
    (hpos_τ : 0 < G.edgeLoad τ e) :
    G.edgeLoad τ e = 1 ∧
      G.IsEoptLocalMin E_opt σ ∧
      ∃ (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)),
        τ = Function.update σ i p' ∧
        e ∈ G.pathEdgeFinset p' ∧
        (∑ e' ∈ (G.pathEdgeFinset p').filter (fun e' ↦ G.edgeLoad σ e' = 0), G.cost e') <
          G.playerCost σ i := by
  have hnot_conf : ¬ G.EoptConfined E_opt σ τ := by
    intro hconf
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos_τ
    have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
    rcases hconf p e hep with ⟨q, hq⟩ | he_opt
    · have hq_pos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem hq
      omega
    · exact he_not_opt he_opt
  rcases hstep.2 with hconf | ⟨hlocal, i, p', hupd⟩
  · exact absurd hconf hnot_conf
  · have hoth_le : G.edgeLoadOther σ i e ≤ G.edgeLoad σ e := by
      have hsp := G.edgeLoad_eq_edgeLoadOther_add σ i e
      omega
    have hoth_zero : G.edgeLoadOther σ i e = 0 := by omega
    have hep' : e ∈ G.pathEdgeFinset p' := by
      by_contra hnot_p'
      have h1 := G.edgeLoad_eq_edgeLoadOther_add τ i e
      rw [hupd, G.edgeLoadOther_update σ i p' e, Function.update_self, hoth_zero] at h1
      simp [hnot_p'] at h1
      rw [hupd] at hpos_τ
      omega
    have hload_τ_one : G.edgeLoad τ e = 1 := by
      have h1 := G.edgeLoad_eq_edgeLoadOther_add τ i e
      rw [hupd, G.edgeLoadOther_update σ i p' e, Function.update_self, hoth_zero] at h1
      simp [hep'] at h1
      rwa [← hupd] at h1
    have hlt_pot : G.rosenthalPotential (Function.update σ i p') < G.rosenthalPotential σ := by
      rw [← hupd]
      exact hstep.1
    exact ⟨hload_τ_one, hlocal, i, p', hupd, hep', G.singleMove_activation_barrier σ i p' hlt_pot⟩

/-- Potential monotonicity at every intermediate index along a `PriorityStep` chain. -/
lemma isPriorityChain_potential_le_at
    {E_opt : Set (Sym2 V)} :
    ∀ {traj : List G.Profile} (hne : traj ≠ []),
      G.IsPriorityChain E_opt traj →
      ∀ (t : ℕ) (ht : t < traj.length),
        G.rosenthalPotential (traj[t]'ht) ≤ G.rosenthalPotential (traj.head hne)
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, 0, _ => le_rfl
  | [_], _, _, t + 1, ht => by
      simp at ht
  | σ :: τ :: tail, _, hchain, 0, _ => le_rfl
  | σ :: τ :: tail, _, hchain, t + 1, ht => by
      have hstep0 : G.PriorityStep E_opt σ τ := hchain 0 (by simp)
      have hrest_chain : G.IsPriorityChain E_opt (τ :: tail) := by
        intro k hk
        have hk' : (k + 1) + 1 < (σ :: τ :: tail).length := by
          simp only [List.length_cons] at hk ⊢
          omega
        exact hchain (k + 1) hk'
      have ht' : t < (τ :: tail).length := by
        simp only [List.length_cons] at ht ⊢
        omega
      have ih := isPriorityChain_potential_le_at (List.cons_ne_nil τ tail) hrest_chain t ht'
      exact ih.trans hstep0.1.le

/-- **Homogenized First-Activation Provenance Theorem**:
Along any nonempty `PriorityStep E_opt` trajectory `traj`, every external edge `e ∉ E_opt` that had
load `0` at the start `traj.head` (in particular, when `supp(traj.head) ⊆ E_opt`) and has positive
load at `traj.getLast` experienced a load-`0 → 1` activation step `traj[t] → traj[t + 1]` at an
`E_opt`-locally minimal (already homogenized!) profile `traj[t]` via a single-player deviation
`Function.update traj[t] i p'` whose newly activated edges have total cost strictly less than
`G.playerCost traj[t] i`. -/
theorem priority_chain_first_activation
    {E_opt : Set (Sym2 V)} :
    ∀ {traj : List G.Profile} (hne : traj ≠ []),
      G.IsPriorityChain E_opt traj →
      ∀ {e : Sym2 V},
        e ∉ E_opt →
        G.edgeLoad (traj.head hne) e = 0 →
        0 < G.edgeLoad (traj.getLast hne) e →
        ∃ (t : ℕ) (ht : t + 1 < traj.length),
          let σ_t := traj[t]'(Nat.lt_of_succ_lt ht)
          let σ_next := traj[t + 1]'ht
          G.edgeLoad σ_t e = 0 ∧
          G.edgeLoad σ_next e = 1 ∧
          G.IsEoptLocalMin E_opt σ_t ∧
          ∃ (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)),
            σ_next = Function.update σ_t i p' ∧
            e ∈ G.pathEdgeFinset p' ∧
            (∑ e' ∈ (G.pathEdgeFinset p').filter (fun e' ↦ G.edgeLoad σ_t e' = 0), G.cost e') <
              G.playerCost σ_t i
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [_], _, _, _, _, hzero, hpos => by
      simp at hzero hpos
      omega
  | σ :: τ :: tail, _, hchain, e, he_not_opt, hzero_σ, hpos_last => by
      have hstep0 : G.PriorityStep E_opt σ τ := hchain 0 (by simp)
      have hrest_chain : G.IsPriorityChain E_opt (τ :: tail) := by
        intro t ht
        have ht' : (t + 1) + 1 < (σ :: τ :: tail).length := by
          simp only [List.length_cons] at ht ⊢
          omega
        exact hchain (t + 1) ht'
      by_cases hpos_τ : 0 < G.edgeLoad τ e
      · change G.edgeLoad σ e = 0 at hzero_σ
        obtain ⟨h1, hlocal, hwit⟩ :=
          G.priorityStep_zero_to_pos hstep0 he_not_opt hzero_σ hpos_τ
        exact ⟨0, by simp, hzero_σ, h1, hlocal, hwit⟩
      · have hzero_τ : G.edgeLoad τ e = 0 := Nat.eq_zero_of_not_pos hpos_τ
        have hlast_eq :
            (σ :: τ :: tail).getLast (List.cons_ne_nil σ _) =
              (τ :: tail).getLast (List.cons_ne_nil τ tail) :=
          List.getLast_cons (List.cons_ne_nil τ tail)
        rw [hlast_eq] at hpos_last
        obtain ⟨t', ht', hz_t', h1_t', hmin_t', hwit_t'⟩ :=
          priority_chain_first_activation (List.cons_ne_nil τ tail) hrest_chain
            he_not_opt hzero_τ hpos_last
        have ht_succ : (t' + 1) + 1 < (σ :: τ :: tail).length := by
          simp only [List.length_cons] at ht' ⊢
          omega
        exact ⟨t' + 1, ht_succ, hz_t', h1_t', hmin_t', hwit_t'⟩

private lemma priority_chain_always_pos_or_last_activation
    {E_opt : Set (Sym2 V)} :
    ∀ {traj : List G.Profile} (hne : traj ≠ []),
      G.IsPriorityChain E_opt traj →
      ∀ {e : Sym2 V},
        e ∉ E_opt →
        0 < G.edgeLoad (traj.getLast hne) e →
        (∀ (s : ℕ) (hs : s < traj.length), 0 < G.edgeLoad (traj[s]'hs) e) ∨
        ∃ (t : ℕ) (ht : t + 1 < traj.length),
          let σ_t := traj[t]'(Nat.lt_of_succ_lt ht)
          let σ_next := traj[t + 1]'ht
          G.edgeLoad σ_t e = 0 ∧
          G.edgeLoad σ_next e = 1 ∧
          (∀ (s : ℕ), t + 1 ≤ s → ∀ (hs : s < traj.length), 0 < G.edgeLoad (traj[s]'hs) e) ∧
          G.IsEoptLocalMin E_opt σ_t ∧
          ∃ (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)),
            σ_next = Function.update σ_t i p' ∧
            e ∈ G.pathEdgeFinset p' ∧
            (∑ e' ∈ (G.pathEdgeFinset p').filter (fun e' ↦ G.edgeLoad σ_t e' = 0), G.cost e') <
              G.playerCost σ_t i
  | [], hne, _, _, _, _ => absurd rfl hne
  | [σ], _, _, _, _, hpos =>
      Or.inl fun s hs => by
        have hs0 : s = 0 := by simp at hs; omega
        subst hs0
        simpa using hpos
  | σ :: τ :: tail, _, hchain, e, he_not_opt, hpos_last => by
      have hstep0 : G.PriorityStep E_opt σ τ := hchain 0 (by simp)
      have hrest_chain : G.IsPriorityChain E_opt (τ :: tail) := by
        intro t ht
        have ht' : (t + 1) + 1 < (σ :: τ :: tail).length := by
          simp only [List.length_cons] at ht ⊢
          omega
        exact hchain (t + 1) ht'
      have hlast_eq :
          (σ :: τ :: tail).getLast (List.cons_ne_nil σ _) =
            (τ :: tail).getLast (List.cons_ne_nil τ tail) :=
        List.getLast_cons (List.cons_ne_nil τ tail)
      rw [hlast_eq] at hpos_last
      rcases priority_chain_always_pos_or_last_activation
          (List.cons_ne_nil τ tail) hrest_chain he_not_opt hpos_last with
        hall_tail | ⟨t', ht', hz_t', h1_t', hpers_t', hmin_t', hwit_t'⟩
      · by_cases hpos_σ : 0 < G.edgeLoad σ e
        · refine Or.inl fun s hs => ?_
          cases s with
          | zero => exact hpos_σ
          | succ s' =>
              have hs' : s' < (τ :: tail).length := by
                simp only [List.length_cons] at hs ⊢
                omega
              exact hall_tail s' hs'
        · have hzero_σ : G.edgeLoad σ e = 0 := Nat.eq_zero_of_not_pos hpos_σ
          have hpos_τ : 0 < G.edgeLoad τ e := hall_tail 0 (by simp)
          obtain ⟨h1, hlocal, hwit⟩ :=
            G.priorityStep_zero_to_pos hstep0 he_not_opt hzero_σ hpos_τ
          refine Or.inr ⟨0, by simp, hzero_σ, h1, ?_, hlocal, hwit⟩
          intro s hs_lo hs_hi
          cases s with
          | zero => omega
          | succ s' =>
              have hs' : s' < (τ :: tail).length := by
                simp only [List.length_cons] at hs_hi ⊢
                omega
              exact hall_tail s' hs'
      · have ht_succ : (t' + 1) + 1 < (σ :: τ :: tail).length := by
          simp only [List.length_cons] at ht' ⊢
          omega
        refine Or.inr ⟨t' + 1, ht_succ, hz_t', h1_t', ?_, hmin_t', hwit_t'⟩
        intro s hs_lo hs_hi
        cases s with
        | zero => omega
        | succ s' =>
            have hs'_lo : t' + 1 ≤ s' := by omega
            have hs'_hi : s' < (τ :: tail).length := by
              simp only [List.length_cons] at hs_hi ⊢
              omega
            exact hpers_t' s' hs'_lo hs'_hi

/-- **Homogenized Last-Activation & Uninterrupted Persistence Theorem**:
Every external edge `e ∉ E_opt` with load `0` at `traj.head` and positive load at `traj.getLast`
has a *final* Phase-B load-`0 → 1` activation step `t` at an `E_opt`-locally minimal profile
`traj[t]` (`Φ(traj[t]) ≤ Φ(traj.head)`) after which `0 < G.edgeLoad traj[s] e` holds uninterruptedly
for all `t + 1 ≤ s < traj.length`. Partitioning `supp(traj.getLast) \ E_opt` by each surviving
edge's final activation index `t` assigns every surviving external edge to a unique Phase-B step
with zero re-activation multiplicity. -/
theorem priority_chain_last_activation
    {E_opt : Set (Sym2 V)}
    {traj : List G.Profile} (hne : traj ≠ [])
    (hchain : G.IsPriorityChain E_opt traj)
    {e : Sym2 V}
    (he_not_opt : e ∉ E_opt)
    (hzero_head : G.edgeLoad (traj.head hne) e = 0)
    (hpos_last : 0 < G.edgeLoad (traj.getLast hne) e) :
    ∃ (t : ℕ) (ht : t + 1 < traj.length),
      let σ_t := traj[t]'(Nat.lt_of_succ_lt ht)
      let σ_next := traj[t + 1]'ht
      G.edgeLoad σ_t e = 0 ∧
      G.edgeLoad σ_next e = 1 ∧
      (∀ (s : ℕ), t + 1 ≤ s → ∀ (hs : s < traj.length), 0 < G.edgeLoad (traj[s]'hs) e) ∧
      G.rosenthalPotential σ_t ≤ G.rosenthalPotential (traj.head hne) ∧
      G.IsEoptLocalMin E_opt σ_t ∧
      ∃ (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)),
        σ_next = Function.update σ_t i p' ∧
        e ∈ G.pathEdgeFinset p' ∧
        (∑ e' ∈ (G.pathEdgeFinset p').filter (fun e' ↦ G.edgeLoad σ_t e' = 0), G.cost e') <
          G.playerCost σ_t i := by
  rcases G.priority_chain_always_pos_or_last_activation hne hchain he_not_opt hpos_last with
    hall | ⟨t, ht, hz, h1, hpers, hmin, hwit⟩
  · cases traj with
    | nil => exact absurd rfl hne
    | cons σ rest =>
        have h0 : 0 < G.edgeLoad σ e := hall 0 (by simp)
        simp at hzero_head
        omega
  · exact ⟨t, ht, hz, h1, hpers,
      G.isPriorityChain_potential_le_at hne hchain t (Nat.lt_of_succ_lt ht), hmin, hwit⟩

/-- At any `E_opt`-locally minimal profile `σ`, no player `i` can pay more than the `walkEdgeCost`
of any `(G.src i → G.dst i)` walk confined to `supp(σ) ∪ E_opt` (in particular, player `i`'s
reference path in an optimal Steiner forest `F★`). -/
theorem isEoptLocalMin_playerCost_le_walkEdgeCost
    {E_opt : Set (Sym2 V)} {σ : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ)
    (i : Player) (W : G.graph.Walk (G.src i) (G.dst i))
    (hW : ∀ e ∈ W.edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt) :
    G.playerCost σ i ≤ G.walkEdgeCost W := by
  classical
  let σ' := Function.update σ i W.toPath
  have hconf : G.EoptConfined E_opt σ σ' := by
    intro p e hep
    by_cases hpi : p = i
    · subst hpi
      have hσ'p : σ' p = W.toPath := Function.update_self p W.toPath σ
      rw [hσ'p] at hep
      exact hW e (Walk.edges_toPath_subset_edges W ((G.mem_pathEdgeFinset _ e).mp hep))
    · have hσ'p : σ' p = σ p := Function.update_of_ne hpi W.toPath σ
      rw [hσ'p] at hep
      exact Or.inl ⟨p, hep⟩
  have hle_pot : G.rosenthalPotential σ ≤ G.rosenthalPotential σ' := hmin σ' hconf
  have hdiff := G.rosenthalPotential_update_sub σ i W.toPath
  have hcost_le : G.playerCost σ i ≤ G.playerCost σ' i := by
    change G.rosenthalPotential σ' - G.rosenthalPotential σ =
      G.playerCost σ' i - G.playerCost σ i at hdiff
    linarith
  have hσ'i : σ' i = W.toPath := Function.update_self i W.toPath σ
  have hsub : G.pathEdgeFinset W.toPath ⊆ W.edges.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (Walk.edges_toPath_subset_edges W ((G.mem_pathEdgeFinset _ e).mp he))
  have hσ'_le_walk : G.playerCost σ' i ≤ G.walkEdgeCost W := by
    unfold ShapleyNetworkGame.playerCost ShapleyNetworkGame.walkEdgeCost
    calc (∑ e ∈ G.pathEdgeFinset (σ' i), G.cost e / (G.edgeLoad σ' e : ℝ))
        ≤ ∑ e ∈ G.pathEdgeFinset (σ' i), G.cost e := by
          apply sum_le_sum
          intro e he
          have h1 : (1 : ℝ) ≤ (G.edgeLoad σ' e : ℝ) :=
            Nat.one_le_cast.mpr (G.edgeLoad_pos_of_mem he)
          simpa using div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1
      _ = ∑ e ∈ G.pathEdgeFinset W.toPath, G.cost e := by rw [hσ'i]
      _ ≤ ∑ e ∈ W.edges.toFinset, G.cost e :=
          sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ G.cost_nonneg e)
  exact hcost_le.trans hσ'_le_walk

/-! ## 4. Potential Sandwich and Homogenization-Ball Pre-Activation Exclusion -/

lemma playerCost_nonneg (σ : G.Profile) (p : Player) : 0 ≤ G.playerCost σ p := by
  unfold ShapleyNetworkGame.playerCost
  exact sum_nonneg fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)

/-- `G.socialCost σ ≤ G.rosenthalPotential σ` for every profile `σ`. -/
theorem socialCost_le_rosenthalPotential (σ : G.Profile) :
    G.socialCost σ ≤ G.rosenthalPotential σ := by
  classical
  unfold ShapleyNetworkGame.socialCost ShapleyNetworkGame.rosenthalPotential
  rw [sum_filter]
  apply sum_le_sum
  intro e _
  by_cases hpos : 0 < G.edgeLoad σ e
  · simp only [hpos, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ harmonicSum (G.edgeLoad σ e) := by
      have hm := harmonicSum_mono (Nat.succ_le_of_lt hpos)
      have hH1 : harmonicSum 1 = 1 := by simp [harmonicSum]
      linarith
    calc G.cost e
        = G.cost e * 1 := (mul_one _).symm
      _ ≤ G.cost e * harmonicSum (G.edgeLoad σ e) :=
          mul_le_mul_of_nonneg_left h1 (G.cost_nonneg e)
  · simp only [hpos, ↓reduceIte]
    exact mul_nonneg (G.cost_nonneg e) (harmonicSum_nonneg _)

/-- `G.rosenthalPotential σ ≤ H_{|Player|} · G.socialCost σ` for every profile `σ`. -/
theorem rosenthalPotential_le_harmonicSum_mul_socialCost (σ : G.Profile) :
    G.rosenthalPotential σ ≤
      harmonicSum (Fintype.card Player) * G.socialCost σ := by
  classical
  unfold ShapleyNetworkGame.rosenthalPotential ShapleyNetworkGame.socialCost
  rw [mul_sum, sum_filter]
  apply sum_le_sum
  intro e _
  by_cases hpos : 0 < G.edgeLoad σ e
  · simp only [hpos, ↓reduceIte]
    have hload_le : G.edgeLoad σ e ≤ Fintype.card Player := by
      unfold ShapleyNetworkGame.edgeLoad
      exact (card_le_card (subset_univ _)).trans_eq card_univ
    have hH : harmonicSum (G.edgeLoad σ e) ≤ harmonicSum (Fintype.card Player) :=
      harmonicSum_mono hload_le
    calc G.cost e * harmonicSum (G.edgeLoad σ e)
        ≤ G.cost e * harmonicSum (Fintype.card Player) :=
          mul_le_mul_of_nonneg_left hH (G.cost_nonneg e)
      _ = harmonicSum (Fintype.card Player) * G.cost e := mul_comm _ _
  · simp only [hpos, ↓reduceIte]
    have hzero : G.edgeLoad σ e = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero, harmonicSum]

/-- **Homogenization-Ball Pre-Activation Payment & Social-Cost Bound**:
At any `E_opt`-locally minimal profile `σ_t`, if player `a 0` makes a unilateral potential-decreasing
deviation `Function.update σ_t (a 0) p'` whose newly activated (`load = 0`) edges have total cost at
least `c_new`, and `a 0, a 1, …, a (K - 1)` (`0 < K`) are `K` distinct players within
`E_opt`-homogenization radius `θ · c_new` from `a 0`, then every player `a j` (`j < K`) pays
strictly more than `(1 - θ) · c_new` at `σ_t` and
`(K : ℝ) · ((1 - θ) · c_new) < G.socialCost σ_t`. -/
theorem priority_activation_homogenization_ball_bound
    {E_opt : Set (Sym2 V)} {σ_t : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ_t)
    (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (p' : G.graph.Path (G.src (a 0)) (G.dst (a 0)))
    (hlt : G.rosenthalPotential (Function.update σ_t (a 0) p') < G.rosenthalPotential σ_t)
    {c_new θ : ℝ}
    (hc_new : c_new ≤ ∑ e' ∈ (G.pathEdgeFinset p').filter (fun e' ↦ G.edgeLoad σ_t e' = 0), G.cost e')
    {K : ℕ} (hK : 0 < K)
    (hinj : ∀ ⦃i j : ℕ⦄, i < K → j < K → a i = a j → i = j)
    (hconn : ∀ h : ℕ, h + 1 < K →
      (∀ e ∈ (Qsrc h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ_t q)) ∨ e ∈ E_opt) ∧
      (∀ e ∈ (Qdst h).edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ_t q)) ∨ e ∈ E_opt))
    (hball : ∀ j < K,
      (∑ h ∈ range j,
        (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
          (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h))) ≤ θ * c_new) :
    (∀ j < K, (1 - θ) * c_new < G.playerCost σ_t (a j)) ∧
      (K : ℝ) * ((1 - θ) * c_new) < G.socialCost σ_t := by
  classical
  have hbar := hc_new.trans_lt (G.singleMove_activation_barrier σ_t (a 0) p' hlt)
  have hper_player : ∀ j < K, (1 - θ) * c_new < G.playerCost σ_t (a j) := by
    intro j hj
    have hhom := G.isEoptLocalMin_homogenization_bound hmin a Qsrc Qdst j
      (fun x y hx hy ↦ hinj (Nat.lt_of_le_of_lt hx hj) (Nat.lt_of_le_of_lt hy hj))
      (fun h hh ↦ hconn h (by omega))
    have hrad := hball j hj
    linarith
  refine ⟨hper_player, ?_⟩
  have hinj_on : Set.InjOn a ↑(range K) :=
    fun _ hi _ hj ↦ hinj (mem_range.mp hi) (mem_range.mp hj)
  have hne_range : (range K).Nonempty := nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hK)
  have hsum_lt :
      (∑ _j ∈ range K, (1 - θ) * c_new) < ∑ j ∈ range K, G.playerCost σ_t (a j) :=
    sum_lt_sum_of_nonempty hne_range fun j hj ↦ hper_player j (mem_range.mp hj)
  rw [sum_const, card_range, nsmul_eq_mul] at hsum_lt
  have himg_le :
      (∑ j ∈ range K, G.playerCost σ_t (a j)) ≤ G.socialCost σ_t := by
    rw [← sum_image hinj_on, ← G.sum_playerCost_eq_socialCost σ_t]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun p _ _ ↦ G.playerCost_nonneg σ_t p)
  exact hsum_lt.trans_le himg_le

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
