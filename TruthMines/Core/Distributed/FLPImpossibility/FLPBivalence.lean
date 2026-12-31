/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Distributed.FLPImpossibility.AsyncSystem

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Distributed.FLPImpossibility

/-!
# FLP Impossibility Theorem (Fischer–Lynch–Paterson, JACM 1985)

This module proves the Fischer–Lynch–Paterson impossibility theorem for deterministic asynchronous
message-passing binary consensus in the presence of a single crash fault:

* **Valence Theory (`CanDecide`, `Univalent`, `Bivalent`)**: reachable decision values, univalence
  preservation under reachability, and dichotomy for terminating protocols.
* **FLP Lemma 2 (`exists_bivalent_initConfig`)**: every 1-crash-resilient binary consensus protocol
  admits a bivalent initial configuration (via a Hamming-distance adjacent-input chain and a
  single-crash `p`-free fair execution).
* **FLP Lemma 3 (`exists_bivalent_delayed_event`)**: from any reachable bivalent configuration `C`
  and any applicable event `e`, there exists an `e`-free schedule `σ` such that applying `e` after
  `σ` yields a bivalent configuration (via the two-case commutativity / `p`-free deciding-run
  argument).
* **FLP Impossibility Theorem (`flp_impossibility`, `flp_impossibility_of_validity`,
  `flp_impossibility_of_init_undecided`)**: for any finite process set `P` with
  `2 ≤ Fintype.card P`, no deterministic asynchronous message-passing protocol solves
  1-crash-resilient binary consensus—constructed via a 0-crash fair `StagedSchedule` that drains
  every buffered message copy and steps every process in every stage while remaining forever
  bivalent.

## References

* M. J. Fischer, N. A. Lynch, M. S. Paterson, *Impossibility of Distributed Consensus with One
  Faulty Process*, Journal of the ACM 32(2), 1985, pp. 374–382, Lemmas 2–3 & Theorem 1.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Theorem 12.1.
-/

section Valence

variable {P S M : Type*} [DecidableEq P] [DecidableEq M]

/-- Configuration `c` can reach a configuration in which some process has decided `v`. -/
def CanDecide (proto : AsyncProtocol P S M) (c : Config P S M) (v : Bool) : Prop :=
  ∃ c' : Config P S M, ReachableFrom proto c c' ∧ HasDecision proto c' v

/-- Configuration `c` is `v`-valent: it can reach a decision `v` and cannot reach `!v`. -/
def Univalent (proto : AsyncProtocol P S M) (c : Config P S M) (v : Bool) : Prop :=
  CanDecide proto c v ∧ ¬ CanDecide proto c (!v)

/-- Configuration `c` is bivalent: it can reach both `false` and `true` decisions. -/
def Bivalent (proto : AsyncProtocol P S M) (c : Config P S M) : Prop :=
  CanDecide proto c false ∧ CanDecide proto c true

theorem canDecide_of_hasDecision (proto : AsyncProtocol P S M)
    {c : Config P S M} {v : Bool} (hdec : HasDecision proto c v) :
    CanDecide proto c v :=
  ⟨c, reachableFrom_refl proto c, hdec⟩

theorem CanDecide.of_reachableFrom {proto : AsyncProtocol P S M}
    {c c' : Config P S M} {v : Bool}
    (hreach : ReachableFrom proto c c') (hdec : CanDecide proto c' v) :
    CanDecide proto c v := by
  rcases hdec with ⟨c'', hc'', hd⟩
  exact ⟨c'', reachableFrom_trans proto hreach hc'', hd⟩

theorem univalent_unique {proto : AsyncProtocol P S M} {c : Config P S M} {v₁ v₂ : Bool}
    (h₁ : Univalent proto c v₁) (h₂ : Univalent proto c v₂) : v₁ = v₂ := by
  cases v₁ <;> cases v₂
  · rfl
  · exact absurd h₂.1 h₁.2
  · exact absurd h₂.1 h₁.2
  · rfl

theorem not_bivalent_of_univalent {proto : AsyncProtocol P S M} {c : Config P S M} {v : Bool}
    (hu : Univalent proto c v) : ¬ Bivalent proto c := by
  intro hb
  cases v
  · exact hu.2 hb.2
  · exact hu.2 hb.1

theorem univalent_of_not_bivalent {proto : AsyncProtocol P S M} {c : Config P S M}
    (hex : ∃ v : Bool, CanDecide proto c v) (hnb : ¬ Bivalent proto c) :
    ∃ v : Bool, Univalent proto c v := by
  rcases hex with ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  intro hnv
  apply hnb
  cases v
  · exact ⟨hv, hnv⟩
  · exact ⟨hnv, hv⟩

theorem univalent_of_hasDecision {proto : AsyncProtocol P S M}
    (hagree : ∀ c : Config P S M, Reachable proto c →
      ∀ (p₁ p₂ : P) (v₁ v₂ : Bool),
        proto.dec (c.state p₁) = some v₁ → proto.dec (c.state p₂) = some v₂ → v₁ = v₂)
    {c : Config P S M} {v : Bool}
    (hc : Reachable proto c) (hdec : HasDecision proto c v) :
    Univalent proto c v := by
  refine ⟨canDecide_of_hasDecision proto hdec, ?_⟩
  intro ⟨c', hreach, ⟨p₂, hp₂⟩⟩
  obtain ⟨p₁, hp₁⟩ := hasDecision_of_reachableFrom proto hdec hreach
  have heq := hagree c' (hc.trans hreach) p₁ p₂ v (!v) hp₁ hp₂
  cases v <;> simp at heq

theorem not_bivalent_of_hasDecision {proto : AsyncProtocol P S M}
    (hagree : ∀ c : Config P S M, Reachable proto c →
      ∀ (p₁ p₂ : P) (v₁ v₂ : Bool),
        proto.dec (c.state p₁) = some v₁ → proto.dec (c.state p₂) = some v₂ → v₁ = v₂)
    {c : Config P S M} {v : Bool}
    (hc : Reachable proto c) (hdec : HasDecision proto c v) :
    ¬ Bivalent proto c :=
  not_bivalent_of_univalent (univalent_of_hasDecision hagree hc hdec)

theorem univalent_of_reachableFrom {proto : AsyncProtocol P S M}
    {c c' : Config P S M} {v : Bool}
    (hu : Univalent proto c v) (hreach : ReachableFrom proto c c')
    (hex : ∃ w : Bool, CanDecide proto c' w) :
    Univalent proto c' v := by
  rcases hex with ⟨w, hw⟩
  have hnot : ¬ CanDecide proto c' (!v) := fun h => hu.2 (h.of_reachableFrom hreach)
  have hwv : w = v := by
    by_contra hne
    have hnotv : w = !v := by cases v <;> cases w <;> simp_all
    exact hnot (hnotv ▸ hw)
  exact ⟨hwv ▸ hw, hnot⟩

/-! ### Weak Partial-Correctness Specification (FLP 1985 Literal Form) -/

/-- Weak 1-crash consensus specification matching FLP (JACM 1985, §2): every initial local state
is undecided (`proto.dec (proto.init p b) = none`), Agreement and Nontriviality hold, and in every
1-crash-admissible run *some* process eventually decides. -/
structure IsWeakOneCrashConsensus (proto : AsyncProtocol P S M) : Prop where
  init_undecided : ∀ (p : P) (b : Bool), proto.dec (proto.init p b) = none
  agreement : ∀ c : Config P S M, Reachable proto c →
    ∀ (p₁ p₂ : P) (v₁ v₂ : Bool),
      proto.dec (c.state p₁) = some v₁ → proto.dec (c.state p₂) = some v₂ → v₁ = v₂
  nontrivial : ∀ v : Bool, ∃ c : Config P S M, Reachable proto c ∧ HasDecision proto c v
  termination : ∀ (input : P → Bool) (run : InfiniteRun proto (initConfig proto input)),
    IsAdmissible proto run →
    ∃ (t : ℕ) (q : P) (v : Bool), proto.dec ((run.configAt t).state q) = some v

/-! ### Shared Core Assumptions for Lemmas 2, 3, and Theorem 1 -/

private structure FLPCore (proto : AsyncProtocol P S M) : Prop where
  agreement : ∀ c : Config P S M, Reachable proto c →
    ∀ (p₁ p₂ : P) (v₁ v₂ : Bool),
      proto.dec (c.state p₁) = some v₁ → proto.dec (c.state p₂) = some v₂ → v₁ = v₂
  nontrivial : ∀ v : Bool, ∃ c : Config P S M, Reachable proto c ∧ HasDecision proto c v
  termination : ∀ (input : P → Bool) (run : InfiniteRun proto (initConfig proto input)),
    IsAdmissible proto run →
    ∃ (t : ℕ) (q : P) (v : Bool), proto.dec ((run.configAt t).state q) = some v
  pFree_init_nonfaulty : ∀ (input : P → Bool) (p : P),
    ∃ (σ : Schedule P M) (q : P) (v : Bool),
      ApplicableSchedule proto (initConfig proto input) σ ∧
      (∀ e ∈ σ, e.1 ≠ p) ∧ q ≠ p ∧
      proto.dec ((applySchedule proto (initConfig proto input) σ).state q) = some v

private theorem flpCore_of_oneCrash [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (h : IsOneCrashConsensus proto) : FLPCore proto where
  agreement := h.agreement
  nontrivial := h.nontrivial
  termination := fun input run hadm => by
    obtain ⟨t, q, v, _, hdec⟩ := h.termination input run hadm
    exact ⟨t, q, v, hdec⟩
  pFree_init_nonfaulty := fun input p => by
    obtain ⟨run, hadm, hpfree⟩ := exists_pFree_admissibleRun hcard proto (initConfig proto input) p
    obtain ⟨t, q, v, hq_nf, hdec⟩ := h.termination input run hadm
    have hqp : q ≠ p := fun hEq => by
      subst hEq
      obtain ⟨t', _, ht'⟩ := hq_nf 0
      exact hpfree t' ht'
    refine ⟨eventSlice run.events 0 t, q, v, ?_, ?_, hqp, ?_⟩
    · simpa [InfiniteRun.configAt, runConfig] using run.applicableSchedule_slice 0 t
    · intro e he
      rcases List.mem_map.1 he with ⟨i, _, rfl⟩
      exact hpfree (0 + i)
    · have hcfg : applySchedule proto (initConfig proto input) (eventSlice run.events 0 t) =
          run.configAt t := by
        simpa [InfiniteRun.configAt, runConfig] using
          (runConfig_add proto (initConfig proto input) run.events 0 t).symm
      rw [hcfg]
      exact hdec

private theorem flpCore_of_weakOneCrash [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (h : IsWeakOneCrashConsensus proto) : FLPCore proto where
  agreement := h.agreement
  nontrivial := h.nontrivial
  termination := h.termination
  pFree_init_nonfaulty := fun input p => by
    obtain ⟨run, hadm, hpfree⟩ := exists_pFree_admissibleRun hcard proto (initConfig proto input) p
    obtain ⟨t, q, v, hdec⟩ := h.termination input run hadm
    have hσ_app : ApplicableSchedule proto (initConfig proto input) (eventSlice run.events 0 t) := by
      simpa [InfiniteRun.configAt, runConfig] using run.applicableSchedule_slice 0 t
    have hσ_pfree : ∀ e ∈ eventSlice run.events 0 t, e.1 ≠ p := by
      intro e he
      rcases List.mem_map.1 he with ⟨i, _, rfl⟩
      exact hpfree (0 + i)
    have hcfg : applySchedule proto (initConfig proto input) (eventSlice run.events 0 t) =
        run.configAt t := by
      simpa [InfiniteRun.configAt, runConfig] using
        (runConfig_add proto (initConfig proto input) run.events 0 t).symm
    have hdec' : proto.dec ((applySchedule proto (initConfig proto input)
        (eventSlice run.events 0 t)).state q) = some v := hcfg ▸ hdec
    have hqp : q ≠ p := by
      intro hEq
      subst hEq
      rw [applySchedule_state_of_not_proc proto (initConfig proto input) _ hσ_pfree] at hdec'
      simp [initConfig, h.init_undecided] at hdec'
    exact ⟨eventSlice run.events 0 t, q, v, hσ_app, hσ_pfree, hqp, hdec'⟩

/-- From any reachable configuration `c` and any process `p`, there exists a `p`-free applicable
finite schedule reaching a decided configuration. -/
private theorem exists_pFree_deciding_schedule [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (hcore : FLPCore proto)
    {c : Config P S M} (hc : Reachable proto c) (p : P) :
    ∃ (τ : Schedule P M) (v : Bool),
      ApplicableSchedule proto c τ ∧ (∀ e ∈ τ, e.1 ≠ p) ∧
      HasDecision proto (applySchedule proto c τ) v := by
  rcases hc with ⟨input, σ, hσ, rfl⟩
  obtain ⟨run, hadm, hpfree⟩ := exists_pFree_admissibleRun hcard proto
    (applySchedule proto (initConfig proto input) σ) p
  let run' := prependSchedule proto σ hσ run
  have hadm' : IsAdmissible proto run' :=
    isAdmissible_prependSchedule proto σ hσ run hadm
  obtain ⟨t, q, v, hdec⟩ := hcore.termination input run' hadm'
  by_cases ht : t ≤ σ.length
  · have hreach : ReachableFrom proto (run'.configAt t) (applySchedule proto (initConfig proto input) σ) := by
      refine ⟨eventSlice run'.events t (σ.length - t), run'.applicableSchedule_slice t (σ.length - t), ?_⟩
      rw [InfiniteRun.configAt, ← runConfig_add, show t + (σ.length - t) = σ.length + 0 by omega]
      simpa [InfiniteRun.configAt, runConfig] using prependSchedule_configAt_add proto σ hσ run 0
    exact ⟨[], v, trivial, by simp, hasDecision_of_reachableFrom proto ⟨q, hdec⟩ hreach⟩
  · have hge : σ.length ≤ t := by omega
    let k := t - σ.length
    have htk : t = σ.length + k := by omega
    have hcfg : run'.configAt t = run.configAt k := by
      rw [htk]
      exact prependSchedule_configAt_add proto σ hσ run k
    rw [hcfg] at hdec
    refine ⟨eventSlice run.events 0 k, v, ?_, ?_, ?_⟩
    · simpa [InfiniteRun.configAt, runConfig] using run.applicableSchedule_slice 0 k
    · intro e he
      rcases List.mem_map.1 he with ⟨i, _, rfl⟩
      exact hpfree (0 + i)
    · have hrc : applySchedule proto (applySchedule proto (initConfig proto input) σ)
          (eventSlice run.events 0 k) = run.configAt k := by
        simpa [InfiniteRun.configAt, runConfig] using
          (runConfig_add proto (applySchedule proto (initConfig proto input) σ) run.events 0 k).symm
      exact ⟨q, hrc ▸ hdec⟩

private theorem canDecide_exists_of_reachable [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (hcore : FLPCore proto)
    {c : Config P S M} (hc : Reachable proto c) :
    ∃ v : Bool, CanDecide proto c v := by
  have hne : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p₀⟩ := hne
  obtain ⟨τ, v, hτ, _, hdec⟩ := exists_pFree_deciding_schedule hcard hcore hc p₀
  exact ⟨v, applySchedule proto c τ, ⟨τ, hτ, rfl⟩, hdec⟩

/-! ### FLP Lemma 2: Existence of a Bivalent Initial Configuration -/

private theorem exists_adjacent_inputs [Fintype P]
    {f : (P → Bool) → Bool} {x₀ x₁ : P → Bool}
    (h₀ : f x₀ = false) (h₁ : f x₁ = true) :
    ∃ (y₀ y₁ : P → Bool) (p : P),
      (∀ q : P, q ≠ p → y₀ q = y₁ q) ∧ f y₀ = false ∧ f y₁ = true := by
  suffices h : ∀ d : ℕ, ∀ x₀ x₁ : P → Bool,
      (Finset.univ.filter (fun q : P => x₀ q ≠ x₁ q)).card ≤ d →
      f x₀ = false → f x₁ = true →
      ∃ (y₀ y₁ : P → Bool) (p : P),
        (∀ q : P, q ≠ p → y₀ q = y₁ q) ∧ f y₀ = false ∧ f y₁ = true by
    exact h (Finset.univ.filter (fun q : P => x₀ q ≠ x₁ q)).card x₀ x₁ le_rfl h₀ h₁
  intro d
  induction d with
  | zero =>
    intro x₀ x₁ hle h₀ h₁
    have hempty : Finset.univ.filter (fun q : P => x₀ q ≠ x₁ q) = ∅ :=
      Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hle)
    have heq : x₀ = x₁ := by
      funext q
      by_contra hne
      have hmem : q ∈ Finset.univ.filter (fun q : P => x₀ q ≠ x₁ q) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ q, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty q hmem
    rw [heq] at h₀
    rw [h₀] at h₁
    cases h₁
  | succ d ih =>
    intro x₀ x₁ hle h₀ h₁
    by_cases hzero : (Finset.univ.filter (fun q : P => x₀ q ≠ x₁ q)).card = 0
    · exact ih x₀ x₁ (by omega) h₀ h₁
    · have hnonempty : (Finset.univ.filter (fun q : P => x₀ q ≠ x₁ q)).Nonempty :=
        Finset.card_pos.1 (Nat.pos_of_ne_zero hzero)
      rcases hnonempty with ⟨p, hp⟩
      have hpne : x₀ p ≠ x₁ p := (Finset.mem_filter.1 hp).2
      let x' : P → Bool := Function.update x₀ p (x₁ p)
      cases hfx' : f x' with
      | true =>
        refine ⟨x₀, x', p, ?_, h₀, hfx'⟩
        intro q hqp
        simp [x', Function.update_of_ne hqp]
      | false =>
        have hsub : Finset.univ.filter (fun q : P => x' q ≠ x₁ q) ⊆
            (Finset.univ.filter (fun q : P => x₀ q ≠ x₁ q)).erase p := by
          intro q hq
          have hqne : x' q ≠ x₁ q := (Finset.mem_filter.1 hq).2
          have hqp : q ≠ p := by
            intro hEq
            subst hEq
            simp [x'] at hqne
          refine Finset.mem_erase.2 ⟨hqp, Finset.mem_filter.2 ⟨Finset.mem_univ q, ?_⟩⟩
          simpa [x', Function.update_of_ne hqp] using hqne
        have hcard' : (Finset.univ.filter (fun q : P => x' q ≠ x₁ q)).card ≤ d := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hp] at h1
          omega
        exact ih x' x₁ hcard' hfx' h₁

private theorem exists_bivalent_initConfig_core [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (hcore : FLPCore proto) :
    ∃ input : P → Bool, Bivalent proto (initConfig proto input) := by
  by_contra hno
  push Not at hno
  have huni : ∀ input : P → Bool, ∃ v : Bool, Univalent proto (initConfig proto input) v :=
    fun input => univalent_of_not_bivalent
      (canDecide_exists_of_reachable hcard hcore (reachable_initConfig proto input)) (hno input)
  classical
  let val : (P → Bool) → Bool := fun input => Classical.choose (huni input)
  have hval : ∀ input : P → Bool, Univalent proto (initConfig proto input) (val input) :=
    fun input => Classical.choose_spec (huni input)
  obtain ⟨c₀, ⟨x₀, hx₀⟩, hdec₀⟩ := hcore.nontrivial false
  have hval₀ : val x₀ = false := by
    have hcd : CanDecide proto (initConfig proto x₀) false := ⟨c₀, hx₀, hdec₀⟩
    have hu := hval x₀
    cases hv : val x₀
    · rfl
    · rw [hv] at hu
      exact absurd hcd hu.2
  obtain ⟨c₁, ⟨x₁, hx₁⟩, hdec₁⟩ := hcore.nontrivial true
  have hval₁ : val x₁ = true := by
    have hcd : CanDecide proto (initConfig proto x₁) true := ⟨c₁, hx₁, hdec₁⟩
    have hu := hval x₁
    cases hv : val x₁
    · rw [hv] at hu
      exact absurd hcd hu.2
    · rfl
  obtain ⟨y₀, y₁, p, hagree_y, hy₀, hy₁⟩ := exists_adjacent_inputs hval₀ hval₁
  have hu₀ : Univalent proto (initConfig proto y₀) false := hy₀ ▸ hval y₀
  have hu₁ : Univalent proto (initConfig proto y₁) true := hy₁ ▸ hval y₁
  obtain ⟨σ, q, v, hσ_app, hσ_pfree, hqp, hdec⟩ := hcore.pFree_init_nonfaulty y₀ p
  have hst_init : ∀ r : P, r ≠ p → (initConfig proto y₀).state r = (initConfig proto y₁).state r := by
    intro r hr
    simp [initConfig, hagree_y r hr]
  obtain ⟨hσ_app₁, _, hst_end⟩ :=
    agree_off_proc_schedule proto (c₁ := initConfig proto y₀) (c₂ := initConfig proto y₁) rfl hst_init hσ_app hσ_pfree
  have hcd₀ : CanDecide proto (initConfig proto y₀) v :=
    ⟨applySchedule proto (initConfig proto y₀) σ, ⟨σ, hσ_app, rfl⟩, ⟨q, hdec⟩⟩
  have hcd₁ : CanDecide proto (initConfig proto y₁) v :=
    ⟨applySchedule proto (initConfig proto y₁) σ, ⟨σ, hσ_app₁, rfl⟩,
      ⟨q, by rw [← hst_end q hqp]; exact hdec⟩⟩
  cases v
  · exact hu₁.2 hcd₁
  · exact hu₀.2 hcd₀

/-- **FLP Lemma 2 (Fischer–Lynch–Paterson, JACM 1985, Lemma 2)**: Every 1-crash-resilient binary
consensus protocol has a bivalent initial configuration. -/
theorem exists_bivalent_initConfig [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (h : IsOneCrashConsensus proto) :
    ∃ input : P → Bool, Bivalent proto (initConfig proto input) :=
  exists_bivalent_initConfig_core hcard (flpCore_of_oneCrash hcard h)

/-! ### FLP Lemma 3: Delayed-Event Bivalent Extension -/

private theorem split_at_first_mem {α : Type*} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    ∃ l₁ l₂ : List α, l = l₁ ++ a :: l₂ ∧ a ∉ l₁ := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨[], xs, rfl, by simp⟩
    · have hxs : a ∈ xs := by
        rcases List.mem_cons.1 h with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      obtain ⟨l₁, l₂, hEq, hnot⟩ := ih hxs
      refine ⟨x :: l₁, l₂, by simp [hEq], ?_⟩
      intro hmem
      rcases List.mem_cons.1 hmem with hEq' | hmem'
      · exact hxa hEq'.symm
      · exact hnot hmem'

private theorem find_adjacent_valence_flip {proto : AsyncProtocol P S M}
    {C : Config P S M} {e : Event P M} {σ : Schedule P M} {v₀ : Bool}
    (he : Applicable C e) (hσ : ApplicableSchedule proto C σ) (hnot : e ∉ σ)
    (hall_uni : ∀ σ₁ : Schedule P M, ApplicableSchedule proto C σ₁ → e ∉ σ₁ →
      ∃ v : Bool, Univalent proto (applyEvent proto (applySchedule proto C σ₁) e) v)
    (hstart : Univalent proto (applyEvent proto C e) v₀)
    (hend : Univalent proto (applyEvent proto (applySchedule proto C σ) e) (!v₀)) :
    ∃ (C₀ : Config P S M) (e' : Event P M),
      ReachableFrom proto C C₀ ∧ Applicable C₀ e ∧ Applicable C₀ e' ∧ e' ≠ e ∧
      Univalent proto (applyEvent proto C₀ e) v₀ ∧
      Univalent proto (applyEvent proto (applyEvent proto C₀ e') e) (!v₀) := by
  induction σ generalizing C with
  | nil =>
    have hEq := univalent_unique hstart hend
    cases v₀ <;> simp at hEq
  | cons e' σ ih =>
    rcases hσ with ⟨he', hσ'⟩
    have hne : e' ≠ e := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : e ∉ σ := fun h => hnot (List.mem_cons_of_mem _ h)
    let C₁ := applyEvent proto C e'
    have he₁ : Applicable C₁ e := applicable_applyEvent_of_ne proto he hne
    obtain ⟨v₁, hv₁⟩ := hall_uni [e'] ⟨he', trivial⟩ (by simp [hne.symm])
    by_cases hv : v₁ = v₀
    · subst hv
      have hall_uni' : ∀ σ₁ : Schedule P M, ApplicableSchedule proto C₁ σ₁ → e ∉ σ₁ →
          ∃ v : Bool, Univalent proto (applyEvent proto (applySchedule proto C₁ σ₁) e) v := by
        intro σ₁ hσ₁ hnot₁
        have hnot_cons : e ∉ e' :: σ₁ := by
          intro hmem
          rcases List.mem_cons.1 hmem with hEq | hmem'
          · exact hne hEq.symm
          · exact hnot₁ hmem'
        exact hall_uni (e' :: σ₁) ⟨he', hσ₁⟩ hnot_cons
      obtain ⟨C₀, e'', hreach, hC₀e, hC₀e'', hne'', hu₀, hu₁⟩ :=
        ih he₁ hσ' hnot' hall_uni' hv₁ hend
      exact ⟨C₀, e'', reachableFrom_trans proto (reachableFrom_applyEvent proto he') hreach,
        hC₀e, hC₀e'', hne'', hu₀, hu₁⟩
    · have hv_flip : v₁ = !v₀ := by cases v₀ <;> cases v₁ <;> simp_all
      subst hv_flip
      exact ⟨C, e', reachableFrom_refl proto C, he, he', hne, hstart, hv₁⟩

private theorem exists_bivalent_delayed_event_core [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (hcore : FLPCore proto)
    {C : Config P S M} (hreachC : Reachable proto C) (hbivC : Bivalent proto C)
    {e : Event P M} (he : Applicable C e) :
    ∃ σ : Schedule P M,
      ApplicableSchedule proto C σ ∧ e ∉ σ ∧
      Bivalent proto (applyEvent proto (applySchedule proto C σ) e) := by
  by_contra hno
  push Not at hno
  -- Every configuration in 𝒟 = {applyEvent (applySchedule C σ) e | e ∉ σ} is univalent.
  have hall_uni : ∀ σ : Schedule P M, ApplicableSchedule proto C σ → e ∉ σ →
      ∃ v : Bool, Univalent proto (applyEvent proto (applySchedule proto C σ) e) v := by
    intro σ hσ hnot
    have he' : Applicable (applySchedule proto C σ) e :=
      applicable_applySchedule_of_not_mem proto he hnot
    have hreachD : Reachable proto (applyEvent proto (applySchedule proto C σ) e) :=
      hreachC.trans (reachableFrom_trans proto ⟨σ, hσ, rfl⟩ (reachableFrom_applyEvent proto he'))
    exact univalent_of_not_bivalent
      (canDecide_exists_of_reachable hcard hcore hreachD) (hno σ hσ hnot)
  -- Step 3a: For every target bit `v`, some `σ` with `e ∉ σ` yields a `v`-valent config in 𝒟.
  have hboth : ∀ v : Bool, ∃ σ : Schedule P M,
      ApplicableSchedule proto C σ ∧ e ∉ σ ∧
      Univalent proto (applyEvent proto (applySchedule proto C σ) e) v := by
    intro v
    have hcdC : CanDecide proto C v := by cases v; exact hbivC.1; exact hbivC.2
    rcases hcdC with ⟨C', ⟨σ, hσ, rfl⟩, hdec⟩
    by_cases hmem : e ∈ σ
    · obtain ⟨σ₁, σ₂, rfl, hnot₁⟩ := split_at_first_mem hmem
      have hsplit := (applicableSchedule_append proto C σ₁ (e :: σ₂)).1 hσ
      have hσ₁ : ApplicableSchedule proto C σ₁ := hsplit.1
      have hσ₂ : ApplicableSchedule proto (applyEvent proto (applySchedule proto C σ₁) e) σ₂ :=
        hsplit.2.2
      have hcdD : CanDecide proto (applyEvent proto (applySchedule proto C σ₁) e) v :=
        ⟨applySchedule proto (applyEvent proto (applySchedule proto C σ₁) e) σ₂,
          ⟨σ₂, hσ₂, rfl⟩, by simpa [applySchedule_append] using hdec⟩
      obtain ⟨w, hw⟩ := hall_uni σ₁ hσ₁ hnot₁
      have hwv : w = v := by
        by_contra hne
        have hv' : v = !w := by cases v <;> cases w <;> simp_all
        exact hw.2 (hv' ▸ hcdD)
      exact ⟨σ₁, hσ₁, hnot₁, hwv ▸ hw⟩
    · have hdec' : HasDecision proto (applyEvent proto (applySchedule proto C σ) e) v := by
        rcases hdec with ⟨q, hq⟩
        exact ⟨q, dec_applyEvent_of_eq proto _ e q v hq⟩
      have hcdD : CanDecide proto (applyEvent proto (applySchedule proto C σ) e) v :=
        canDecide_of_hasDecision proto hdec'
      obtain ⟨w, hw⟩ := hall_uni σ hσ hmem
      have hwv : w = v := by
        by_contra hne
        have hv' : v = !w := by cases v <;> cases w <;> simp_all
        exact hw.2 (hv' ▸ hcdD)
      exact ⟨σ, hσ, hmem, hwv ▸ hw⟩
  -- Step 3b: Find adjacent `(C₀, C₁ = applyEvent C₀ e')` flipping the valence after `e`.
  obtain ⟨v₀, hv₀⟩ := hall_uni [] trivial (by simp)
  obtain ⟨σ_flip, hσ_flip, hnot_flip, hv_flip⟩ := hboth (!v₀)
  obtain ⟨C₀, e', hreach₀, hC₀e, hC₀e', hne_e, hu₀, hu₁⟩ :=
    find_adjacent_valence_flip he hσ_flip hnot_flip hall_uni hv₀ hv_flip
  -- Step 3c: Case split on whether `e'` and `e` belong to different processes or the same process.
  by_cases hproc : e'.1 ≠ e.1
  · obtain ⟨hap₁, _, hcomm⟩ := commute_events proto hC₀e hC₀e' hproc.symm
    have hreachD : ReachableFrom proto (applyEvent proto C₀ e)
        (applyEvent proto (applyEvent proto C₀ e') e) := by
      rw [← hcomm]
      exact reachableFrom_applyEvent proto hap₁
    exact hu₀.2 (hu₁.1.of_reachableFrom hreachD)
  · push Not at hproc
    -- Same process `p = e.1 = e'.1`: run a `p`-free deciding schedule `τ` from `C₀`.
    obtain ⟨τ, v, hτ_app, hτ_pfree, hdecA⟩ :=
      exists_pFree_deciding_schedule hcard hcore (hreachC.trans hreach₀) e.1
    let A := applySchedule proto C₀ τ
    -- Commute `e` with `τ` from `C₀`:
    obtain ⟨hτ_D₀, _, hcomm₀⟩ := commute_event_schedule proto hC₀e hτ_app hτ_pfree
    have hdec_D₀ : HasDecision proto (applySchedule proto (applyEvent proto C₀ e) τ) v := by
      rw [hcomm₀]
      rcases hdecA with ⟨q, hq⟩
      exact ⟨q, dec_applyEvent_of_eq proto A e q v hq⟩
    have hcd_D₀ : CanDecide proto (applyEvent proto C₀ e) v :=
      ⟨applySchedule proto (applyEvent proto C₀ e) τ, ⟨τ, hτ_D₀, rfl⟩, hdec_D₀⟩
    -- Commute `e'` with `τ` from `C₀`, then commute `e` with `τ` from `applyEvent C₀ e'`:
    have hτ_pfree' : ∀ x ∈ τ, x.1 ≠ e'.1 := fun x hx => hproc.symm ▸ hτ_pfree x hx
    obtain ⟨hτ_C₁, _, hcomm₁⟩ := commute_event_schedule proto hC₀e' hτ_app hτ_pfree'
    have he_C₁ : Applicable (applyEvent proto C₀ e') e :=
      applicable_applyEvent_of_ne proto hC₀e hne_e
    obtain ⟨hτ_D₁, _, hcomm₂⟩ := commute_event_schedule proto he_C₁ hτ_C₁ hτ_pfree
    have hdec_D₁ : HasDecision proto (applySchedule proto (applyEvent proto (applyEvent proto C₀ e') e) τ) v := by
      rw [hcomm₂, hcomm₁]
      rcases hdecA with ⟨q, hq⟩
      exact ⟨q, dec_applyEvent_of_eq proto (applyEvent proto A e') e q v
        (dec_applyEvent_of_eq proto A e' q v hq)⟩
    have hcd_D₁ : CanDecide proto (applyEvent proto (applyEvent proto C₀ e') e) v :=
      ⟨applySchedule proto (applyEvent proto (applyEvent proto C₀ e') e) τ, ⟨τ, hτ_D₁, rfl⟩, hdec_D₁⟩
    cases v₀ <;> cases v
    · exact hu₁.2 hcd_D₁
    · exact hu₀.2 hcd_D₀
    · exact hu₀.2 hcd_D₀
    · exact hu₁.2 hcd_D₁

/-- **FLP Lemma 3 (Fischer–Lynch–Paterson, JACM 1985, Lemma 3)**: Given any reachable bivalent
configuration `C` and any applicable event `e`, there exists an `e`-free applicable schedule `σ`
from `C` such that applying `e` to `applySchedule proto C σ` yields a bivalent configuration. -/
theorem exists_bivalent_delayed_event [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (h : IsOneCrashConsensus proto)
    {C : Config P S M} (hreachC : Reachable proto C) (hbivC : Bivalent proto C)
    {e : Event P M} (he : Applicable C e) :
    ∃ σ : Schedule P M,
      ApplicableSchedule proto C σ ∧ e ∉ σ ∧
      Bivalent proto (applyEvent proto (applySchedule proto C σ) e) :=
  exists_bivalent_delayed_event_core hcard (flpCore_of_oneCrash hcard h) hreachC hbivC he

/-! ### Stage-Draining Bivalent Extension and Main FLP Impossibility Theorem -/

private theorem drain_list_bivalent [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (hcore : FLPCore proto)
    {C₀ : Config P S M} (hreach₀ : Reachable proto C₀) (L : List (P × M)) :
    ∀ (done : Multiset (P × M)) (τ : Schedule P M),
      ApplicableSchedule proto C₀ τ →
      Bivalent proto (applySchedule proto C₀ τ) →
      done + (L : Multiset (P × M)) ≤ C₀.buffer →
      (∀ (q : P) (m : M), done.count (q, m) ≤ τ.count (q, some m)) →
      ∃ σ : Schedule P M,
        ApplicableSchedule proto (applySchedule proto C₀ τ) σ ∧
        Bivalent proto (applySchedule proto C₀ (τ ++ σ)) ∧
        ∀ (q : P) (m : M),
          (done + (L : Multiset (P × M))).count (q, m) ≤ (τ ++ σ).count (q, some m) := by
  induction L with
  | nil =>
    intro done τ _ hbiv _ hdone
    exact ⟨[], trivial, by simpa using hbiv, by simpa using hdone⟩
  | cons x L ih =>
    intro done τ hτ hbiv hle hdone
    rcases x with ⟨p, m⟩
    let done' : Multiset (P × M) := done + {(p, m)}
    have hsplit_ms : done' + (L : Multiset (P × M)) = done + (((p, m) :: L : List (P × M)) : Multiset (P × M)) := by
      ext y
      simp only [done', Multiset.count_add, Multiset.coe_count, List.count_cons, Multiset.count_singleton]
      by_cases hy : y = (p, m)
      · subst hy; simp; omega
      · have hbeq : ((p, m) == y) = false := beq_false_of_ne (Ne.symm hy)
        simp [hy, hbeq]
    have hle' : done' + (L : Multiset (P × M)) ≤ C₀.buffer := hsplit_ms ▸ hle
    by_cases halready : done.count (p, m) + 1 ≤ τ.count (p, some m)
    · have hdone' : ∀ (q : P) (m' : M), done'.count (q, m') ≤ τ.count (q, some m') := by
        intro q m'
        simp only [done', Multiset.count_add, Multiset.count_singleton]
        by_cases hqm : q = p ∧ m' = m
        · rcases hqm with ⟨rfl, rfl⟩
          simpa using halready
        · simp [hqm]
          exact hdone q m'
      obtain ⟨σ, hσ, hbiv', hcnt⟩ := ih done' τ hτ hbiv hle' hdone'
      exact ⟨σ, hσ, hbiv', by simpa [hsplit_ms] using hcnt⟩
    · have hbound : done.count (p, m) + 1 ≤ C₀.buffer.count (p, m) := by
        have h1 := (Multiset.le_iff_count.1 hle') (p, m)
        simp only [done', Multiset.count_add, Multiset.count_singleton, ↓reduceIte] at h1
        omega
      have hcons := count_le_count_applySchedule_add_deliveries proto C₀ τ p m
      have hpos : 0 < (applySchedule proto C₀ τ).buffer.count (p, m) := by omega
      have happ : Applicable (applySchedule proto C₀ τ) (p, some m) :=
        Multiset.count_pos.1 hpos
      have hreach_cur : Reachable proto (applySchedule proto C₀ τ) :=
        hreach₀.trans ⟨τ, hτ, rfl⟩
      obtain ⟨σ₁, hσ₁_app, hσ₁_not, hbiv₁⟩ :=
        exists_bivalent_delayed_event_core hcard hcore hreach_cur hbiv happ
      let step₁ : Schedule P M := σ₁ ++ [(p, some m)]
      have hstep₁_app : ApplicableSchedule proto (applySchedule proto C₀ τ) step₁ := by
        rw [applicableSchedule_append]
        exact ⟨hσ₁_app, applicable_applySchedule_of_not_mem proto happ hσ₁_not, trivial⟩
      let τ' := τ ++ step₁
      have hτ'_app : ApplicableSchedule proto C₀ τ' :=
        (applicableSchedule_append proto C₀ τ step₁).2 ⟨hτ, hstep₁_app⟩
      have hbiv_τ' : Bivalent proto (applySchedule proto C₀ τ') := by
        simpa [τ', step₁, applySchedule_append] using hbiv₁
      have hdone' : ∀ (q : P) (m' : M), done'.count (q, m') ≤ τ'.count (q, some m') := by
        intro q m'
        have hprev := hdone q m'
        simp only [done', Multiset.count_add, Multiset.count_singleton, τ', step₁,
          List.count_append]
        by_cases hqm : q = p ∧ m' = m
        · rcases hqm with ⟨rfl, rfl⟩
          simp
          omega
        · simp [hqm]
          omega
      obtain ⟨σ₂, hσ₂_app, hbiv₂, hcnt₂⟩ := ih done' τ' hτ'_app hbiv_τ' hle' hdone'
      refine ⟨step₁ ++ σ₂, ?_, ?_, ?_⟩
      · rw [applicableSchedule_append]
        refine ⟨hstep₁_app, ?_⟩
        simpa [τ', applySchedule_append] using hσ₂_app
      · simpa [τ', List.append_assoc] using hbiv₂
      · intro q m'
        simpa [τ', List.append_assoc, hsplit_ms] using hcnt₂ q m'

private theorem touch_procs_bivalent [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (hcore : FLPCore proto) (ps : List P) :
    ∀ (C : Config P S M), Reachable proto C → Bivalent proto C →
      ∃ σ : Schedule P M,
        ApplicableSchedule proto C σ ∧
        Bivalent proto (applySchedule proto C σ) ∧
        ∀ p ∈ ps, ∃ e ∈ σ, e.1 = p := by
  induction ps with
  | nil =>
    intro C _ hbiv
    exact ⟨[], trivial, hbiv, by simp⟩
  | cons p ps ih =>
    intro C hreach hbiv
    obtain ⟨σ₁, hσ₁_app, _, hbiv₁⟩ :=
      exists_bivalent_delayed_event_core hcard hcore hreach hbiv (applicable_none C p)
    let step₁ : Schedule P M := σ₁ ++ [(p, none)]
    have hstep₁_app : ApplicableSchedule proto C step₁ := by
      rw [applicableSchedule_append]
      exact ⟨hσ₁_app, trivial, trivial⟩
    have hC₁_reach : Reachable proto (applySchedule proto C step₁) :=
      hreach.trans ⟨step₁, hstep₁_app, rfl⟩
    have hC₁_biv : Bivalent proto (applySchedule proto C step₁) := by
      simpa [step₁, applySchedule_append] using hbiv₁
    obtain ⟨σ₂, hσ₂_app, hbiv₂, hprocs⟩ := ih (applySchedule proto C step₁) hC₁_reach hC₁_biv
    refine ⟨step₁ ++ σ₂, (applicableSchedule_append proto C step₁ σ₂).2 ⟨hstep₁_app, hσ₂_app⟩,
      by simpa [applySchedule_append] using hbiv₂, ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hmem
    · exact ⟨(q, none), by simp [step₁], rfl⟩
    · obtain ⟨e, he_mem, he_proc⟩ := hprocs q hmem
      exact ⟨e, List.mem_append_right _ he_mem, he_proc⟩

private theorem exists_bivalent_fair_stage [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (hcore : FLPCore proto)
    {C : Config P S M} (hreach : Reachable proto C) (hbiv : Bivalent proto C) :
    ∃ σ : Schedule P M,
      0 < σ.length ∧
      ApplicableSchedule proto C σ ∧
      Bivalent proto (applySchedule proto C σ) ∧
      (∀ p : P, ∃ e ∈ σ, e.1 = p) ∧
      (∀ (p : P) (m : M), C.buffer.count (p, m) ≤ σ.count (p, some m)) := by
  have hle_buf : (0 : Multiset (P × M)) + (C.buffer.toList : Multiset (P × M)) ≤ C.buffer := by
    simp [Multiset.coe_toList]
  obtain ⟨σ₁, hσ₁_app, hbiv₁, hcnt₁⟩ :=
    drain_list_bivalent hcard hcore hreach C.buffer.toList 0 [] trivial hbiv hle_buf (by simp)
  have hC₁_reach : Reachable proto (applySchedule proto C σ₁) :=
    hreach.trans ⟨σ₁, hσ₁_app, rfl⟩
  have hC₁_biv : Bivalent proto (applySchedule proto C σ₁) := by simpa using hbiv₁
  obtain ⟨σ₂, hσ₂_app, hbiv₂, hprocs⟩ :=
    touch_procs_bivalent hcard hcore (Finset.univ : Finset P).toList
      (applySchedule proto C σ₁) hC₁_reach hC₁_biv
  refine ⟨σ₁ ++ σ₂, ?_, (applicableSchedule_append proto C σ₁ σ₂).2 ⟨hσ₁_app, hσ₂_app⟩,
    by simpa [applySchedule_append] using hbiv₂, ?_, ?_⟩
  · have hne : Nonempty P := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨p₀⟩ := hne
    obtain ⟨e, he_mem, _⟩ := hprocs p₀ (Finset.mem_toList.2 (Finset.mem_univ p₀))
    exact List.length_pos_of_mem (List.mem_append_right _ he_mem)
  · intro p
    obtain ⟨e, he_mem, he_proc⟩ := hprocs p (Finset.mem_toList.2 (Finset.mem_univ p))
    exact ⟨e, List.mem_append_right _ he_mem, he_proc⟩
  · intro p m
    have h1 := hcnt₁ p m
    simp only [Multiset.zero_add, Multiset.coe_toList, List.nil_append] at h1
    rw [List.count_append]
    omega

private theorem flp_impossibility_core [Fintype P] (hcard : 2 ≤ Fintype.card P)
    {proto : AsyncProtocol P S M} (hcore : FLPCore proto) : False := by
  obtain ⟨input₀, hbiv₀⟩ := exists_bivalent_initConfig_core hcard hcore
  have hreach₀ : Reachable proto (initConfig proto input₀) := reachable_initConfig proto input₀
  -- Define a sequence of reachable bivalent configurations and fair draining stages.
  let State := { c : Config P S M // Reachable proto c ∧ Bivalent proto c }
  let stepFn : State → State × Schedule P M := fun s =>
    let h := exists_bivalent_fair_stage hcard hcore s.2.1 s.2.2
    let σ := Classical.choose h
    let hspec := Classical.choose_spec h
    (⟨applySchedule proto s.1 σ, s.2.1.trans ⟨σ, hspec.2.1, rfl⟩, hspec.2.2.1⟩, σ)
  let states : ℕ → State :=
    Nat.rec ⟨initConfig proto input₀, hreach₀, hbiv₀⟩ (fun _ s => (stepFn s).1)
  let seg : ℕ → Schedule P M := fun k => (stepFn (states k)).2
  have hspec_k : ∀ k,
      0 < (seg k).length ∧
      ApplicableSchedule proto (states k).1 (seg k) ∧
      Bivalent proto (applySchedule proto (states k).1 (seg k)) ∧
      (∀ p : P, ∃ e ∈ seg k, e.1 = p) ∧
      (∀ (p : P) (m : M), (states k).1.buffer.count (p, m) ≤ (seg k).count (p, some m)) :=
    fun k => Classical.choose_spec (exists_bivalent_fair_stage hcard hcore (states k).2.1 (states k).2.2)
  let S : StagedSchedule proto (initConfig proto input₀) :=
    { cfg := fun k => (states k).1
      seg := seg
      cfg_zero := rfl
      seg_pos := fun k => (hspec_k k).1
      seg_app := fun k => (hspec_k k).2.1
      cfg_succ := fun _ => rfl }
  have hne : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f₀⟩ := hne
  have hadm : IsAdmissible proto S.toInfiniteRun :=
    S.isAdmissible f₀
      (fun k q _ => (hspec_k k).2.2.2.1 q)
      (fun k q m _ => (hspec_k k).2.2.2.2 q m)
  obtain ⟨t, q, v, hdec⟩ := hcore.termination input₀ S.toInfiniteRun hadm
  let k := (locate (fun k => (S.seg k).length) t).1
  have hreach_succ : ReachableFrom proto (S.toInfiniteRun.configAt t) (S.cfg (k + 1)) :=
    S.reachableFrom_configAt_to_cfg_succ t
  have hdec_succ : HasDecision proto (S.cfg (k + 1)) v :=
    hasDecision_of_reachableFrom proto ⟨q, hdec⟩ hreach_succ
  exact not_bivalent_of_hasDecision hcore.agreement (states (k + 1)).2.1 hdec_succ (states (k + 1)).2.2

/-- **Fischer–Lynch–Paterson Impossibility Theorem (JACM 1985, Theorem 1)**:
For any finite process set `P` with `2 ≤ Fintype.card P`, there is no deterministic asynchronous
message-passing protocol solving 1-crash-resilient binary consensus. -/
theorem flp_impossibility [Fintype P] (hcard : 2 ≤ Fintype.card P)
    (proto : AsyncProtocol P S M) :
    ¬ IsOneCrashConsensus proto :=
  fun h => flp_impossibility_core hcard (flpCore_of_oneCrash hcard h)

/-- **FLP Impossibility (Validity Form)**: No deterministic asynchronous message-passing protocol
over `2 ≤ Fintype.card P` processes satisfies Agreement, standard Validity, and 1-crash
termination (even requiring only some non-faulty process to decide). -/
theorem flp_impossibility_of_validity [Fintype P] (hcard : 2 ≤ Fintype.card P)
    (proto : AsyncProtocol P S M)
    (hagree : ∀ c : Config P S M, Reachable proto c →
      ∀ (p₁ p₂ : P) (v₁ v₂ : Bool),
        proto.dec (c.state p₁) = some v₁ → proto.dec (c.state p₂) = some v₂ → v₁ = v₂)
    (hval : SatisfiesValidity proto)
    (hterm : ∀ (input : P → Bool) (run : InfiniteRun proto (initConfig proto input)),
      IsAdmissible proto run →
      ∃ (t : ℕ) (q : P) (v : Bool),
        IsNonfaulty proto run q ∧ proto.dec ((run.configAt t).state q) = some v) :
    False :=
  flp_impossibility hcard proto
    { agreement := hagree
      nontrivial := nontrivial_of_validity hcard proto hval (fun input run hadm => by
        obtain ⟨t, q, v, _, hdec⟩ := hterm input run hadm
        exact ⟨t, q, v, hdec⟩)
      termination := hterm }

/-- **FLP Impossibility (Weak-Termination / Undecided-Init Form)**: Matching FLP (JACM 1985, §2)
literally, if all initial states are undecided, no protocol satisfies Agreement, Nontriviality, and
even weak 1-crash termination (some process—not specified as non-faulty—eventually decides). -/
theorem flp_impossibility_of_init_undecided [Fintype P] (hcard : 2 ≤ Fintype.card P)
    (proto : AsyncProtocol P S M) :
    ¬ IsWeakOneCrashConsensus proto :=
  fun h => flp_impossibility_core hcard (flpCore_of_weakOneCrash hcard h)

end Valence

end TruthMines.Core.Distributed.FLPImpossibility
