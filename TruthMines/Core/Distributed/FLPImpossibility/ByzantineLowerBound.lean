/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Distributed.FLPImpossibility

/-!
# Synchronous Unauthenticated Byzantine Agreement Lower Bound (`n ≥ 3f + 1`)

This module formalizes fixed-round (`R`-round) deterministic synchronous unauthenticated message-passing
protocols under a Byzantine adversary and proves the tight resilience lower bound of Pease,
Shostak, and Lamport (JACM 1980) via the covering-graph argument of Fischer, Lynch, and Merritt
(Distributed Computing 1986):

* **`SyncProtocol n R S M`**: `n`-process, `R`-round deterministic synchronous message-passing
  protocol with local states `S`, messages `M`, initialization `init`, per-round send function
  `send`, state transition `update`, and final binary decision `decide`.
* **`ByzantineAdversary n M`, `execState`, `execOutput`, `SolvesByzantineAgreement`**:
  equivocating Byzantine executions with at most `f` faulty processes, Agreement, and Validity.
* **3-Process / 1-Byzantine Impossibility (`not_solvesByzantineAgreement_three_one`)**:
  proved via the 6-process covering hexagon (Fischer–Lynch–Merritt 1986, §3), where each adjacent
  pair on the 6-cycle simulates a 3-process execution with 1 Byzantine fault.
* **2-Process Byzantine Impossibility (`not_solvesByzantineAgreement_two`)**:
  direct indistinguishability argument for `n = 2, f ≥ 1`.
* **General Resilience Lower Bound (`byzantine_agreement_lower_bound`)**: for all `2 ≤ n` and
  `1 ≤ f`, any protocol solving `f`-Byzantine Agreement on `n` processes requires `3 * f + 1 ≤ n`
  (proved for `3 ≤ n ≤ 3 * f` by simulating `n` processes on `3` virtual processes partitioned
  modulo `3`, each block of size at most `f`).

## References

* M. Pease, R. Shostak, L. Lamport, *Reaching Agreement in the Presence of Faults*, Journal of
  the ACM 27(2), 1980, pp. 228–234, Theorem 1.
* M. J. Fischer, N. A. Lynch, M. Merritt, *Easy Impossibility Proofs for Distributed Consensus
  Problems*, Distributed Computing 1(1), 1986, pp. 26–39, Theorem 1.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Theorem 6.27.
-/

/-- A deterministic `R`-round synchronous unauthenticated message-passing binary consensus
protocol on `n` processes (`Fin n`). -/
structure SyncProtocol (n R : ℕ) (S M : Type*) where
  /-- Initial local state of process `p` given its binary input bit. -/
  init : Fin n → Bool → S
  /-- Message sent by process `p` to process `q` in round `r` from local state `s`. -/
  send : ℕ → Fin n → Fin n → S → M
  /-- State update of process `p` at the end of round `r`, given its current state and the vector
      of messages received from all senders `q : Fin n`. -/
  update : ℕ → Fin n → S → (Fin n → M) → S
  /-- Binary decision output of process `p` after `R` rounds. -/
  decide : Fin n → S → Bool

/-- A Byzantine adversary corrupting a subset `faulty : Finset (Fin n)` of processes and sending
arbitrary (possibly equivocating) messages `byzMsg r q p` from `q ∈ faulty` to `p` in round `r`. -/
structure ByzantineAdversary (n : ℕ) (M : Type*) where
  faulty : Finset (Fin n)
  byzMsg : ℕ → Fin n → Fin n → M

section Execution

variable {n R : ℕ} {S M : Type*}

/-- Global state vector after `r` synchronous rounds of `proto` on inputs `input` under Byzantine
adversary `adv`. Honest processes (`q ∉ adv.faulty`) send according to `proto.send`; faulty
processes (`q ∈ adv.faulty`) send `adv.byzMsg r q p`. -/
def execState (proto : SyncProtocol n R S M) (input : Fin n → Bool)
    (adv : ByzantineAdversary n M) : ℕ → Fin n → S
  | 0, p => proto.init p (input p)
  | r + 1, p =>
      proto.update r p (execState proto input adv r p) (fun q =>
        if q ∈ adv.faulty then adv.byzMsg r q p
        else proto.send r q p (execState proto input adv r q))

/-- Final binary decision of process `p` after `R` synchronous rounds. -/
def execOutput (proto : SyncProtocol n R S M) (input : Fin n → Bool)
    (adv : ByzantineAdversary n M) (p : Fin n) : Bool :=
  proto.decide p (execState proto input adv R p)

/-- Honest states do not depend on the inputs assigned to faulty processes. -/
theorem execState_honest_eq_of_input_eq (proto : SyncProtocol n R S M)
    {input₁ input₂ : Fin n → Bool} (adv : ByzantineAdversary n M)
    (hinput : ∀ p : Fin n, p ∉ adv.faulty → input₁ p = input₂ p) :
    ∀ (r : ℕ) (p : Fin n), p ∉ adv.faulty →
      execState proto input₁ adv r p = execState proto input₂ adv r p := by
  intro r
  induction r with
  | zero =>
    intro p hp
    simp [execState, hinput p hp]
  | succ r ih =>
    intro p hp
    simp only [execState]
    rw [ih p hp]
    congr 1
    funext q
    by_cases hq : q ∈ adv.faulty
    · simp [hq]
    · simp [hq, ih q hq]

/-- **Synchronous `f`-Byzantine Agreement**:
1. **Agreement**: in every execution with at most `f` faulty processes, all honest processes
   output the same bit.
2. **Validity**: in every execution with at most `f` faulty processes where all honest processes
   start with the same input `v`, every honest process outputs `v`. -/
structure SolvesByzantineAgreement (proto : SyncProtocol n R S M) (f : ℕ) : Prop where
  agreement : ∀ (input : Fin n → Bool) (adv : ByzantineAdversary n M),
    adv.faulty.card ≤ f →
    ∀ p q : Fin n, p ∉ adv.faulty → q ∉ adv.faulty →
      execOutput proto input adv p = execOutput proto input adv q
  validity : ∀ (input : Fin n → Bool) (adv : ByzantineAdversary n M) (v : Bool),
    adv.faulty.card ≤ f →
    (∀ p : Fin n, p ∉ adv.faulty → input p = v) →
    ∀ p : Fin n, p ∉ adv.faulty → execOutput proto input adv p = v

end Execution

/-! ### 6-Process Covering Hexagon Proof for `n = 3, f = 1` (Fischer–Lynch–Merritt 1986) -/

section Hexagon

private def proj3 (i : Fin 6) : Fin 3 :=
  ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

private def next6 (i : Fin 6) : Fin 6 :=
  ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

private def prev6 (i : Fin 6) : Fin 6 :=
  ⟨(i.val + 5) % 6, Nat.mod_lt _ (by decide)⟩

private def lift6 (i : Fin 6) (q : Fin 3) : Fin 6 :=
  if q = proj3 i then i
  else if q = proj3 (next6 i) then next6 i
  else prev6 i

private theorem proj3_prev_ne_self (i : Fin 6) : proj3 (prev6 i) ≠ proj3 i := by
  revert i; decide

private theorem proj3_prev_ne_next (i : Fin 6) : proj3 (prev6 i) ≠ proj3 (next6 i) := by
  revert i; decide

private theorem proj3_self_ne_next (i : Fin 6) : proj3 i ≠ proj3 (next6 i) := by
  revert i; decide

private theorem lift6_self (i : Fin 6) : lift6 i (proj3 i) = i := by
  revert i; decide

private theorem lift6_next (i : Fin 6) : lift6 i (proj3 (next6 i)) = next6 i := by
  revert i; decide

private theorem lift6_prev (i : Fin 6) : lift6 i (proj3 (prev6 i)) = prev6 i := by
  revert i; decide

private theorem lift6_next_of_self (i : Fin 6) : lift6 (next6 i) (proj3 i) = i := by
  revert i; decide

private theorem lift6_next_of_next (i : Fin 6) : lift6 (next6 i) (proj3 (next6 i)) = next6 i := by
  revert i; decide

private theorem lift6_next_of_prev (i : Fin 6) :
    lift6 (next6 i) (proj3 (prev6 i)) = next6 (next6 i) := by
  revert i; decide

private theorem fin3_cases_edge (i : Fin 6) (q : Fin 3) :
    q = proj3 i ∨ q = proj3 (next6 i) ∨ q = proj3 (prev6 i) := by
  revert i q; decide

/-- Binary inputs on the 6-cycle: `(0, 0, 0, 1, 1, 1)`. -/
private def hexInput (i : Fin 6) : Bool :=
  decide (3 ≤ i.val)

/-- Deterministic synchronous execution on the 6-process covering hexagon, where node `i` runs the
local algorithm of `proj3 i` and receives from its two ring neighbors and itself via `lift6`. -/
private def hexState {R : ℕ} {S M : Type*} (proto : SyncProtocol 3 R S M) : ℕ → Fin 6 → S
  | 0, i => proto.init (proj3 i) (hexInput i)
  | r + 1, i =>
      proto.update r (proj3 i) (hexState proto r i)
        (fun q => proto.send r q (proj3 i) (hexState proto r (lift6 i q)))

private def hexOutput {R : ℕ} {S M : Type*} (proto : SyncProtocol 3 R S M) (i : Fin 6) : Bool :=
  proto.decide (proj3 i) (hexState proto R i)

/-- Every adjacent edge `(i, next6 i)` of the 6-cycle is indistinguishable at every round from a
3-process execution in which `proj3 i` and `proj3 (next6 i)` are honest and `proj3 (prev6 i)` is
Byzantine. -/
private theorem hex_edge_simulation {R : ℕ} {S M : Type*} (proto : SyncProtocol 3 R S M)
    (i : Fin 6) :
    ∃ (input₃ : Fin 3 → Bool) (adv₃ : ByzantineAdversary 3 M),
      adv₃.faulty = {proj3 (prev6 i)} ∧
      input₃ (proj3 i) = hexInput i ∧
      input₃ (proj3 (next6 i)) = hexInput (next6 i) ∧
      ∀ r : ℕ,
        execState proto input₃ adv₃ r (proj3 i) = hexState proto r i ∧
        execState proto input₃ adv₃ r (proj3 (next6 i)) = hexState proto r (next6 i) := by
  let p₁ := proj3 i
  let p₂ := proj3 (next6 i)
  let b := proj3 (prev6 i)
  let input₃ : Fin 3 → Bool := fun q => if q = p₁ then hexInput i else hexInput (next6 i)
  let adv₃ : ByzantineAdversary 3 M :=
    { faulty := {b}
      byzMsg := fun r _ p =>
        proto.send r b p (hexState proto r (if p = p₁ then prev6 i else next6 (next6 i))) }
  have hp₁p₂ : proj3 (next6 i) ≠ proj3 i := (proj3_self_ne_next i).symm
  have hbp₁ : proj3 i ≠ proj3 (prev6 i) := (proj3_prev_ne_self i).symm
  have hbp₂ : proj3 (next6 i) ≠ proj3 (prev6 i) := (proj3_prev_ne_next i).symm
  refine ⟨input₃, adv₃, rfl, by simp [input₃, p₁], by simp [input₃, p₁, hp₁p₂], ?_⟩
  intro r
  induction r with
  | zero =>
    simp [execState, hexState, input₃, p₁, hp₁p₂]
  | succ r ih =>
    rcases ih with ⟨ih₁, ih₂⟩
    constructor
    · simp only [execState, hexState, ih₁]
      congr 1
      funext q
      rcases fin3_cases_edge i q with rfl | rfl | rfl
      · simp [adv₃, b, hbp₁, lift6_self, ih₁]
      · simp [adv₃, b, hbp₂, lift6_next, ih₂]
      · simp [adv₃, b, p₁, lift6_prev]
    · simp only [execState, hexState, ih₂]
      congr 1
      funext q
      rcases fin3_cases_edge i q with rfl | rfl | rfl
      · simp [adv₃, b, hbp₁, lift6_next_of_self, ih₁]
      · simp [adv₃, b, hbp₂, lift6_next_of_next, ih₂]
      · simp [adv₃, b, p₁, hp₁p₂, lift6_next_of_prev]

/-- **3-Process / 1-Byzantine Impossibility** (Pease–Shostak–Lamport 1980;
Fischer–Lynch–Merritt 1986, Theorem 1): No deterministic unauthenticated synchronous protocol on
`3` processes solves `1`-Byzantine Agreement. -/
theorem not_solvesByzantineAgreement_three_one {R : ℕ} {S M : Type*}
    (proto : SyncProtocol 3 R S M) :
    ¬ SolvesByzantineAgreement proto 1 := by
  intro hsol
  -- Edge (0, 1): inputs (false, false) ⇒ node 1 outputs false by Validity.
  have h1 : hexOutput proto 1 = false := by
    obtain ⟨input₃, adv₃, hfault, hin₀, hin₁, hsim⟩ := hex_edge_simulation proto 0
    have hcard : adv₃.faulty.card ≤ 1 := by simp [hfault]
    have hval_in : ∀ p : Fin 3, p ∉ adv₃.faulty → input₃ p = false := by
      intro p hp
      rw [hfault, Finset.mem_singleton] at hp
      rcases fin3_cases_edge 0 p with rfl | rfl | rfl
      · simpa [hexInput] using hin₀
      · simpa [hexInput, next6] using hin₁
      · exact absurd rfl hp
    have hnot1 : proj3 (next6 0) ∉ adv₃.faulty := by
      rw [hfault, Finset.mem_singleton]
      exact (proj3_prev_ne_next 0).symm
    have hv := hsol.validity input₃ adv₃ false hcard hval_in (proj3 (next6 0)) hnot1
    have hnext0 : next6 0 = 1 := by decide
    have hsimR := (hsim R).2
    rw [hnext0] at hv hsimR
    simpa [execOutput, hexOutput, hsimR] using hv
  -- Edge (1, 2): Agreement gives hexOutput 1 = hexOutput 2.
  have h12 : hexOutput proto 1 = hexOutput proto 2 := by
    obtain ⟨input₃, adv₃, hfault, _, _, hsim⟩ := hex_edge_simulation proto 1
    have hcard : adv₃.faulty.card ≤ 1 := by simp [hfault]
    have hnot₁ : proj3 1 ∉ adv₃.faulty := by
      rw [hfault, Finset.mem_singleton]
      exact (proj3_prev_ne_self 1).symm
    have hnot₂ : proj3 (next6 1) ∉ adv₃.faulty := by
      rw [hfault, Finset.mem_singleton]
      exact (proj3_prev_ne_next 1).symm
    have ha := hsol.agreement input₃ adv₃ hcard (proj3 1) (proj3 (next6 1)) hnot₁ hnot₂
    have hnext1 : next6 1 = 2 := by decide
    have hsim1 := (hsim R).1
    have hsim2 := (hsim R).2
    rw [hnext1] at ha hsim2
    simpa [execOutput, hexOutput, hsim1, hsim2] using ha
  -- Edge (2, 3): Agreement gives hexOutput 2 = hexOutput 3.
  have h23 : hexOutput proto 2 = hexOutput proto 3 := by
    obtain ⟨input₃, adv₃, hfault, _, _, hsim⟩ := hex_edge_simulation proto 2
    have hcard : adv₃.faulty.card ≤ 1 := by simp [hfault]
    have hnot₁ : proj3 2 ∉ adv₃.faulty := by
      rw [hfault, Finset.mem_singleton]
      exact (proj3_prev_ne_self 2).symm
    have hnot₂ : proj3 (next6 2) ∉ adv₃.faulty := by
      rw [hfault, Finset.mem_singleton]
      exact (proj3_prev_ne_next 2).symm
    have ha := hsol.agreement input₃ adv₃ hcard (proj3 2) (proj3 (next6 2)) hnot₁ hnot₂
    have hnext2 : next6 2 = 3 := by decide
    have hsim1 := (hsim R).1
    have hsim2 := (hsim R).2
    rw [hnext2] at ha hsim2
    simpa [execOutput, hexOutput, hsim1, hsim2] using ha
  -- Edge (3, 4): inputs (true, true) ⇒ node 3 outputs true by Validity.
  have h3 : hexOutput proto 3 = true := by
    obtain ⟨input₃, adv₃, hfault, hin₀, hin₁, hsim⟩ := hex_edge_simulation proto 3
    have hcard : adv₃.faulty.card ≤ 1 := by simp [hfault]
    have hval_in : ∀ p : Fin 3, p ∉ adv₃.faulty → input₃ p = true := by
      intro p hp
      rw [hfault, Finset.mem_singleton] at hp
      rcases fin3_cases_edge 3 p with rfl | rfl | rfl
      · simpa [hexInput] using hin₀
      · simpa [hexInput, next6] using hin₁
      · exact absurd rfl hp
    have hnot0 : proj3 3 ∉ adv₃.faulty := by
      rw [hfault, Finset.mem_singleton]
      exact (proj3_prev_ne_self 3).symm
    have hv := hsol.validity input₃ adv₃ true hcard hval_in (proj3 3) hnot0
    simpa [execOutput, hexOutput, (hsim R).1] using hv
  have hcontra : (false : Bool) = true := h1.symm.trans (h12.trans (h23.trans h3))
  cases hcontra

end Hexagon

/-! ### 2-Process Impossibility and General `n ≥ 3f + 1` Lower Bound -/

/-- **2-Process Byzantine Impossibility**: No fixed-round (`R`-round) deterministic synchronous
protocol on `2` processes solves `f`-Byzantine Agreement for any `1 ≤ f`. -/
theorem not_solvesByzantineAgreement_two {R f : ℕ} {S M : Type*}
    (hf : 1 ≤ f) (proto : SyncProtocol 2 R S M) :
    ¬ SolvesByzantineAgreement proto f := by
  intro hsol
  let input₀₁ : Fin 2 → Bool := fun p => decide (p.val = 1)
  let advNone : ByzantineAdversary 2 M :=
    { faulty := ∅
      byzMsg := fun r q p => proto.send r q p (proto.init q false) }
  let sHon := execState proto input₀₁ advNone
  let adv₁ : ByzantineAdversary 2 M :=
    { faulty := {1}
      byzMsg := fun r q p => proto.send r q p (sHon r q) }
  let adv₀ : ByzantineAdversary 2 M :=
    { faulty := {0}
      byzMsg := fun r q p => proto.send r q p (sHon r q) }
  have hsim₀ : ∀ r : ℕ, execState proto (fun _ => false) adv₁ r 0 = sHon r 0 := by
    intro r
    induction r with
    | zero => simp [sHon, execState, input₀₁]
    | succ r ih =>
      simp only [sHon, execState, ih]
      congr 1
      funext q
      by_cases hq : q = 0
      · subst hq; simp [adv₁, advNone, sHon, ih]
      · have hq1 : q = 1 := Fin.ext (by omega)
        subst hq1; simp [adv₁, advNone, sHon]
  have hsim₁ : ∀ r : ℕ, execState proto (fun _ => true) adv₀ r 1 = sHon r 1 := by
    intro r
    induction r with
    | zero => simp [sHon, execState, input₀₁]
    | succ r ih =>
      simp only [sHon, execState, ih]
      congr 1
      funext q
      by_cases hq : q = 0
      · subst hq; simp [adv₀, advNone, sHon]
      · have hq1 : q = 1 := Fin.ext (by omega)
        subst hq1; simp [adv₀, advNone, sHon, ih]
  have hout₀ : execOutput proto input₀₁ advNone 0 = false := by
    have hv := hsol.validity (fun _ => false) adv₁ false (by simp [adv₁, hf])
      (fun _ _ => rfl) 0 (by simp [adv₁])
    simpa [execOutput, sHon, hsim₀ R] using hv
  have hout₁ : execOutput proto input₀₁ advNone 1 = true := by
    have hv := hsol.validity (fun _ => true) adv₀ true (by simp [adv₀, hf])
      (fun _ _ => rfl) 1 (by simp [adv₀])
    simpa [execOutput, sHon, hsim₁ R] using hv
  have hagree := hsol.agreement input₀₁ advNone (by simp [advNone]) 0 1
    (by simp [advNone]) (by simp [advNone])
  rw [hout₀, hout₁] at hagree
  cases hagree

private def block3 {n : ℕ} (p : Fin n) : Fin 3 :=
  ⟨p.val % 3, Nat.mod_lt _ (by decide)⟩

private theorem card_block3_le {n f : ℕ} (hn : n ≤ 3 * f) (k : Fin 3) :
    (Finset.univ.filter (fun p : Fin n => block3 p = k)).card ≤ f := by
  let S := Finset.univ.filter (fun p : Fin n => block3 p = k)
  let g : Fin n → Fin f := fun p => ⟨p.val / 3, by omega⟩
  have hinj : Set.InjOn g S := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h₁ : p₁.val % 3 = k.val := congrArg Fin.val (Finset.mem_filter.1 hp₁).2
    have h₂ : p₂.val % 3 = k.val := congrArg Fin.val (Finset.mem_filter.1 hp₂).2
    have hd : p₁.val / 3 = p₂.val / 3 := congrArg Fin.val hEq
    exact Fin.ext (by omega)
  calc
    S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin f)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = f := by simp

/-- **General Byzantine Agreement Resilience Lower Bound** (Pease–Shostak–Lamport, JACM 1980,
Theorem 1; Lynch, *Distributed Algorithms*, Theorem 6.27):
For any `n ≥ 2` processes and `f ≥ 1` Byzantine faults, any fixed-round (`R`-round)
deterministic synchronous unauthenticated protocol solving `f`-Byzantine Agreement requires
`n ≥ 3f + 1`. -/
theorem byzantine_agreement_lower_bound {n R f : ℕ} {S M : Type*}
    (hn : 2 ≤ n) (hf : 1 ≤ f) (proto : SyncProtocol n R S M)
    (hsol : SolvesByzantineAgreement proto f) :
    3 * f + 1 ≤ n := by
  by_contra hlt
  have hle : n ≤ 3 * f := by omega
  by_cases hn2 : n = 2
  · subst hn2
    exact not_solvesByzantineAgreement_two hf proto hsol
  · have hn3 : 3 ≤ n := by omega
    let rep : Fin 3 → Fin n := fun k => ⟨k.val, by omega⟩
    have hblock_rep : ∀ k : Fin 3, block3 (rep k) = k := by
      intro k
      ext
      simp [block3, rep, Nat.mod_eq_of_lt k.isLt]
    -- Simulate the `n`-process protocol on `3` virtual processes partitioned modulo `3`.
    let simProto : SyncProtocol 3 R (Fin n → S) (Fin n → Fin n → M) :=
      { init := fun _ v => fun p => proto.init p v
        send := fun r _ _ s => fun p q => proto.send r p q (s p)
        update := fun r _ s recv => fun p =>
          proto.update r p (s p) (fun q => recv (block3 q) q p)
        decide := fun k s => proto.decide (rep k) (s (rep k)) }
    have hsim_sol : SolvesByzantineAgreement simProto 1 := by
      have hsim_exec : ∀ (input₃ : Fin 3 → Bool) (adv₃ : ByzantineAdversary 3 (Fin n → Fin n → M)),
          adv₃.faulty.card ≤ 1 →
          ∃ (input_n : Fin n → Bool) (adv_n : ByzantineAdversary n M),
            adv_n.faulty.card ≤ f ∧
            (∀ p : Fin n, input_n p = input₃ (block3 p)) ∧
            (∀ p : Fin n, p ∈ adv_n.faulty ↔ block3 p ∈ adv₃.faulty) ∧
            ∀ (r : ℕ) (k : Fin 3), k ∉ adv₃.faulty →
              ∀ p : Fin n, block3 p = k →
                execState simProto input₃ adv₃ r k p = execState proto input_n adv_n r p := by
        intro input₃ adv₃ hcard₃
        let input_n : Fin n → Bool := fun p => input₃ (block3 p)
        let adv_n : ByzantineAdversary n M :=
          { faulty := Finset.univ.filter (fun p : Fin n => block3 p ∈ adv₃.faulty)
            byzMsg := fun r q p => adv₃.byzMsg r (block3 q) (block3 p) q p }
        have hcard_n : adv_n.faulty.card ≤ f := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard₃ with h0 | h1
          · have hempty : adv₃.faulty = ∅ := Finset.card_eq_zero.1 h0
            simp [adv_n, hempty]
          · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1
            have hfilt : adv_n.faulty = Finset.univ.filter (fun p : Fin n => block3 p = k) := by
              ext p
              simp [adv_n, hk]
            rw [hfilt]
            exact card_block3_le hle k
        refine ⟨input_n, adv_n, hcard_n, fun _ => rfl, fun p => by simp [adv_n], ?_⟩
        intro r
        induction r with
        | zero =>
          intro k _ p hpk
          simp [simProto, execState, input_n, hpk]
        | succ r ih =>
          intro k hk p hpk
          rw [execState, execState]
          dsimp only [simProto]
          rw [ih k hk p hpk]
          congr 1
          funext q
          by_cases hq : block3 q ∈ adv₃.faulty
          · have hqn : q ∈ adv_n.faulty := by simp [adv_n, hq]
            simp [hq, hqn, adv_n, hpk]
          · have hqn : q ∉ adv_n.faulty := by simp [adv_n, hq]
            simp only [hq, hqn, ↓reduceIte]
            rw [ih (block3 q) hq q rfl]
      constructor
      · intro input₃ adv₃ hcard₃ k₁ k₂ hk₁ hk₂
        obtain ⟨input_n, adv_n, hcard_n, _, hmem, hsim⟩ := hsim_exec input₃ adv₃ hcard₃
        have hr₁ : rep k₁ ∉ adv_n.faulty := by rw [hmem, hblock_rep]; exact hk₁
        have hr₂ : rep k₂ ∉ adv_n.faulty := by rw [hmem, hblock_rep]; exact hk₂
        have ha := hsol.agreement input_n adv_n hcard_n (rep k₁) (rep k₂) hr₁ hr₂
        simpa [execOutput, simProto, hsim R k₁ hk₁ (rep k₁) (hblock_rep k₁),
          hsim R k₂ hk₂ (rep k₂) (hblock_rep k₂)] using ha
      · intro input₃ adv₃ v hcard₃ hval_in k hk
        obtain ⟨input_n, adv_n, hcard_n, hin, hmem, hsim⟩ := hsim_exec input₃ adv₃ hcard₃
        have hr : rep k ∉ adv_n.faulty := by rw [hmem, hblock_rep]; exact hk
        have hval_n : ∀ p : Fin n, p ∉ adv_n.faulty → input_n p = v := by
          intro p hp
          rw [hin p]
          exact hval_in (block3 p) (fun h => hp ((hmem p).2 h))
        have hv := hsol.validity input_n adv_n v hcard_n hval_n (rep k) hr
        simpa [execOutput, simProto, hsim R k hk (rep k) (hblock_rep k)] using hv
    exact not_solvesByzantineAgreement_three_one simProto hsim_sol

end TruthMines.Core.Distributed.FLPImpossibility
