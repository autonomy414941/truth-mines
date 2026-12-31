/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import TruthMines.Core.Distributed.FLPImpossibility.ByzantineLowerBound

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Distributed.ByzantineAgreement

open TruthMines.Core.Distributed.FLPImpossibility

/-!
# Lamport–Shostak–Pease Oral Messages Algorithm (`OM(m)`) and Tight Threshold

This module formalizes the constructive synchronous unauthenticated Byzantine Generals /
Interactive Consistency algorithm `OM(m)` of Lamport, Shostak, and Pease (ACM TOPLAS 1982) and
Pease, Shostak, and Lamport (JACM 1980), packaged directly as an explicit `SyncProtocol` from
`TruthMines.Core.Distributed.FLPImpossibility.ByzantineLowerBound`:

* **Strict Majority Function (`strictMajority`)**: boolean majority over an arbitrary finite set
  `S : Finset α`, returning `b` whenever strictly more than half of `S` vote `b`.
* **Exponential Information Gathering / `OM(m)` Protocol (`omProtocol n m`)**: an `(m + 1)`-round
  deterministic synchronous unauthenticated protocol in which each process broadcasts its path-
  indexed table `List (Fin n) → Bool` and evaluates the recursive `OM(m)` decision tree `evalOM`
  for every commander `c : Fin n`, taking the majority over all `n` commanders for Byzantine
  Agreement.
* **LSP Lemma 1 / Interactive Consistency Validity (`evalOM_honest_commander`, `omProtocol_ic2`)**:
  if commander `c` is honest and `2 * t + m < n`, every honest process evaluates `c`'s tree to
  `input c`.
* **LSP Theorem 1 / Interactive Consistency Agreement (`evalOM_agreement`, `omProtocol_ic1`)**:
  for every commander `c` (honest or Byzantine), if `t ≤ m` and `2 * t + m < n` (in particular
  `n ≥ 3 * m + 1`), all honest processes evaluate `c`'s tree to the exact same bit.
* **Byzantine Agreement Upper Bound (`omProtocol_solvesByzantineAgreement`)**: for all `n f : ℕ`
  with `3 * f + 1 ≤ n`, `omProtocol n f` satisfies `SolvesByzantineAgreement (omProtocol n f) f`.
* **Exact Tight Resilience Threshold (`sync_byzantine_agreement_threshold_iff`)**: combining
  `omProtocol_solvesByzantineAgreement` with `ByzantineLowerBound.byzantine_agreement_lower_bound`,
  for all `2 ≤ n` and `f : ℕ`, synchronous unauthenticated `f`-Byzantine Agreement is solvable on
  `n` processes if and only if `3 * f + 1 ≤ n`.

## References

* L. Lamport, R. Shostak, M. Pease, *The Byzantine Generals Problem*, ACM Transactions on
  Programming Languages and Systems 4(3), 1982, pp. 382–401 (Section 3, Algorithm `OM(m)`,
  Lemma 1, Theorem 1).
* M. Pease, R. Shostak, L. Lamport, *Reaching Agreement in the Presence of Faults*, Journal of
  the ACM 27(2), 1980, pp. 228–234.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Section 6.3.2 (EIGByz).
-/

/-- Strict boolean majority over a finite set `S`: returns `true` iff strictly more than half of
the elements of `S` map to `true`. -/
def strictMajority {α : Type*} (S : Finset α) (val : α → Bool) : Bool :=
  decide (S.card < 2 * (S.filter (fun x => val x = true)).card)

/-- If two vote functions agree on `S`, they have the same strict majority on `S`. -/
theorem strictMajority_congr {α : Type*} {S : Finset α} {v₁ v₂ : α → Bool}
    (h : ∀ x ∈ S, v₁ x = v₂ x) :
    strictMajority S v₁ = strictMajority S v₂ := by
  unfold strictMajority
  congr 1
  have hfilt : S.filter (fun x => v₁ x = true) = S.filter (fun x => v₂ x = true) := by
    apply Finset.filter_congr
    intro x hx
    rw [h x hx]
  rw [hfilt]

/-- If a subset `A ⊆ S` with `S.card < 2 * A.card` votes unanimously for `b`, then
`strictMajority S val = b`. -/
theorem strictMajority_eq_of_strict_majority {α : Type*} [DecidableEq α]
    {S A : Finset α} {val : α → Bool} {b : Bool}
    (hsub : A ⊆ S) (hmaj : S.card < 2 * A.card) (hunif : ∀ x ∈ A, val x = b) :
    strictMajority S val = b := by
  unfold strictMajority
  cases b with
  | true =>
    have hAsub : A ⊆ S.filter (fun x => val x = true) := by
      intro x hx
      exact Finset.mem_filter.2 ⟨hsub hx, hunif x hx⟩
    have hle : A.card ≤ (S.filter (fun x => val x = true)).card := Finset.card_le_card hAsub
    exact decide_eq_true (by omega)
  | false =>
    have hFsub : S.filter (fun x => val x = true) ⊆ S \ A := by
      intro x hx
      rcases Finset.mem_filter.1 hx with ⟨hxS, hxt⟩
      refine Finset.mem_sdiff.2 ⟨hxS, fun hxA => ?_⟩
      have hxf := hunif x hxA
      rw [hxf] at hxt
      cases hxt
    have hle : (S.filter (fun x => val x = true)).card ≤ (S \ A).card := Finset.card_le_card hFsub
    have hdiff : (S \ A).card + A.card = S.card := by
      have hinter : S ∩ A = A := Finset.inter_eq_right.2 hsub
      have := Finset.card_sdiff_add_card_inter S A
      rw [hinter] at this
      exact this
    exact decide_eq_false (by omega)

/-- Active participant set for a recursive `OM` sub-call with already-traversed commanders `rest`. -/
def activeSet (n : ℕ) (rest : List (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x ∉ rest)

theorem activeSet_cons (n : ℕ) (c : Fin n) (rest : List (Fin n)) :
    activeSet n (c :: rest) = (activeSet n rest).erase c := by
  ext x
  simp [activeSet]

/-- Recursive evaluation of Lamport–Shostak–Pease `OM(k)` from a process's path-indexed value
table `T : List (Fin n) → Bool`. Here `p` is the evaluating process, `rest` is the list of
commanders already traversed in outer recursive calls (newest first), and `c` is the commander of
the current sub-call. -/
def evalOM {n : ℕ} (T : List (Fin n) → Bool) :
    ℕ → Fin n → List (Fin n) → Fin n → Bool
  | 0, _, rest, c => T (c :: rest)
  | k + 1, p, rest, c =>
      if p = c then
        T (c :: rest)
      else
        strictMajority ((activeSet n rest).erase c)
          (fun q => evalOM T k p (c :: rest) q)

/-- The `(m + 1)`-round Lamport–Shostak–Pease Oral Messages protocol `OM(m)` packaged as a
deterministic synchronous unauthenticated protocol `SyncProtocol n (m + 1)`.

Local states and messages are path-indexed boolean tables `List (Fin n) → Bool`. In round `0`,
each process broadcasts its initial value (stored at `[]`); in round `r`, upon receiving `recv`,
process `p` records `recv q rest` at path `q :: rest` whenever `(q :: rest).length = r + 1`.
After `m + 1` rounds, each process evaluates `evalOM` for all `n` commanders and outputs the
strict majority. -/
def omProtocol (n m : ℕ) :
    SyncProtocol n (m + 1) (List (Fin n) → Bool) (List (Fin n) → Bool) where
  init := fun _ v => fun _ => v
  send := fun _ _ _ s => s
  update := fun r _ s recv => fun path =>
    match path with
    | [] => s []
    | q :: rest =>
        if rest.length = r then recv q rest else s (q :: rest)
  decide := fun p s => strictMajority Finset.univ (fun c => evalOM s m p [] c)

section OMInvariants

variable {n m : ℕ}

/-- Once round `path.length` has completed, the entry for `path` in `omProtocol` never changes. -/
theorem om_execState_stable (input : Fin n → Bool)
    (adv : ByzantineAdversary n (List (Fin n) → Bool))
    (p : Fin n) (path : List (Fin n)) :
    ∀ {r : ℕ}, path.length ≤ r →
      execState (omProtocol n m) input adv r p path =
        execState (omProtocol n m) input adv path.length p path := by
  intro r hr
  induction r with
  | zero =>
    have hlen : path.length = 0 := by omega
    rw [hlen]
  | succ r ih =>
    by_cases hEq : path.length = r + 1
    · rw [hEq]
    · have hle : path.length ≤ r := by omega
      rw [execState]
      dsimp only [omProtocol]
      cases path with
      | nil =>
        exact ih hle
      | cons q rest =>
        have hne : rest.length ≠ r := by
          simp only [List.length_cons] at hEq
          omega
        simp only [hne, ↓reduceIte]
        exact ih hle

/-- At every round, every process stores its input at the empty path `[]`. -/
theorem om_execState_nil (input : Fin n → Bool)
    (adv : ByzantineAdversary n (List (Fin n) → Bool))
    (r : ℕ) (p : Fin n) :
    execState (omProtocol n m) input adv r p [] = input p := by
  rw [om_execState_stable input adv p [] (Nat.zero_le r)]
  rfl

/-- **Relay Honesty**: if `q` is honest (`q ∉ adv.faulty`) and `(q :: rest).length ≤ r`, then
every process `p` records `q`'s round-`r` value for `rest` at `q :: rest`. -/
theorem om_execState_honest_relay (input : Fin n → Bool)
    (adv : ByzantineAdversary n (List (Fin n) → Bool))
    {q : Fin n} (hq : q ∉ adv.faulty) (p : Fin n) (rest : List (Fin n))
    {r : ℕ} (hr : rest.length + 1 ≤ r) :
    execState (omProtocol n m) input adv r p (q :: rest) =
      execState (omProtocol n m) input adv r q rest := by
  have hlen : (q :: rest).length = rest.length + 1 := rfl
  rw [om_execState_stable input adv p (q :: rest) (by omega)]
  rw [om_execState_stable input adv q rest (by omega)]
  rw [hlen, execState]
  simp [omProtocol, hq]

/-- **Lamport–Shostak–Pease Lemma 1 (Honest Commander Validity)**:
In a recursive sub-call `OM(k)` over active participants `V = activeSet n rest`, if the commander
`c ∈ V` is honest and `2 * (V ∩ adv.faulty).card + k < V.card`, then every honest process `p ∈ V`
evaluates `evalOM` to `c`'s table value `execState ... R c rest`. -/
theorem evalOM_honest_commander (input : Fin n → Bool)
    (adv : ByzantineAdversary n (List (Fin n) → Bool))
    {R : ℕ} (k : ℕ) :
    ∀ (rest : List (Fin n)) (c p : Fin n),
      c ∈ activeSet n rest →
      p ∈ activeSet n rest →
      c ∉ adv.faulty →
      p ∉ adv.faulty →
      rest.length + k + 1 ≤ R →
      2 * (activeSet n rest ∩ adv.faulty).card + k < (activeSet n rest).card →
      evalOM (execState (omProtocol n m) input adv R p) k p rest c =
        execState (omProtocol n m) input adv R c rest := by
  induction k with
  | zero =>
    intro rest c p _ _ hc _ hR _
    simp only [evalOM]
    exact om_execState_honest_relay input adv hc p rest (by omega)
  | succ k ih =>
    intro rest c p hcV hpV hcF hpF hR hcard
    simp only [evalOM]
    by_cases hpc : p = c
    · subst hpc
      simp only [↓reduceIte]
      exact om_execState_honest_relay input adv hcF p rest (by omega)
    · simp only [hpc, ↓reduceIte]
      have hV' : activeSet n (c :: rest) = (activeSet n rest).erase c := activeSet_cons n c rest
      rw [← hV']
      have hcardV' : (activeSet n (c :: rest)).card + 1 = (activeSet n rest).card := by
        rw [hV']
        exact Finset.card_erase_add_one hcV
      have hinter : activeSet n (c :: rest) ∩ adv.faulty = activeSet n rest ∩ adv.faulty := by
        ext x
        simp only [Finset.mem_inter, hV', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxV⟩, hxF⟩
          exact ⟨hxV, hxF⟩
        · rintro ⟨hxV, hxF⟩
          refine ⟨⟨?_, hxV⟩, hxF⟩
          intro hxc
          exact hcF (hxc ▸ hxF)
      have hcard' :
          2 * (activeSet n (c :: rest) ∩ adv.faulty).card + k < (activeSet n (c :: rest)).card := by
        rw [hinter]
        omega
      let A := activeSet n (c :: rest) \ adv.faulty
      have hAsub : A ⊆ activeSet n (c :: rest) := Finset.sdiff_subset
      have hAmaj : (activeSet n (c :: rest)).card < 2 * A.card := by
        have hsum : A.card + (activeSet n (c :: rest) ∩ adv.faulty).card =
            (activeSet n (c :: rest)).card :=
          Finset.card_sdiff_add_card_inter _ _
        omega
      apply strictMajority_eq_of_strict_majority hAsub hAmaj
      intro q hqA
      rcases Finset.mem_sdiff.1 hqA with ⟨hqV', hqF⟩
      have hpV' : p ∈ activeSet n (c :: rest) := by
        rw [hV']
        exact Finset.mem_erase.2 ⟨hpc, hpV⟩
      have hrec := ih (c :: rest) q p hqV' hpV' hqF hpF (by simp; omega) hcard'
      rw [hrec]
      exact om_execState_honest_relay input adv hcF q rest (by omega)

/-- **Lamport–Shostak–Pease Theorem 1 (Interactive Consistency Agreement)**:
In a recursive sub-call `OM(k)` over active participants `V = activeSet n rest`, if the number of
faulty processes in `V` satisfies `(V ∩ adv.faulty).card ≤ k` and
`2 * (V ∩ adv.faulty).card + k < V.card`, then for EVERY commander `c ∈ V` (honest or faulty),
any two honest processes `p₁, p₂ ∈ V` compute the exact same `evalOM` value. -/
theorem evalOM_agreement (input : Fin n → Bool)
    (adv : ByzantineAdversary n (List (Fin n) → Bool))
    {R : ℕ} (k : ℕ) :
    ∀ (rest : List (Fin n)) (c p₁ p₂ : Fin n),
      c ∈ activeSet n rest →
      p₁ ∈ activeSet n rest →
      p₂ ∈ activeSet n rest →
      p₁ ∉ adv.faulty →
      p₂ ∉ adv.faulty →
      rest.length + k + 1 ≤ R →
      (activeSet n rest ∩ adv.faulty).card ≤ k →
      2 * (activeSet n rest ∩ adv.faulty).card + k < (activeSet n rest).card →
      evalOM (execState (omProtocol n m) input adv R p₁) k p₁ rest c =
        evalOM (execState (omProtocol n m) input adv R p₂) k p₂ rest c := by
  induction k with
  | zero =>
    intro rest c p₁ p₂ hcV hp₁V hp₂V hp₁F hp₂F hR ht hcard
    have hcF : c ∉ adv.faulty := by
      intro hmem
      have hpos : 0 < (activeSet n rest ∩ adv.faulty).card :=
        Finset.card_pos.2 ⟨c, Finset.mem_inter.2 ⟨hcV, hmem⟩⟩
      omega
    rw [evalOM_honest_commander input adv 0 rest c p₁ hcV hp₁V hcF hp₁F hR hcard,
        evalOM_honest_commander input adv 0 rest c p₂ hcV hp₂V hcF hp₂F hR hcard]
  | succ k ih =>
    intro rest c p₁ p₂ hcV hp₁V hp₂V hp₁F hp₂F hR ht hcard
    by_cases hcF : c ∉ adv.faulty
    · rw [evalOM_honest_commander input adv (k + 1) rest c p₁ hcV hp₁V hcF hp₁F hR hcard,
          evalOM_honest_commander input adv (k + 1) rest c p₂ hcV hp₂V hcF hp₂F hR hcard]
    · push Not at hcF
      have hp₁c : p₁ ≠ c := fun h => hp₁F (h ▸ hcF)
      have hp₂c : p₂ ≠ c := fun h => hp₂F (h ▸ hcF)
      simp only [evalOM, hp₁c, hp₂c, ↓reduceIte]
      have hV' : activeSet n (c :: rest) = (activeSet n rest).erase c := activeSet_cons n c rest
      rw [← hV']
      have hcardV' : (activeSet n (c :: rest)).card + 1 = (activeSet n rest).card := by
        rw [hV']
        exact Finset.card_erase_add_one hcV
      have hinter :
          activeSet n (c :: rest) ∩ adv.faulty = (activeSet n rest ∩ adv.faulty).erase c := by
        ext x
        simp only [Finset.mem_inter, hV', Finset.mem_erase]
        tauto
      have hcInter : c ∈ activeSet n rest ∩ adv.faulty := Finset.mem_inter.2 ⟨hcV, hcF⟩
      have hcardF' :
          (activeSet n (c :: rest) ∩ adv.faulty).card + 1 =
            (activeSet n rest ∩ adv.faulty).card := by
        rw [hinter]
        exact Finset.card_erase_add_one hcInter
      have ht' : (activeSet n (c :: rest) ∩ adv.faulty).card ≤ k := by omega
      have hcard' :
          2 * (activeSet n (c :: rest) ∩ adv.faulty).card + k < (activeSet n (c :: rest)).card := by
        omega
      have hp₁V' : p₁ ∈ activeSet n (c :: rest) := by
        rw [hV']
        exact Finset.mem_erase.2 ⟨hp₁c, hp₁V⟩
      have hp₂V' : p₂ ∈ activeSet n (c :: rest) := by
        rw [hV']
        exact Finset.mem_erase.2 ⟨hp₂c, hp₂V⟩
      apply strictMajority_congr
      intro q hqV'
      exact ih (c :: rest) q p₁ p₂ hqV' hp₁V' hp₂V' hp₁F hp₂F (by simp; omega) ht' hcard'

end OMInvariants

/-- **Interactive Consistency Validity (IC2)** for `omProtocol n f`:
when `3 * f + 1 ≤ n` and `adv.faulty.card ≤ f`, for every honest commander `c` and honest
process `p`, `p`'s `OM(f)` evaluation for commander `c` equals `input c`. -/
theorem omProtocol_ic2 {n f : ℕ} (hn : 3 * f + 1 ≤ n)
    (input : Fin n → Bool) (adv : ByzantineAdversary n (List (Fin n) → Bool))
    (hf : adv.faulty.card ≤ f) {c p : Fin n} (hc : c ∉ adv.faulty) (hp : p ∉ adv.faulty) :
    evalOM (execState (omProtocol n f) input adv (f + 1) p) f p [] c = input c := by
  have hact : activeSet n [] = Finset.univ := by
    ext x; simp [activeSet]
  have hcard : 2 * (activeSet n [] ∩ adv.faulty).card + f < (activeSet n []).card := by
    rw [hact, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
    omega
  rw [evalOM_honest_commander input adv f [] c p
        (by rw [hact]; exact Finset.mem_univ c)
        (by rw [hact]; exact Finset.mem_univ p)
        hc hp (by simp) hcard]
  exact om_execState_nil input adv (f + 1) c

/-- **Interactive Consistency Agreement (IC1)** for `omProtocol n f`:
when `3 * f + 1 ≤ n` and `adv.faulty.card ≤ f`, for every commander `c` (honest or faulty) and
any two honest processes `p₁, p₂`, their `OM(f)` evaluations for commander `c` agree. -/
theorem omProtocol_ic1 {n f : ℕ} (hn : 3 * f + 1 ≤ n)
    (input : Fin n → Bool) (adv : ByzantineAdversary n (List (Fin n) → Bool))
    (hf : adv.faulty.card ≤ f) (c : Fin n) {p₁ p₂ : Fin n}
    (hp₁ : p₁ ∉ adv.faulty) (hp₂ : p₂ ∉ adv.faulty) :
    evalOM (execState (omProtocol n f) input adv (f + 1) p₁) f p₁ [] c =
      evalOM (execState (omProtocol n f) input adv (f + 1) p₂) f p₂ [] c := by
  have hact : activeSet n [] = Finset.univ := by
    ext x; simp [activeSet]
  have ht : (activeSet n [] ∩ adv.faulty).card ≤ f := by
    rw [hact, Finset.univ_inter]
    exact hf
  have hcard : 2 * (activeSet n [] ∩ adv.faulty).card + f < (activeSet n []).card := by
    rw [hact, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
    omega
  exact evalOM_agreement input adv f [] c p₁ p₂
    (by rw [hact]; exact Finset.mem_univ c)
    (by rw [hact]; exact Finset.mem_univ p₁)
    (by rw [hact]; exact Finset.mem_univ p₂)
    hp₁ hp₂ (by simp) ht hcard

/-- **Lamport–Shostak–Pease Upper Bound (Pease–Shostak–Lamport 1980; Lamport–Shostak–Pease 1982)**:
For every `n f : ℕ` with `3 * f + 1 ≤ n` (including `f = 0`), the `(f + 1)`-round Oral Messages
protocol `omProtocol n f` solves synchronous unauthenticated `f`-Byzantine Agreement. -/
theorem omProtocol_solvesByzantineAgreement {n f : ℕ} (hn : 3 * f + 1 ≤ n) :
    SolvesByzantineAgreement (omProtocol n f) f where
  agreement := by
    intro input adv hf p₁ p₂ hp₁ hp₂
    change strictMajority Finset.univ
        (fun c => evalOM (execState (omProtocol n f) input adv (f + 1) p₁) f p₁ [] c) =
      strictMajority Finset.univ
        (fun c => evalOM (execState (omProtocol n f) input adv (f + 1) p₂) f p₂ [] c)
    apply strictMajority_congr
    intro c _
    exact omProtocol_ic1 hn input adv hf c hp₁ hp₂
  validity := by
    intro input adv v hf hval p hp
    change strictMajority Finset.univ
      (fun c => evalOM (execState (omProtocol n f) input adv (f + 1) p) f p [] c) = v
    let H := (Finset.univ : Finset (Fin n)) \ adv.faulty
    have hHsub : H ⊆ Finset.univ := Finset.subset_univ _
    have hHmaj : (Finset.univ : Finset (Fin n)).card < 2 * H.card := by
      have hsum : H.card + (Finset.univ ∩ adv.faulty).card =
          (Finset.univ : Finset (Fin n)).card :=
        Finset.card_sdiff_add_card_inter _ _
      rw [Finset.univ_inter] at hsum
      rw [Finset.card_univ, Fintype.card_fin] at hsum ⊢
      omega
    apply strictMajority_eq_of_strict_majority hHsub hHmaj
    intro c hcH
    have hcF : c ∉ adv.faulty := (Finset.mem_sdiff.1 hcH).2
    rw [omProtocol_ic2 hn input adv hf hcF hp, hval c hcF]

/-- **Exact Tight Resilience Threshold for Synchronous Unauthenticated Byzantine Agreement**:
For any `n ≥ 2` processes and `f : ℕ` Byzantine faults, there exists a fixed-round deterministic
synchronous unauthenticated protocol solving `f`-Byzantine Agreement if and only if
`3 * f + 1 ≤ n`.

* Necessity (`→`) is `byzantine_agreement_lower_bound` (Pease–Shostak–Lamport 1980 /
  Fischer–Lynch–Merritt 1986).
* Sufficiency (`←`) is `omProtocol_solvesByzantineAgreement` (Lamport–Shostak–Pease `OM(f)`). -/
theorem sync_byzantine_agreement_threshold_iff {n f : ℕ} (hn : 2 ≤ n) :
    (∃ (R : ℕ) (S M : Type) (proto : SyncProtocol n R S M),
      SolvesByzantineAgreement proto f) ↔ 3 * f + 1 ≤ n := by
  constructor
  · rintro ⟨R, S, M, proto, hsol⟩
    by_cases hf : f = 0
    · omega
    · exact byzantine_agreement_lower_bound hn (by omega) proto hsol
  · intro hle
    exact ⟨f + 1, List (Fin n) → Bool, List (Fin n) → Bool, omProtocol n f,
      omProtocol_solvesByzantineAgreement hle⟩

end TruthMines.Core.Distributed.ByzantineAgreement
