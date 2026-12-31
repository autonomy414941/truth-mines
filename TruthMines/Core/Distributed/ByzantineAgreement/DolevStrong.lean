/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import TruthMines.Core.Distributed.FLPImpossibility.ByzantineLowerBound
public import TruthMines.Core.Distributed.ByzantineAgreement.OralMessages

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Distributed.ByzantineAgreement

open TruthMines.Core.Distributed.FLPImpossibility

/-!
# Dolev–Strong Authenticated Byzantine Agreement (`f + 1` Rounds, `n > f`)

This module formalizes the `(f + 1)`-round authenticated Byzantine Agreement protocol of Dolev and
Strong (SIAM J. Comput. 1983) in a general abstract unforgeable signature-chain model, proving
Agreement, Validity, and Termination for **all** `n > f` (breaking the unauthenticated `n ≥ 3f + 1`
barrier of Pease–Shostak–Lamport):

* **Unforgeable Signature-Chain Model (`SignedMsg`, `SignedMsg.ValidChain`, `AuthSyncProtocol`,
  `AuthByzantineAdversary`, `authExecState`, `authDelivered`, `IsUnforgeable`,
  `RespectsSignatures`, `honest_signer_provenance`)**: synchronous round-based protocols exchanging
  finite sets of signature chains `⟨val, signers⟩`. A Byzantine adversary may equivocate arbitrarily
  across recipients and may even rush within a round (`r' ≤ r`), subject to cryptographic
  unforgeability (`IsUnforgeable`), while honest protocols must satisfy signature provenance
  (`RespectsSignatures`, required in every authenticated solution predicate): an honest process can
  only originate unsigned/self-signed messages, forward previously received chains, or prepend its
  own signature to a previously received chain. Together these yield `honest_signer_provenance`
  (Lamport–Shostak–Pease §4 A4) across all senders, honest or faulty.
* **Dolev–Strong Single-Commander Protocol (`dolevStrongProtocol n f c defaultVal`)**: `(f + 1)`-
  round authenticated Byzantine Broadcast / Byzantine Generals protocol for any value type `V`
  with `[DecidableEq V]`:
  * **Extracted-Set Equality (`dolevStrong_extracted_eq`)**: after `f + 1` rounds, every two honest
    processes hold the exact same extracted value set `E_p = E_q` (using relay propagation before
    round `f` and the Pigeonhole Principle on `(f + 1)` distinct signers in round `f`).
  * **Agreement (`dolevStrong_agreement`)** and **Validity (`dolevStrong_validity`)**, packaged in
    **`dolevStrong_solvesAuthBroadcast`** for all `n f : ℕ` (non-vacuous for all `f + 1 ≤ n`).
* **Breaking the Unauthenticated `3f + 1` Barrier**:
  * **Interactive Consistency (`dolevStrongICProtocol`)**: running all `n` commanders in parallel
    in `f + 1` rounds solves authenticated Interactive Consistency for all `n ≥ f + 1`.
  * **Multi-Input Authenticated Byzantine Agreement (`dolevStrongBAProtocol`)**: taking majority
    over the `n` commanders solves full multi-input Strong-Validity Byzantine Agreement for all
    `n ≥ 2 * f + 1`, explicitly contrasting with `byzantine_agreement_lower_bound` in the regime
    `2 * f + 1 ≤ n ≤ 3 * f` (e.g. `n = 3, f = 1`).
  * **Authenticated Feasibility Contrast (`authenticated_breaks_unauthenticated_barrier`)**: for
    every `f ≥ 1` and `n` with `f + 1 ≤ n ≤ 3 * f` (`2 ≤ n`), contrasts authenticated
    single-commander Byzantine Broadcast and Interactive Consistency (both solvable in `f + 1`
    rounds with at least one honest process) against unauthenticated multi-input `f`-Byzantine
    Agreement (impossible for `n ≤ 3 * f`); for the direct same-task multi-input Strong-Validity
    Byzantine Agreement contrast at `2 * f + 1 ≤ n ≤ 3 * f`, see
    `dolevStrongBA_solvesAuthByzantineAgreement`.

## References

* D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*, SIAM Journal on
  Computing 12(4), 1983, pp. 656–666 (Theorem 1).
* L. Lamport, R. Shostak, and M. Pease, *The Byzantine Generals Problem*, ACM Trans. Program.
  Lang. Syst. 4(3), 1982, Section 4 (Assumption A4).
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Section 6.2.4.
* M. Raynal, *Fault-Tolerant Message-Passing Distributed Systems*, Springer, 2018, Chapter 14.
-/

/-- A value `val : V` accompanied by a chain of signers `signers : List (Fin n)`, ordered from the
most recent signer (head) back to the originating commander (last element). -/
structure SignedMsg (n : ℕ) (V : Type*) where
  val : V
  signers : List (Fin n)
deriving DecidableEq

/-- A signed message `m` is a valid round-`r` signature chain rooted at commander `c` if its
signers are pairwise distinct, its length is `r + 1`, and its originating (last) signer is `c`. -/
def SignedMsg.ValidChain {n : ℕ} {V : Type*} (c : Fin n) (r : ℕ) (m : SignedMsg n V) : Prop :=
  m.signers.Nodup ∧ m.signers.length = r + 1 ∧ m.signers.getLast? = some c

instance instDecidableValidChain {n : ℕ} {V : Type*} (c : Fin n) (r : ℕ) (m : SignedMsg n V) :
    Decidable (m.ValidChain c r) := by
  unfold SignedMsg.ValidChain
  infer_instance

/-- A deterministic `R`-round synchronous authenticated protocol on `n` processes with input type
`I`, output type `O`, local state `S`, and signed message payload type `V`. -/
structure AuthSyncProtocol (n R : ℕ) (I O S V : Type*) where
  init : Fin n → I → S
  send : ℕ → Fin n → Fin n → S → Finset (SignedMsg n V)
  update : ℕ → Fin n → S → (Fin n → Finset (SignedMsg n V)) → S
  decide : Fin n → S → O

/-- A Byzantine adversary in the authenticated synchronous model: corrupts `faulty : Finset (Fin n)`
and injects arbitrary sets of signed messages `byzMsg r q p` from `q ∈ faulty` to `p` in round `r`. -/
structure AuthByzantineAdversary (n : ℕ) (V : Type*) where
  faulty : Finset (Fin n)
  byzMsg : ℕ → Fin n → Fin n → Finset (SignedMsg n V)

/-- Global state vector after `r` synchronous rounds of an authenticated protocol `proto`. -/
def authExecState {n R : ℕ} {I O S V : Type*} (proto : AuthSyncProtocol n R I O S V)
    (input : Fin n → I) (adv : AuthByzantineAdversary n V) : ℕ → Fin n → S
  | 0, p => proto.init p (input p)
  | r + 1, p =>
      proto.update r p (authExecState proto input adv r p) (fun q =>
        if q ∈ adv.faulty then adv.byzMsg r q p
        else proto.send r q p (authExecState proto input adv r q))

/-- Signed messages delivered from sender `q` to recipient `p` in round `r` under protocol
`proto`, input `input`, and adversary `adv`. -/
def authDelivered {n R : ℕ} {I O S V : Type*} (proto : AuthSyncProtocol n R I O S V)
    (input : Fin n → I) (adv : AuthByzantineAdversary n V)
    (r : ℕ) (q p : Fin n) : Finset (SignedMsg n V) :=
  if q ∈ adv.faulty then adv.byzMsg r q p
  else proto.send r q p (authExecState proto input adv r q)

/-- Final output of process `p` after `R` synchronous rounds of `proto`. -/
def authExecOutput {n R : ℕ} {I O S V : Type*} (proto : AuthSyncProtocol n R I O S V)
    (input : Fin n → I) (adv : AuthByzantineAdversary n V) (p : Fin n) : O :=
  proto.decide p (authExecState proto input adv R p)

/-- **Cryptographic Unforgeability of Signature Chains**:
Whenever a faulty process `q ∈ adv.faulty` delivers a signed message `m` in round `r` whose signer
chain contains an honest process `h ∉ adv.faulty` (so `m.signers = pref ++ h :: rest`), the honest
process `h` must have genuinely created and sent the signed suffix `⟨m.val, h :: rest⟩` to some
recipient `p'` in some round `r' ≤ r`. -/
def IsUnforgeable {n R : ℕ} {I O S V : Type*} (proto : AuthSyncProtocol n R I O S V)
    (input : Fin n → I) (adv : AuthByzantineAdversary n V) : Prop :=
  ∀ (r : ℕ) (q p : Fin n) (m : SignedMsg n V),
    q ∈ adv.faulty →
    m ∈ adv.byzMsg r q p →
    ∀ (h : Fin n) (pref rest : List (Fin n)),
      h ∉ adv.faulty →
      m.signers = pref ++ h :: rest →
      ∃ r' ≤ r, ∃ p' : Fin n,
        ⟨m.val, h :: rest⟩ ∈ proto.send r' h p' (authExecState proto input adv r' h)

/-- **Honest Signature Provenance (Signing Discipline)**:
Every honest process `p ∉ adv.faulty` in round `r` can only send signed messages `m` that:
1. carry no external signatures (`m.signers = []` or `m.signers = [p]`), or
2. were previously delivered to `p` in some earlier round `r' < r` (unmodified relay), or
3. prepend `p`'s own signature (`m.signers = p :: rest`) to a chain `⟨m.val, rest⟩`
   previously delivered to `p` in some earlier round `r' < r`.

Together with `IsUnforgeable` on faulty senders, this enforces Lamport–Shostak–Pease §4
assumption A4 globally: no process (honest or faulty) can forge an honest process's
signature. -/
def RespectsSignatures {n R : ℕ} {I O S V : Type*}
    (proto : AuthSyncProtocol n R I O S V) : Prop :=
  ∀ (input : Fin n → I) (adv : AuthByzantineAdversary n V)
    (r : ℕ) (p q : Fin n) (m : SignedMsg n V),
    p ∉ adv.faulty →
    m ∈ proto.send r p q (authExecState proto input adv r p) →
    (m.signers = [] ∨ m.signers = [p]) ∨
    (∃ r' < r, ∃ q' : Fin n, m ∈ authDelivered proto input adv r' q' p) ∨
    (∃ rest : List (Fin n), m.signers = p :: rest ∧
      ∃ r' < r, ∃ q' : Fin n, ⟨m.val, rest⟩ ∈ authDelivered proto input adv r' q' p)

/-- **Universal Honest-Signer Provenance**:
Under `RespectsSignatures proto` and `IsUnforgeable proto input adv`, whenever *any* process
`q` (honest or faulty) delivers a message `m` in round `r` whose signer chain contains an
honest process `h ∉ adv.faulty` (`m.signers = pref ++ h :: rest`), `h` itself must have
emitted the suffix `⟨m.val, h :: rest⟩` in some round `r' ≤ r`. -/
theorem honest_signer_provenance {n R : ℕ} {I O S V : Type*}
    {proto : AuthSyncProtocol n R I O S V}
    (hresp : RespectsSignatures proto)
    {input : Fin n → I} {adv : AuthByzantineAdversary n V}
    (hunf : IsUnforgeable proto input adv) :
    ∀ (r : ℕ) (q p : Fin n) (m : SignedMsg n V),
      m ∈ authDelivered proto input adv r q p →
      ∀ (h : Fin n) (pref rest : List (Fin n)),
        h ∉ adv.faulty →
        m.signers = pref ++ h :: rest →
        ∃ r' ≤ r, ∃ p' : Fin n,
          ⟨m.val, h :: rest⟩ ∈ proto.send r' h p' (authExecState proto input adv r' h) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro q p m hm h pref rest hh hsig
    by_cases hq : q ∈ adv.faulty
    · simp only [authDelivered, hq, ↓reduceIte] at hm
      exact hunf r q p m hq hm h pref rest hh hsig
    · simp only [authDelivered, hq, ↓reduceIte] at hm
      by_cases hself : pref = [] ∧ q = h
      · rcases hself with ⟨hpref, hqh⟩
        subst hpref
        subst hqh
        simp only [List.nil_append] at hsig
        refine ⟨r, le_rfl, p, ?_⟩
        have hmEq : (⟨m.val, q :: rest⟩ : SignedMsg n V) = m := by
          cases m
          simpa using hsig.symm
        rwa [hmEq]
      · rcases hresp input adv r q p m hq hm with htriv | hfwd | hext
        · rcases htriv with hempty | hsing
          · rw [hempty] at hsig
            cases pref <;> simp at hsig
          · rw [hsing] at hsig
            cases pref with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hsig
              exact absurd ⟨rfl, hsig.1⟩ hself
            | cons a as =>
              simp only [List.cons_append, List.cons.injEq] at hsig
              cases as <;> simp at hsig
        · rcases hfwd with ⟨r', hr', q', hm'⟩
          obtain ⟨r'', hr'', p', hsent⟩ := ih r' hr' q' q m hm' h pref rest hh hsig
          exact ⟨r'', le_trans hr'' (le_of_lt hr'), p', hsent⟩
        · rcases hext with ⟨rest', hcons, r', hr', q', hm'⟩
          cases pref with
          | nil =>
            simp only [List.nil_append] at hsig
            rw [hcons] at hsig
            have hqh : q = h := (List.cons.inj hsig).1
            exact absurd ⟨rfl, hqh⟩ hself
          | cons a pref' =>
            simp only [List.cons_append] at hsig
            rw [hcons] at hsig
            have hrest : rest' = pref' ++ h :: rest := (List.cons.inj hsig).2
            obtain ⟨r'', hr'', p', hsent⟩ :=
              ih r' hr' q' q ⟨m.val, rest'⟩ hm' h pref' rest hh hrest
            exact ⟨r'', le_trans hr'' (le_of_lt hr'), p', hsent⟩

/-- **Authenticated Byzantine Broadcast (Single-Commander Byzantine Agreement / Byzantine Generals)**
for commander `c : Fin n` tolerating up to `f` Byzantine faults:
1. **Honest Signature Provenance**: the protocol obeys `RespectsSignatures`.
2. **Agreement**: all honest processes output the same value (even when `c` is faulty).
3. **Validity**: if `c` is honest, every honest process outputs `input c`.
(Fixed-round termination after `R` rounds is built into `authExecOutput`.) -/
structure SolvesAuthBroadcast {n R : ℕ} {S V : Type*}
    (proto : AuthSyncProtocol n R V V S V) (c : Fin n) (f : ℕ) : Prop where
  honest_provenance : RespectsSignatures proto
  agreement : ∀ (input : Fin n → V) (adv : AuthByzantineAdversary n V),
    adv.faulty.card ≤ f →
    IsUnforgeable proto input adv →
    ∀ p q : Fin n, p ∉ adv.faulty → q ∉ adv.faulty →
      authExecOutput proto input adv p = authExecOutput proto input adv q
  validity : ∀ (input : Fin n → V) (adv : AuthByzantineAdversary n V),
    adv.faulty.card ≤ f →
    IsUnforgeable proto input adv →
    c ∉ adv.faulty →
    ∀ p : Fin n, p ∉ adv.faulty →
      authExecOutput proto input adv p = input c

/-! ### Dolev–Strong Single-Commander Protocol -/

/-- Local state of a process in the Dolev–Strong protocol: the finite set `extracted` of values
accepted so far and the finite set `toRelay` of valid signature chains to broadcast in the next
round. -/
structure DSState (n : ℕ) (V : Type*) where
  extracted : Finset V
  toRelay : Finset (SignedMsg n V)

/-- Deterministic decision rule of Dolev–Strong: if `E` is a singleton `{v}` (checked by choosing
a value when `E.card = 1`), output `v`; otherwise output `defaultVal`. -/
noncomputable def dsDecide {V : Type*} (defaultVal : V) (E : Finset V) : V :=
  open Classical in
  if h : ∃ v : V, E = {v} then Classical.choose h else defaultVal

theorem dsDecide_singleton {V : Type*} (defaultVal : V) (v : V) :
    dsDecide defaultVal {v} = v := by
  unfold dsDecide
  have hex : ∃ w : V, ({v} : Finset V) = {w} := ⟨v, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec : ({v} : Finset V) = {Classical.choose hex} := Classical.choose_spec hex
  exact (Finset.singleton_injective hspec).symm

/-- Constructive boolean specialization of `dsDecide false`: returns `true` iff `E = {true}`. -/
def dsDecideBool (E : Finset Bool) : Bool :=
  decide (E = {true})

theorem dsDecideBool_singleton (v : Bool) : dsDecideBool {v} = v := by
  cases v <;> decide

/-- The `(f + 1)`-round Dolev–Strong authenticated Byzantine Broadcast protocol for commander `c`
and value type `V`. -/
noncomputable def dolevStrongProtocol (n f : ℕ) (c : Fin n) {V : Type*} [DecidableEq V]
    (defaultVal : V) : AuthSyncProtocol n (f + 1) V V (DSState n V) V where
  init := fun p v =>
    if p = c then
      { extracted := {v}, toRelay := {⟨v, [c]⟩} }
    else
      { extracted := ∅, toRelay := ∅ }
  send := fun _ _ _ s => s.toRelay
  update := fun r p s recv =>
    let allRecv : Finset (SignedMsg n V) := Finset.univ.biUnion recv
    let validRecv : Finset (SignedMsg n V) := allRecv.filter (fun m => m.ValidChain c r)
    { extracted := s.extracted ∪ validRecv.image SignedMsg.val
      toRelay := (validRecv.filter (fun m => p ∉ m.signers)).image
        (fun m => ⟨m.val, p :: m.signers⟩) }
  decide := fun _ s => dsDecide defaultVal s.extracted

section DSProofs

variable {n f : ℕ} {c : Fin n} {V : Type*} [DecidableEq V] {defaultVal : V}

private theorem list_dropLast_append_singleton_of_getLast? {α : Type*} :
    ∀ {l : List α} {a : α}, l.getLast? = some a → ∃ pref : List α, l = pref ++ a :: []
  | [], _, h => by simp at h
  | [x], a, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact ⟨[], by simp [h]⟩
  | x :: y :: xs, a, h => by
    have h' : (y :: xs).getLast? = some a := by
      simpa [List.getLast?_cons_cons] using h
    obtain ⟨pref, hpref⟩ := list_dropLast_append_singleton_of_getLast? h'
    exact ⟨x :: pref, by simp [hpref]⟩

private theorem list_append_cons_of_mem {α : Type*} :
    ∀ {l : List α} {a : α}, a ∈ l → ∃ pref rest : List α, l = pref ++ a :: rest
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    rcases List.mem_cons.1 h with rfl | hmem
    · exact ⟨[], xs, rfl⟩
    · obtain ⟨pref, rest, hEq⟩ := list_append_cons_of_mem hmem
      exact ⟨x :: pref, rest, by simp [hEq]⟩

/-- The `extracted` set of every process in `dolevStrongProtocol` is monotone across rounds. -/
theorem ds_extracted_mono (input : Fin n → V) (adv : AuthByzantineAdversary n V)
    (p : Fin n) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    (authExecState (dolevStrongProtocol n f c defaultVal) input adv r₁ p).extracted ⊆
      (authExecState (dolevStrongProtocol n f c defaultVal) input adv r₂ p).extracted := by
  induction hr with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    intro v hv
    rw [authExecState]
    dsimp only [dolevStrongProtocol]
    exact Finset.mem_union_left _ (ih hv)

/-- Every message in `(state r p).toRelay` of any process `p` is a valid round-`r` chain rooted at
commander `c`. -/
theorem ds_toRelay_valid (input : Fin n → V) (adv : AuthByzantineAdversary n V) :
    ∀ (r : ℕ) (p : Fin n) (m : SignedMsg n V),
      m ∈ (authExecState (dolevStrongProtocol n f c defaultVal) input adv r p).toRelay →
      m.ValidChain c r := by
  intro r
  induction r with
  | zero =>
    intro p m hm
    rw [authExecState] at hm
    dsimp only [dolevStrongProtocol] at hm
    by_cases hpc : p = c
    · simp only [hpc, ↓reduceIte, Finset.mem_singleton] at hm
      subst hm
      exact ⟨by simp, rfl, rfl⟩
    · simp only [hpc, ↓reduceIte, Finset.notMem_empty] at hm
  | succ r _ =>
    intro p m hm
    rw [authExecState] at hm
    dsimp only [dolevStrongProtocol] at hm
    rcases Finset.mem_image.1 hm with ⟨m₀, hm₀, rfl⟩
    rcases Finset.mem_filter.1 hm₀ with ⟨hm₀v, hpnot⟩
    rcases Finset.mem_filter.1 hm₀v with ⟨_, hnodup, hlen, hlast⟩
    refine ⟨List.nodup_cons.2 ⟨hpnot, hnodup⟩, by simp [hlen], ?_⟩
    cases hsig : m₀.signers with
    | nil =>
      rw [hsig] at hlen
      simp at hlen
    | cons x xs =>
      rw [hsig] at hlast
      simpa [List.getLast?_cons_cons] using hlast

/-- If a valid round-`r` chain `m` is delivered to `p` from sender `q` in round `r`, then `m.val`
is extracted by `p` at round `r + 1`. -/
private theorem ds_extract_of_recv (input : Fin n → V) (adv : AuthByzantineAdversary n V)
    (r : ℕ) (p q : Fin n) (m : SignedMsg n V)
    (hm : m ∈ (if q ∈ adv.faulty then adv.byzMsg r q p
      else (authExecState (dolevStrongProtocol n f c defaultVal) input adv r q).toRelay))
    (hval : m.ValidChain c r) :
    m.val ∈ (authExecState (dolevStrongProtocol n f c defaultVal) input adv (r + 1) p).extracted := by
  rw [authExecState]
  dsimp only [dolevStrongProtocol]
  apply Finset.mem_union_right
  refine Finset.mem_image.2 ⟨m, ?_, rfl⟩
  refine Finset.mem_filter.2 ⟨?_, hval⟩
  exact Finset.mem_biUnion.2 ⟨q, Finset.mem_univ q, hm⟩

/-- **Dolev–Strong Set-Equality Lemma**: after `f + 1` rounds under at most `f` Byzantine faults
and cryptographic unforgeability, any two honest processes hold the exact same extracted set. -/
theorem dolevStrong_extracted_eq (input : Fin n → V) (adv : AuthByzantineAdversary n V)
    (hf : adv.faulty.card ≤ f)
    (hunf : IsUnforgeable (dolevStrongProtocol n f c defaultVal) input adv)
    {p₁ p₂ : Fin n} (hp₁ : p₁ ∉ adv.faulty) (hp₂ : p₂ ∉ adv.faulty) :
    (authExecState (dolevStrongProtocol n f c defaultVal) input adv (f + 1) p₁).extracted =
      (authExecState (dolevStrongProtocol n f c defaultVal) input adv (f + 1) p₂).extracted := by
  have hsub : ∀ {a b : Fin n}, a ∉ adv.faulty → b ∉ adv.faulty →
      ∀ r ≤ f + 1,
        (authExecState (dolevStrongProtocol n f c defaultVal) input adv r a).extracted ⊆
          (authExecState (dolevStrongProtocol n f c defaultVal) input adv (f + 1) b).extracted := by
    intro a b ha hb r hr
    induction r with
    | zero =>
      intro v hv
      rw [authExecState] at hv
      dsimp only [dolevStrongProtocol] at hv
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte, Finset.mem_singleton] at hv
        subst hv
        have hm0 : ⟨input a, [a]⟩ ∈
            (if a ∈ adv.faulty then adv.byzMsg 0 a b
             else (authExecState (dolevStrongProtocol n f a defaultVal) input adv 0 a).toRelay) := by
          simp [ha, authExecState, dolevStrongProtocol]
        have h1 : input a ∈
            (authExecState (dolevStrongProtocol n f a defaultVal) input adv 1 b).extracted :=
          ds_extract_of_recv input adv 0 b a ⟨input a, [a]⟩ hm0 ⟨by simp, rfl, rfl⟩
        exact ds_extracted_mono input adv b (Nat.succ_le_succ (Nat.zero_le f)) h1
      · simp only [hac, ↓reduceIte, Finset.notMem_empty] at hv
    | succ r ih =>
      intro v hv
      rw [authExecState] at hv
      dsimp only [dolevStrongProtocol] at hv
      rcases Finset.mem_union.1 hv with hprev | hnew
      · exact ih (by omega) hprev
      · rcases Finset.mem_image.1 hnew with ⟨m, hm, rfl⟩
        rcases Finset.mem_filter.1 hm with ⟨hmRecv, hmVal⟩
        rcases Finset.mem_biUnion.1 hmRecv with ⟨q, _, hmq⟩
        by_cases hq : q ∈ adv.faulty
        · simp only [hq, ↓reduceIte] at hmq
          by_cases hexHon : ∃ h ∈ m.signers, h ∉ adv.faulty
          · rcases hexHon with ⟨h, hhMem, hhF⟩
            obtain ⟨pref, rest, hsig⟩ := list_append_cons_of_mem hhMem
            obtain ⟨r', hr'le, p', hsent⟩ := hunf r q a m hq hmq h pref rest hhF hsig
            have hvalid' : (⟨m.val, h :: rest⟩ : SignedMsg n V).ValidChain c r' :=
              ds_toRelay_valid input adv r' h ⟨m.val, h :: rest⟩ hsent
            have hdeliv : (⟨m.val, h :: rest⟩ : SignedMsg n V) ∈
                (if h ∈ adv.faulty then adv.byzMsg r' h b
                 else (authExecState (dolevStrongProtocol n f c defaultVal) input adv r' h).toRelay) := by
              simp only [hhF, ↓reduceIte]
              exact hsent
            have hExt := ds_extract_of_recv input adv r' b h ⟨m.val, h :: rest⟩ hdeliv hvalid'
            exact ds_extracted_mono input adv b (by omega) hExt
          · push Not at hexHon
            have hsubF : m.signers.toFinset ⊆ adv.faulty := by
              intro s hs
              exact hexHon s (List.mem_toFinset.1 hs)
            have hlenLe : r + 1 ≤ f := by
              have hcard := Finset.card_le_card hsubF
              rw [List.toFinset_card_of_nodup hmVal.1, hmVal.2.1] at hcard
              omega
            have haNot : a ∉ m.signers := fun hmem => ha (hexHon a hmem)
            have hInRelay : (⟨m.val, a :: m.signers⟩ : SignedMsg n V) ∈
                (authExecState (dolevStrongProtocol n f c defaultVal) input adv (r + 1) a).toRelay := by
              rw [authExecState]
              dsimp only [dolevStrongProtocol]
              refine Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, hmVal⟩, haNot⟩, rfl⟩
              exact Finset.mem_biUnion.2 ⟨q, Finset.mem_univ q, by simp [hq, hmq]⟩
            have hvalNext : (⟨m.val, a :: m.signers⟩ : SignedMsg n V).ValidChain c (r + 1) :=
              ds_toRelay_valid input adv (r + 1) a _ hInRelay
            have hdeliv : (⟨m.val, a :: m.signers⟩ : SignedMsg n V) ∈
                (if a ∈ adv.faulty then adv.byzMsg (r + 1) a b
                 else (authExecState (dolevStrongProtocol n f c defaultVal) input adv (r + 1) a).toRelay) := by
              simp [ha, hInRelay]
            have hExt := ds_extract_of_recv input adv (r + 1) b a _ hdeliv hvalNext
            exact ds_extracted_mono input adv b (by omega) hExt
        · simp only [hq, ↓reduceIte] at hmq
          have hdeliv : m ∈ (if q ∈ adv.faulty then adv.byzMsg r q b
            else (authExecState (dolevStrongProtocol n f c defaultVal) input adv r q).toRelay) := by
            simp only [hq, ↓reduceIte]
            exact hmq
          have hExt := ds_extract_of_recv input adv r b q m hdeliv hmVal
          exact ds_extracted_mono input adv b (by omega) hExt
  exact Finset.Subset.antisymm (hsub hp₁ hp₂ (f + 1) le_rfl) (hsub hp₂ hp₁ (f + 1) le_rfl)

/-- If commander `c` is honest, every value extracted by any process in any round equals `input c`. -/
theorem dolevStrong_honest_commander_extracted_eq_singleton (input : Fin n → V)
    (adv : AuthByzantineAdversary n V)
    (hunf : IsUnforgeable (dolevStrongProtocol n f c defaultVal) input adv)
    (hc : c ∉ adv.faulty) (p : Fin n) :
    (authExecState (dolevStrongProtocol n f c defaultVal) input adv (f + 1) p).extracted =
      {input c} := by
  have hvalEq : ∀ r (q : Fin n),
      (∀ m ∈ (authExecState (dolevStrongProtocol n f c defaultVal) input adv r q).toRelay,
        m.val = input c) ∧
      (∀ v ∈ (authExecState (dolevStrongProtocol n f c defaultVal) input adv r q).extracted,
        v = input c) := by
    intro r
    induction r with
    | zero =>
      intro q
      rw [authExecState]
      dsimp only [dolevStrongProtocol]
      by_cases hqc : q = c
      · subst hqc; simp
      · simp [hqc]
    | succ r ih =>
      intro q
      have hvalidVal : ∀ m : SignedMsg n V,
          m ∈ (Finset.univ.biUnion fun s =>
            if s ∈ adv.faulty then adv.byzMsg r s q
            else (authExecState (dolevStrongProtocol n f c defaultVal) input adv r s).toRelay) →
          m.ValidChain c r → m.val = input c := by
        intro m hmRecv hmVal
        rcases Finset.mem_biUnion.1 hmRecv with ⟨s, _, hms⟩
        by_cases hs : s ∈ adv.faulty
        · simp only [hs, ↓reduceIte] at hms
          obtain ⟨pref, hsig⟩ := list_dropLast_append_singleton_of_getLast? hmVal.2.2
          obtain ⟨r', _, p', hsent⟩ := hunf r s q m hs hms c pref [] hc hsig
          have hvc := ds_toRelay_valid input adv r' c ⟨m.val, [c]⟩ hsent
          have hr'0 : r' = 0 := by
            have := hvc.2.1
            simp at this
            omega
          subst hr'0
          rw [authExecState] at hsent
          simp [dolevStrongProtocol] at hsent
          exact hsent
        · simp only [hs, ↓reduceIte] at hms
          exact (ih s).1 m hms
      constructor
      · intro m hm
        rw [authExecState] at hm
        dsimp only [dolevStrongProtocol] at hm
        rcases Finset.mem_image.1 hm with ⟨m₀, hm₀, rfl⟩
        rcases Finset.mem_filter.1 hm₀ with ⟨hm₀v, _⟩
        rcases Finset.mem_filter.1 hm₀v with ⟨hm₀r, hm₀val⟩
        exact hvalidVal m₀ hm₀r hm₀val
      · intro v hv
        rw [authExecState] at hv
        dsimp only [dolevStrongProtocol] at hv
        rcases Finset.mem_union.1 hv with hprev | hnew
        · exact (ih q).2 v hprev
        · rcases Finset.mem_image.1 hnew with ⟨m₀, hm₀, rfl⟩
          rcases Finset.mem_filter.1 hm₀ with ⟨hm₀r, hm₀val⟩
          exact hvalidVal m₀ hm₀r hm₀val
  apply Finset.ext
  intro v
  simp only [Finset.mem_singleton]
  constructor
  · exact (hvalEq (f + 1) p).2 v
  · rintro rfl
    have hm0 : (⟨input c, [c]⟩ : SignedMsg n V) ∈
        (if c ∈ adv.faulty then adv.byzMsg 0 c p
         else (authExecState (dolevStrongProtocol n f c defaultVal) input adv 0 c).toRelay) := by
      simp [hc, authExecState, dolevStrongProtocol]
    have h1 := ds_extract_of_recv input adv 0 p c ⟨input c, [c]⟩ hm0 ⟨by simp, rfl, rfl⟩
    exact ds_extracted_mono input adv p (Nat.succ_le_succ (Nat.zero_le f)) h1

/-- The Dolev–Strong single-commander protocol obeys honest signature provenance. -/
theorem dolevStrongProtocol_respectsSignatures (n f : ℕ) (c : Fin n) {V : Type*} [DecidableEq V]
    (defaultVal : V) :
    RespectsSignatures (dolevStrongProtocol n f c defaultVal) := by
  intro input adv r p q m _ hm
  cases r with
  | zero =>
    rw [authExecState] at hm
    dsimp only [dolevStrongProtocol] at hm
    split_ifs at hm with hpc
    · subst hpc
      simp only [Finset.mem_singleton] at hm
      subst hm
      exact Or.inl (Or.inr rfl)
    · simp at hm
  | succ r =>
    rw [authExecState] at hm
    dsimp only [dolevStrongProtocol] at hm
    rcases Finset.mem_image.1 hm with ⟨m₀, hm₀, rfl⟩
    rcases Finset.mem_filter.1 hm₀ with ⟨hm₀v, _⟩
    rcases Finset.mem_filter.1 hm₀v with ⟨hm₀r, _⟩
    rcases Finset.mem_biUnion.1 hm₀r with ⟨q', _, hq'⟩
    exact Or.inr (Or.inr ⟨m₀.signers, rfl, r, Nat.lt_succ_self r, q', hq'⟩)

/-- **Dolev–Strong Theorem 1** (Dolev & Strong, SIAM J. Comput. 1983):
For every `n f : ℕ`, commander `c : Fin n`, and value type `V`, the `(f + 1)`-round protocol
`dolevStrongProtocol n f c defaultVal` solves authenticated `f`-Byzantine Broadcast (Agreement,
Validity, and `(f + 1)`-round Termination), with NO `n ≥ 3f + 1` requirement (in particular, it is
non-vacuous for every `n ≥ f + 1`). -/
theorem dolevStrong_solvesAuthBroadcast (n f : ℕ) (c : Fin n) {V : Type*} [DecidableEq V]
    (defaultVal : V) :
    SolvesAuthBroadcast (dolevStrongProtocol n f c defaultVal) c f where
  honest_provenance := dolevStrongProtocol_respectsSignatures n f c defaultVal
  agreement := by
    intro input adv hf hunf p₁ p₂ hp₁ hp₂
    change dsDecide defaultVal
        (authExecState (dolevStrongProtocol n f c defaultVal) input adv (f + 1) p₁).extracted =
      dsDecide defaultVal
        (authExecState (dolevStrongProtocol n f c defaultVal) input adv (f + 1) p₂).extracted
    rw [dolevStrong_extracted_eq input adv hf hunf hp₁ hp₂]
  validity := by
    intro input adv _ hunf hc p _
    change dsDecide defaultVal
        (authExecState (dolevStrongProtocol n f c defaultVal) input adv (f + 1) p).extracted =
      input c
    rw [dolevStrong_honest_commander_extracted_eq_singleton input adv hunf hc p]
    exact dsDecide_singleton defaultVal (input c)

end DSProofs

/-! ### Multi-Commander Interactive Consistency and Multi-Input Authenticated Byzantine Agreement -/

/-- **Authenticated Interactive Consistency**: the protocol obeys `RespectsSignatures`, all honest
processes output the same vector `Fin n → Bool`, and for every honest process `c`, the `c`-th
coordinate equals `input c`. -/
structure SolvesAuthInteractiveConsistency {n R : ℕ} {S V : Type*}
    (proto : AuthSyncProtocol n R Bool (Fin n → Bool) S V) (f : ℕ) : Prop where
  honest_provenance : RespectsSignatures proto
  agreement : ∀ (input : Fin n → Bool) (adv : AuthByzantineAdversary n V),
    adv.faulty.card ≤ f →
    IsUnforgeable proto input adv →
    ∀ p q : Fin n, p ∉ adv.faulty → q ∉ adv.faulty →
      authExecOutput proto input adv p = authExecOutput proto input adv q
  validity : ∀ (input : Fin n → Bool) (adv : AuthByzantineAdversary n V),
    adv.faulty.card ≤ f →
    IsUnforgeable proto input adv →
    ∀ c p : Fin n, c ∉ adv.faulty → p ∉ adv.faulty →
      authExecOutput proto input adv p c = input c

/-- **Multi-Input Authenticated `f`-Byzantine Agreement**: honest signature provenance, Agreement,
and Strong Validity across all honest processes under an unforgeable Byzantine adversary corrupting
at most `f` processes. -/
structure SolvesAuthByzantineAgreement {n R : ℕ} {S V : Type*}
    (proto : AuthSyncProtocol n R Bool Bool S V) (f : ℕ) : Prop where
  honest_provenance : RespectsSignatures proto
  agreement : ∀ (input : Fin n → Bool) (adv : AuthByzantineAdversary n V),
    adv.faulty.card ≤ f →
    IsUnforgeable proto input adv →
    ∀ p q : Fin n, p ∉ adv.faulty → q ∉ adv.faulty →
      authExecOutput proto input adv p = authExecOutput proto input adv q
  validity : ∀ (input : Fin n → Bool) (adv : AuthByzantineAdversary n V) (v : Bool),
    adv.faulty.card ≤ f →
    IsUnforgeable proto input adv →
    (∀ p : Fin n, p ∉ adv.faulty → input p = v) →
    ∀ p : Fin n, p ∉ adv.faulty →
      authExecOutput proto input adv p = v

/-- Local state for `n` parallel instances of Dolev–Strong (one per originating commander `c`). -/
structure DSICState (n : ℕ) where
  extracted : Fin n → Finset Bool
  toRelay : Finset (SignedMsg n Bool)

/-- `(f + 1)`-round Dolev–Strong Interactive Consistency protocol running all `n` commanders in
parallel; chains are naturally tagged by their originating commander (`m.signers.getLast?`). -/
def dolevStrongICProtocol (n f : ℕ) :
    AuthSyncProtocol n (f + 1) Bool (Fin n → Bool) (DSICState n) Bool where
  init := fun p v =>
    { extracted := fun c => if c = p then {v} else ∅
      toRelay := {⟨v, [p]⟩} }
  send := fun _ _ _ s => s.toRelay
  update := fun r p s recv =>
    let allRecv : Finset (SignedMsg n Bool) := Finset.univ.biUnion recv
    let validFor (c : Fin n) : Finset (SignedMsg n Bool) :=
      allRecv.filter (fun m => m.ValidChain c r)
    let anyValid : Finset (SignedMsg n Bool) :=
      allRecv.filter (fun m => ∃ c : Fin n, m.ValidChain c r)
    { extracted := fun c => s.extracted c ∪ (validFor c).image SignedMsg.val
      toRelay := (anyValid.filter (fun m => p ∉ m.signers)).image
        (fun m => ⟨m.val, p :: m.signers⟩) }
  decide := fun _ s => fun c => dsDecideBool (s.extracted c)

/-- `(f + 1)`-round multi-input Authenticated Byzantine Agreement protocol obtained by taking
`strictMajority` over the Dolev–Strong Interactive Consistency vector. -/
def dolevStrongBAProtocol (n f : ℕ) :
    AuthSyncProtocol n (f + 1) Bool Bool (DSICState n) Bool where
  init := (dolevStrongICProtocol n f).init
  send := (dolevStrongICProtocol n f).send
  update := (dolevStrongICProtocol n f).update
  decide := fun _ s => strictMajority Finset.univ (fun c => dsDecideBool (s.extracted c))

section DSICProofs

variable {n f : ℕ}

private theorem dsIC_extracted_mono (input : Fin n → Bool) (adv : AuthByzantineAdversary n Bool)
    (p c : Fin n) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    (authExecState (dolevStrongICProtocol n f) input adv r₁ p).extracted c ⊆
      (authExecState (dolevStrongICProtocol n f) input adv r₂ p).extracted c := by
  induction hr with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    intro v hv
    rw [authExecState]
    dsimp only [dolevStrongICProtocol]
    exact Finset.mem_union_left _ (ih hv)

private theorem dsIC_toRelay_valid (input : Fin n → Bool) (adv : AuthByzantineAdversary n Bool) :
    ∀ (r : ℕ) (p : Fin n) (m : SignedMsg n Bool),
      m ∈ (authExecState (dolevStrongICProtocol n f) input adv r p).toRelay →
      ∃ c : Fin n, m.ValidChain c r := by
  intro r
  induction r with
  | zero =>
    intro p m hm
    rw [authExecState] at hm
    simp only [dolevStrongICProtocol, Finset.mem_singleton] at hm
    subst hm
    exact ⟨p, by simp, rfl, rfl⟩
  | succ r _ =>
    intro p m hm
    rw [authExecState] at hm
    dsimp only [dolevStrongICProtocol] at hm
    rcases Finset.mem_image.1 hm with ⟨m₀, hm₀, rfl⟩
    rcases Finset.mem_filter.1 hm₀ with ⟨hm₀v, hpnot⟩
    rcases Finset.mem_filter.1 hm₀v with ⟨_, c, hnodup, hlen, hlast⟩
    refine ⟨c, List.nodup_cons.2 ⟨hpnot, hnodup⟩, by simp [hlen], ?_⟩
    cases hsig : m₀.signers with
    | nil =>
      rw [hsig] at hlen
      simp at hlen
    | cons x xs =>
      rw [hsig] at hlast
      simpa [List.getLast?_cons_cons] using hlast

private theorem dsIC_extract_of_recv (input : Fin n → Bool) (adv : AuthByzantineAdversary n Bool)
    (r : ℕ) (p q c : Fin n) (m : SignedMsg n Bool)
    (hm : m ∈ (if q ∈ adv.faulty then adv.byzMsg r q p
      else (authExecState (dolevStrongICProtocol n f) input adv r q).toRelay))
    (hval : m.ValidChain c r) :
    m.val ∈ (authExecState (dolevStrongICProtocol n f) input adv (r + 1) p).extracted c := by
  rw [authExecState]
  dsimp only [dolevStrongICProtocol]
  apply Finset.mem_union_right
  refine Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨?_, hval⟩, rfl⟩
  exact Finset.mem_biUnion.2 ⟨q, Finset.mem_univ q, hm⟩

/-- The Dolev–Strong Interactive Consistency protocol obeys honest signature provenance. -/
theorem dolevStrongICProtocol_respectsSignatures (n f : ℕ) :
    RespectsSignatures (dolevStrongICProtocol n f) := by
  intro input adv r p q m _ hm
  cases r with
  | zero =>
    rw [authExecState] at hm
    simp only [dolevStrongICProtocol, Finset.mem_singleton] at hm
    subst hm
    exact Or.inl (Or.inr rfl)
  | succ r =>
    rw [authExecState] at hm
    dsimp only [dolevStrongICProtocol] at hm
    rcases Finset.mem_image.1 hm with ⟨m₀, hm₀, rfl⟩
    rcases Finset.mem_filter.1 hm₀ with ⟨hm₀v, _⟩
    rcases Finset.mem_filter.1 hm₀v with ⟨hm₀r, _⟩
    rcases Finset.mem_biUnion.1 hm₀r with ⟨q', _, hq'⟩
    exact Or.inr (Or.inr ⟨m₀.signers, rfl, r, Nat.lt_succ_self r, q', hq'⟩)

/-- **Dolev–Strong Interactive Consistency** (all `n` commanders in parallel, `f + 1` rounds,
valid for all `n f : ℕ`, non-vacuous for all `n ≥ f + 1`). -/
theorem dolevStrongIC_solvesAuthInteractiveConsistency (n f : ℕ) :
    SolvesAuthInteractiveConsistency (dolevStrongICProtocol n f) f where
  honest_provenance := dolevStrongICProtocol_respectsSignatures n f
  agreement := by
    intro input adv hf hunf p₁ p₂ hp₁ hp₂
    simp only [authExecOutput, dolevStrongICProtocol]
    funext c
    congr 1
    have hsub : ∀ {a b : Fin n}, a ∉ adv.faulty → b ∉ adv.faulty →
        ∀ r ≤ f + 1,
          (authExecState (dolevStrongICProtocol n f) input adv r a).extracted c ⊆
            (authExecState (dolevStrongICProtocol n f) input adv (f + 1) b).extracted c := by
      intro a b ha hb r hr
      induction r with
      | zero =>
        intro v hv
        rw [authExecState] at hv
        dsimp only [dolevStrongICProtocol] at hv
        by_cases hca : c = a
        · subst hca
          simp only [↓reduceIte, Finset.mem_singleton] at hv
          subst hv
          have hm0 : (⟨input c, [c]⟩ : SignedMsg n Bool) ∈
              (if c ∈ adv.faulty then adv.byzMsg 0 c b
               else (authExecState (dolevStrongICProtocol n f) input adv 0 c).toRelay) := by
            simp [ha, authExecState, dolevStrongICProtocol]
          have h1 := dsIC_extract_of_recv input adv 0 b c c ⟨input c, [c]⟩ hm0 ⟨by simp, rfl, rfl⟩
          exact dsIC_extracted_mono input adv b c (Nat.succ_le_succ (Nat.zero_le f)) h1
        · simp only [hca, ↓reduceIte, Finset.notMem_empty] at hv
      | succ r ih =>
        intro v hv
        rw [authExecState] at hv
        dsimp only [dolevStrongICProtocol] at hv
        rcases Finset.mem_union.1 hv with hprev | hnew
        · exact ih (by omega) hprev
        · rcases Finset.mem_image.1 hnew with ⟨m, hm, rfl⟩
          rcases Finset.mem_filter.1 hm with ⟨hmRecv, hmVal⟩
          rcases Finset.mem_biUnion.1 hmRecv with ⟨q, _, hmq⟩
          by_cases hq : q ∈ adv.faulty
          · simp only [hq, ↓reduceIte] at hmq
            by_cases hexHon : ∃ h ∈ m.signers, h ∉ adv.faulty
            · rcases hexHon with ⟨h, hhMem, hhF⟩
              obtain ⟨pref, rest, hsig⟩ := list_append_cons_of_mem hhMem
              obtain ⟨r', hr'le, p', hsent⟩ := hunf r q a m hq hmq h pref rest hhF hsig
              obtain ⟨c', hvc'⟩ := dsIC_toRelay_valid input adv r' h ⟨m.val, h :: rest⟩ hsent
              have hcEq : c' = c := by
                have hlast1 : (h :: rest).getLast? = some c' := hvc'.2.2
                have hlast2 : m.signers.getLast? = some c := hmVal.2.2
                rw [hsig, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil h rest)] at hlast2
                rw [hlast1] at hlast2
                exact Option.some.inj hlast2
              subst hcEq
              have hdeliv : (⟨m.val, h :: rest⟩ : SignedMsg n Bool) ∈
                  (if h ∈ adv.faulty then adv.byzMsg r' h b
                   else (authExecState (dolevStrongICProtocol n f) input adv r' h).toRelay) := by
                simp only [hhF, ↓reduceIte]
                exact hsent
              have hExt := dsIC_extract_of_recv input adv r' b h c' ⟨m.val, h :: rest⟩ hdeliv hvc'
              exact dsIC_extracted_mono input adv b c' (by omega) hExt
            · push Not at hexHon
              have hsubF : m.signers.toFinset ⊆ adv.faulty := fun s hs =>
                hexHon s (List.mem_toFinset.1 hs)
              have hlenLe : r + 1 ≤ f := by
                have hcard := Finset.card_le_card hsubF
                rw [List.toFinset_card_of_nodup hmVal.1, hmVal.2.1] at hcard
                omega
              have haNot : a ∉ m.signers := fun hmem => ha (hexHon a hmem)
              have hInRelay : (⟨m.val, a :: m.signers⟩ : SignedMsg n Bool) ∈
                  (authExecState (dolevStrongICProtocol n f) input adv (r + 1) a).toRelay := by
                rw [authExecState]
                dsimp only [dolevStrongICProtocol]
                refine Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ⟨c, hmVal⟩⟩, haNot⟩, rfl⟩
                exact Finset.mem_biUnion.2 ⟨q, Finset.mem_univ q, by simp [hq, hmq]⟩
              have hvalNext : (⟨m.val, a :: m.signers⟩ : SignedMsg n Bool).ValidChain c (r + 1) := by
                refine ⟨List.nodup_cons.2 ⟨haNot, hmVal.1⟩, by simp [hmVal.2.1], ?_⟩
                cases hsig : m.signers with
                | nil =>
                  have := hmVal.2.1
                  rw [hsig] at this
                  simp at this
                | cons x xs =>
                  have := hmVal.2.2
                  rw [hsig] at this
                  simpa [List.getLast?_cons_cons] using this
              have hdeliv : (⟨m.val, a :: m.signers⟩ : SignedMsg n Bool) ∈
                  (if a ∈ adv.faulty then adv.byzMsg (r + 1) a b
                   else (authExecState (dolevStrongICProtocol n f) input adv (r + 1) a).toRelay) := by
                simp [ha, hInRelay]
              have hExt := dsIC_extract_of_recv input adv (r + 1) b a c _ hdeliv hvalNext
              exact dsIC_extracted_mono input adv b c (by omega) hExt
          · simp only [hq, ↓reduceIte] at hmq
            have hdeliv : m ∈ (if q ∈ adv.faulty then adv.byzMsg r q b
              else (authExecState (dolevStrongICProtocol n f) input adv r q).toRelay) := by
              simp only [hq, ↓reduceIte]
              exact hmq
            have hExt := dsIC_extract_of_recv input adv r b q c m hdeliv hmVal
            exact dsIC_extracted_mono input adv b c (by omega) hExt
    exact Finset.Subset.antisymm (hsub hp₁ hp₂ (f + 1) le_rfl) (hsub hp₂ hp₁ (f + 1) le_rfl)
  validity := by
    intro input adv _ hunf c p hc _
    change dsDecideBool
      ((authExecState (dolevStrongICProtocol n f) input adv (f + 1) p).extracted c) = input c
    have hvalEq : ∀ r (q : Fin n),
        (∀ m ∈ (authExecState (dolevStrongICProtocol n f) input adv r q).toRelay,
          m.signers.getLast? = some c → m.val = input c) ∧
        (∀ v ∈ (authExecState (dolevStrongICProtocol n f) input adv r q).extracted c,
          v = input c) := by
      intro r
      induction r with
      | zero =>
        intro q
        rw [authExecState]
        dsimp only [dolevStrongICProtocol]
        constructor
        · intro m hm hlast
          simp only [Finset.mem_singleton] at hm
          subst hm
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          rfl
        · intro v hv
          by_cases hcq : c = q
          · subst hcq; simp at hv; exact hv
          · simp [hcq] at hv
      | succ r ih =>
        intro q
        have hvalidVal : ∀ m : SignedMsg n Bool,
            m ∈ (Finset.univ.biUnion fun s =>
              if s ∈ adv.faulty then adv.byzMsg r s q
              else (authExecState (dolevStrongICProtocol n f) input adv r s).toRelay) →
            m.ValidChain c r → m.val = input c := by
          intro m hmRecv hmVal
          rcases Finset.mem_biUnion.1 hmRecv with ⟨s, _, hms⟩
          by_cases hs : s ∈ adv.faulty
          · simp only [hs, ↓reduceIte] at hms
            obtain ⟨pref, hsig⟩ := list_dropLast_append_singleton_of_getLast? hmVal.2.2
            obtain ⟨r', _, _, hsent⟩ := hunf r s q m hs hms c pref [] hc hsig
            obtain ⟨c', hvc'⟩ := dsIC_toRelay_valid input adv r' c ⟨m.val, [c]⟩ hsent
            have hr'0 : r' = 0 := by
              have := hvc'.2.1
              simp at this
              omega
            subst hr'0
            rw [authExecState] at hsent
            simp [dolevStrongICProtocol] at hsent
            exact hsent
          · simp only [hs, ↓reduceIte] at hms
            exact (ih s).1 m hms hmVal.2.2
        constructor
        · intro m hm hlast
          rw [authExecState] at hm
          dsimp only [dolevStrongICProtocol] at hm
          rcases Finset.mem_image.1 hm with ⟨m₀, hm₀, rfl⟩
          rcases Finset.mem_filter.1 hm₀ with ⟨hm₀v, _⟩
          rcases Finset.mem_filter.1 hm₀v with ⟨hm₀r, c', hm₀val⟩
          have hcEq : c' = c := by
            cases hsig : m₀.signers with
            | nil =>
              have := hm₀val.2.1
              rw [hsig] at this
              simp at this
            | cons x xs =>
              have h1 := hm₀val.2.2
              rw [hsig] at h1
              simp only [hsig, List.getLast?_cons_cons] at hlast
              rw [h1] at hlast
              exact Option.some.inj hlast
          subst hcEq
          exact hvalidVal m₀ hm₀r hm₀val
        · intro v hv
          rw [authExecState] at hv
          dsimp only [dolevStrongICProtocol] at hv
          rcases Finset.mem_union.1 hv with hprev | hnew
          · exact (ih q).2 v hprev
          · rcases Finset.mem_image.1 hnew with ⟨m₀, hm₀, rfl⟩
            rcases Finset.mem_filter.1 hm₀ with ⟨hm₀r, hm₀val⟩
            exact hvalidVal m₀ hm₀r hm₀val
    have hEq : (authExecState (dolevStrongICProtocol n f) input adv (f + 1) p).extracted c =
        {input c} := by
      apply Finset.ext
      intro v
      simp only [Finset.mem_singleton]
      constructor
      · exact (hvalEq (f + 1) p).2 v
      · rintro rfl
        have hm0 : (⟨input c, [c]⟩ : SignedMsg n Bool) ∈
            (if c ∈ adv.faulty then adv.byzMsg 0 c p
             else (authExecState (dolevStrongICProtocol n f) input adv 0 c).toRelay) := by
          simp [hc, authExecState, dolevStrongICProtocol]
        have h1 := dsIC_extract_of_recv input adv 0 p c c ⟨input c, [c]⟩ hm0 ⟨by simp, rfl, rfl⟩
        exact dsIC_extracted_mono input adv p c (Nat.succ_le_succ (Nat.zero_le f)) h1
    rw [hEq]
    exact dsDecideBool_singleton (input c)

/-- **Multi-Input Authenticated Byzantine Agreement for `n ≥ 2f + 1`**:
Running `n` parallel Dolev–Strong broadcasts and taking `strictMajority` solves full multi-input
Strong-Validity Byzantine Agreement in `f + 1` rounds for every `n ≥ 2 * f + 1` (breaking the
unauthenticated `n ≥ 3 * f + 1` barrier whenever `2 * f + 1 ≤ n ≤ 3 * f`). -/
theorem dolevStrongBA_solvesAuthByzantineAgreement {n f : ℕ} (hn : 2 * f + 1 ≤ n) :
    SolvesAuthByzantineAgreement (dolevStrongBAProtocol n f) f := by
  have hstate : ∀ input adv r p,
      authExecState (dolevStrongBAProtocol n f) input adv r p =
        authExecState (dolevStrongICProtocol n f) input adv r p := by
    intro input adv r
    induction r with
    | zero => intro p; rfl
    | succ r ih =>
      intro p
      change (dolevStrongICProtocol n f).update r p
          (authExecState (dolevStrongBAProtocol n f) input adv r p)
          (fun q => if q ∈ adv.faulty then adv.byzMsg r q p
            else (dolevStrongICProtocol n f).send r q p
              (authExecState (dolevStrongBAProtocol n f) input adv r q)) =
        (dolevStrongICProtocol n f).update r p
          (authExecState (dolevStrongICProtocol n f) input adv r p)
          (fun q => if q ∈ adv.faulty then adv.byzMsg r q p
            else (dolevStrongICProtocol n f).send r q p
              (authExecState (dolevStrongICProtocol n f) input adv r q))
      rw [ih p]
      congr 1
      funext q
      by_cases hq : q ∈ adv.faulty
      · simp [hq]
      · simp [hq, ih q]
  have hIC := dolevStrongIC_solvesAuthInteractiveConsistency n f
  refine ⟨?_, ?_, ?_⟩
  · intro input adv r p q m hp hm
    have hmIC : m ∈ (dolevStrongICProtocol n f).send r p q
        (authExecState (dolevStrongICProtocol n f) input adv r p) := by
      change m ∈ (dolevStrongICProtocol n f).send r p q
        (authExecState (dolevStrongBAProtocol n f) input adv r p) at hm
      rwa [hstate] at hm
    rcases dolevStrongICProtocol_respectsSignatures n f input adv r p q m hp hmIC with
      htriv | ⟨r', hr', q', hdel⟩ | ⟨rest, hcons, r', hr', q', hdel⟩
    · exact Or.inl htriv
    · refine Or.inr (Or.inl ⟨r', hr', q', ?_⟩)
      dsimp only [authDelivered] at hdel ⊢
      split_ifs at hdel ⊢ with hq'
      · exact hdel
      · change m ∈ (dolevStrongICProtocol n f).send r' q' p
          (authExecState (dolevStrongBAProtocol n f) input adv r' q')
        rwa [hstate]
    · refine Or.inr (Or.inr ⟨rest, hcons, r', hr', q', ?_⟩)
      dsimp only [authDelivered] at hdel ⊢
      split_ifs at hdel ⊢ with hq'
      · exact hdel
      · change ⟨m.val, rest⟩ ∈ (dolevStrongICProtocol n f).send r' q' p
          (authExecState (dolevStrongBAProtocol n f) input adv r' q')
        rwa [hstate]
  · intro input adv hf hunf p₁ p₂ hp₁ hp₂
    have hunfIC : IsUnforgeable (dolevStrongICProtocol n f) input adv := by
      intro r q p m hq hm h pref rest hh hsig
      obtain ⟨r', hr', p', hsent⟩ := hunf r q p m hq hm h pref rest hh hsig
      change ⟨m.val, h :: rest⟩ ∈ (dolevStrongICProtocol n f).send r' h p'
        (authExecState (dolevStrongBAProtocol n f) input adv r' h) at hsent
      rw [hstate] at hsent
      exact ⟨r', hr', p', hsent⟩
    have ha := hIC.agreement input adv hf hunfIC p₁ p₂ hp₁ hp₂
    change strictMajority Finset.univ
        (fun c => dsDecideBool ((authExecState (dolevStrongBAProtocol n f) input adv (f + 1) p₁).extracted c)) =
      strictMajority Finset.univ
        (fun c => dsDecideBool ((authExecState (dolevStrongBAProtocol n f) input adv (f + 1) p₂).extracted c))
    simp only [hstate]
    apply strictMajority_congr
    intro c _
    exact congrFun ha c
  · intro input adv v hf hunf hval p hp
    have hunfIC : IsUnforgeable (dolevStrongICProtocol n f) input adv := by
      intro r q p' m hq hm h pref rest hh hsig
      obtain ⟨r', hr', p'', hsent⟩ := hunf r q p' m hq hm h pref rest hh hsig
      change ⟨m.val, h :: rest⟩ ∈ (dolevStrongICProtocol n f).send r' h p''
        (authExecState (dolevStrongBAProtocol n f) input adv r' h) at hsent
      rw [hstate] at hsent
      exact ⟨r', hr', p'', hsent⟩
    change strictMajority Finset.univ
      (fun c => dsDecideBool ((authExecState (dolevStrongBAProtocol n f) input adv (f + 1) p).extracted c)) = v
    simp only [hstate]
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
    have hv := hIC.validity input adv hf hunfIC c p hcF hp
    change dsDecideBool ((authExecState (dolevStrongICProtocol n f) input adv (f + 1) p).extracted c) =
      input c at hv
    rw [hv, hval c hcF]

end DSICProofs

/-- **Authenticated vs. Unauthenticated Feasibility Contrast (`n ≥ f + 1` vs. `n ≥ 3f + 1`)**:
For every `f ≥ 1` and `n` in the gap `f + 1 ≤ n ≤ 3 * f` (with `2 ≤ n`):
1. There is always at least one honest process (`∃ p, p ∉ adv.faulty`) whenever `adv.faulty.card ≤ f`.
2. Dolev–Strong solves authenticated `f`-Byzantine Broadcast (single-commander, for every `c`) and
   authenticated Interactive Consistency in `f + 1` rounds (both obeying `RespectsSignatures`).
3. No unauthenticated fixed-round deterministic synchronous protocol solves multi-input
   `f`-Byzantine Agreement.

Note: this theorem contrasts authenticated single-commander broadcast / interactive consistency
against unauthenticated multi-input agreement across the entire `f + 1 ≤ n ≤ 3 * f` regime; for
the direct same-task multi-input Strong-Validity Byzantine Agreement contrast at
`2 * f + 1 ≤ n ≤ 3 * f`, combine `dolevStrongBA_solvesAuthByzantineAgreement` with
`byzantine_agreement_lower_bound`. -/
theorem authenticated_breaks_unauthenticated_barrier {n f : ℕ}
    (hn2 : 2 ≤ n) (hf1 : 1 ≤ f) (hlow : f + 1 ≤ n) (hhigh : n ≤ 3 * f) (c : Fin n) :
    (∀ adv : AuthByzantineAdversary n Bool, adv.faulty.card ≤ f → ∃ p : Fin n, p ∉ adv.faulty) ∧
    SolvesAuthBroadcast (dolevStrongProtocol n f c false) c f ∧
    SolvesAuthInteractiveConsistency (dolevStrongICProtocol n f) f ∧
    (∀ (R : ℕ) (S M : Type*) (proto : SyncProtocol n R S M),
      ¬ SolvesByzantineAgreement proto f) := by
  refine ⟨?_, dolevStrong_solvesAuthBroadcast n f c false,
    dolevStrongIC_solvesAuthInteractiveConsistency n f, ?_⟩
  · intro adv hcard
    have hlt : adv.faulty.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨p, hp⟩
  · intro R S M proto hsol
    have hlb := byzantine_agreement_lower_bound hn2 hf1 proto hsol
    omega

end TruthMines.Core.Distributed.ByzantineAgreement
