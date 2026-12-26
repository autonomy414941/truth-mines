module

public import TruthMines.Results.ShannonCapacityComputability.PermutationConfig

/-!
# Exact Reversible-Automaton Capacity Equality on Arbitrary Finite Simple Graphs

Resolves the general reversible-capacity open problem of Alexander Meiburg,
*"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`, Section 5) — *"whether reversible regular
languages achieve the full Shannon capacity"* — affirmatively for **every** nonempty finite simple
graph `G` (without assuming vertex-transitivity):

* **`sccReversibleCapacity_eq_shannonCapacity`**, **`reversibleCapacity_eq_shannonCapacity`**, and
  **`meiburg_reversibleCapacity_eq_shannonCapacity`**:
  For every nonempty finite simple graph `G`,
  `sccReversibleCapacity G = reversibleCapacity G = shannonCapacity G`
  (`Θ_REV^{SCC}(G) = Θ_REV(G) = Θ(G)`), under both Meiburg's Section 3 strongly connected
  single-state Algorithm-1 normal form and the unrestricted Section 5 operational definition.

### Proof Overview

Given any block length `m ≥ 1` and any zero-error code `S ⊆ V(G^{\boxtimes m})` with `|S| ≥ 2`
(when `|S| ≤ 1`, a 1-state constant-symbol reversible DFA already achieves rate `1`), fix any scale
`s ≥ 1`, set `r = 2 ^ s` and `N = m * r`, and let `K = |validPartials S|` and
`ℓ = (s + m + m * K + 1) * (m * K)`. Using the symmetric-group coordinate-interleaving configuration
space and closed-form natural-number multiplicities `μ_d(cfg)` from `PermutationConfig.lean`:

1. **Zero-drop reversible `N`-step code layers**: At phase `0`, states are pairs `(cfg₀, idx)` with
   `cfg₀ ∈ initConfigFinset S r` and `idx < μ_N(cfg₀)`, of total cardinality `|Q₀| ≥ N!`. At
   intermediate code horizons `1 ≤ d < N`, states are pairs `(cfg, idx)` with
   `cfg ∈ configFinset S d` and `idx < μ_d(cfg)`. The multiplicity inequality
   `∑_{cfg : stepConfig x cfg = some cfg'} μ_{d+1}(cfg) ≤ μ_d(cfg')` provides partial injections on
   every symbol `x : V` preserving all valid transitions of every initial schedule `cfg₀`.
2. **Logarithmic binary-tree funnel (`ℓ = O(s)` steps)**: At `d = 0`, the unique configuration `∅`
   has multiplicity `μ_0(∅) ≤ (N + mK)! ≤ N! * (N + mK)^{mK} ≤ 2 ^ ℓ * N! ≤ 2 ^ ℓ * |Q₀|`, injecting
   into `Fin (2 ^ ℓ) × Q₀`. Over `ℓ` steps, reading two fixed distinct symbols `a₀ ≠ a₁` drains the
   `ℓ`-bit prefix one bit per step reversibly back to `Q₀`, so every `q₀ ∈ Q₀` initiates exactly
   `|S|^r` valid `(N + ℓ)`-letter cycles into `Q₀` forming an independent set of
   `G^{\boxtimes (N + ℓ)}`.
3. **Minimal sink-SCC trim and `s → ∞` limit**: Restricting to the bi-reachable component of a
   minimal-reachability anchor state `q₀ ∈ Q₀` yields a finite strongly connected reversible partial
   DFA with `accept = {init}` passing Algorithm 1 and achieving growth rate at least
   `(|S|^{2^s})^{1 / (m * 2^s + ℓ(s))} → |S|^{1/m}` as `s → ∞`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShannonCapacityComputability

open SimpleGraph Filter Classical TruthMines.Core.Combinatorics

noncomputable section

/-! ## Section 1: Universal lower bound `1 ≤ sccReversibleCapacity G` on nonempty graphs -/

/-- One-state reversible partial DFA accepting `{v₀}^*`. -/
def constSymbolDFA {V : Type*} [DecidableEq V] (v₀ : V) : ReversiblePartialDFA V 1 where
  step x _ := if x = v₀ then some 0 else none
  step_inj _ {_ _ _} _ _ := Subsingleton.elim _ _

theorem isStronglyConnected_constSymbolDFA {V : Type*} [DecidableEq V] (v₀ : V) :
    IsStronglyConnectedDFA (constSymbolDFA v₀) := by
  intro s t
  have hst : s = t := Subsingleton.elim s t
  subst hst
  exact ⟨[], rfl⟩

theorem passesAlgorithm1_constSymbolDFA {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v₀ : V) :
    PassesAlgorithm1 G (constSymbolDFA v₀) := by
  intro s g h hadj t₁ t₂ hg hh
  unfold constSymbolDFA at hg hh
  dsimp only at hg hh
  split_ifs at hg with hgv
  split_ifs at hh with hhv
  subst hgv
  subst hhv
  exact False.elim (G.ne_of_adj hadj rfl)

private theorem runList_constSymbolDFA_const {V : Type*} [DecidableEq V] (v₀ : V) :
    ∀ n : ℕ, runList (constSymbolDFA v₀) (List.replicate n v₀) 0 = some 0
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, runList_cons, constSymbolDFA, ↓reduceIte, Option.bind]
      exact runList_constSymbolDFA_const v₀ n

/-- Every nonempty finite simple graph satisfies `1 ≤ sccReversibleCapacity G`. -/
theorem one_le_sccReversibleCapacity {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    (1 : ℝ) ≤ sccReversibleCapacity G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let M := constSymbolDFA v₀
  let A := singleStateAutomaton M 0
  have hmem_score : growthRate A ∈ sccReversibleGrowthScoreSet G :=
    ⟨1, M, 0, isStronglyConnected_constSymbolDFA v₀,
      passesAlgorithm1_constSymbolDFA G v₀, rfl⟩
  refine le_trans ?_ (le_csSup (bddAbove_sccReversibleGrowthScoreSet G) hmem_score)
  apply Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_wordRate A)
  rw [Filter.frequently_atTop]
  intro b
  let n : ℕ := b + 1
  have hf_acc : (fun _ : Fin n => v₀) ∈ acceptedWords A n := by
    rw [mem_acceptedWords_iff]
    refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
    unfold runWord
    have hof : ∀ m : ℕ, List.ofFn (fun _ : Fin m => v₀) = List.replicate m v₀ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [List.ofFn_succ, List.replicate_succ, ih]
    rw [hof n]
    exact runList_constSymbolDFA_const v₀ n
  have hpos : 1 ≤ (acceptedWords A n).card := Finset.card_pos.mpr ⟨_, hf_acc⟩
  refine ⟨n, Nat.le_succ b, ?_⟩
  unfold wordRate
  calc
    (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by simp
    _ ≤ ((acceptedWords A n).card : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
        Real.rpow_le_rpow zero_le_one (by exact_mod_cast hpos) (by positivity)

/-! ## Section 2: Generic SCC trimming for periodic `TypedReversibleAutomaton`s -/

/-- Directed reachability in a `TypedReversibleAutomaton`. -/
def TypedReach {V Q : Type*} (T : TypedReversibleAutomaton V Q) (s t : Q) : Prop :=
  ∃ w : List V, T.runList w s = some t

theorem typedReach_refl {V Q : Type*} (T : TypedReversibleAutomaton V Q) (s : Q) :
    TypedReach T s s :=
  ⟨[], rfl⟩

private theorem typedReach_trans {V Q : Type*} {T : TypedReversibleAutomaton V Q}
    {a b c : Q} (hab : TypedReach T a b) (hbc : TypedReach T b c) :
    TypedReach T a c := by
  rcases hab with ⟨w₁, hw₁⟩
  rcases hbc with ⟨w₂, hw₂⟩
  refine ⟨w₁ ++ w₂, ?_⟩
  rw [T.runList_append, hw₁]
  exact hw₂

/-- Mutual reachability with `q₀` in `T`. -/
def IsTypedBiReach {V Q : Type*} (T : TypedReversibleAutomaton V Q) (q₀ q : Q) : Prop :=
  TypedReach T q₀ q ∧ TypedReach T q q₀

/-- Subtype of states mutually reachable with `q₀` in `T`. -/
def TypedBiReachState {V Q : Type*} (T : TypedReversibleAutomaton V Q) (q₀ : Q) : Type _ :=
  { q : Q // IsTypedBiReach T q₀ q }

noncomputable instance fintypeTypedBiReachState {V Q : Type*} [Fintype Q]
    (T : TypedReversibleAutomaton V Q) (q₀ : Q) :
    Fintype (TypedBiReachState T q₀) :=
  open Classical in Subtype.fintype (fun q => IsTypedBiReach T q₀ q)

/-- Restriction of `T` to the strongly connected component of `q₀`, with `init = q₀` and
single accepting state `q₀`. -/
def typedBiReachAutomaton {V Q : Type*} (T : TypedReversibleAutomaton V Q) (q₀ : Q) :
    TypedReversibleAutomaton V (TypedBiReachState T q₀) :=
  open Classical in
  { step := fun X q =>
      match T.step X q.1 with
      | none => none
      | some q' => if h : IsTypedBiReach T q₀ q' then some ⟨q', h⟩ else none
    step_inj := by
      intro X q₁ q₂ tgt h₁ h₂
      cases hs₁ : T.step X q₁.1 with
      | none => simp [hs₁] at h₁
      | some q₁' =>
          cases hs₂ : T.step X q₂.1 with
          | none => simp [hs₂] at h₂
          | some q₂' =>
              simp only [hs₁] at h₁
              simp only [hs₂] at h₂
              split_ifs at h₁ with hb₁
              split_ifs at h₂ with hb₂
              have hq' : q₁' = q₂' :=
                congrArg Subtype.val ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
              subst hq'
              exact Subtype.ext (T.step_inj X hs₁ hs₂)
    init := ⟨q₀, typedReach_refl T q₀, typedReach_refl T q₀⟩
    accept := fun q => q.1 = q₀ }

private theorem typedBiReach_runList_iff {V Q : Type*}
    (T : TypedReversibleAutomaton V Q) (q₀ : Q) :
    ∀ (w : List V) (s t : TypedBiReachState T q₀),
      (typedBiReachAutomaton T q₀).runList w s = some t ↔
        T.runList w s.1 = some t.1
  | [], s, t => by
      simp only [TypedReversibleAutomaton.runList, Option.some.injEq]
      exact Subtype.ext_iff
  | X :: w, s, t => by
      simp only [TypedReversibleAutomaton.runList]
      constructor
      · intro h
        dsimp only [typedBiReachAutomaton] at h
        cases hs : T.step X s.1 with
        | none => simp [hs] at h
        | some q' =>
            simp only [hs] at h
            split_ifs at h with hbi
            · dsimp only [Option.bind] at h
              exact (typedBiReach_runList_iff T q₀ w ⟨q', hbi⟩ t).mp h
            · nomatch h
      · intro h
        cases hs : T.step X s.1 with
        | none => rw [hs] at h; nomatch h
        | some q' =>
            rw [hs] at h
            dsimp only [Option.bind] at h
            have hstep_reach : TypedReach T s.1 q' :=
              ⟨[X], by simp [TypedReversibleAutomaton.runList, hs]⟩
            have hbi : IsTypedBiReach T q₀ q' :=
              ⟨typedReach_trans s.2.1 hstep_reach, typedReach_trans ⟨w, h⟩ t.2.2⟩
            dsimp only [typedBiReachAutomaton]
            simp only [hs, hbi, ↓reduceDIte, Option.bind]
            exact (typedBiReach_runList_iff T q₀ w ⟨q', hbi⟩ t).mpr h

private theorem typedBiReach_toFin_eq_singleState {V Q : Type*} [Fintype Q]
    (T : TypedReversibleAutomaton V Q) (q₀ : Q) :
    let T_bi := typedBiReachAutomaton T q₀
    let e := Fintype.equivFin (TypedBiReachState T q₀)
    T_bi.toFinAutomaton e = singleStateAutomaton (T_bi.toFinAutomaton e).dfa (e T_bi.init) := by
  intro T_bi e
  cases hA : T_bi.toFinAutomaton e with
  | mk dfa init accept =>
      have hinit : init = e T_bi.init := (congrArg ReversibleGraphAutomaton.init hA).symm
      subst hinit
      have hdfa : dfa = (T_bi.toFinAutomaton e).dfa :=
        (congrArg ReversibleGraphAutomaton.dfa hA).symm
      subst hdfa
      unfold singleStateAutomaton
      congr 1
      have hacc : accept = Finset.univ.filter (fun i => T_bi.accept (e.symm i)) :=
        (congrArg ReversibleGraphAutomaton.accept hA).symm
      rw [hacc]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        have hq : e.symm i = T_bi.init := Subtype.ext hi
        rw [← hq, Equiv.apply_symm_apply]
      · rintro rfl
        rw [Equiv.symm_apply_apply]
        rfl

private theorem typedBiReach_isStronglyConnectedDFA {V Q : Type*} [Fintype Q]
    (T : TypedReversibleAutomaton V Q) (q₀ : Q) :
    let T_bi := typedBiReachAutomaton T q₀
    let e := Fintype.equivFin (TypedBiReachState T q₀)
    IsStronglyConnectedDFA (T_bi.toFinAutomaton e).dfa := by
  intro T_bi e i j
  let s := e.symm i
  let t := e.symm j
  rcases s.2.2 with ⟨w₁, hw₁⟩
  rcases t.2.1 with ⟨w₂, hw₂⟩
  refine ⟨w₁ ++ w₂, ?_⟩
  have hrun_T : T.runList (w₁ ++ w₂) s.1 = some t.1 := by
    rw [T.runList_append, hw₁]
    exact hw₂
  have hrun_bi : T_bi.runList (w₁ ++ w₂) s = some t :=
    (typedBiReach_runList_iff T q₀ (w₁ ++ w₂) s t).mpr hrun_T
  have hfin := T_bi.runList_toFinAutomaton e (w₁ ++ w₂) s
  simp only [s, t, Equiv.apply_symm_apply] at hfin hrun_bi
  rw [hfin, hrun_bi]
  simp

private theorem bernoulli_pow_gen {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ N : ℕ, 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N
  | 0 => by simp
  | N + 1 => by
      have ih := bernoulli_pow_gen hδ N
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hnn : 0 ≤ (N : ℝ) * (δ * δ) := by positivity
      nlinarith

private theorem rem_runList {V Q : Type*} {T : TypedReversibleAutomaton V Q}
    {L : ℕ} {rem : Q → Fin L}
    (hrem_step : ∀ (x : V) (q q' : Q), T.step x q = some q' →
      ((rem q').val + 1) % L = (rem q).val) :
    ∀ (w : List V) {s t : Q}, T.runList w s = some t →
      ((rem t).val + w.length) % L = (rem s).val
  | [], s, t, h => by
      have hts : t = s := (Option.some.inj h).symm
      subst hts
      simpa using Nat.mod_eq_of_lt (rem t).isLt
  | x :: ws, s, t, h => by
      dsimp only [TypedReversibleAutomaton.runList] at h
      cases hs : T.step x s with
      | none => rw [hs] at h; nomatch h
      | some u =>
          rw [hs] at h
          dsimp only [Option.bind] at h
          have ih := rem_runList hrem_step ws h
          have h1 : ((rem t).val + (x :: ws).length) % L =
              (((rem t).val + ws.length) % L + 1 % L) % L := by
            have ha : (rem t).val + (x :: ws).length = ((rem t).val + ws.length) + 1 := by
              simp [Nat.add_assoc]
            rw [ha, Nat.add_mod]
          have h2 : ((rem u).val + 1) % L = ((rem u).val % L + 1 % L) % L :=
            Nat.add_mod _ _ _
          rw [Nat.mod_eq_of_lt (rem u).isLt] at h2
          rw [h1, ih, ← h2, hrem_step x s u hs]

/-- **Generic Periodic SCC-Trimming Lower Bound**:
If a finite-state `TypedReversibleAutomaton` `T` carries a countdown `rem : Q → Fin L` (`L > 0`)
such that the phase-`0` anchor slice `Q₀ = {q | (rem q).val = 0}` is nonempty and every `q ∈ Q₀`
initiates at least `M ≥ 1` valid `L`-letter cycles forming an independent set in `strongPower G L`,
then `M^{1/L} ≤ sccReversibleCapacity G`. -/
theorem rpow_le_sccReversibleCapacity_of_periodicTyped
    {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    {G : SimpleGraph V} (T : TypedReversibleAutomaton V Q)
    {L : ℕ} (hL : 0 < L) {M : ℕ} (hM : 1 ≤ M)
    (rem : Q → Fin L)
    (hrem_step : ∀ (x : V) (q q' : Q), T.step x q = some q' →
      ((rem q').val + 1) % L = (rem q).val)
    (hQ₀_ne : (Finset.univ.filter fun q : Q => (rem q).val = 0).Nonempty)
    (hcycle_indep : ∀ q : Q, (rem q).val = 0 →
      (strongPower G L).IsIndepSet
        {u : Fin L → V | ∃ q' : Q, (rem q').val = 0 ∧ T.runWord u q = some q'})
    (hcycle_card : ∀ q : Q, (rem q).val = 0 →
      M ≤ (Finset.univ.filter fun u : Fin L → V =>
        ∃ q' : Q, (rem q').val = 0 ∧ T.runWord u q = some q').card) :
    (M : ℝ) ^ ((1 : ℝ) / (L : ℝ)) ≤ sccReversibleCapacity G := by
  let Q₀ : Finset Q := Finset.univ.filter fun q : Q => (rem q).val = 0
  have hmem_Q₀ : ∀ q : Q, q ∈ Q₀ ↔ (rem q).val = 0 := by
    intro q; simp [Q₀]
  have hQ₀_after_L : ∀ {q q' : Q}, (rem q).val = 0 →
      ∀ u : Fin L → V, T.runWord u q = some q' → (rem q').val = 0 := by
    intro q q' hq u hrun
    have hr := rem_runList hrem_step (List.ofFn u) hrun
    simp only [List.length_ofFn, hq, Nat.add_mod_right, Nat.mod_eq_of_lt (rem q').isLt] at hr
    exact hr
  have hmod_of_Q₀ : ∀ {n : ℕ} {q q' : Q}, (rem q).val = 0 → (rem q').val = 0 →
      ∀ f : Fin n → V, T.runWord f q = some q' → n % L = 0 := by
    intro n q q' hq hq' f hrun
    have hr := rem_runList hrem_step (List.ofFn f) hrun
    simpa [hq, hq'] using hr
  -- Multi-block zero-error uniqueness from any anchor state `q ∈ Q₀`
  have hmulti_eq : ∀ (B : ℕ) {q : Q}, (rem q).val = 0 →
      ∀ {w₁ w₂ : Fin (B * L) → V} {q₁ q₂ : Q},
        (rem q₁).val = 0 → (rem q₂).val = 0 →
        T.runWord w₁ q = some q₁ → T.runWord w₂ q = some q₂ →
        (∀ i : Fin (B * L), w₁ i = w₂ i ∨ G.Adj (w₁ i) (w₂ i)) →
        w₁ = w₂ := by
    intro B
    induction B with
    | zero =>
        intro _ _ w₁ w₂ _ _ _ _ _ _ _
        funext i
        exact Fin.elim0 (Fin.cast (Nat.zero_mul L) i)
    | succ B ih =>
        intro q hq w₁ w₂ q₁ q₂ hq₁ hq₂ hr₁ hr₂ hconf
        have hBL : (B + 1) * L = B * L + L := Nat.succ_mul B L
        let u₁ : Fin L → V := fun i => w₁ ⟨i.val, by have := i.isLt; omega⟩
        let v₁ : Fin (B * L) → V := fun j => w₁ ⟨L + j.val, by have := j.isLt; omega⟩
        let u₂ : Fin L → V := fun i => w₂ ⟨i.val, by have := i.isLt; omega⟩
        let v₂ : Fin (B * L) → V := fun j => w₂ ⟨L + j.val, by have := j.isLt; omega⟩
        have hsplit : ∀ w : Fin ((B + 1) * L) → V,
            List.ofFn w =
              List.ofFn (fun i : Fin L => w ⟨i.val, by have := i.isLt; omega⟩) ++
                List.ofFn (fun j : Fin (B * L) => w ⟨L + j.val, by have := j.isLt; omega⟩) := by
          intro w
          apply List.ext_getElem
          · simp; ring
          · intro k hk₁ hk₂
            simp only [List.getElem_ofFn]
            by_cases hk : k < L
            · rw [List.getElem_append_left (by simpa using hk), List.getElem_ofFn]
            · have hge : L ≤ k := Nat.le_of_not_lt hk
              rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn]
              congr 1
              ext
              simp [Nat.add_sub_of_le hge]
        have hrun₁ : (T.runWord u₁ q).bind (T.runWord v₁) = some q₁ := by
          unfold TypedReversibleAutomaton.runWord at hr₁ ⊢
          rw [hsplit w₁, T.runList_append] at hr₁
          exact hr₁
        have hrun₂ : (T.runWord u₂ q).bind (T.runWord v₂) = some q₂ := by
          unfold TypedReversibleAutomaton.runWord at hr₂ ⊢
          rw [hsplit w₂, T.runList_append] at hr₂
          exact hr₂
        cases hm₁ : T.runWord u₁ q with
        | none => rw [hm₁] at hrun₁; nomatch hrun₁
        | some m₁ =>
            cases hm₂ : T.runWord u₂ q with
            | none => rw [hm₂] at hrun₂; nomatch hrun₂
            | some m₂ =>
                rw [hm₁, Option.bind] at hrun₁
                rw [hm₂, Option.bind] at hrun₂
                have hm₁_0 : (rem m₁).val = 0 := hQ₀_after_L hq u₁ hm₁
                have hm₂_0 : (rem m₂).val = 0 := hQ₀_after_L hq u₂ hm₂
                have hu_eq : u₁ = u₂ := by
                  by_contra hu_ne
                  have hind := hcycle_indep q hq
                  rw [isIndepSet_iff] at hind
                  exact hind ⟨m₁, hm₁_0, hm₁⟩ ⟨m₂, hm₂_0, hm₂⟩ hu_ne
                    ⟨hu_ne, fun i => hconf ⟨i.val, by have := i.isLt; omega⟩⟩
                have hm_eq : m₁ = m₂ := by
                  rw [hu_eq] at hm₁
                  exact Option.some.inj (hm₁.symm.trans hm₂)
                subst hm_eq
                have hv_eq : v₁ = v₂ :=
                  ih hm₁_0 hq₁ hq₂ hrun₁ hrun₂ fun j =>
                    hconf ⟨L + j.val, by have := j.isLt; omega⟩
                funext k
                by_cases hk : k.val < L
                · exact congrFun hu_eq ⟨k.val, hk⟩
                · have hge : L ≤ k.val := Nat.le_of_not_lt hk
                  have hk_sub : k.val - L < B * L := by
                    have hlt : k.val < (B + 1) * L := k.isLt
                    omega
                  have hv_k := congrFun hv_eq ⟨k.val - L, hk_sub⟩
                  dsimp only [v₁, v₂] at hv_k
                  have hidx : (⟨L + (k.val - L), by omega⟩ : Fin ((B + 1) * L)) = k := by
                    ext; simp [Nat.add_sub_of_le hge]
                  simpa [hidx] using hv_k
  -- Multi-block accepted word count `≥ M ^ B` from any anchor state `q ∈ Q₀`
  have hmulti_card : ∀ (B : ℕ) {q : Q}, (rem q).val = 0 →
      M ^ B ≤ (Finset.univ.filter fun w : Fin (B * L) → V =>
        ∃ q' : Q, (rem q').val = 0 ∧ T.runWord w q = some q').card := by
    intro B
    induction B with
    | zero =>
        intro q hq
        rw [pow_zero]
        let w₀ : Fin (0 * L) → V := fun i => Fin.elim0 (Fin.cast (Nat.zero_mul L) i)
        refine Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        refine ⟨q, hq, ?_⟩
        unfold TypedReversibleAutomaton.runWord
        have hnil : List.ofFn w₀ = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp
        rw [hnil]
        rfl
    | succ B ih =>
        intro q hq
        let U := Finset.univ.filter fun u : Fin (B * L) → V =>
          ∃ m : Q, (rem m).val = 0 ∧ T.runWord u q = some m
        have hU_card : M ^ B ≤ U.card := ih hq
        let endM : ∀ u : Fin (B * L) → V, u ∈ U → Q :=
          fun u hu => Classical.choose (Finset.mem_filter.mp hu).2
        have hendM_spec : ∀ (u : Fin (B * L) → V) (hu : u ∈ U),
            (rem (endM u hu)).val = 0 ∧ T.runWord u q = some (endM u hu) :=
          fun u hu => Classical.choose_spec (Finset.mem_filter.mp hu).2
        let VSet : (Fin (B * L) → V) → Finset (Fin L → V) := fun u =>
          if hu : u ∈ U then
            Finset.univ.filter fun v : Fin L → V =>
              ∃ q' : Q, (rem q').val = 0 ∧ T.runWord v (endM u hu) = some q'
          else ∅
        have hVSet_card : ∀ u ∈ U, M ≤ (VSet u).card := by
          intro u hu
          dsimp only [VSet]
          rw [dite_eq_left hu]
          exact hcycle_card (endM u hu) (hendM_spec u hu).1
        let Sig := U.sigma VSet
        have hSig_card : M ^ (B + 1) ≤ Sig.card := by
          calc
            M ^ (B + 1) = M ^ B * M := pow_succ M B
            _ ≤ U.card * M := Nat.mul_le_mul_right M hU_card
            _ = ∑ _u ∈ U, M := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ U, (VSet u).card := Finset.sum_le_sum hVSet_card
            _ = Sig.card := (Finset.card_sigma U VSet).symm
        let eIdx : Fin ((B + 1) * L) ≃ Fin (B * L + L) :=
          finCongr (Nat.succ_mul B L)
        let joinFn : (Σ _ : Fin (B * L) → V, Fin L → V) → (Fin ((B + 1) * L) → V) :=
          fun p i => concatWords p.1 p.2 (eIdx i)
        have hjoin_inj : Function.Injective joinFn := by
          intro p₁ p₂ hEq
          rcases p₁ with ⟨u₁, v₁⟩
          rcases p₂ with ⟨u₂, v₂⟩
          have hcat : concatWords u₁ v₁ = concatWords u₂ v₂ := by
            funext k
            have hk := congrFun hEq (eIdx.symm k)
            simpa [joinFn] using hk
          have hu : u₁ = u₂ := by
            funext i
            have hi := congrFun hcat (Fin.castAdd L i)
            simpa using hi
          have hv : v₁ = v₂ := by
            funext j
            have hj := congrFun hcat (Fin.natAdd (B * L) j)
            simpa using hj
          subst hu; subst hv; rfl
        let Target := Finset.univ.filter fun w : Fin ((B + 1) * L) → V =>
          ∃ q' : Q, (rem q').val = 0 ∧ T.runWord w q = some q'
        have himg_sub : Sig.map ⟨joinFn, hjoin_inj⟩ ⊆ Target := by
          intro w hw
          rcases Finset.mem_map.mp hw with ⟨⟨u, v⟩, hmem, rfl⟩
          rcases Finset.mem_sigma.mp hmem with ⟨hu, hv⟩
          dsimp only [VSet] at hv
          rw [dite_eq_left hu] at hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨q', hq'_0, hrun_v⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q', hq'_0, ?_⟩
          have hof_eq : List.ofFn (joinFn ⟨u, v⟩) = List.ofFn (concatWords u v) := by
            apply List.ext_getElem
            · simp [Nat.succ_mul]
            · intro k hk₁ hk₂
              simp [joinFn, eIdx]
          unfold TypedReversibleAutomaton.runWord
          change T.runList (List.ofFn (joinFn ⟨u, v⟩)) q = some q'
          rw [hof_eq, ofFn_concatWords, T.runList_append]
          change (T.runWord u q).bind (T.runWord v) = some q'
          rw [(hendM_spec u hu).2, Option.bind, hrun_v]
        calc
          M ^ (B + 1) ≤ Sig.card := hSig_card
          _ = (Sig.map ⟨joinFn, hjoin_inj⟩).card := (Finset.card_map _).symm
          _ ≤ Target.card := Finset.card_le_card himg_sub
  -- Pick minimal-reachability anchor state `q₀ ∈ Q₀`
  let reachQ₀ : Q → Finset Q := fun q => Q₀.filter (fun q' => TypedReach T q q')
  rcases Finset.exists_min_image Q₀ (fun q => (reachQ₀ q).card) hQ₀_ne with
    ⟨q₀, hq₀_mem, hq₀_min⟩
  have hq₀_0 : (rem q₀).val = 0 := (hmem_Q₀ q₀).mp hq₀_mem
  have hret_reach : ∀ {q' : Q}, q' ∈ reachQ₀ q₀ → TypedReach T q' q₀ := by
    intro q' hq'
    rcases Finset.mem_filter.mp hq' with ⟨hq'_Q₀, hr_q₀_q'⟩
    have hsub : reachQ₀ q' ⊆ reachQ₀ q₀ := by
      intro q'' hq''
      rcases Finset.mem_filter.mp hq'' with ⟨hq''_Q₀, hr_q'_q''⟩
      exact Finset.mem_filter.mpr ⟨hq''_Q₀, typedReach_trans hr_q₀_q' hr_q'_q''⟩
    have heq : reachQ₀ q' = reachQ₀ q₀ :=
      Finset.eq_of_subset_of_card_le hsub (hq₀_min q' hq'_Q₀)
    have hself : q₀ ∈ reachQ₀ q₀ :=
      Finset.mem_filter.mpr ⟨hq₀_mem, typedReach_refl T q₀⟩
    rw [← heq] at hself
    exact (Finset.mem_filter.mp hself).2
  -- Build strongly connected normal-form reversible partial DFA around `q₀`
  let T_bi := typedBiReachAutomaton T q₀
  let e := Fintype.equivFin (TypedBiReachState T q₀)
  let M_scc := (T_bi.toFinAutomaton e).dfa
  let s₀ := e T_bi.init
  let A_scc := singleStateAutomaton M_scc s₀
  have hA_eq : T_bi.toFinAutomaton e = A_scc := typedBiReach_toFin_eq_singleState T q₀
  have hsc : IsStronglyConnectedDFA M_scc := typedBiReach_isStronglyConnectedDFA T q₀
  have hdist_scc : IsDistinguishable G A_scc := by
    intro n
    rw [isIndepSet_iff]
    intro f₁ hf₁ f₂ hf₂ hne hadj
    rw [Finset.mem_coe, ← hA_eq, TypedReversibleAutomaton.mem_acceptedWords_toFinAutomaton] at hf₁ hf₂
    rcases hf₁ with ⟨qf₁, hqf₁, hrf₁⟩
    rcases hf₂ with ⟨qf₂, hqf₂, hrf₂⟩
    have hqf₁' : qf₁ = T_bi.init := Subtype.ext hqf₁
    have hqf₂' : qf₂ = T_bi.init := Subtype.ext hqf₂
    subst hqf₁'; subst hqf₂'
    have hT₁ : T.runWord f₁ q₀ = some q₀ :=
      (typedBiReach_runList_iff T q₀ (List.ofFn f₁) T_bi.init T_bi.init).mp hrf₁
    have hT₂ : T.runWord f₂ q₀ = some q₀ :=
      (typedBiReach_runList_iff T q₀ (List.ofFn f₂) T_bi.init T_bi.init).mp hrf₂
    have hmod : n % L = 0 := hmod_of_Q₀ hq₀_0 hq₀_0 f₁ hT₁
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨B, hB⟩
    rw [mul_comm] at hB
    subst hB
    exact hne (hmulti_eq B hq₀_0 hq₀_0 hq₀_0 hT₁ hT₂ hadj.2)
  have hpass : PassesAlgorithm1 G M_scc :=
    (passesAlgorithm1_iff_isDistinguishable hsc s₀).mpr hdist_scc
  have hmem_score : growthRate A_scc ∈ sccReversibleGrowthScoreSet G :=
    ⟨Fintype.card (TypedBiReachState T q₀), M_scc, s₀, hsc, hpass, rfl⟩
  suffices hgrow : (M : ℝ) ^ ((1 : ℝ) / (L : ℝ)) ≤ growthRate A_scc by
    exact le_trans hgrow (le_csSup (bddAbove_sccReversibleGrowthScoreSet G) hmem_score)
  -- Pigeonhole over `RSet = reachQ₀ q₀` and Bernoulli tail bound
  let RSet := reachQ₀ q₀
  have hRSet_ne : RSet.Nonempty :=
    ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_mem, typedReach_refl T q₀⟩⟩
  let K_R : ℕ := RSet.card
  have hKR_pos : 0 < K_R := Finset.Nonempty.card_pos hRSet_ne
  let retList : Q → List V := fun q' =>
    if h : q' ∈ RSet then Classical.choose (hret_reach h) else []
  have hretList_spec : ∀ {q' : Q} (h : q' ∈ RSet),
      T.runList (retList q') q' = some q₀ := by
    intro q' h
    dsimp only [retList]
    rw [dite_eq_left h]
    exact Classical.choose_spec (hret_reach h)
  let L_max : ℕ := RSet.sup (fun q' => (retList q').length)
  have hpigeon : ∀ B : ℕ, ∃ ℓ' : ℕ, ℓ' ≤ L_max ∧
      M ^ B ≤ K_R * (acceptedWords A_scc (B * L + ℓ')).card := by
    intro B
    let W := Finset.univ.filter fun u : Fin (B * L) → V =>
      ∃ q' : Q, (rem q').val = 0 ∧ T.runWord u q₀ = some q'
    have hW_card : M ^ B ≤ W.card := hmulti_card B hq₀_0
    let endQ : ∀ u : Fin (B * L) → V, u ∈ W → Q :=
      fun u hu => Classical.choose (Finset.mem_filter.mp hu).2
    have hendQ_spec : ∀ (u : Fin (B * L) → V) (hu : u ∈ W),
        endQ u hu ∈ RSet ∧ T.runWord u q₀ = some (endQ u hu) := by
      intro u hu
      rcases Classical.choose_spec (Finset.mem_filter.mp hu).2 with ⟨hq'_0, hrun_u⟩
      refine ⟨Finset.mem_filter.mpr ⟨(hmem_Q₀ _).mpr hq'_0, ⟨List.ofFn u, hrun_u⟩⟩, hrun_u⟩
    let fib : Q → Finset (Fin (B * L) → V) := fun q' =>
      W.filter fun u => T.runWord u q₀ = some q'
    have hW_sub : W ⊆ RSet.biUnion fib := by
      intro u hu
      exact Finset.mem_biUnion.mpr ⟨endQ u hu, (hendQ_spec u hu).1,
        Finset.mem_filter.mpr ⟨hu, (hendQ_spec u hu).2⟩⟩
    rcases Finset.exists_max_image RSet (fun q' => (fib q').card) hRSet_ne with
      ⟨q', hq'_mem, hq'_max⟩
    have hcard_pigeon : M ^ B ≤ K_R * (fib q').card := by
      calc
        M ^ B ≤ W.card := hW_card
        _ ≤ (RSet.biUnion fib).card := Finset.card_le_card hW_sub
        _ ≤ ∑ x ∈ RSet, (fib x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ RSet, (fib q').card := Finset.sum_le_sum fun x hx => hq'_max x hx
        _ = K_R * (fib q').card := by simp [K_R]
    let rL := retList q'
    let ℓ' : ℕ := rL.length
    have hℓ'_le : ℓ' ≤ L_max := Finset.le_sup (f := fun x => (retList x).length) hq'_mem
    let rVec : Fin ℓ' → V := fun i => rL[i.val]'i.isLt
    have hrVec_ofFn : List.ofFn rVec = rL := by
      apply List.ext_getElem <;> simp [rVec, ℓ']
    let extFn : (Fin (B * L) → V) → (Fin (B * L + ℓ') → V) := fun u => concatWords u rVec
    have hext_inj : Function.Injective extFn := by
      intro u₁ u₂ h
      funext i
      have hi := congrFun h (Fin.castAdd ℓ' i)
      simpa [extFn] using hi
    have himg_sub : (fib q').map ⟨extFn, hext_inj⟩ ⊆ acceptedWords A_scc (B * L + ℓ') := by
      intro w hw
      rcases Finset.mem_map.mp hw with ⟨u, hu_fib, rfl⟩
      have hrun_u : T.runWord u q₀ = some q' := (Finset.mem_filter.mp hu_fib).2
      have hrun_r : T.runWord rVec q' = some q₀ := by
        unfold TypedReversibleAutomaton.runWord
        rw [hrVec_ofFn]
        exact hretList_spec hq'_mem
      have hrun_cat : T.runWord (extFn u) q₀ = some q₀ := by
        dsimp only [extFn]
        rw [T.runWord_concatWords, hrun_u, Option.bind, hrun_r]
      have hrun_bi : T_bi.runWord (extFn u) T_bi.init = some T_bi.init :=
        (typedBiReach_runList_iff T q₀ (List.ofFn (extFn u)) T_bi.init T_bi.init).mpr hrun_cat
      rw [← hA_eq, TypedReversibleAutomaton.mem_acceptedWords_toFinAutomaton]
      exact ⟨T_bi.init, rfl, hrun_bi⟩
    refine ⟨ℓ', hℓ'_le, le_trans hcard_pigeon (Nat.mul_le_mul_left K_R ?_)⟩
    calc
      (fib q').card = ((fib q').map ⟨extFn, hext_inj⟩).card := (Finset.card_map _).symm
      _ ≤ (acceptedWords A_scc (B * L + ℓ')).card := Finset.card_le_card himg_sub
  have hgrow_ge_one : (1 : ℝ) ≤ growthRate A_scc := by
    apply Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_wordRate A_scc)
    rw [Filter.frequently_atTop]
    intro b
    let B : ℕ := b + 1
    rcases hpigeon B with ⟨ℓ', _, hcardB⟩
    have hpos_acc : 1 ≤ (acceptedWords A_scc (B * L + ℓ')).card := by
      by_contra hlt1
      have hz : (acceptedWords A_scc (B * L + ℓ')).card = 0 := by omega
      rw [hz, Nat.mul_zero] at hcardB
      have hpow_pos : 1 ≤ M ^ B := Nat.one_le_pow B M hM
      omega
    refine ⟨B * L + ℓ', ?_, ?_⟩
    · calc
        b ≤ B := Nat.le_succ b
        _ = B * 1 := (Nat.mul_one B).symm
        _ ≤ B * L := Nat.mul_le_mul_left B hL
        _ ≤ B * L + ℓ' := Nat.le_add_right _ _
    · unfold wordRate
      calc
        (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / ((B * L + ℓ' : ℕ) : ℝ)) := by simp
        _ ≤ ((acceptedWords A_scc (B * L + ℓ')).card : ℝ) ^
              ((1 : ℝ) / ((B * L + ℓ' : ℕ) : ℝ)) :=
            Real.rpow_le_rpow zero_le_one (by exact_mod_cast hpos_acc) (by positivity)
  by_contra hlt_grow
  push Not at hlt_grow
  let target : ℝ := (M : ℝ) ^ ((1 : ℝ) / (L : ℝ))
  let r : ℝ := (growthRate A_scc + target) / 2
  have hr_gt_grow : growthRate A_scc < r := by dsimp [r]; linarith
  have hr_lt_target : r < target := by dsimp [r]; linarith
  have hr_ge_one : 1 ≤ r := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge_one
  have hrL_lt : r ^ L < (M : ℝ) := by
    have hpow_lt : r ^ L < target ^ L :=
      pow_lt_pow_left₀ hr_lt_target hr_pos.le hL.ne'
    have htarget_L : target ^ L = (M : ℝ) := by
      dsimp only [target]
      rw [← Real.rpow_natCast _ L, ← Real.rpow_mul (Nat.cast_nonneg _),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hL.ne'), Real.rpow_one]
    rwa [htarget_L] at hpow_lt
  have hrL_pos : 0 < r ^ L := pow_pos hr_pos L
  let q : ℝ := (M : ℝ) / (r ^ L)
  have hq_gt_one : 1 < q := (one_lt_div hrL_pos).mpr hrL_lt
  let δ : ℝ := q - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hq_gt_one
  have hr_le_grow : r ≤ growthRate A_scc := by
    apply Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_wordRate A_scc)
    rw [Filter.frequently_atTop]
    intro b
    let C : ℝ := (K_R : ℝ) * r ^ L_max
    let B : ℕ := max (b + 1) (Nat.ceil (C / δ))
    have hB_pos : 0 < B := lt_of_lt_of_le (Nat.succ_pos b) (le_max_left _ _)
    rcases hpigeon B with ⟨ℓ', hℓ'_le, hcardB⟩
    let n : ℕ := B * L + ℓ'
    have hn_pos : 0 < n := by
      have : 0 < B * L := Nat.mul_pos hB_pos hL
      omega
    have hn_ge_b : b ≤ n := by
      calc
        b ≤ b + 1 := Nat.le_succ b
        _ ≤ B := le_max_left _ _
        _ = B * 1 := (Nat.mul_one B).symm
        _ ≤ B * L := Nat.mul_le_mul_left B hL
        _ ≤ n := Nat.le_add_right _ _
    have hC_le_qB : C ≤ q ^ B := by
      have hceil : C / δ ≤ (B : ℝ) := by
        calc
          C / δ ≤ (Nat.ceil (C / δ) : ℝ) := Nat.le_ceil _
          _ ≤ (B : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      have hC_le_Bδ : C ≤ (B : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hceil
      have hbern : 1 + (B : ℝ) * δ ≤ (1 + δ) ^ B := bernoulli_pow_gen hδ_pos.le B
      have h1δ : 1 + δ = q := by dsimp [δ]; ring
      rw [h1δ] at hbern
      linarith
    have hKrn_le : (K_R : ℝ) * r ^ n ≤ (M : ℝ) ^ B := by
      have hr_ell : r ^ ℓ' ≤ r ^ L_max := pow_le_pow_right₀ hr_ge_one hℓ'_le
      have hrn_eq : r ^ n = (r ^ L) ^ B * r ^ ℓ' := by
        dsimp only [n]
        rw [pow_add, mul_comm B L, pow_mul]
      calc
        (K_R : ℝ) * r ^ n = (K_R : ℝ) * ((r ^ L) ^ B * r ^ ℓ') := by rw [hrn_eq]
        _ ≤ (K_R : ℝ) * ((r ^ L) ^ B * r ^ L_max) := by
            have hK_nn : (0 : ℝ) ≤ (K_R : ℝ) := Nat.cast_nonneg K_R
            have hrLB_nn : 0 ≤ (r ^ L) ^ B := pow_nonneg hrL_pos.le B
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hr_ell hrLB_nn) hK_nn
        _ = C * (r ^ L) ^ B := by dsimp [C]; ring
        _ ≤ q ^ B * (r ^ L) ^ B :=
            mul_le_mul_of_nonneg_right hC_le_qB (pow_nonneg hrL_pos.le B)
        _ = (q * r ^ L) ^ B := (mul_pow q (r ^ L) B).symm
        _ = (M : ℝ) ^ B := by
            have hqrL : q * r ^ L = (M : ℝ) := div_mul_cancel₀ _ hrL_pos.ne'
            rw [hqrL]
    have hrn_le_acc : r ^ n ≤ ((acceptedWords A_scc n).card : ℝ) := by
      have hcast : (M : ℝ) ^ B ≤ (K_R : ℝ) * ((acceptedWords A_scc n).card : ℝ) := by
        exact_mod_cast hcardB
      have hKR_posR : (0 : ℝ) < (K_R : ℝ) := Nat.cast_pos.mpr hKR_pos
      exact le_of_mul_le_mul_left (le_trans hKrn_le hcast) hKR_posR
    refine ⟨n, hn_ge_b, ?_⟩
    unfold wordRate
    have hr_rpow : (r ^ n) ^ ((1 : ℝ) / (n : ℝ)) = r := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
    rw [← hr_rpow]
    exact Real.rpow_le_rpow (pow_nonneg hr_pos.le n) hrn_le_acc (by positivity)
  exact not_le_of_gt hr_gt_grow hr_le_grow

/-! ## Section 3: Coordinate-interleaving + binary-tree funnel reversible automaton -/

/-- Phase-`0` anchor copy space: pairs `(cfg₀, idx)` with `cfg₀ ∈ initConfigFinset S r` and
`idx < configMult (m * r) (m * K) P cfg₀`. -/
def InitCopy {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (r : ℕ) : Type _ :=
  Σ cfg₀ : {c // c ∈ initConfigFinset S r},
    Fin (configMult (m * r) (m * (validPartials S).card) (validPartials S) cfg₀.1)

noncomputable instance fintypeInitCopy {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (r : ℕ) : Fintype (InitCopy S r) :=
  Sigma.instFintype

noncomputable instance decidableEqInitCopy {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (r : ℕ) : DecidableEq (InitCopy S r) :=
  Classical.decEq _

/-- Intermediate code copy space at remaining horizon `d`: pairs `(cfg, idx)` with
`cfg ∈ configFinset S d` and `idx < configMult N (m * K) P cfg`. -/
def MidCopy {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (N d : ℕ) : Type _ :=
  Σ cfg : {c // c ∈ configFinset S d},
    Fin (configMult N (m * (validPartials S).card) (validPartials S) cfg.1)

noncomputable instance fintypeMidCopy {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (N d : ℕ) : Fintype (MidCopy S N d) :=
  Sigma.instFintype

noncomputable instance decidableEqMidCopy {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (N d : ℕ) : DecidableEq (MidCopy S N d) :=
  Classical.decEq _

/-- Inclusion of `InitCopy S r` into `MidCopy S (m * r) (m * r)`. -/
def initToMid {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {S : Finset (Fin m → V)} {r : ℕ} (q₀ : InitCopy S r) :
    MidCopy S (m * r) (m * r) :=
  ⟨⟨q₀.1.1, (Finset.mem_filter.mp q₀.1.2).1⟩, q₀.2⟩

theorem initToMid_injective {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {S : Finset (Fin m → V)} {r : ℕ} :
    Function.Injective (initToMid (S := S) (r := r)) := by
  rintro ⟨⟨c₁, hc₁⟩, i₁⟩ ⟨⟨c₂, hc₂⟩, i₂⟩ h
  dsimp only [initToMid] at h
  have hc : c₁ = c₂ := congrArg (fun p : MidCopy S (m * r) (m * r) => p.1.1) h
  subst hc
  have hi : i₁ = i₂ := eq_of_heq (Sigma.mk.inj h).2
  subst hi
  rfl

/-- Fiber of parent copies at horizon `d + 1` transitioning on symbol `x` to `cfg'`. -/
def PreCopy {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (N d : ℕ) (x : V)
    (cfg' : {c // c ∈ configFinset S d}) : Type _ :=
  Σ cfg : {c // c ∈ (configFinset S (d + 1)).filter (fun c => stepConfig S x c = some cfg'.1)},
    Fin (configMult N (m * (validPartials S).card) (validPartials S) cfg.1)

noncomputable instance fintypePreCopy {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (N d : ℕ) (x : V)
    (cfg' : {c // c ∈ configFinset S d}) : Fintype (PreCopy S N d x cfg') :=
  Sigma.instFintype

theorem card_preCopy_le {V : Type*} [Fintype V] [DecidableEq V] {m N d : ℕ}
    (S : Finset (Fin m → V)) (hd : d < N) (x : V)
    (cfg' : {c // c ∈ configFinset S d}) :
    Fintype.card (PreCopy S N d x cfg') ≤
      configMult N (m * (validPartials S).card) (validPartials S) cfg'.1 := by
  unfold PreCopy
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_coe_sort]
  exact sum_configMult_preimages_le S hd x (mem_configFinset_iff.mp cfg'.2)

def optMapEq {α β : Type*} : ∀ (o : Option α), (∀ a, o = some a → β) → Option β
  | none, _ => none
  | some a, f => some (f a rfl)

private theorem optMapEq_eq_some_iff {α β : Type*} (o : Option α)
    (f : ∀ a, o = some a → β) (b : β) :
    optMapEq o f = some b ↔ ∃ (a : α) (ha : o = some a), f a ha = b := by
  cases o with
  | none => simp [optMapEq]
  | some a =>
      simp only [optMapEq, Option.some.injEq]
      exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨a', ha', h⟩ => by cases ha'; exact h⟩

/-- Construct the image state at horizon `d` from a valid `stepConfig` transition. -/
def codeStepAux {V : Type*} [Fintype V] [DecidableEq V] {m N d : ℕ}
    (S : Finset (Fin m → V)) (hd : d < N) (x : V)
    (q : MidCopy S N (d + 1)) (c' : Finset (Blk V m d))
    (hstep : stepConfig S x q.1.1 = some c') : MidCopy S N d :=
  let hc' : c' ∈ configFinset S d :=
    mem_configFinset_iff.mpr (stepConfig_isConfig (mem_configFinset_iff.mp q.1.2) hstep)
  let cfg' : {c // c ∈ configFinset S d} := ⟨c', hc'⟩
  let hpre : q.1.1 ∈ (configFinset S (d + 1)).filter (fun c => stepConfig S x c = some cfg'.1) :=
    Finset.mem_filter.mpr ⟨q.1.2, hstep⟩
  ⟨cfg', Fin.castLE (card_preCopy_le S hd x cfg') (Fintype.equivFin _ ⟨⟨q.1.1, hpre⟩, q.2⟩)⟩

/-- Reversible single-symbol transition from horizon `d + 1` to horizon `d` (`d < N`). -/
def codeStep {V : Type*} [Fintype V] [DecidableEq V] {m N d : ℕ}
    (S : Finset (Fin m → V)) (hd : d < N) (x : V)
    (q : MidCopy S N (d + 1)) : Option (MidCopy S N d) :=
  optMapEq (stepConfig S x q.1.1) (codeStepAux S hd x q)

theorem codeStep_inj {V : Type*} [Fintype V] [DecidableEq V] {m N d : ℕ}
    (S : Finset (Fin m → V)) (hd : d < N) (x : V)
    {q₁ q₂ : MidCopy S N (d + 1)} {tgt : MidCopy S N d}
    (h₁ : codeStep S hd x q₁ = some tgt)
    (h₂ : codeStep S hd x q₂ = some tgt) :
    q₁ = q₂ := by
  rcases q₁ with ⟨⟨c₁, hc₁⟩, i₁⟩
  rcases q₂ with ⟨⟨c₂, hc₂⟩, i₂⟩
  rcases (optMapEq_eq_some_iff _ _ _).mp h₁ with ⟨c₁', hs₁, ht₁⟩
  rcases (optMapEq_eq_some_iff _ _ _).mp h₂ with ⟨c₂', hs₂, ht₂⟩
  have hc₁' : c₁' = tgt.1.1 := congrArg (fun z : MidCopy S N d => z.1.1) ht₁
  have hc₂' : c₂' = tgt.1.1 := congrArg (fun z : MidCopy S N d => z.1.1) ht₂
  subst hc₁'
  subst hc₂'
  have hpair := ht₁.trans ht₂.symm
  dsimp only [codeStepAux] at hpair
  have hidx := eq_of_heq (Sigma.mk.inj hpair).2
  have hfin := Fin.castLE_injective _ hidx
  have hp := (Fintype.equivFin _).injective hfin
  have hc_eq : c₁ = c₂ := congrArg (fun z : PreCopy S N d x _ => z.1.1) hp
  subst hc_eq
  have hi_eq : i₁ = i₂ := eq_of_heq (Sigma.mk.inj hp).2
  subst hi_eq
  rfl

theorem codeStep_fst_eq {V : Type*} [Fintype V] [DecidableEq V] {m N d : ℕ}
    (S : Finset (Fin m → V)) (hd : d < N) (x : V)
    {q : MidCopy S N (d + 1)} {q' : MidCopy S N d}
    (h : codeStep S hd x q = some q') :
    stepConfig S x q.1.1 = some q'.1.1 := by
  rcases (optMapEq_eq_some_iff _ _ _).mp h with ⟨c', hs, ht⟩
  have hEq : c' = q'.1.1 := congrArg (fun z : MidCopy S N d => z.1.1) ht
  rwa [← hEq]

theorem codeStep_isSome_of_stepConfig {V : Type*} [Fintype V] [DecidableEq V] {m N d : ℕ}
    (S : Finset (Fin m → V)) (hd : d < N) (x : V)
    (q : MidCopy S N (d + 1)) {c' : Finset (Blk V m d)}
    (hs : stepConfig S x q.1.1 = some c') :
    ∃ q' : MidCopy S N d, codeStep S hd x q = some q' ∧ q'.1.1 = c' := by
  refine ⟨codeStepAux S hd x q c' hs, ?_, rfl⟩
  exact (optMapEq_eq_some_iff _ _ _).mpr ⟨c', hs, rfl⟩

/-- Elementary factorial growth bound `(N + k)! ≤ N! * (N + k)^k`. -/
private theorem factorial_add_le_factorial_mul_pow (N : ℕ) :
    ∀ k : ℕ, Nat.factorial (N + k) ≤ Nat.factorial N * (N + k) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := factorial_add_le_factorial_mul_pow N k
      have hpow_mono : (N + k) ^ k ≤ (N + (k + 1)) ^ k :=
        Nat.pow_le_pow_left (by omega) k
      calc
        Nat.factorial (N + (k + 1))
            = (N + k + 1) * Nat.factorial (N + k) := by
              have h1 : N + (k + 1) = (N + k) + 1 := by omega
              rw [h1, Nat.factorial_succ]
        _ ≤ (N + (k + 1)) * (Nat.factorial N * (N + k) ^ k) := by
              have h1 : N + k + 1 = N + (k + 1) := by omega
              rw [h1]
              exact Nat.mul_le_mul_left _ ih
        _ ≤ (N + (k + 1)) * (Nat.factorial N * (N + (k + 1)) ^ k) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_mono)
        _ = Nat.factorial N * ((N + (k + 1)) ^ k * (N + (k + 1))) := by ring
        _ = Nat.factorial N * (N + (k + 1)) ^ (k + 1) := by rw [← pow_succ]

private theorem nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_le_two_pow n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rw [pow_succ]
      omega

/-- Cardinality bound enabling the logarithmic binary-tree funnel at `r = 2 ^ s` and
`ℓ = (s + m + mK + 1) * mK = ℓ_pred + 1`. -/
private theorem card_midCopy_zero_le_funnel
    {V : Type*} [Fintype V] [DecidableEq V] {m s : ℕ} (hm : 0 < m)
    {S : Finset (Fin m → V)} (hS : S.Nonempty) :
    let mK := m * (validPartials S).card
    let ℓ := (s + m + mK + 1) * mK
    Fintype.card (MidCopy S (m * 2 ^ s) 0) ≤
      Fintype.card (Fin (2 ^ ℓ) × InitCopy S (2 ^ s)) := by
  intro mK ℓ
  let N := m * 2 ^ s
  let P := validPartials S
  have hcfg0_eq : configFinset S 0 = {(∅ : Finset (Blk V m 0))} := by
    ext c
    simp only [mem_configFinset_iff, Finset.mem_singleton]
    exact ⟨config_zero_eq_empty, fun h => h ▸ empty_isConfig_zero S⟩
  have hmid_card : Fintype.card (MidCopy S N 0) = configMult N mK P (∅ : Finset (Blk V m 0)) := by
    unfold MidCopy
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort, hcfg0_eq, Finset.sum_singleton]
  have hmult0_le : configMult N mK P (∅ : Finset (Blk V m 0)) ≤ Nat.factorial (N + mK) := by
    unfold configMult
    have hprod_one : (∏ γ ∈ P, Nat.factorial (countOf (∅ : Finset (Blk V m 0)) γ)) = 1 := by
      refine Finset.prod_eq_one fun γ _ => ?_
      simp [countOf]
    rw [hprod_one, mul_one]
    exact Nat.div_le_self _ _
  have hN_le : N ≤ 2 ^ (s + m + mK) := by
    calc
      N = m * 2 ^ s := rfl
      _ ≤ 2 ^ m * 2 ^ s := Nat.mul_le_mul_right _ (nat_le_two_pow m)
      _ = 2 ^ (m + s) := (pow_add 2 m s).symm
      _ ≤ 2 ^ (s + m + mK) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmK_le : mK ≤ 2 ^ (s + m + mK) :=
    le_trans (nat_le_two_pow mK) (Nat.pow_le_pow_right (by decide) (by omega))
  have hsum_le : N + mK ≤ 2 ^ (s + m + mK + 1) := by
    rw [pow_succ]
    omega
  have hpow_le : (N + mK) ^ mK ≤ 2 ^ ℓ := by
    calc
      (N + mK) ^ mK ≤ (2 ^ (s + m + mK + 1)) ^ mK := Nat.pow_le_pow_left hsum_le mK
      _ = 2 ^ ((s + m + mK + 1) * mK) := (pow_mul 2 (s + m + mK + 1) mK).symm
      _ = 2 ^ ℓ := rfl
  have hinit_ge : Nat.factorial N ≤ Fintype.card (InitCopy S (2 ^ s)) := by
    unfold InitCopy
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort]
    exact factorial_le_sum_initConfigFinset_configMult hm hS mK
  rw [Fintype.card_prod, Fintype.card_fin, hmid_card]
  calc
    configMult N mK P (∅ : Finset (Blk V m 0))
        ≤ Nat.factorial (N + mK) := hmult0_le
    _ ≤ Nat.factorial N * (N + mK) ^ mK := factorial_add_le_factorial_mul_pow N mK
    _ ≤ Nat.factorial N * 2 ^ ℓ := Nat.mul_le_mul_left _ hpow_le
    _ = 2 ^ ℓ * Nat.factorial N := mul_comm _ _
    _ ≤ 2 ^ ℓ * Fintype.card (InitCopy S (2 ^ s)) := Nat.mul_le_mul_left _ hinit_ge

attribute [irreducible] fintypeInitCopy fintypeMidCopy fintypePreCopy

/-- Injection from code-completion states `MidCopy S N 0` into funnel entry states
`Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r` whenever the cardinality bound holds. -/
def enterFunnel {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)}
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r))
    (q : MidCopy S (m * r) 0) :
    Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r :=
  (Fintype.equivFin (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r)).symm
    (Fin.castLE hcard (Fintype.equivFin (MidCopy S (m * r) 0) q))

theorem enterFunnel_injective {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)}
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r)) :
    Function.Injective (enterFunnel hcard) :=
  (Fintype.equivFin _).symm.injective.comp
    ((Fin.castLE_injective hcard).comp (Fintype.equivFin _).injective)

/-- Combined state space of the `(m * r + (ℓ_pred + 1))`-periodic reversible partial DFA:
phase-`0` anchor states `InitCopy S r`, intermediate code states `MidCopy S (m * r) d`
(`1 ≤ d < m * r`, with `d = 0` unused), and binary-tree funnel states
`Fin (2 ^ (t + 1)) × InitCopy S r` (`0 ≤ t ≤ ℓ_pred`). -/
abbrev GenState {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (r ℓ_pred : ℕ) : Type _ :=
  InitCopy S r ⊕
    ((Σ d : Fin (m * r), MidCopy S (m * r) d.val) ⊕
      (Σ t : Fin (ℓ_pred + 1), Fin (2 ^ (t.val + 1)) × InitCopy S r))

/-- Route the output of a code transition at remaining horizon `d < m * r` into `GenState`. -/
def afterCode {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)}
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r)) :
    ∀ {d : ℕ}, d < m * r → MidCopy S (m * r) d → GenState S r ℓ_pred
  | 0, _, q =>
      Sum.inr (Sum.inr ⟨⟨ℓ_pred, Nat.lt_succ_self ℓ_pred⟩, enterFunnel hcard q⟩)
  | k + 1, hk, q =>
      Sum.inr (Sum.inl ⟨⟨k + 1, hk⟩, q⟩)

/-- Execute one code symbol from horizon `d ≤ m * r`. -/
def stepFromD {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)}
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r)) :
    ∀ {d : ℕ}, d ≤ m * r → V → MidCopy S (m * r) d → Option (GenState S r ℓ_pred)
  | 0, _, _, _ => none
  | _ + 1, hd, x, q =>
      (codeStep S (Nat.lt_of_succ_le hd) x q).map (afterCode hcard (Nat.lt_of_succ_le hd))

theorem div_two_lt_pow {t : ℕ} (u : Fin (2 ^ (t + 1))) : u.val / 2 < 2 ^ t := by
  have h : u.val < 2 ^ t * 2 := by simpa only [pow_succ] using u.isLt
  omega

/-- Single binary-tree funnel step reading low bit `0` on `a₀` and low bit `1` on `a₁`. -/
def funnelHalf {V : Type*} [DecidableEq V] (a₀ a₁ : V) {t : ℕ}
    (x : V) (u : Fin (2 ^ (t + 1))) : Option (Fin (2 ^ t)) :=
  if (u.val % 2 = 0 ∧ x = a₀) ∨ (u.val % 2 = 1 ∧ x = a₁) then
    some ⟨u.val / 2, div_two_lt_pow u⟩
  else
    none

theorem funnelHalf_inj {V : Type*} [DecidableEq V] {a₀ a₁ : V} (ha_ne : a₀ ≠ a₁) {t : ℕ}
    (x : V) {u₁ u₂ : Fin (2 ^ (t + 1))} {u' : Fin (2 ^ t)}
    (h₁ : funnelHalf a₀ a₁ x u₁ = some u')
    (h₂ : funnelHalf a₀ a₁ x u₂ = some u') :
    u₁ = u₂ := by
  unfold funnelHalf at h₁ h₂
  split_ifs at h₁ with hc₁
  split_ifs at h₂ with hc₂
  have hd₁ : u₁.val / 2 = u'.val := congrArg Fin.val (Option.some.inj h₁)
  have hd₂ : u₂.val / 2 = u'.val := congrArg Fin.val (Option.some.inj h₂)
  apply Fin.ext
  rcases hc₁ with ⟨hm₁, rfl⟩ | ⟨hm₁, rfl⟩ <;> rcases hc₂ with ⟨hm₂, hEq⟩ | ⟨hm₂, hEq⟩
  · omega
  · exact False.elim (ha_ne hEq)
  · exact False.elim (ha_ne hEq.symm)
  · omega

theorem funnelHalf_eq_some_iff {V : Type*} [DecidableEq V] (a₀ a₁ : V) {t : ℕ}
    (x : V) (u : Fin (2 ^ (t + 1))) (u' : Fin (2 ^ t)) :
    funnelHalf a₀ a₁ x u = some u' ↔
      x = (if u.val % 2 = 0 then a₀ else a₁) ∧
        u' = ⟨u.val / 2, div_two_lt_pow u⟩ := by
  unfold funnelHalf
  have hmod : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
  rcases hmod with hm | hm
  · simp [hm, eq_comm]
  · simp [hm, eq_comm]

/-- Execute one funnel symbol from funnel index `t < ℓ_pred + 1`. -/
def stepFunnelFromT {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)} (a₀ a₁ : V) :
    ∀ {t : ℕ}, t < ℓ_pred + 1 → V → Fin (2 ^ (t + 1)) × InitCopy S r →
      Option (GenState S r ℓ_pred)
  | 0, _, x, p =>
      (funnelHalf a₀ a₁ x p.1).map (fun _ => Sum.inl p.2)
  | t' + 1, ht, x, p =>
      (funnelHalf a₀ a₁ x p.1).map (fun u' =>
        Sum.inr (Sum.inr ⟨⟨t', Nat.lt_trans (Nat.lt_succ_self t') ht⟩, (u', p.2)⟩))

/-- Full single-symbol transition on `GenState S r ℓ_pred`. -/
def genStep {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)} (a₀ a₁ : V)
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r))
    (x : V) : GenState S r ℓ_pred → Option (GenState S r ℓ_pred)
  | Sum.inl q₀ => stepFromD hcard le_rfl x (initToMid q₀)
  | Sum.inr (Sum.inl ⟨d, q⟩) => stepFromD hcard d.isLt.le x q
  | Sum.inr (Sum.inr ⟨⟨_, ht⟩, p⟩) => stepFunnelFromT a₀ a₁ ht x p

private theorem stepFromD_ne_stepFunnelFromT
    {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)} {a₀ a₁ : V}
    {hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r)}
    {d : ℕ} {hd : d ≤ m * r} {x : V} {q : MidCopy S (m * r) d}
    {t : ℕ} {ht : t < ℓ_pred + 1} {p : Fin (2 ^ (t + 1)) × InitCopy S r}
    {tgt : GenState S r ℓ_pred}
    (h₁ : stepFromD hcard hd x q = some tgt)
    (h₂ : stepFunnelFromT a₀ a₁ ht x p = some tgt) :
    False := by
  cases d with
  | zero => nomatch h₁
  | succ d' =>
      dsimp only [stepFromD] at h₁
      cases hcs : codeStep S (Nat.lt_of_succ_le hd) x q with
      | none => rw [hcs] at h₁; nomatch h₁
      | some q' =>
          rw [hcs, Option.map_some] at h₁
          have ht₁ := Option.some.inj h₁
          cases t with
          | zero =>
              dsimp only [stepFunnelFromT] at h₂
              cases hfh : funnelHalf a₀ a₁ x p.1 with
              | none => rw [hfh] at h₂; nomatch h₂
              | some u' =>
                  rw [hfh, Option.map_some] at h₂
                  have ht₂ := Option.some.inj h₂
                  rw [← ht₂] at ht₁
                  cases d' <;> nomatch ht₁
          | succ t' =>
              dsimp only [stepFunnelFromT] at h₂
              cases hfh : funnelHalf a₀ a₁ x p.1 with
              | none => rw [hfh] at h₂; nomatch h₂
              | some u' =>
                  rw [hfh, Option.map_some] at h₂
                  have ht₂ := Option.some.inj h₂
                  rw [← ht₂] at ht₁
                  cases d' with
                  | zero =>
                      dsimp only [afterCode] at ht₁
                      have hidx : ℓ_pred = t' :=
                        congrArg (fun z : Σ t : Fin (ℓ_pred + 1), _ => z.1.val)
                          (Sum.inr.inj (Sum.inr.inj ht₁))
                      omega
                  | succ k => nomatch ht₁

private theorem stepFromD_eq_d
    {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)}
    {hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r)}
    {d₁ d₂ : ℕ} {hd₁ : d₁ ≤ m * r} {hd₂ : d₂ ≤ m * r} {x : V}
    {q₁ : MidCopy S (m * r) d₁} {q₂ : MidCopy S (m * r) d₂}
    {tgt : GenState S r ℓ_pred}
    (h₁ : stepFromD hcard hd₁ x q₁ = some tgt)
    (h₂ : stepFromD hcard hd₂ x q₂ = some tgt) :
    d₁ = d₂ := by
  cases d₁ with
  | zero => nomatch h₁
  | succ d₁' =>
      cases d₂ with
      | zero => nomatch h₂
      | succ d₂' =>
          dsimp only [stepFromD] at h₁ h₂
          cases hcs₁ : codeStep S (Nat.lt_of_succ_le hd₁) x q₁ with
          | none => rw [hcs₁] at h₁; nomatch h₁
          | some q₁' =>
              cases hcs₂ : codeStep S (Nat.lt_of_succ_le hd₂) x q₂ with
              | none => rw [hcs₂] at h₂; nomatch h₂
              | some q₂' =>
                  rw [hcs₁, Option.map_some] at h₁
                  rw [hcs₂, Option.map_some] at h₂
                  have hEq := (Option.some.inj h₁).trans (Option.some.inj h₂).symm
                  cases d₁' with
                  | zero =>
                      cases d₂' with
                      | zero => rfl
                      | succ k₂ => nomatch hEq
                  | succ k₁ =>
                      cases d₂' with
                      | zero => nomatch hEq
                      | succ k₂ =>
                          have hk : k₁ + 1 = k₂ + 1 :=
                            congrArg (fun z : Σ d : Fin (m * r), _ => z.1.val)
                              (Sum.inl.inj (Sum.inr.inj hEq))
                          omega

private theorem stepFromD_inj_same
    {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)}
    {hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r)}
    {d : ℕ} {hd₁ hd₂ : d ≤ m * r} {x : V}
    {q₁ q₂ : MidCopy S (m * r) d} {tgt : GenState S r ℓ_pred}
    (h₁ : stepFromD hcard hd₁ x q₁ = some tgt)
    (h₂ : stepFromD hcard hd₂ x q₂ = some tgt) :
    q₁ = q₂ := by
  cases d with
  | zero => nomatch h₁
  | succ d' =>
      have hproof : hd₁ = hd₂ := Subsingleton.elim _ _
      subst hproof
      dsimp only [stepFromD] at h₁ h₂
      cases hcs₁ : codeStep S (Nat.lt_of_succ_le hd₁) x q₁ with
      | none => rw [hcs₁] at h₁; nomatch h₁
      | some q₁' =>
          cases hcs₂ : codeStep S (Nat.lt_of_succ_le hd₁) x q₂ with
          | none => rw [hcs₂] at h₂; nomatch h₂
          | some q₂' =>
              rw [hcs₁, Option.map_some] at h₁
              rw [hcs₂, Option.map_some] at h₂
              have hEq := (Option.some.inj h₁).trans (Option.some.inj h₂).symm
              have hq' : q₁' = q₂' := by
                cases d' with
                | zero =>
                    dsimp only [afterCode] at hEq
                    have hp := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj hEq))).2
                    exact enterFunnel_injective hcard hp
                | succ k =>
                    dsimp only [afterCode] at hEq
                    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).2
              subst hq'
              exact codeStep_inj S (Nat.lt_of_succ_le hd₁) x hcs₁ hcs₂

theorem genStep_inj {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)} {a₀ a₁ : V} (ha_ne : a₀ ≠ a₁)
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r))
    (x : V) {s₁ s₂ tgt : GenState S r ℓ_pred}
    (h₁ : genStep a₀ a₁ hcard x s₁ = some tgt)
    (h₂ : genStep a₀ a₁ hcard x s₂ = some tgt) :
    s₁ = s₂ := by
  rcases s₁ with q₁ | (⟨⟨d₁, hd₁⟩, q₁⟩ | ⟨⟨t₁, ht₁⟩, p₁⟩) <;>
    rcases s₂ with q₂ | (⟨⟨d₂, hd₂⟩, q₂⟩ | ⟨⟨t₂, ht₂⟩, p₂⟩)
  · exact congrArg Sum.inl (initToMid_injective (stepFromD_inj_same h₁ h₂))
  · exfalso
    have hd_eq : m * r = d₂ := stepFromD_eq_d h₁ h₂
    omega
  · exact False.elim (stepFromD_ne_stepFunnelFromT h₁ h₂)
  · exfalso
    have hd_eq : d₁ = m * r := stepFromD_eq_d h₁ h₂
    omega
  · have hd_eq : d₁ = d₂ := stepFromD_eq_d h₁ h₂
    subst hd_eq
    have hq_eq : q₁ = q₂ := stepFromD_inj_same h₁ h₂
    subst hq_eq
    rfl
  · exact False.elim (stepFromD_ne_stepFunnelFromT h₁ h₂)
  · exact False.elim (stepFromD_ne_stepFunnelFromT h₂ h₁)
  · exact False.elim (stepFromD_ne_stepFunnelFromT h₂ h₁)
  · dsimp only [genStep] at h₁ h₂
    cases t₁ with
    | zero =>
        cases t₂ with
        | zero =>
            dsimp only [stepFunnelFromT] at h₁ h₂
            cases hfh₁ : funnelHalf a₀ a₁ x p₁.1 with
            | none => rw [hfh₁] at h₁; nomatch h₁
            | some u₁' =>
                cases hfh₂ : funnelHalf a₀ a₁ x p₂.1 with
                | none => rw [hfh₂] at h₂; nomatch h₂
                | some u₂' =>
                    rw [hfh₁, Option.map_some] at h₁
                    rw [hfh₂, Option.map_some] at h₂
                    have hu'_eq : u₁' = u₂' := by
                      apply Fin.ext
                      have h1 := u₁'.isLt
                      have h2 := u₂'.isLt
                      change u₁'.val < 1 at h1
                      change u₂'.val < 1 at h2
                      omega
                    subst hu'_eq
                    have hu_eq : p₁.1 = p₂.1 := funnelHalf_inj ha_ne x hfh₁ hfh₂
                    have hq_eq : p₁.2 = p₂.2 :=
                      Sum.inl.inj ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
                    have hp_eq : p₁ = p₂ := Prod.ext hu_eq hq_eq
                    subst hp_eq
                    rfl
        | succ t₂' =>
            dsimp only [stepFunnelFromT] at h₁ h₂
            cases hfh₁ : funnelHalf a₀ a₁ x p₁.1 with
            | none => rw [hfh₁] at h₁; nomatch h₁
            | some u₁' =>
                cases hfh₂ : funnelHalf a₀ a₁ x p₂.1 with
                | none => rw [hfh₂] at h₂; nomatch h₂
                | some u₂' =>
                    rw [hfh₁, Option.map_some] at h₁
                    rw [hfh₂, Option.map_some] at h₂
                    have hEq := (Option.some.inj h₁).trans (Option.some.inj h₂).symm
                    nomatch hEq
    | succ t₁' =>
        cases t₂ with
        | zero =>
            dsimp only [stepFunnelFromT] at h₁ h₂
            cases hfh₁ : funnelHalf a₀ a₁ x p₁.1 with
            | none => rw [hfh₁] at h₁; nomatch h₁
            | some u₁' =>
                cases hfh₂ : funnelHalf a₀ a₁ x p₂.1 with
                | none => rw [hfh₂] at h₂; nomatch h₂
                | some u₂' =>
                    rw [hfh₁, Option.map_some] at h₁
                    rw [hfh₂, Option.map_some] at h₂
                    have hEq := (Option.some.inj h₁).trans (Option.some.inj h₂).symm
                    nomatch hEq
        | succ t₂' =>
            dsimp only [stepFunnelFromT] at h₁ h₂
            cases hfh₁ : funnelHalf a₀ a₁ x p₁.1 with
            | none => rw [hfh₁] at h₁; nomatch h₁
            | some u₁' =>
                cases hfh₂ : funnelHalf a₀ a₁ x p₂.1 with
                | none => rw [hfh₂] at h₂; nomatch h₂
                | some u₂' =>
                    rw [hfh₁, Option.map_some] at h₁
                    rw [hfh₂, Option.map_some] at h₂
                    have hEq := Sum.inr.inj (Sum.inr.inj
                      ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))
                    have ht'_eq : t₁' = t₂' :=
                      congrArg (fun z : Σ t : Fin (ℓ_pred + 1), _ => z.1.val) hEq
                    subst ht'_eq
                    have hpair : (u₁', p₁.2) = (u₂', p₂.2) := eq_of_heq (Sigma.mk.inj hEq).2
                    have hu'_eq : u₁' = u₂' := (Prod.mk.inj hpair).1
                    subst hu'_eq
                    have hu_eq : p₁.1 = p₂.1 := funnelHalf_inj ha_ne x hfh₁ hfh₂
                    have hp_eq : p₁ = p₂ := Prod.ext hu_eq (Prod.mk.inj hpair).2
                    subst hp_eq
                    rfl

/-- Polymorphic-state `(m * r + (ℓ_pred + 1))`-periodic reversible partial DFA for arbitrary graphs. -/
def genTypedAutomaton {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)} {a₀ a₁ : V} (ha_ne : a₀ ≠ a₁)
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r))
    (q_init : InitCopy S r) :
    TypedReversibleAutomaton V (GenState S r ℓ_pred) where
  step := genStep a₀ a₁ hcard
  step_inj := fun x {_ _ _} h₁ h₂ => genStep_inj ha_ne hcard x h₁ h₂
  init := Sum.inl q_init
  accept
    | Sum.inl _ => True
    | Sum.inr _ => False

/-- Countdown map `rem : GenState S r ℓ_pred → Fin (m * r + (ℓ_pred + 1))` vanishing exclusively on
the phase-`0` anchor slice `Sum.inl q₀`. -/
def genRem {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    (hN : 0 < m * r) {S : Finset (Fin m → V)} :
    GenState S r ℓ_pred → Fin (m * r + (ℓ_pred + 1))
  | Sum.inl _ => ⟨0, by omega⟩
  | Sum.inr (Sum.inl ⟨d, _⟩) =>
      if hd : 0 < d.val then ⟨d.val + (ℓ_pred + 1), by have := d.isLt; omega⟩
      else ⟨1, by omega⟩
  | Sum.inr (Sum.inr ⟨t, _⟩) => ⟨t.val + 1, by have := t.isLt; omega⟩

@[simp]
theorem genRem_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    (hN : 0 < m * r) {S : Finset (Fin m → V)} (q : GenState S r ℓ_pred) :
    (genRem hN q).val = 0 ↔ ∃ q₀ : InitCopy S r, q = Sum.inl q₀ := by
  rcases q with q₀ | (⟨d, _⟩ | ⟨t, _⟩)
  · simp [genRem]
  · dsimp only [genRem]
    split_ifs <;> simp
  · simp [genRem]

private theorem genRem_afterCode {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    (hN : 0 < m * r) {S : Finset (Fin m → V)}
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r))
    {d : ℕ} (hd : d < m * r) (q : MidCopy S (m * r) d) :
    (genRem hN (afterCode hcard hd q)).val = d + (ℓ_pred + 1) := by
  cases d with
  | zero => simp [afterCode, genRem]
  | succ k => simp [afterCode, genRem]

theorem genRem_step {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    (hN : 0 < m * r) {S : Finset (Fin m → V)} (a₀ a₁ : V)
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r))
    (x : V) (q q' : GenState S r ℓ_pred)
    (h : genStep a₀ a₁ hcard x q = some q') :
    ((genRem hN q').val + 1) % (m * r + (ℓ_pred + 1)) = (genRem hN q).val := by
  rcases q with q₀ | (⟨⟨d, hd⟩, qm⟩ | ⟨⟨t, ht⟩, p⟩)
  · dsimp only [genStep] at h
    have hrhs0 : (genRem hN (Sum.inl q₀ : GenState S r ℓ_pred)).val = 0 := rfl
    rw [hrhs0]
    have hstep_val : ∀ {d : ℕ} (hle : d ≤ m * r) (qz : MidCopy S (m * r) d),
        0 < d →
        stepFromD hcard hle x qz = some q' →
        (genRem hN q').val = (d - 1) + (ℓ_pred + 1) := by
      intro d hle qz hd_pos hs
      cases d with
      | zero => omega
      | succ d' =>
          dsimp only [stepFromD] at hs
          cases hcs : codeStep S (Nat.lt_of_succ_le hle) x qz with
          | none => rw [hcs] at hs; nomatch hs
          | some qz' =>
              rw [hcs, Option.map_some] at hs
              rw [← Option.some.inj hs, genRem_afterCode]
              simp
    rw [hstep_val le_rfl (initToMid q₀) hN h]
    have hEq : (m * r - 1) + (ℓ_pred + 1) + 1 = m * r + (ℓ_pred + 1) := by omega
    rw [hEq, Nat.mod_self]
  · dsimp only [genStep] at h
    cases d with
    | zero => nomatch h
    | succ d' =>
        dsimp only [stepFromD] at h
        cases hcs : codeStep S (Nat.lt_of_succ_le hd.le) x qm with
        | none => rw [hcs] at h; nomatch h
        | some qm' =>
            rw [hcs, Option.map_some] at h
            rw [← Option.some.inj h, genRem_afterCode]
            have hrhs : (genRem hN (Sum.inr (Sum.inl ⟨⟨d' + 1, hd⟩, qm⟩) :
                GenState S r ℓ_pred)).val = (d' + 1) + (ℓ_pred + 1) := by
              simp [genRem]
            rw [hrhs]
            have hlt : d' + (ℓ_pred + 1) + 1 < m * r + (ℓ_pred + 1) := by omega
            rw [Nat.mod_eq_of_lt hlt]
            omega
  · dsimp only [genStep] at h
    cases t with
    | zero =>
        dsimp only [stepFunnelFromT] at h
        cases hfh : funnelHalf a₀ a₁ x p.1 with
        | none => rw [hfh] at h; nomatch h
        | some u' =>
            rw [hfh, Option.map_some] at h
            rw [← Option.some.inj h]
            dsimp only [genRem]
            exact Nat.mod_eq_of_lt (by omega)
    | succ t' =>
        dsimp only [stepFunnelFromT] at h
        cases hfh : funnelHalf a₀ a₁ x p.1 with
        | none => rw [hfh] at h; nomatch h
        | some u' =>
            rw [hfh, Option.map_some] at h
            rw [← Option.some.inj h]
            dsimp only [genRem]
            have hlt : (t' + 1) + 1 < m * r + (ℓ_pred + 1) := by omega
            rw [Nat.mod_eq_of_lt hlt]

/-- Multi-step code execution from remaining horizon `d ≤ N` down to `0`. -/
def iterCodeStep {V : Type*} [Fintype V] [DecidableEq V] {m N : ℕ}
    (S : Finset (Fin m → V)) :
    ∀ {d : ℕ}, d ≤ N → (Fin d → V) → MidCopy S N d → Option (MidCopy S N 0)
  | 0, _, _, q => some q
  | _ + 1, hd, w, q =>
      match codeStep S (Nat.lt_of_succ_le hd) (w 0) q with
      | none => none
      | some q' => iterCodeStep S (Nat.lt_of_succ_le hd).le (fun t => w t.succ) q'

private theorem iterCodeStep_spec {V : Type*} [Fintype V] [DecidableEq V] {m N : ℕ}
    (S : Finset (Fin m → V)) :
    ∀ {d : ℕ} (hd : d ≤ N) (w : Fin d → V) (q : MidCopy S N d),
      (∃ q' : MidCopy S N 0, iterCodeStep S hd w q = some q') ↔
        iterStepConfig S w q.1.1 = some ∅
  | 0, _, w, q => by
      have h0 : q.1.1 = ∅ := config_zero_eq_empty (mem_configFinset_iff.mp q.1.2)
      simp [iterCodeStep, iterStepConfig, h0]
  | d + 1, hd, w, q => by
      dsimp only [iterCodeStep, iterStepConfig]
      constructor
      · rintro ⟨q', h⟩
        cases hcs : codeStep S (Nat.lt_of_succ_le hd) (w 0) q with
        | none => rw [hcs] at h; nomatch h
        | some q₁ =>
            rw [hcs] at h
            rw [codeStep_fst_eq S (Nat.lt_of_succ_le hd) (w 0) hcs]
            exact (iterCodeStep_spec S (Nat.lt_of_succ_le hd).le (fun t => w t.succ) q₁).mp ⟨q', h⟩
      · intro h
        cases hsc : stepConfig S (w 0) q.1.1 with
        | none => rw [hsc] at h; nomatch h
        | some c₁ =>
            rw [hsc] at h
            rcases codeStep_isSome_of_stepConfig S (Nat.lt_of_succ_le hd) (w 0) q hsc with
              ⟨q₁, hcs, hfst⟩
            rw [hcs]
            rw [← hfst] at h
            exact (iterCodeStep_spec S (Nat.lt_of_succ_le hd).le (fun t => w t.succ) q₁).mpr h

private theorem runList_afterCode_eq
    {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    (hN : 0 < m * r) {S : Finset (Fin m → V)} {a₀ a₁ : V} (ha_ne : a₀ ≠ a₁)
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r))
    (q_init : InitCopy S r) :
    ∀ {d : ℕ} (hd : d < m * r) (w : Fin d → V) (q : MidCopy S (m * r) d),
      (genTypedAutomaton ha_ne hcard q_init).runList (List.ofFn w) (afterCode hcard hd q) =
        (iterCodeStep S hd.le w q).map (afterCode hcard hN)
  | 0, hd, w, q => by
      simp [TypedReversibleAutomaton.runList, iterCodeStep]
  | d + 1, hd, w, q => by
      rw [List.ofFn_succ]
      dsimp only [TypedReversibleAutomaton.runList, genTypedAutomaton, afterCode, genStep,
        stepFromD, iterCodeStep]
      cases hcs : codeStep S (Nat.lt_of_succ_le hd.le) (w 0) q with
      | none => rfl
      | some q' =>
          dsimp only [Option.map, Option.bind]
          exact runList_afterCode_eq hN ha_ne hcard q_init (Nat.lt_of_succ_le hd.le)
            (fun t => w t.succ) q'

private theorem runWord_init_code_eq
    {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    (hN : 0 < m * r) {S : Finset (Fin m → V)} {a₀ a₁ : V} (ha_ne : a₀ ≠ a₁)
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r))
    (q_init q₀ : InitCopy S r) (w : Fin (m * r) → V) :
    (genTypedAutomaton ha_ne hcard q_init).runWord w (Sum.inl q₀) =
      (iterCodeStep S le_rfl w (initToMid q₀)).map (afterCode hcard hN) := by
  unfold TypedReversibleAutomaton.runWord
  have hgen : ∀ {d : ℕ} (hle : d ≤ m * r) (hd_pos : 0 < d)
      (w' : Fin d → V) (qm : MidCopy S (m * r) d),
      ((stepFromD hcard hle (w' ⟨0, hd_pos⟩) qm).bind
        ((genTypedAutomaton ha_ne hcard q_init).runList
          (List.ofFn (fun t : Fin (d - 1) => w' ⟨t.val + 1, by omega⟩)))) =
        (iterCodeStep S hle w' qm).map (afterCode hcard hN) := by
    intro d hle hd_pos w' qm
    cases d with
    | zero => omega
    | succ d' =>
        dsimp only [stepFromD, iterCodeStep]
        have h0 : (⟨0, hd_pos⟩ : Fin (d' + 1)) = 0 := rfl
        rw [h0]
        change ((codeStep S (Nat.lt_of_succ_le hle) (w' 0) qm).map
            (afterCode hcard (Nat.lt_of_succ_le hle))).bind
          ((genTypedAutomaton ha_ne hcard q_init).runList (List.ofFn fun t : Fin d' => w' t.succ)) =
          _
        cases hcs : codeStep S (Nat.lt_of_succ_le hle) (w' 0) qm with
        | none => rfl
        | some q' =>
            dsimp only [Option.map, Option.bind]
            exact runList_afterCode_eq hN ha_ne hcard q_init (Nat.lt_of_succ_le hle)
              (fun t => w' t.succ) q'
  have hlist : List.ofFn w =
      w ⟨0, hN⟩ :: List.ofFn (fun t : Fin (m * r - 1) => w ⟨t.val + 1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk₁ hk₂
      cases k with
      | zero => simp
      | succ k' => simp
  rw [hlist]
  exact hgen le_rfl hN w (initToMid q₀)

/-- Unique funnel drainage word of length `t` determined by the binary expansion of `u : Fin (2 ^ t)`. -/
def funnelWord {V : Type*} (a₀ a₁ : V) : ∀ {t : ℕ}, Fin (2 ^ t) → Fin t → V
  | 0, _, i => Fin.elim0 i
  | _ + 1, u, i =>
      Fin.cases (if u.val % 2 = 0 then a₀ else a₁)
        (funnelWord a₀ a₁ ⟨u.val / 2, div_two_lt_pow u⟩) i

private theorem runList_funnel_eq_some_iff
    {V : Type*} [Fintype V] [DecidableEq V] {m r ℓ_pred : ℕ}
    {S : Finset (Fin m → V)} {a₀ a₁ : V} (ha_ne : a₀ ≠ a₁)
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r))
    (q_init : InitCopy S r) :
    ∀ {t : ℕ} (ht : t < ℓ_pred + 1) (u : Fin (2 ^ (t + 1))) (q_next : InitCopy S r)
      (v : Fin (t + 1) → V) (res : GenState S r ℓ_pred),
      (genTypedAutomaton ha_ne hcard q_init).runList (List.ofFn v)
        (Sum.inr (Sum.inr ⟨⟨t, ht⟩, (u, q_next)⟩)) = some res ↔
        v = funnelWord a₀ a₁ u ∧ res = Sum.inl q_next
  | 0, ht, u, q_next, v, res => by
      rw [List.ofFn_succ, List.ofFn_zero]
      dsimp only [TypedReversibleAutomaton.runList, genTypedAutomaton, genStep, stepFunnelFromT]
      constructor
      · intro h
        cases hfh : funnelHalf a₀ a₁ (v 0) u with
        | none => rw [hfh] at h; nomatch h
        | some u' =>
            rw [hfh, Option.map_some] at h
            dsimp only [Option.bind] at h
            have hv0 := ((funnelHalf_eq_some_iff a₀ a₁ (v 0) u u').mp hfh).1
            refine ⟨?_, (Option.some.inj h).symm⟩
            funext i
            rcases Fin.eq_zero i with rfl
            simpa [funnelWord] using hv0
      · rintro ⟨rfl, rfl⟩
        have hfh : funnelHalf a₀ a₁ (funnelWord a₀ a₁ u 0) u =
            some ⟨u.val / 2, div_two_lt_pow u⟩ := by
          rw [funnelHalf_eq_some_iff]
          exact ⟨by simp [funnelWord], rfl⟩
        rw [hfh, Option.map_some]
        rfl
  | t + 1, ht, u, q_next, v, res => by
      rw [List.ofFn_succ]
      dsimp only [TypedReversibleAutomaton.runList, genTypedAutomaton, genStep, stepFunnelFromT]
      let u_half : Fin (2 ^ (t + 1)) := ⟨u.val / 2, div_two_lt_pow u⟩
      let ht' : t < ℓ_pred + 1 := Nat.lt_trans (Nat.lt_succ_self t) ht
      constructor
      · intro h
        cases hfh : funnelHalf a₀ a₁ (v 0) u with
        | none => rw [hfh] at h; nomatch h
        | some u' =>
            rw [hfh, Option.map_some] at h
            dsimp only [Option.bind] at h
            rcases (funnelHalf_eq_some_iff a₀ a₁ (v 0) u u').mp hfh with ⟨hv0, rfl⟩
            rcases (runList_funnel_eq_some_iff ha_ne hcard q_init ht' u_half q_next
              (fun i => v i.succ) res).mp h with ⟨hv_tail, hres⟩
            refine ⟨?_, hres⟩
            funext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simpa [funnelWord] using hv0
            · have hj := congrFun hv_tail j
              simpa [funnelWord] using hj
      · rintro ⟨rfl, rfl⟩
        have hfh : funnelHalf a₀ a₁ (funnelWord a₀ a₁ u 0) u = some u_half := by
          rw [funnelHalf_eq_some_iff]
          exact ⟨by simp [funnelWord], rfl⟩
        rw [hfh, Option.map_some]
        dsimp only [Option.bind]
        exact (runList_funnel_eq_some_iff ha_ne hcard q_init ht' u_half q_next
          (fun i => funnelWord a₀ a₁ u i.succ) (Sum.inl q_next)).mpr ⟨by
            funext j; simp [funnelWord, u_half], rfl⟩

/-! ## Section 4: Asymptotic `s → ∞` limit and main general reversible capacity theorems -/

private theorem sq_le_two_pow_add_two : ∀ k : ℕ, k ^ 2 ≤ 2 ^ (k + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n + 4 => by
      have ih := sq_le_two_pow_add_two (n + 3)
      have hquad : (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := by
        have hring : (n + 4) ^ 2 + (n ^ 2 + 4 * n + 2) = 2 * (n + 3) ^ 2 := by ring
        omega
      calc
        (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := hquad
        _ ≤ 2 * 2 ^ ((n + 3) + 2) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ ((n + 4) + 2) := by
            rw [mul_comm, ← pow_succ]

/-- Fixed-parameter lower bound `((S.card ^ r) : ℝ) ^ (1 / (m * r + (ℓ_pred + 1))) ≤ sccReversibleCapacity G`
for arbitrary opaque `r, ℓ_pred : ℕ` satisfying the funnel cardinality inequality. -/
private theorem rpow_pow_le_sccReversibleCapacity_of_bound
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m r ℓ_pred : ℕ} (hm : 0 < m) (hr : 0 < r)
    {a₀ a₁ : V} (ha_ne : a₀ ≠ a₁)
    {S : Finset (Fin m → V)} (hSne : S.Nonempty)
    (hS : (strongPower G m).IsIndepSet (S : Set (Fin m → V)))
    (hcard : Fintype.card (MidCopy S (m * r) 0) ≤
      Fintype.card (Fin (2 ^ (ℓ_pred + 1)) × InitCopy S r)) :
    ((S.card ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / ((m * r + (ℓ_pred + 1) : ℕ) : ℝ)) ≤
      sccReversibleCapacity G := by
  have hN_pos : 0 < m * r := Nat.mul_pos hm hr
  rcases initConfigFinset_nonempty hm hSne (r := r) with ⟨c₀, hc₀⟩
  let q_init : InitCopy S r := ⟨⟨c₀, hc₀⟩, ⟨0, configMult_pos le_rfl (validPartials S) c₀⟩⟩
  let T := genTypedAutomaton ha_ne hcard q_init
  have hL_pos : 0 < m * r + (ℓ_pred + 1) := by omega
  have hS_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
  have hM_ge1 : 1 ≤ S.card ^ r := Nat.one_le_pow r S.card hS_pos
  have hcycle_iff : ∀ (q₀ : InitCopy S r) (W : Fin (m * r + (ℓ_pred + 1)) → V),
      (∃ q' : GenState S r ℓ_pred, (genRem hN_pos q').val = 0 ∧
        T.runWord W (Sum.inl q₀) = some q') ↔
      ∃ qm : MidCopy S (m * r) 0,
        iterCodeStep S le_rfl (fun i : Fin (m * r) => W (Fin.castAdd (ℓ_pred + 1) i))
          (initToMid q₀) = some qm ∧
        (fun j : Fin (ℓ_pred + 1) => W (Fin.natAdd (m * r) j)) =
          funnelWord a₀ a₁ (enterFunnel hcard qm).1 := by
    intro q₀ W
    let w : Fin (m * r) → V := fun i => W (Fin.castAdd (ℓ_pred + 1) i)
    let v : Fin (ℓ_pred + 1) → V := fun j => W (Fin.natAdd (m * r) j)
    have hW_eq : W = concatWords w v := by
      funext k
      exact Fin.addCases (m := m * r) (n := ℓ_pred + 1)
        (motive := fun idx => W idx = concatWords w v idx)
        (fun i => by simp [w]) (fun j => by simp [v]) k
    have hrun_split : T.runWord W (Sum.inl q₀) =
        (T.runWord w (Sum.inl q₀)).bind (T.runWord v) := by
      conv_lhs => rw [hW_eq]
      exact T.runWord_concatWords w v (Sum.inl q₀)
    rw [hrun_split, runWord_init_code_eq hN_pos ha_ne hcard q_init q₀ w]
    constructor
    · rintro ⟨q', _, hrun⟩
      cases hics : iterCodeStep S le_rfl w (initToMid q₀) with
      | none => rw [hics] at hrun; nomatch hrun
      | some qm =>
          rw [hics, Option.map_some, Option.bind] at hrun
          dsimp only [afterCode] at hrun
          rcases (runList_funnel_eq_some_iff ha_ne hcard q_init
            (Nat.lt_succ_self ℓ_pred) (enterFunnel hcard qm).1 (enterFunnel hcard qm).2
            v q').mp hrun with ⟨hv, _⟩
          exact ⟨qm, rfl, hv⟩
    · rintro ⟨qm, hics, hv⟩
      rw [hics, Option.map_some, Option.bind]
      dsimp only [afterCode]
      refine ⟨Sum.inl (enterFunnel hcard qm).2, by simp [genRem], ?_⟩
      exact (runList_funnel_eq_some_iff ha_ne hcard q_init
        (Nat.lt_succ_self ℓ_pred) (enterFunnel hcard qm).1 (enterFunnel hcard qm).2
        v (Sum.inl (enterFunnel hcard qm).2)).mpr ⟨hv, rfl⟩
  exact rpow_le_sccReversibleCapacity_of_periodicTyped
    (G := G) T hL_pos hM_ge1 (genRem hN_pos)
    (genRem_step hN_pos a₀ a₁ hcard)
    ⟨Sum.inl q_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [genRem]⟩⟩
    (fun q hq => by
      rcases (genRem_eq_zero_iff hN_pos q).mp hq with ⟨q₀, rfl⟩
      rw [isIndepSet_iff]
      intro W₁ hW₁ W₂ hW₂ hne hadj
      rcases (hcycle_iff q₀ W₁).mp hW₁ with ⟨qm₁, hics₁, hv₁⟩
      rcases (hcycle_iff q₀ W₂).mp hW₂ with ⟨qm₂, hics₂, hv₂⟩
      let w₁ : Fin (m * r) → V := fun i => W₁ (Fin.castAdd (ℓ_pred + 1) i)
      let w₂ : Fin (m * r) → V := fun i => W₂ (Fin.castAdd (ℓ_pred + 1) i)
      have hw₁_acc : iterStepConfig S w₁ q₀.1.1 = some ∅ :=
        (iterCodeStep_spec S le_rfl w₁ (initToMid q₀)).mp ⟨qm₁, hics₁⟩
      have hw₂_acc : iterStepConfig S w₂ q₀.1.1 = some ∅ :=
        (iterCodeStep_spec S le_rfl w₂ (initToMid q₀)).mp ⟨qm₂, hics₂⟩
      have hw_eq : w₁ = w₂ := by
        by_contra hw_ne
        have hind := isIndepSet_iterStepConfig_init hS q₀.1.2
        rw [isIndepSet_iff] at hind
        exact hind hw₁_acc hw₂_acc hw_ne
          ⟨hw_ne, fun i => hadj.2 (Fin.castAdd (ℓ_pred + 1) i)⟩
      have hqm_eq : qm₁ = qm₂ := by
        change iterCodeStep S le_rfl w₁ (initToMid q₀) = some qm₁ at hics₁
        change iterCodeStep S le_rfl w₂ (initToMid q₀) = some qm₂ at hics₂
        rw [hw_eq] at hics₁
        exact Option.some.inj (hics₁.symm.trans hics₂)
      subst hqm_eq
      have hv_eq : (fun j : Fin (ℓ_pred + 1) => W₁ (Fin.natAdd (m * r) j)) =
          (fun j : Fin (ℓ_pred + 1) => W₂ (Fin.natAdd (m * r) j)) := hv₁.trans hv₂.symm
      apply hne
      funext k
      exact Fin.addCases (m := m * r) (n := ℓ_pred + 1)
        (motive := fun idx => W₁ idx = W₂ idx)
        (fun i => congrFun hw_eq i) (fun j => congrFun hv_eq j) k)
    (fun q hq => by
      rcases (genRem_eq_zero_iff hN_pos q).mp hq with ⟨q₀, rfl⟩
      let WCode := Finset.univ.filter fun w : Fin (m * r) → V =>
        iterStepConfig S w q₀.1.1 = some ∅
      have hWCode_card : WCode.card = S.card ^ r :=
        card_iterStepConfig_init_eq hm q₀.1.2
      let qmOf : ∀ w : Fin (m * r) → V, w ∈ WCode → MidCopy S (m * r) 0 := fun w hw =>
        Classical.choose ((iterCodeStep_spec S le_rfl w (initToMid q₀)).mpr
          (Finset.mem_filter.mp hw).2)
      have hqmOf_spec : ∀ (w : Fin (m * r) → V) (hw : w ∈ WCode),
          iterCodeStep S le_rfl w (initToMid q₀) = some (qmOf w hw) := fun w hw =>
        Classical.choose_spec ((iterCodeStep_spec S le_rfl w (initToMid q₀)).mpr
          (Finset.mem_filter.mp hw).2)
      let liftW : (Fin (m * r) → V) → Fin (m * r + (ℓ_pred + 1)) → V := fun w =>
        if hw : w ∈ WCode then
          concatWords w (funnelWord a₀ a₁ (enterFunnel hcard (qmOf w hw)).1)
        else
          concatWords w (fun _ => a₀)
      have hlift_first : ∀ (w : Fin (m * r) → V) (i : Fin (m * r)),
          liftW w (Fin.castAdd (ℓ_pred + 1) i) = w i := by
        intro w i
        dsimp only [liftW]
        split_ifs <;> simp
      have hlift_inj : Function.Injective liftW := by
        intro w₁ w₂ hEq
        funext i
        have hi := congrFun hEq (Fin.castAdd (ℓ_pred + 1) i)
        rwa [hlift_first, hlift_first] at hi
      rw [← hWCode_card, ← Finset.card_map ⟨liftW, hlift_inj⟩]
      refine Finset.card_le_card fun W hW => ?_
      rcases Finset.mem_map.mp hW with ⟨w, hw, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine (hcycle_iff q₀ (liftW w)).mpr ⟨qmOf w hw, ?_, ?_⟩
      · have hw_proj :
            (fun i : Fin (m * r) => liftW w (Fin.castAdd (ℓ_pred + 1) i)) = w :=
          funext (hlift_first w)
        rw [hw_proj]
        exact hqmOf_spec w hw
      · funext j
        dsimp only [liftW]
        rw [dite_eq_left hw]
        simp)

/-- Finite-power lower bound `|S|^{1/m} ≤ sccReversibleCapacity G` in Meiburg's strongly connected
single-state Algorithm-1 normal form on **every** nonempty finite simple graph `G` (without
assuming vertex-transitivity). -/
theorem rpow_card_le_sccReversibleCapacity
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {m : ℕ} (hm : 0 < m)
    {S : Finset (Fin m → V)} (hS : (strongPower G m).IsIndepSet (S : Set (Fin m → V))) :
    (S.card : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ sccReversibleCapacity G := by
  by_cases hS2 : 2 ≤ S.card
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- Since `2 ≤ S.card ≤ |V|^m` and `0 < m`, `V` has at least two distinct vertices `a₀ ≠ a₁`
    have hV2 : 2 ≤ Fintype.card V := by
      by_contra hlt2
      have hle1 : Fintype.card V ≤ 1 := by omega
      have hcard_le : S.card ≤ Fintype.card V ^ m := by
        simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ S
      have hpow_le : Fintype.card V ^ m ≤ 1 ^ m := Nat.pow_le_pow_left hle1 m
      rw [one_pow] at hpow_le
      omega
    have hex_pair : ∃ a₀ a₁ : V, a₀ ≠ a₁ := by
      have h1 : 1 < Fintype.card V := by omega
      rw [Fintype.one_lt_card_iff] at h1
      exact h1
    rcases hex_pair with ⟨a₀, a₁, ha_ne⟩
    let P := validPartials S
    let K := P.card
    let mK := m * K
    have hK_pos : 0 < K :=
      Finset.card_pos.mpr ⟨emptyPartial V m, emptyPartial_mem_validPartials hm hSne⟩
    have hmK_pos : 0 < mK := Nat.mul_pos hm hK_pos
    -- Step 1: Prove `((S.card ^ (2 ^ s)) : ℝ) ^ (1 / (N + ℓ)) ≤ sccReversibleCapacity G` for all `s`
    have hscale_le : ∀ s : ℕ,
        ((S.card ^ (2 ^ s) : ℕ) : ℝ) ^
          ((1 : ℝ) / ((m * 2 ^ s + (s + m + mK + 1) * mK : ℕ) : ℝ)) ≤
          sccReversibleCapacity G := by
      intro s
      have hr_pos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
      have hℓ_pos : 0 < (s + m + mK + 1) * mK := Nat.mul_pos (by omega) hmK_pos
      have hℓ_eq : (s + m + mK + 1) * mK - 1 + 1 = (s + m + mK + 1) * mK :=
        Nat.sub_add_cancel hℓ_pos
      have hcard : Fintype.card (MidCopy S (m * 2 ^ s) 0) ≤
          Fintype.card (Fin (2 ^ (((s + m + mK + 1) * mK - 1) + 1)) × InitCopy S (2 ^ s)) := by
        rw [hℓ_eq]
        exact card_midCopy_zero_le_funnel hm hSne
      have hb := rpow_pow_le_sccReversibleCapacity_of_bound hm hr_pos ha_ne hSne hS hcard
      simpa only [hℓ_eq] using hb
    -- Step 2: Take logarithms and send `s → ∞` via `k^2 ≤ 2^(k + 2)`
    let C : ℝ := sccReversibleCapacity G
    have hC_ge1 : (1 : ℝ) ≤ C := one_le_sccReversibleCapacity G
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
    have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC_ge1
    have hS_gt1 : (1 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS2
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_trans zero_lt_one hS_gt1
    let logS : ℝ := Real.log (S.card : ℝ)
    have hlogS_pos : 0 < logS := Real.log_pos hS_gt1
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    suffices hlog_le : logS ≤ (m : ℝ) * Real.log C by
      change (S.card : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ C
      rw [Real.rpow_def_of_pos hS_pos, ← Real.exp_log hC_pos]
      apply Real.exp_le_exp.mpr
      have hdiv : logS * ((1 : ℝ) / (m : ℝ)) = logS / (m : ℝ) := mul_one_div logS (m : ℝ)
      rw [hdiv, div_le_iff₀ hm_posR]
      linarith
    by_contra hlt_log
    push Not at hlt_log
    let ε : ℝ := logS - (m : ℝ) * Real.log C
    have hε_pos : 0 < ε := sub_pos.mpr hlt_log
    let A : ℝ := ((m + mK + 4) * mK : ℝ) * Real.log C
    have hA_nn : 0 ≤ A := by positivity
    let k : ℕ := max 1 (Nat.ceil (A / ε) + 1)
    have hk_ge1 : 1 ≤ k := le_max_left 1 _
    have hk_gt : A / ε < (k : ℝ) := by
      have h1 : Nat.ceil (A / ε) + 1 ≤ k := le_max_right 1 _
      calc
        A / ε ≤ (Nat.ceil (A / ε) : ℝ) := Nat.le_ceil _
        _ < ((Nat.ceil (A / ε) + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self _)
        _ ≤ (k : ℝ) := Nat.cast_le.mpr h1
    have hA_lt_kε : A < (k : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hk_gt
    let s : ℕ := k + 2
    let r : ℕ := 2 ^ s
    let N : ℕ := m * r
    let ℓ : ℕ := (s + m + mK + 1) * mK
    have hs_bound : ((S.card ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / ((N + ℓ : ℕ) : ℝ)) ≤ C :=
      hscale_le s
    have hNL_pos : (0 : ℝ) < ((N + ℓ : ℕ) : ℝ) := by
      have hr_pos : 0 < r := Nat.pos_of_ne_zero (by positivity)
      have : 0 < N + ℓ := Nat.add_pos_left (Nat.mul_pos hm hr_pos) ℓ
      exact Nat.cast_pos.mpr this
    have hrpow_eq : ((S.card ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / ((N + ℓ : ℕ) : ℝ)) =
        (S.card : ℝ) ^ ((r : ℝ) / ((N + ℓ : ℕ) : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (S.card : ℝ) r,
        ← Real.rpow_mul hS_pos.le, mul_one_div]
    rw [hrpow_eq] at hs_bound
    have hlog_ineq : ((r : ℝ) / ((N + ℓ : ℕ) : ℝ)) * logS ≤ Real.log C := by
      have hl := Real.log_le_log (Real.rpow_pos_of_pos hS_pos _) hs_bound
      rwa [Real.log_rpow hS_pos] at hl
    have hmul_ineq : (r : ℝ) * logS ≤ ((N + ℓ : ℕ) : ℝ) * Real.log C := by
      have h1 : (r : ℝ) * logS / ((N + ℓ : ℕ) : ℝ) ≤ Real.log C := by
        simpa [div_mul_eq_mul_div] using hlog_ineq
      linarith [(div_le_iff₀ hNL_pos).mp h1]
    have hNL_cast : ((N + ℓ : ℕ) : ℝ) = (m : ℝ) * (r : ℝ) + (ℓ : ℝ) := by
      dsimp only [N]
      push_cast
      ring
    have hr_eps : (r : ℝ) * ε ≤ (ℓ : ℝ) * Real.log C := by
      rw [hNL_cast] at hmul_ineq
      dsimp only [ε]
      linarith
    have hk_sq_le_r : (k : ℝ) ^ 2 ≤ (r : ℝ) := by
      have hnat : k ^ 2 ≤ r := sq_le_two_pow_add_two k
      exact_mod_cast hnat
    have hℓ_le : (ℓ : ℝ) ≤ (k : ℝ) * (((m + mK + 4) * mK : ℕ) : ℝ) := by
      have hnat : ℓ ≤ k * ((m + mK + 4) * mK) := by
        have hlin : k + 2 + m + mK + 1 ≤ k * (m + mK + 4) := by nlinarith
        calc
          ℓ = (k + 2 + m + mK + 1) * mK := rfl
          _ ≤ (k * (m + mK + 4)) * mK := Nat.mul_le_mul_right mK hlin
          _ = k * ((m + mK + 4) * mK) := Nat.mul_assoc _ _ _
      exact_mod_cast hnat
    have hℓ_log : (ℓ : ℝ) * Real.log C ≤ (k : ℝ) * A := by
      calc
        (ℓ : ℝ) * Real.log C
            ≤ ((k : ℝ) * (((m + mK + 4) * mK : ℕ) : ℝ)) * Real.log C :=
              mul_le_mul_of_nonneg_right hℓ_le hlogC_nn
        _ = (k : ℝ) * A := by dsimp only [A]; push_cast; ring
    have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  · -- Degenerate case `S.card ≤ 1`: `(S.card : ℝ) ^ (1 / m) ≤ 1 ≤ sccReversibleCapacity G`
    have hle1 : S.card ≤ 1 := by omega
    refine le_trans ?_ (one_le_sccReversibleCapacity G)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [h0, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))]
      exact zero_le_one
    · rw [h1, Nat.cast_one, Real.one_rpow]

/-- **Exact Equality `Θ_REV^{SCC}(G) = Θ(G)` on Every Nonempty Finite Simple Graph**:
For every nonempty finite simple graph `G` (without assuming vertex-transitivity), Meiburg's
Section 3 normal-form reversible capacity — over strongly connected finite reversible partial DFAs
with single accepting state `accept = {init}` passing Section 3.3 Algorithm 1 — equals its Shannon
capacity `shannonCapacity G`. -/
theorem sccReversibleCapacity_eq_shannonCapacity
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    sccReversibleCapacity G = shannonCapacity G := by
  apply le_antisymm
  · exact le_trans (sccReversibleCapacity_le_reversibleCapacity G)
      (reversibleCapacity_le_shannonCapacity G)
  · unfold shannonCapacity
    have : Nonempty {n : ℕ // 0 < n} := ⟨⟨1, Nat.one_pos⟩⟩
    refine ciSup_le fun ⟨m, hm⟩ => ?_
    rcases (strongPower G m).exists_isNIndepSet_indepNum with ⟨S, hS, hcard⟩
    rw [← hcard]
    exact rpow_card_le_sccReversibleCapacity hm hS

/-- **Exact Equality `Θ_REV(G) = Θ(G)` on Every Nonempty Finite Simple Graph**:
For every nonempty finite simple graph `G` (without assuming vertex-transitivity), Meiburg's
Section 5 operational reversible-automaton capacity equals its Shannon capacity. -/
theorem reversibleCapacity_eq_shannonCapacity
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    reversibleCapacity G = shannonCapacity G := by
  apply le_antisymm
  · exact reversibleCapacity_le_shannonCapacity G
  · rw [← sccReversibleCapacity_eq_shannonCapacity G]
    exact sccReversibleCapacity_le_reversibleCapacity G

/-- **General Affirmative Resolution of Meiburg's Reversible Capacity Question (2025, Section 5)**:
For every nonempty finite simple graph `G`, both its Section 3 strongly connected normal-form
reversible capacity `sccReversibleCapacity G` and its Section 5 unrestricted reversible capacity
`reversibleCapacity G` equal `shannonCapacity G`. -/
theorem meiburg_reversibleCapacity_eq_shannonCapacity
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    sccReversibleCapacity G = shannonCapacity G ∧
      reversibleCapacity G = shannonCapacity G :=
  ⟨sccReversibleCapacity_eq_shannonCapacity G, reversibleCapacity_eq_shannonCapacity G⟩

end
end TruthMines.Results.ShannonCapacityComputability
