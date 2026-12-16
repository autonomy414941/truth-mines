import TruthMines.ShannonCapacityComputability.LiteralMixedCondition
import Mathlib.Order.LiminfLimsup

/-!
# Exact Reversible-Automaton Capacity Equality on Vertex-Transitive Graphs

Resolves the reversible-capacity question of Alexander Meiburg,
*"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`, Section 5 & Appendix A) — *"whether
reversible regular languages achieve the full Shannon capacity"* — on the class of all finite
simple vertex-transitive graphs:

* **Operational Formalization (`ReversibleGraphAutomaton`, `IsDistinguishable`, `growthRate`,
  `reversibleCapacity`)**: Formalizes Meiburg's Section 2 & Section 5 model verbatim: a finite
  `k`-state reversible partial DFA (`ReversiblePartialDFA V k`, Definition 5.1, where each symbol
  transition matrix is a `0`–`1` subpermutation / partial injection) equipped with an initial state
  `init : Fin k` and accepting set `accept : Finset (Fin k)` recognizes a distinguishable
  (zero-error) graph language on `G` (Definition 2.1) iff for every word length `n`, its accepted
  `n`-letter words form an independent set in `strongPower G n` (`G^{\boxtimes n}`), with growth
  rate `limsup_{n → ∞} |L(n)|^{1/n}` (Definition 2.2) and reversible capacity
  `Θ_REV(G) = sup_A growthRate(A)` (Section 5).
* **Automorphism-Carry Reversible Automaton (`autCarryAutomaton`)**: Given any nonempty finite
  vertex-transitive simple graph `G` (`IsVertexTransitive G`), any block length `m ≥ 1`, and any
  nonempty independent set `S ⊆ V(G^{\boxtimes m})`, constructs an explicit finite `m`-periodic
  reversible partial DFA whose state carries `(m - 1)` coset-stabilizer automorphism slots
  `(x_i, h_i) ∈ V × Stab(G, v₀)`. At each intermediate step `0 ≤ p < m - 1`, reading symbol `X`
  reversibly converts the stored automorphism `g_p = τ_{x_p} ∘ h_p` into the untwisted symbol
  `x'_p = g_p⁻¹(X)` and stabilizer witness `h'_p = τ_X⁻¹ ∘ g_p ∘ τ_{x'_p} ∈ Stab(G, v₀)`; at step
  `m - 1`, membership of `(x'_0, …, x'_{m-2}, X)` in `S` is checked while preserving the slots as
  the next block's automorphism carries. Every `N`-block run (`n = N * m`) accepts exact cardinality
  `|S| ^ N` and forms an independent set in `G^{\boxtimes (N * m)}`, eliminating the
  `⌈log_{|G|} |S|⌉` rewinding suffix overhead of Meiburg's Section 5.1 Theorem 10 on
  vertex-transitive graphs.
* **Exact Equality (`reversibleCapacity_eq_shannonCapacity_of_isVertexTransitive`)**: For every
  nonempty finite vertex-transitive simple graph `G`,
  `reversibleCapacity G = shannonCapacity G` (`Θ_REV(G) = Θ(G)`), establishing in particular
  `Θ_REV(C_n) = Θ(C_n)` for all cycle graphs `C_n` (`n ≥ 1`, upgrading Meiburg's Appendix A
  Theorem 15 bound `Θ_REV(C_7) ≥ √10` to exact equality `Θ_REV(C_7) = Θ(C_7)`).
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph Filter TruthMines.ShannonCapacitySevenCycle

noncomputable section

/-! ## Section 1: Operational reversible graph automata and `Θ_REV(G)` (Meiburg §2 & §5) -/

/-- Multi-step execution of a `k`-state reversible partial DFA along a list of symbols. -/
def runList {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) :
    List V → Fin k → Option (Fin k)
  | [], s => some s
  | g :: w, s => (M.step g s).bind (runList M w)

@[simp]
theorem runList_nil {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) (s : Fin k) :
    runList M [] s = some s := rfl

@[simp]
theorem runList_cons {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k)
    (g : V) (w : List V) (s : Fin k) :
    runList M (g :: w) s = (M.step g s).bind (runList M w) := rfl

theorem runList_append {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) :
    ∀ (w₁ w₂ : List V) (s : Fin k),
      runList M (w₁ ++ w₂) s = (runList M w₁ s).bind (runList M w₂)
  | [], _, _ => rfl
  | g :: w₁, w₂, s => by
      simp only [List.cons_append, runList_cons]
      cases M.step g s with
      | none => rfl
      | some t => exact runList_append M w₁ w₂ t

theorem runList_inj {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) :
    ∀ (w : List V) {s₁ s₂ t : Fin k},
      runList M w s₁ = some t → runList M w s₂ = some t → s₁ = s₂
  | [], _, _, _, h₁, h₂ => by
      rw [runList_nil] at h₁ h₂
      exact (Option.some.inj h₁).trans (Option.some.inj h₂).symm
  | g :: w, s₁, s₂, t, h₁, h₂ => by
      rw [runList_cons] at h₁ h₂
      cases hs₁ : M.step g s₁ with
      | none => rw [hs₁] at h₁; nomatch h₁
      | some u₁ =>
          cases hs₂ : M.step g s₂ with
          | none => rw [hs₂] at h₂; nomatch h₂
          | some u₂ =>
              rw [hs₁] at h₁
              rw [hs₂] at h₂
              have hu : u₁ = u₂ := runList_inj M w h₁ h₂
              subst hu
              exact M.step_inj g hs₁ hs₂

/-- Execution of `M` on an `n`-letter word `f : Fin n → V` via `List.ofFn f`. -/
def runWord {V : Type*} {k n : ℕ} (M : ReversiblePartialDFA V k)
    (f : Fin n → V) (s : Fin k) : Option (Fin k) :=
  runList M (List.ofFn f) s

theorem ofFn_concatWords {V : Type*} {d₁ d₂ : ℕ} (u : Fin d₁ → V) (v : Fin d₂ → V) :
    List.ofFn (concatWords u v) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    by_cases hi : i < d₁
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
      have hfin : (⟨i, by simpa using h₁⟩ : Fin (d₁ + d₂)) = Fin.castAdd d₂ ⟨i, hi⟩ := by
        ext; rfl
      rw [hfin, concatWords_castAdd]
    · have hge : d₁ ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn]
      have hfin : (⟨i, by simpa using h₁⟩ : Fin (d₁ + d₂)) =
          Fin.natAdd d₁ ⟨i - d₁, by simp at h₁; omega⟩ := by
        ext; simp [Nat.add_sub_of_le hge]
      rw [hfin, concatWords_natAdd]
      congr 1
      ext
      simp

theorem runWord_concatWords {V : Type*} {k d₁ d₂ : ℕ} (M : ReversiblePartialDFA V k)
    (u : Fin d₁ → V) (v : Fin d₂ → V) (s : Fin k) :
    runWord M (concatWords u v) s = (runWord M u s).bind (runWord M v) := by
  unfold runWord
  rw [ofFn_concatWords, runList_append]

/-- An operational `k`-state reversible partial DFA with designated initial state and accepting
state set (Meiburg `arXiv:2403.10985v1`, §2 & §5). -/
structure ReversibleGraphAutomaton (V : Type*) (k : ℕ) where
  dfa : ReversiblePartialDFA V k
  init : Fin k
  accept : Finset (Fin k)

/-- The finite set `L(n)` of `n`-letter words over `V` accepted by `A`. -/
def acceptedWords {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) (n : ℕ) : Finset (Fin n → V) :=
  open Classical in
  Finset.univ.filter fun f : Fin n → V =>
    ∃ q ∈ A.accept, runWord A.dfa f A.init = some q

theorem mem_acceptedWords_iff {V : Type*} [Fintype V] [DecidableEq V] {k n : ℕ}
    (A : ReversibleGraphAutomaton V k) (f : Fin n → V) :
    f ∈ acceptedWords A n ↔ ∃ q ∈ A.accept, runWord A.dfa f A.init = some q := by
  classical
  simp [acceptedWords]

/-- Meiburg Definition 2.1: `A` recognizes a distinguishable (zero-error) graph language on `G`
iff for every word length `n`, its accepted `n`-letter words form an independent set in
`strongPower G n` (`G^{\boxtimes n}`). -/
def IsDistinguishable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (A : ReversibleGraphAutomaton V k) : Prop :=
  ∀ n : ℕ, (strongPower G n).IsIndepSet (acceptedWords A n : Set (Fin n → V))

/-- Normalized length-`n` rate `|L(n)|^{1/n}` of `A`. -/
def wordRate {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) (n : ℕ) : ℝ :=
  ((acceptedWords A n).card : ℝ) ^ ((1 : ℝ) / (n : ℝ))

/-- Meiburg Definition 2.2: growth rate `limsup_{n → ∞} |L(n)|^{1/n}` of the regular language
recognized by `A`. -/
def growthRate {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) : ℝ :=
  Filter.limsup (wordRate A) Filter.atTop

theorem wordRate_nonneg {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) (n : ℕ) : 0 ≤ wordRate A n := by
  unfold wordRate
  positivity

theorem wordRate_le_card {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) {n : ℕ} (hn : 0 < n) :
    wordRate A n ≤ (Fintype.card V : ℝ) := by
  unfold wordRate
  have hcard : (acceptedWords A n).card ≤ Fintype.card V ^ n := by
    simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (acceptedWords A n)
  have hcast : ((acceptedWords A n).card : ℝ) ≤ (Fintype.card V : ℝ) ^ n := by
    exact_mod_cast hcard
  calc
    ((acceptedWords A n).card : ℝ) ^ ((1 : ℝ) / (n : ℝ))
        ≤ ((Fintype.card V : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by positivity)
    _ = (Fintype.card V : ℝ) := by
      rw [← Real.rpow_natCast (Fintype.card V : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [mul_one_div_cancel hne, Real.rpow_one]

theorem isBoundedUnder_wordRate {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (wordRate A) := by
  refine Filter.isBoundedUnder_of ⟨(Fintype.card V : ℝ) + 1, fun n => ?_⟩
  by_cases hn : 0 < n
  · linarith [wordRate_le_card A hn]
  · have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst h0
    unfold wordRate
    simp only [Nat.cast_zero, div_zero, Real.rpow_zero]
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    linarith

theorem isCoboundedUnder_wordRate {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (wordRate A) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (wordRate_nonneg A)

theorem growthRate_le_shannonCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (A : ReversibleGraphAutomaton V k)
    (hdist : IsDistinguishable G A) :
    growthRate A ≤ shannonCapacity G := by
  apply Filter.limsup_le_of_le (isCoboundedUnder_wordRate A)
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.one_pos hn
  have hind : (acceptedWords A n).card ≤ (strongPower G n).indepNum :=
    (hdist n).card_le_indepNum
  calc
    wordRate A n = ((acceptedWords A n).card : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := rfl
    _ ≤ ((strongPower G n).indepNum : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hind) (by positivity)
    _ ≤ shannonCapacity G :=
      le_ciSup (bddAbove_shannonCapacity_range G) ⟨n, hn_pos⟩

/-- Set of growth rates attained by finite reversible partial DFAs recognizing distinguishable
languages on `G` (Meiburg `arXiv:2403.10985v1`, §5). -/
def reversibleGrowthScoreSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Set ℝ :=
  { r : ℝ | ∃ (k : ℕ) (A : ReversibleGraphAutomaton V k),
      IsDistinguishable G A ∧ r = growthRate A }

/-- Meiburg Section 5: the reversible capacity `Θ_REV(G)` of a finite simple graph `G`, defined as
the supremum of language growth rates over all finite reversible partial DFAs recognizing
distinguishable (zero-error) graph languages on `G`. -/
def reversibleCapacity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sSup (reversibleGrowthScoreSet G)

/-- Trivial `1`-state reversible partial DFA with no transitions and empty accepting set. -/
def emptyReversibleAutomaton (V : Type*) : ReversibleGraphAutomaton V 1 where
  dfa :=
    { step := fun _ _ => none
      step_inj := fun _ {_ _ _} h₁ _ => nomatch h₁ }
  init := 0
  accept := ∅

theorem emptyReversibleAutomaton_acceptedWords {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) :
    acceptedWords (emptyReversibleAutomaton V) n = ∅ := by
  ext f
  rw [mem_acceptedWords_iff]
  simp [emptyReversibleAutomaton]

theorem emptyReversibleAutomaton_isDistinguishable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsDistinguishable G (emptyReversibleAutomaton V) := by
  intro n
  rw [emptyReversibleAutomaton_acceptedWords]
  simp [isIndepSet_iff]

theorem nonempty_reversibleGrowthScoreSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (reversibleGrowthScoreSet G).Nonempty :=
  ⟨growthRate (emptyReversibleAutomaton V), 1, emptyReversibleAutomaton V,
    emptyReversibleAutomaton_isDistinguishable G, rfl⟩

theorem bddAbove_reversibleGrowthScoreSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : BddAbove (reversibleGrowthScoreSet G) := by
  refine ⟨shannonCapacity G, ?_⟩
  rintro _ ⟨k, A, hdist, rfl⟩
  exact growthRate_le_shannonCapacity G A hdist

/-- **Meiburg Section 5 Soundness Upper Bound (`Θ_REV(G) ≤ Θ(G)`)**:
The reversible capacity of any finite simple graph is at most its Shannon capacity. -/
theorem reversibleCapacity_le_shannonCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : reversibleCapacity G ≤ shannonCapacity G := by
  apply csSup_le (nonempty_reversibleGrowthScoreSet G)
  rintro _ ⟨k, A, hdist, rfl⟩
  exact growthRate_le_shannonCapacity G A hdist

/-- Polymorphic-state reversible partial DFA over alphabet `V` and finite state type `Q`, which
transports canonically along `Fintype.equivFin Q` to a `ReversibleGraphAutomaton V (Fintype.card Q)`. -/
structure TypedReversibleAutomaton (V Q : Type*) where
  step : V → Q → Option Q
  step_inj : ∀ (g : V) {s₁ s₂ t : Q}, step g s₁ = some t → step g s₂ = some t → s₁ = s₂
  init : Q
  accept : Q → Prop

def TypedReversibleAutomaton.runList {V Q : Type*} (T : TypedReversibleAutomaton V Q) :
    List V → Q → Option Q
  | [], s => some s
  | g :: w, s => (T.step g s).bind (T.runList w)

def TypedReversibleAutomaton.runWord {V Q : Type*} {n : ℕ}
    (T : TypedReversibleAutomaton V Q) (f : Fin n → V) (s : Q) : Option Q :=
  T.runList (List.ofFn f) s

theorem TypedReversibleAutomaton.runList_append {V Q : Type*}
    (T : TypedReversibleAutomaton V Q) :
    ∀ (w₁ w₂ : List V) (s : Q),
      T.runList (w₁ ++ w₂) s = (T.runList w₁ s).bind (T.runList w₂)
  | [], _, _ => rfl
  | g :: w₁, w₂, s => by
      simp only [List.cons_append, TypedReversibleAutomaton.runList]
      cases T.step g s with
      | none => rfl
      | some t => exact T.runList_append w₁ w₂ t

theorem TypedReversibleAutomaton.runWord_concatWords {V Q : Type*} {d₁ d₂ : ℕ}
    (T : TypedReversibleAutomaton V Q) (u : Fin d₁ → V) (v : Fin d₂ → V) (s : Q) :
    T.runWord (concatWords u v) s = (T.runWord u s).bind (T.runWord v) := by
  unfold TypedReversibleAutomaton.runWord
  rw [ofFn_concatWords, T.runList_append]

/-- Reindex a `TypedReversibleAutomaton V Q` along an equivalence `e : Q ≃ Fin k`. -/
def TypedReversibleAutomaton.toFinAutomaton {V Q : Type*} {k : ℕ}
    (T : TypedReversibleAutomaton V Q) (e : Q ≃ Fin k) :
    ReversibleGraphAutomaton V k :=
  open Classical in
  { dfa :=
      { step := fun g i => (T.step g (e.symm i)).map e
        step_inj := by
          intro g i₁ i₂ j h₁ h₂
          cases hs₁ : T.step g (e.symm i₁) with
          | none => rw [hs₁] at h₁; nomatch h₁
          | some t₁ =>
              cases hs₂ : T.step g (e.symm i₂) with
              | none => rw [hs₂] at h₂; nomatch h₂
              | some t₂ =>
                  rw [hs₁, Option.map_some] at h₁
                  rw [hs₂, Option.map_some] at h₂
                  have ht : t₁ = t₂ := e.injective ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
                  subst ht
                  exact e.symm.injective (T.step_inj g hs₁ hs₂) }
    init := e T.init
    accept := Finset.univ.filter (fun i : Fin k => T.accept (e.symm i)) }

theorem TypedReversibleAutomaton.runList_toFinAutomaton {V Q : Type*} {k : ℕ}
    (T : TypedReversibleAutomaton V Q) (e : Q ≃ Fin k) :
    ∀ (w : List V) (s : Q),
      ShannonCapacityComputability.runList (T.toFinAutomaton e).dfa w (e s) =
        (T.runList w s).map e
  | [], s => rfl
  | g :: w, s => by
      simp only [ShannonCapacityComputability.runList, TypedReversibleAutomaton.runList,
        TypedReversibleAutomaton.toFinAutomaton, Equiv.symm_apply_apply]
      cases T.step g s with
      | none => rfl
      | some t =>
          exact T.runList_toFinAutomaton e w t

theorem TypedReversibleAutomaton.mem_acceptedWords_toFinAutomaton
    {V Q : Type*} [Fintype V] [DecidableEq V] {k n : ℕ}
    (T : TypedReversibleAutomaton V Q) (e : Q ≃ Fin k) (f : Fin n → V) :
    f ∈ acceptedWords (T.toFinAutomaton e) n ↔
      ∃ q : Q, T.accept q ∧ T.runWord f T.init = some q := by
  classical
  rw [mem_acceptedWords_iff]
  have hrun : ShannonCapacityComputability.runWord (T.toFinAutomaton e).dfa f
      (T.toFinAutomaton e).init = (T.runWord f T.init).map e :=
    T.runList_toFinAutomaton e (List.ofFn f) T.init
  rw [hrun]
  constructor
  · rintro ⟨i, hi, hmap⟩
    cases hr : T.runWord f T.init with
    | none => rw [hr] at hmap; nomatch hmap
    | some q =>
        rw [hr, Option.map_some] at hmap
        have hiq : e q = i := Option.some.inj hmap
        subst hiq
        have hacc : T.accept q := by
          simpa [TypedReversibleAutomaton.toFinAutomaton] using (Finset.mem_filter.mp hi).2
        exact ⟨q, hacc, rfl⟩
  · rintro ⟨q, hacc, hr⟩
    refine ⟨e q, ?_, by simp [hr]⟩
    simp [TypedReversibleAutomaton.toFinAutomaton, hacc]

/-! ## Section 2: Vertex-transitive graphs and the automorphism-carry reversible DFA -/

/-- A simple graph `G` is vertex-transitive if its automorphism group `G ≃g G` acts transitively
on its vertex type `V`. -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- Stabilizer subgroup `{ h : G ≃g G // h v₀ = v₀ }` of a base vertex `v₀`. -/
def Stab {V : Type*} (G : SimpleGraph V) (v₀ : V) : Type _ :=
  { h : G ≃g G // h v₀ = v₀ }

noncomputable instance fintypeGraphAut {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (G ≃g G) :=
  open Classical in
  Fintype.ofInjective (fun φ : G ≃g G => φ.toEquiv) (fun φ₁ φ₂ h => by
    ext x
    exact Equiv.congr_fun h x)

noncomputable instance fintypeStab {V : Type*} [Fintype V] (G : SimpleGraph V) (v₀ : V) :
    Fintype (Stab G v₀) :=
  open Classical in Subtype.fintype (fun h : G ≃g G => h v₀ = v₀)

/-- Reconstruct a graph automorphism `g : G ≃g G` from a coset-stabilizer pair
`s = (x, h) : V × Stab G v₀` via `g(z) = τ_x(h(z))`, satisfying `g(v₀) = x`. -/
def slotAut {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (s : V × Stab G v₀) : G ≃g G :=
  s.2.1.trans (τ s.1)

theorem slotAut_apply {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (s : V × Stab G v₀) (z : V) :
    slotAut τ s z = τ s.1 (s.2.1 z) := rfl

theorem slotAut_base {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x) (s : V × Stab G v₀) :
    slotAut τ s v₀ = s.1 := by
  change τ s.1 (s.2.1 v₀) = s.1
  rw [s.2.2, hτ s.1]

theorem slotAut_injective {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x) :
    Function.Injective (slotAut (G := G) (v₀ := v₀) τ) := by
  rintro ⟨x₁, h₁, hh₁⟩ ⟨x₂, h₂, hh₂⟩ heq
  have hx : x₁ = x₂ := by
    have hb := congrArg (fun φ : G ≃g G => φ v₀) heq
    simpa [slotAut_base τ hτ] using hb
  subst hx
  congr 1
  apply Subtype.ext
  ext z
  have hz := congrArg (fun φ : G ≃g G => φ z) heq
  exact (τ x₁).injective hz

/-- Reversible single-symbol slot update: reading symbol `X : V` against stored automorphism
`g = slotAut τ s` produces the untwisted symbol `x' = g⁻¹(X)` together with the stabilizer element
`h' = τ_X⁻¹ ∘ g ∘ τ_{x'} ∈ Stab G v₀`. -/
def twistSlot {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    (s : V × Stab G v₀) (X : V) : V × Stab G v₀ :=
  let g : G ≃g G := slotAut τ s
  let x' : V := g.symm X
  ⟨x', ⟨(τ x').trans (g.trans (τ X).symm), by
    change (τ X).symm (g (τ x' v₀)) = v₀
    rw [hτ x', g.apply_symm_apply]
    exact (τ X).injective (by rw [(τ X).apply_symm_apply, hτ X])⟩⟩

@[simp]
theorem twistSlot_fst {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    (s : V × Stab G v₀) (X : V) :
    (twistSlot τ hτ s X).1 = (slotAut τ s).symm X := rfl

theorem twistSlot_injective {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x) (X : V) :
    Function.Injective (fun s : V × Stab G v₀ => twistSlot τ hτ s X) := by
  intro s₁ s₂ heq
  let g₁ : G ≃g G := slotAut τ s₁
  let g₂ : G ≃g G := slotAut τ s₂
  have hx : g₁.symm X = g₂.symm X := congrArg Prod.fst heq
  let x' : V := g₁.symm X
  have hstab : ((τ x').trans (g₁.trans (τ X).symm)) =
      ((τ x').trans (g₂.trans (τ X).symm)) := by
    have h2 : (twistSlot τ hτ s₁ X).2.1 = (twistSlot τ hτ s₂ X).2.1 :=
      congrArg (fun p : V × Stab G v₀ => p.2.1) heq
    simpa [twistSlot, g₁, g₂, x', ← hx] using h2
  have hg : g₁ = g₂ := by
    ext z
    have hw := congrArg (fun φ : G ≃g G => φ ((τ x').symm z)) hstab
    have hw' : (τ X).symm (g₁ (τ x' ((τ x').symm z))) =
        (τ X).symm (g₂ (τ x' ((τ x').symm z))) := hw
    rw [(τ x').apply_symm_apply] at hw'
    exact (τ X).symm.injective hw'
  exact slotAut_injective τ hτ hg

/-- State space `Fin m × (Fin (m - 1) → V × Stab G v₀)` of the `m`-periodic automorphism-carry
reversible partial DFA. -/
abbrev CarryState {V : Type*} (G : SimpleGraph V) (v₀ : V) (m : ℕ) : Type _ :=
  Fin m × (Fin (m - 1) → V × Stab G v₀)

/-- Single-step transition of the `m`-periodic automorphism-carry reversible partial DFA. -/
def autCarryStep {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (X : V) (st : CarryState G v₀ m) : Option (CarryState G v₀ m) :=
  if hlt : st.1.val + 1 < m then
    some (⟨st.1.val + 1, hlt⟩,
      Function.update st.2 ⟨st.1.val, by omega⟩ (twistSlot τ hτ (st.2 ⟨st.1.val, by omega⟩) X))
  else if (fun j : Fin m => if hj : j.val < m - 1 then (st.2 ⟨j.val, hj⟩).1 else X) ∈ S then
    some (⟨0, hm⟩, st.2)
  else
    none

theorem autCarryStep_inj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V)) (X : V)
    {s₁ s₂ tgt : CarryState G v₀ m}
    (h₁ : autCarryStep τ hτ hm S X s₁ = some tgt)
    (h₂ : autCarryStep τ hτ hm S X s₂ = some tgt) : s₁ = s₂ := by
  unfold autCarryStep at h₁ h₂
  split_ifs at h₁ with hlt₁ hmem₁
  · split_ifs at h₂ with hlt₂ _
    · have ht₁ := Option.some.inj h₁
      have ht₂ := Option.some.inj h₂
      have hp : s₁.1 = s₂.1 := by
        ext
        have h1v := congrArg (fun z : CarryState G v₀ m => z.1.val) ht₁
        have h2v := congrArg (fun z : CarryState G v₀ m => z.1.val) ht₂
        dsimp at h1v h2v
        omega
      rcases s₁ with ⟨p₁, sl₁⟩
      rcases s₂ with ⟨p₂, sl₂⟩
      dsimp at hp hlt₁ hlt₂ ht₁ ht₂
      subst hp
      congr 1
      have hsl : Function.update sl₁ ⟨p₁.val, by omega⟩
          (twistSlot τ hτ (sl₁ ⟨p₁.val, by omega⟩) X) =
        Function.update sl₂ ⟨p₁.val, by omega⟩
          (twistSlot τ hτ (sl₂ ⟨p₁.val, by omega⟩) X) :=
        (congrArg Prod.snd ht₁).trans (congrArg Prod.snd ht₂).symm
      funext j
      by_cases hj : j = ⟨p₁.val, by omega⟩
      · subst hj
        have hidx := congrFun hsl ⟨p₁.val, by omega⟩
        simp only [Function.update_self] at hidx
        exact twistSlot_injective τ hτ X hidx
      · have hne := congrFun hsl j
        simpa [Function.update_of_ne hj] using hne
    · exfalso
      have h1v := congrArg (fun z : CarryState G v₀ m => z.1.val) (Option.some.inj h₁)
      have h2v := congrArg (fun z : CarryState G v₀ m => z.1.val) (Option.some.inj h₂)
      dsimp at h1v h2v
      omega
  · split_ifs at h₂ with hlt₂ _
    · exfalso
      have h1v := congrArg (fun z : CarryState G v₀ m => z.1.val) (Option.some.inj h₁)
      have h2v := congrArg (fun z : CarryState G v₀ m => z.1.val) (Option.some.inj h₂)
      dsimp at h1v h2v
      omega
    · have ht₁ := Option.some.inj h₁
      have ht₂ := Option.some.inj h₂
      rcases s₁ with ⟨p₁, sl₁⟩
      rcases s₂ with ⟨p₂, sl₂⟩
      dsimp at hlt₁ hlt₂ ht₁ ht₂
      have hp : p₁ = p₂ := by
        ext
        have h1 : p₁.val < m := p₁.isLt
        have h2 : p₂.val < m := p₂.isLt
        omega
      have hsl : sl₁ = sl₂ := (congrArg Prod.snd ht₁).trans (congrArg Prod.snd ht₂).symm
      rw [hp, hsl]

/-- Default initial carry slots mapping every coordinate to `(v₀, id)`. -/
def defaultCarrySlots {V : Type*} {G : SimpleGraph V} (v₀ : V) (m : ℕ) :
    Fin (m - 1) → V × Stab G v₀ :=
  fun _ => (v₀, ⟨SimpleGraph.Iso.refl, rfl⟩)

/-- Polymorphic-state automorphism-carry reversible partial DFA with arbitrary phase-`0` initial
carry slots `slots₀`, accepting at phase `0`. -/
def autCarryTypedFrom {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) :
    TypedReversibleAutomaton V (CarryState G v₀ m) where
  step := autCarryStep τ hτ hm S
  step_inj := fun X {_ _ _} h₁ h₂ => autCarryStep_inj τ hτ hm S X h₁ h₂
  init := (⟨0, hm⟩, slots₀)
  accept := fun st => st.1.val = 0

/-- Polymorphic-state automorphism-carry reversible partial DFA accepting at phase `0`. -/
abbrev autCarryTyped {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V)) :
    TypedReversibleAutomaton V (CarryState G v₀ m) :=
  autCarryTypedFrom v₀ τ hτ hm S (defaultCarrySlots v₀ m)

theorem autCarryTypedFrom_runList_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (sl₁ sl₂ : Fin (m - 1) → V × Stab G v₀) :
    ∀ (w : List V) (st : CarryState G v₀ m),
      (autCarryTypedFrom v₀ τ hτ hm S sl₁).runList w st =
        (autCarryTypedFrom v₀ τ hτ hm S sl₂).runList w st
  | [], _ => rfl
  | X :: w, st => by
      dsimp only [TypedReversibleAutomaton.runList, autCarryTypedFrom]
      cases autCarryStep τ hτ hm S X st with
      | none => rfl
      | some mid => exact autCarryTypedFrom_runList_eq v₀ τ hτ hm S sl₁ sl₂ w mid

theorem autCarryTypedFrom_runWord_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m n : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (sl₁ sl₂ : Fin (m - 1) → V × Stab G v₀) (f : Fin n → V) (st : CarryState G v₀ m) :
    (autCarryTypedFrom v₀ τ hτ hm S sl₁).runWord f st =
      (autCarryTypedFrom v₀ τ hτ hm S sl₂).runWord f st :=
  autCarryTypedFrom_runList_eq v₀ τ hτ hm S sl₁ sl₂ (List.ofFn f) st

/-! ### Block execution and phase tracking of `autCarryTyped` -/

theorem autCarryStep_phase {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (X : V) {st tgt : CarryState G v₀ m}
    (h : autCarryStep τ hτ hm S X st = some tgt) :
    tgt.1.val = (st.1.val + 1) % m := by
  unfold autCarryStep at h
  split_ifs at h with hlt _
  · have ht := Option.some.inj h
    rw [← ht]
    exact (Nat.mod_eq_of_lt hlt).symm
  · have ht := Option.some.inj h
    rw [← ht]
    have heq : st.1.val + 1 = m := by
      have h1 : st.1.val < m := st.1.isLt
      omega
    dsimp
    rw [heq, Nat.mod_self]

theorem autCarry_runList_phase {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V)) :
    ∀ (w : List V) {st tgt : CarryState G v₀ m},
      (autCarryTyped v₀ τ hτ hm S).runList w st = some tgt →
      tgt.1.val = (st.1.val + w.length) % m
  | [], st, tgt, h => by
      simp only [TypedReversibleAutomaton.runList, Option.some.injEq] at h
      rw [← h, List.length_nil, Nat.add_zero, Nat.mod_eq_of_lt st.1.isLt]
  | X :: w, st, tgt, h => by
      simp only [TypedReversibleAutomaton.runList] at h
      cases hs : (autCarryTyped v₀ τ hτ hm S).step X st with
      | none => rw [hs] at h; nomatch h
      | some mid =>
          rw [hs] at h
          have hmid : mid.1.val = (st.1.val + 1) % m :=
            autCarryStep_phase τ hτ hm S X hs
          have hrest : tgt.1.val = (mid.1.val + w.length) % m :=
            autCarry_runList_phase τ hτ hm S w h
          rw [hrest, hmid, List.length_cons]
          calc
            ((st.1.val + 1) % m + w.length) % m
                = ((st.1.val + 1) + w.length) % m := Nat.mod_add_mod _ _ _
            _ = (st.1.val + (w.length + 1)) % m := by ring_nf

private theorem ofFn_take_succ {V : Type*} {m : ℕ} (v : Fin m → V) {k : ℕ} (hk : k < m) :
    (List.ofFn v).take (k + 1) = (List.ofFn v).take k ++ [v ⟨k, hk⟩] := by
  apply List.ext_getElem
  · simp [Nat.le_of_lt hk, Nat.succ_le_of_lt hk]
  · intro i h₁ h₂
    rw [List.getElem_take, List.getElem_ofFn]
    by_cases hi : i < k
    · have hlt : i < ((List.ofFn v).take k).length := by simp [Nat.le_of_lt hk, hi]
      rw [List.getElem_append_left hlt, List.getElem_take, List.getElem_ofFn]
    · have hik : i = k := by simp [Nat.succ_le_of_lt hk] at h₁; omega
      subst hik
      have hge : ((List.ofFn v).take i).length ≤ i := by simp [Nat.le_of_lt hk]
      rw [List.getElem_append_right hge]
      have hlen : ((List.ofFn v).take i).length = i := by simp [Nat.le_of_lt hk]
      simp [hlen]

/-- Untwist an `m`-letter channel word `v : Fin m → V` using carry slots `slots₀`. -/
def untwistWord {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) {m : ℕ}
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (v : Fin m → V) : Fin m → V :=
  fun j => if hj : j.val < m - 1 then (slotAut τ (slots₀ ⟨j.val, hj⟩)).symm (v j) else v j

/-- Twist an `m`-letter codeword `c : Fin m → V` using carry slots `slots₀`. -/
def twistWord {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) {m : ℕ}
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (c : Fin m → V) : Fin m → V :=
  fun j => if hj : j.val < m - 1 then slotAut τ (slots₀ ⟨j.val, hj⟩) (c j) else c j

/-- Updated carry slots after reading an `m`-letter block `v : Fin m → V` from `slots₀`. -/
def nextCarrySlots {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x) {m : ℕ}
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (v : Fin m → V) :
    Fin (m - 1) → V × Stab G v₀ :=
  fun i => twistSlot τ hτ (slots₀ i) (v ⟨i.val, by omega⟩)

@[simp]
theorem untwistWord_twistWord {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) {m : ℕ}
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (c : Fin m → V) :
    untwistWord τ slots₀ (twistWord τ slots₀ c) = c := by
  funext j
  unfold untwistWord twistWord
  by_cases hj : j.val < m - 1
  · simp [hj]
  · simp [hj]

@[simp]
theorem twistWord_untwistWord {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) {m : ℕ}
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (v : Fin m → V) :
    twistWord τ slots₀ (untwistWord τ slots₀ v) = v := by
  funext j
  unfold twistWord untwistWord
  by_cases hj : j.val < m - 1
  · simp [hj]
  · simp [hj]

/-- `twistWord τ slots₀` is a graph automorphism of `strongPower G m`. -/
def twistWordIso {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) {m : ℕ}
    (slots₀ : Fin (m - 1) → V × Stab G v₀) :
    strongPower G m ≃g strongPower G m where
  toEquiv :=
    { toFun := twistWord τ slots₀
      invFun := untwistWord τ slots₀
      left_inv := untwistWord_twistWord τ slots₀
      right_inv := twistWord_untwistWord τ slots₀ }
  map_rel_iff' := by
    intro f g
    simp only [Equiv.coe_fn_mk, strongPower]
    have hne_iff : twistWord τ slots₀ f ≠ twistWord τ slots₀ g ↔ f ≠ g := by
      constructor
      · intro h heq; exact h (congrArg _ heq)
      · intro h heq
        apply h
        have h' := congrArg (untwistWord τ slots₀) heq
        simpa using h'
    refine and_congr hne_iff (forall_congr' fun j => ?_)
    unfold twistWord
    by_cases hj : j.val < m - 1
    · simp only [hj, ↓reduceDIte]
      let φ : G ≃g G := slotAut τ (slots₀ ⟨j.val, hj⟩)
      exact or_congr φ.injective.eq_iff φ.map_rel_iff
    · simp [hj]

theorem autCarry_runPrefix {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (v : Fin m → V) :
    ∀ (k : ℕ) (hk : k ≤ m - 1),
      (autCarryTyped v₀ τ hτ hm S).runList ((List.ofFn v).take k) (⟨0, hm⟩, slots₀) =
        some (⟨k, by omega⟩, fun i : Fin (m - 1) =>
          if i.val < k then twistSlot τ hτ (slots₀ i) (v ⟨i.val, by omega⟩) else slots₀ i)
  | 0, hk => by
      simp only [List.take_zero, TypedReversibleAutomaton.runList]
      congr 1
  | k + 1, hk => by
      have hk_lt : k < m := by omega
      have hk_prev : k ≤ m - 1 := by omega
      rw [ofFn_take_succ v hk_lt, TypedReversibleAutomaton.runList_append,
        autCarry_runPrefix τ hτ hm S slots₀ v k hk_prev]
      dsimp only [TypedReversibleAutomaton.runList, autCarryTyped, autCarryTypedFrom, Option.bind]
      unfold autCarryStep
      have hlt : k + 1 < m := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1
      apply Prod.ext
      · rfl
      · funext i
        dsimp
        by_cases hik : i = ⟨k, by omega⟩
        · subst hik
          simp
        · rw [Function.update_of_ne hik]
          have hne_val : i.val ≠ k := fun h => hik (Fin.ext h)
          by_cases hi1 : i.val < k + 1
          · have hi0 : i.val < k := by omega
            simp [hi1, hi0]
          · have hi0 : ¬ (i.val < k) := by omega
            simp [hi1, hi0]

/-- Exact 1-block (`m`-letter) execution formula for `autCarryTyped` starting at phase `0`. -/
theorem autCarry_runWord_block {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (v : Fin m → V) :
    (autCarryTyped v₀ τ hτ hm S).runWord v (⟨0, hm⟩, slots₀) =
      if untwistWord τ slots₀ v ∈ S then
        some (⟨0, hm⟩, nextCarrySlots τ hτ slots₀ v)
      else
        none := by
  unfold TypedReversibleAutomaton.runWord
  have hsplit : List.ofFn v = (List.ofFn v).take (m - 1) ++ [v ⟨m - 1, by omega⟩] := by
    have h1 := ofFn_take_succ v (k := m - 1) (by omega)
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub, List.take_of_length_le (by simp)] at h1
    exact h1
  have hslots_eq : (fun i : Fin (m - 1) =>
      if i.val < m - 1 then twistSlot τ hτ (slots₀ i) (v ⟨i.val, by omega⟩) else slots₀ i) =
      nextCarrySlots τ hτ slots₀ v := by
    funext i
    simp [i.isLt, nextCarrySlots]
  rw [hsplit, TypedReversibleAutomaton.runList_append,
    autCarry_runPrefix τ hτ hm S slots₀ v (m - 1) (le_refl _), hslots_eq]
  dsimp [TypedReversibleAutomaton.runList, autCarryTyped, autCarryTypedFrom, Option.bind]
  unfold autCarryStep
  have hnlt : ¬ ((m - 1) + 1 < m) := by omega
  simp only [hnlt, ↓reduceDIte]
  have hcand_eq : (fun j : Fin m =>
      if hj : j.val < m - 1 then (nextCarrySlots τ hτ slots₀ v ⟨j.val, hj⟩).1
      else v ⟨m - 1, by omega⟩) = untwistWord τ slots₀ v := by
    funext j
    unfold untwistWord nextCarrySlots
    by_cases hj : j.val < m - 1
    · simp [hj]
    · simp only [hj, ↓reduceDIte]
      congr 1
      ext
      dsimp
      have : j.val < m := j.isLt
      omega
  rw [hcand_eq]
  split_ifs <;> rfl

/-! ## Section 3: Multi-block distinguishability, exact growth rate, and `Θ_REV(G) = Θ(G)` -/

/-- `Fin k`-indexed reversible partial DFA associated with `autCarryTypedFrom` at initial carry
slots `slots₀`. -/
def autCarryAutomatonFrom {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) :
    ReversibleGraphAutomaton V (Fintype.card (CarryState G v₀ m)) :=
  (autCarryTypedFrom v₀ τ hτ hm S slots₀).toFinAutomaton (Fintype.equivFin (CarryState G v₀ m))

/-- `Fin k`-indexed reversible partial DFA associated with `autCarryTyped`. -/
abbrev autCarryAutomaton {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V)) :
    ReversibleGraphAutomaton V (Fintype.card (CarryState G v₀ m)) :=
  autCarryAutomatonFrom v₀ τ hτ hm S (defaultCarrySlots v₀ m)

theorem mem_autCarryFrom_acceptedWords_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m n : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (f : Fin n → V) :
    f ∈ acceptedWords (autCarryAutomatonFrom v₀ τ hτ hm S slots₀) n ↔
      ∃ slots : Fin (m - 1) → V × Stab G v₀,
        (autCarryTypedFrom v₀ τ hτ hm S slots₀).runWord f (⟨0, hm⟩, slots₀) =
          some (⟨0, hm⟩, slots) := by
  unfold autCarryAutomatonFrom
  rw [TypedReversibleAutomaton.mem_acceptedWords_toFinAutomaton]
  constructor
  · rintro ⟨⟨p, slots⟩, hacc, hrun⟩
    dsimp [autCarryTypedFrom] at hacc
    have hp : p = ⟨0, hm⟩ := Fin.ext hacc
    subst hp
    exact ⟨slots, hrun⟩
  · rintro ⟨slots, hrun⟩
    exact ⟨(⟨0, hm⟩, slots), rfl, hrun⟩

theorem autCarryFrom_acceptedWords_eq_empty_of_mod_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m n : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (hmod : n % m ≠ 0) :
    acceptedWords (autCarryAutomatonFrom v₀ τ hτ hm S slots₀) n = ∅ := by
  ext f
  simp only [Finset.notMem_empty, iff_false]
  rw [mem_autCarryFrom_acceptedWords_iff]
  rintro ⟨slots, hrun⟩
  rw [autCarryTypedFrom_runWord_eq v₀ τ hτ hm S slots₀ (defaultCarrySlots v₀ m)] at hrun
  have hph := autCarry_runList_phase τ hτ hm S (List.ofFn f) hrun
  simp only [List.length_ofFn, Nat.zero_add] at hph
  exact hmod hph.symm

/-- Terminal carry slots reached after running `u` on `autCarryTypedFrom` from `slots₀`. -/
def autCarryEndSlotsFrom {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m d : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (u : Fin d → V) :
    Fin (m - 1) → V × Stab G v₀ :=
  match (autCarryTypedFrom v₀ τ hτ hm S slots₀).runWord u (⟨0, hm⟩, slots₀) with
  | some st => st.2
  | none => slots₀

/-- Append one twisted `m`-letter codeword `c ∈ S` to an accepted `d`-letter prefix `u`. -/
def autCarryExtendFrom {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m d : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀)
    (p : (Fin d → V) × (Fin m → V)) : Fin (d + m) → V :=
  concatWords p.1 (twistWord τ (autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ p.1) p.2)

theorem autCarryExtendFrom_injective {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m d : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) :
    Function.Injective (autCarryExtendFrom v₀ τ hτ hm S slots₀ (d := d)) := by
  rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ heq
  have hpair : (u₁, twistWord τ (autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u₁) c₁) =
      (u₂, twistWord τ (autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u₂) c₂) :=
    concatWords_injective heq
  have hu : u₁ = u₂ := congrArg Prod.fst hpair
  subst hu
  have htw : twistWord τ (autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u₁) c₁ =
      twistWord τ (autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u₁) c₂ := congrArg Prod.snd hpair
  have hc : c₁ = c₂ := by
    have h' := congrArg (untwistWord τ (autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u₁)) htw
    simpa using h'
  rw [hc]

theorem autCarryFrom_acceptedWords_add_block {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) (N : ℕ) :
    acceptedWords (autCarryAutomatonFrom v₀ τ hτ hm S slots₀) (N * m + m) =
      ((acceptedWords (autCarryAutomatonFrom v₀ τ hτ hm S slots₀) (N * m)) ×ˢ S).map
        ⟨autCarryExtendFrom v₀ τ hτ hm S slots₀,
          autCarryExtendFrom_injective v₀ τ hτ hm S slots₀⟩ := by
  ext w
  rw [Finset.mem_map]
  constructor
  · intro hw
    rw [mem_autCarryFrom_acceptedWords_iff] at hw
    rcases hw with ⟨slots_end, hrun_w⟩
    let u : Fin (N * m) → V := fun i => w (Fin.castAdd m i)
    let v : Fin m → V := fun j => w (Fin.natAdd (N * m) j)
    have hw_eq : w = concatWords u v := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [concatWords, u, v]
    rw [hw_eq, TypedReversibleAutomaton.runWord_concatWords] at hrun_w
    cases hrun_u : (autCarryTypedFrom v₀ τ hτ hm S slots₀).runWord u (⟨0, hm⟩, slots₀) with
    | none => rw [hrun_u] at hrun_w; nomatch hrun_w
    | some mid =>
        rw [hrun_u] at hrun_w
        dsimp only [Option.bind] at hrun_w
        have hmid_ph : mid.1.val = 0 := by
          have hrun_u' := hrun_u
          rw [autCarryTypedFrom_runWord_eq v₀ τ hτ hm S slots₀ (defaultCarrySlots v₀ m)] at hrun_u'
          have hp := autCarry_runList_phase τ hτ hm S (List.ofFn u) hrun_u'
          simp only [List.length_ofFn, Nat.zero_add, Nat.mul_mod_left] at hp
          exact hp
        have hmid_eq : mid = (⟨0, hm⟩, autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u) := by
          rcases mid with ⟨mp, msl⟩
          apply Prod.ext
          · exact Fin.ext hmid_ph
          · simp [autCarryEndSlotsFrom, hrun_u]
        have hblk : (autCarryTypedFrom v₀ τ hτ hm S slots₀).runWord v mid =
            (autCarryTyped v₀ τ hτ hm S).runWord v mid :=
          autCarryTypedFrom_runWord_eq v₀ τ hτ hm S slots₀ (defaultCarrySlots v₀ m) v mid
        rw [hblk, hmid_eq, autCarry_runWord_block] at hrun_w
        split_ifs at hrun_w with hc
        · refine ⟨(u, untwistWord τ (autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u) v), ?_, ?_⟩
          · rw [Finset.mem_product, mem_autCarryFrom_acceptedWords_iff]
            exact ⟨⟨autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u, hmid_eq ▸ hrun_u⟩, hc⟩
          · dsimp [autCarryExtendFrom]
            rw [twistWord_untwistWord, ← hw_eq]
  · rintro ⟨⟨u, c⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨hu, hc⟩
    rw [mem_autCarryFrom_acceptedWords_iff] at hu ⊢
    rcases hu with ⟨slots_u, hrun_u⟩
    have hend : autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u = slots_u := by
      simp [autCarryEndSlotsFrom, hrun_u]
    refine ⟨nextCarrySlots τ hτ slots_u (twistWord τ slots_u c), ?_⟩
    dsimp [autCarryExtendFrom]
    rw [hend, TypedReversibleAutomaton.runWord_concatWords, hrun_u]
    dsimp only [Option.bind]
    rw [autCarryTypedFrom_runWord_eq v₀ τ hτ hm S slots₀ (defaultCarrySlots v₀ m),
      autCarry_runWord_block]
    simp [hc]

theorem autCarryFrom_acceptedWords_card_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) :
    ∀ N : ℕ,
      (acceptedWords (autCarryAutomatonFrom v₀ τ hτ hm S slots₀) (N * m)).card = S.card ^ N
  | 0 => by
      rw [zero_mul, pow_zero]
      have hall : acceptedWords (autCarryAutomatonFrom v₀ τ hτ hm S slots₀) 0 = Finset.univ := by
        ext f
        simp only [Finset.mem_univ, iff_true, mem_autCarryFrom_acceptedWords_iff]
        have hnil : List.ofFn f = [] := by simp
        refine ⟨slots₀, ?_⟩
        unfold TypedReversibleAutomaton.runWord
        rw [hnil]
        rfl
      rw [hall]
      simp
  | N + 1 => by
      rw [Nat.succ_mul, autCarryFrom_acceptedWords_add_block, Finset.card_map, Finset.card_product,
        autCarryFrom_acceptedWords_card_mul v₀ τ hτ hm S slots₀ N, pow_succ]

theorem autCarry_acceptedWords_card_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V)) (N : ℕ) :
    (acceptedWords (autCarryAutomaton v₀ τ hτ hm S) (N * m)).card = S.card ^ N :=
  autCarryFrom_acceptedWords_card_mul v₀ τ hτ hm S (defaultCarrySlots v₀ m) N

theorem autCarryFrom_isIndepSet_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) {S : Finset (Fin m → V)}
    (hS : (strongPower G m).IsIndepSet (S : Set (Fin m → V)))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) :
    ∀ N : ℕ, (strongPower G (N * m)).IsIndepSet
      (acceptedWords (autCarryAutomatonFrom v₀ τ hτ hm S slots₀) (N * m) :
        Set (Fin (N * m) → V))
  | 0 => by
      rw [zero_mul, isIndepSet_iff]
      intro f _ g _ hne
      exact False.elim (hne (Subsingleton.elim f g))
  | N + 1 => by
      rw [Nat.succ_mul, autCarryFrom_acceptedWords_add_block]
      have ih := autCarryFrom_isIndepSet_mul v₀ τ hτ hm hS slots₀ N
      rw [isIndepSet_iff] at ih hS ⊢
      intro w₁ hw₁ w₂ hw₂ hne hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hw₁) with ⟨⟨u₁, c₁⟩, hp₁, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hw₂) with ⟨⟨u₂, c₂⟩, hp₂, rfl⟩
      rcases Finset.mem_product.mp hp₁ with ⟨hu₁, hc₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hu₂, hc₂⟩
      by_cases hu : u₁ = u₂
      · subst hu
        have hc_ne : c₁ ≠ c₂ := fun hc_eq => hne (by rw [hc_eq])
        let sl := autCarryEndSlotsFrom v₀ τ hτ hm S slots₀ u₁
        have htw_ne : twistWord τ sl c₁ ≠ twistWord τ sl c₂ := by
          intro htw
          apply hc_ne
          have h' := congrArg (untwistWord τ sl) htw
          simpa using h'
        have hadj_suf : (strongPower G m).Adj (twistWord τ sl c₁) (twistWord τ sl c₂) := by
          refine ⟨htw_ne, fun j => ?_⟩
          have hj := hadj.2 (Fin.natAdd (N * m) j)
          simpa [autCarryExtendFrom, sl] using hj
        have hadj_c : (strongPower G m).Adj c₁ c₂ :=
          ((twistWordIso τ sl).map_rel_iff).mp hadj_suf
        exact hS hc₁ hc₂ hc_ne hadj_c
      · have hadj_pre : (strongPower G (N * m)).Adj u₁ u₂ := by
          refine ⟨hu, fun i => ?_⟩
          have hi := hadj.2 (Fin.castAdd m i)
          simpa [autCarryExtendFrom] using hi
        exact ih hu₁ hu₂ hu hadj_pre

theorem autCarryFrom_isDistinguishable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) {S : Finset (Fin m → V)}
    (hS : (strongPower G m).IsIndepSet (S : Set (Fin m → V)))
    (slots₀ : Fin (m - 1) → V × Stab G v₀) :
    IsDistinguishable G (autCarryAutomatonFrom v₀ τ hτ hm S slots₀) := by
  intro n
  by_cases hmod : n % m = 0
  · have hmul : (n / m) * m = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    rw [← hmul]
    exact autCarryFrom_isIndepSet_mul v₀ τ hτ hm hS slots₀ (n / m)
  · rw [autCarryFrom_acceptedWords_eq_empty_of_mod_ne_zero v₀ τ hτ hm S slots₀ hmod]
    simp [isIndepSet_iff]

theorem autCarry_isDistinguishable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) {S : Finset (Fin m → V)}
    (hS : (strongPower G m).IsIndepSet (S : Set (Fin m → V))) :
    IsDistinguishable G (autCarryAutomaton v₀ τ hτ hm S) :=
  autCarryFrom_isDistinguishable v₀ τ hτ hm hS (defaultCarrySlots v₀ m)

theorem autCarry_growthRate_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V)
    (τ : V → (G ≃g G)) (hτ : ∀ x : V, τ x v₀ = x)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin m → V)) :
    (S.card : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤
      growthRate (autCarryAutomaton v₀ τ hτ hm S) := by
  let A := autCarryAutomaton v₀ τ hτ hm S
  apply Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_wordRate A)
  rw [Filter.frequently_atTop]
  intro b
  let N : ℕ := b + 1
  have hN : 0 < N := Nat.succ_pos b
  refine ⟨N * m, ?_, ?_⟩
  · calc
      b ≤ N := Nat.le_succ b
      _ = N * 1 := (Nat.mul_one N).symm
      _ ≤ N * m := Nat.mul_le_mul_left N hm
  · unfold wordRate
    rw [autCarry_acceptedWords_card_mul v₀ τ hτ hm S N]
    have hge : ((S.card : ℝ) ^ ((1 : ℝ) / (m : ℝ))) =
        (((S.card ^ N : ℕ) : ℝ) ^ ((1 : ℝ) / ((N * m : ℕ) : ℝ))) := by
      rw [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast (S.card : ℝ) N,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp
    exact le_of_eq hge

/-- **Exact Finite-Power Attainment for Reversible Capacity on Vertex-Transitive Graphs**:
For every nonempty finite vertex-transitive graph `G`, every `m ≥ 1`, and every independent set
`S` in `strongPower G m`, `|S|^{1/m} ≤ reversibleCapacity G`. -/
theorem rpow_card_le_reversibleCapacity_of_isVertexTransitive
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hvt : IsVertexTransitive G) {m : ℕ} (hm : 0 < m)
    {S : Finset (Fin m → V)} (hS : (strongPower G m).IsIndepSet (S : Set (Fin m → V))) :
    (S.card : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ reversibleCapacity G := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    let τ : V → (G ≃g G) := fun x => Classical.choose (hvt v₀ x)
    have hτ : ∀ x : V, τ x v₀ = x := fun x => Classical.choose_spec (hvt v₀ x)
    let A := autCarryAutomaton v₀ τ hτ hm S
    have hmem : growthRate A ∈ reversibleGrowthScoreSet G :=
      ⟨Fintype.card (CarryState G v₀ m), A, autCarry_isDistinguishable v₀ τ hτ hm hS, rfl⟩
    exact le_trans (autCarry_growthRate_ge v₀ τ hτ hm S)
      (le_csSup (bddAbove_reversibleGrowthScoreSet G) hmem)
  · have hempty : IsEmpty V := not_nonempty_iff.mp hne
    have hSempty : S = ∅ := by
      ext f
      have : IsEmpty (Fin m → V) := ⟨fun g => hempty.false (g ⟨0, hm⟩)⟩
      exact False.elim (this.false f)
    rw [hSempty, Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))]
    rcases nonempty_reversibleGrowthScoreSet G with ⟨r, ⟨k, A, hA, rfl⟩⟩
    have h0 : (0 : ℝ) ≤ growthRate A := by
      apply Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_wordRate A)
      exact Filter.Frequently.of_forall (wordRate_nonneg A)
    exact le_trans h0 (le_csSup (bddAbove_reversibleGrowthScoreSet G) ⟨k, A, hA, rfl⟩)

/-- **Exact Equality `Θ_REV(G) = Θ(G)` on All Finite Vertex-Transitive Graphs**
(answering Meiburg, *IEEE Trans. Inform. Theory* **71**(5), 3305–3316, May 2025, Section 5 on all
vertex-transitive graphs and upgrading Section 5.1 Theorem 10 to exact equality on that class):
For every nonempty finite simple vertex-transitive graph `G`, its reversible-automaton zero-error
capacity equals its Shannon capacity. -/
theorem reversibleCapacity_eq_shannonCapacity_of_isVertexTransitive
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (hvt : IsVertexTransitive G) :
    reversibleCapacity G = shannonCapacity G := by
  apply le_antisymm (reversibleCapacity_le_shannonCapacity G)
  unfold shannonCapacity
  have : Nonempty {n : ℕ // 0 < n} := ⟨⟨1, Nat.one_pos⟩⟩
  refine ciSup_le fun ⟨m, hm⟩ => ?_
  rcases (strongPower G m).exists_isNIndepSet_indepNum with ⟨S, hS, hcard⟩
  rw [← hcard]
  exact rpow_card_le_reversibleCapacity_of_isVertexTransitive hvt hm hS

/-! ### Cycle-graph instances (Meiburg Appendix A, Theorems 14–15) -/

/-- Every cycle graph `C_n` (`n : ℕ`) is vertex-transitive. -/
theorem isVertexTransitive_cycleGraph :
    ∀ n : ℕ, IsVertexTransitive (SimpleGraph.cycleGraph n)
  | 0 => fun u => Fin.elim0 u
  | 1 => by
      intro u v
      refine ⟨SimpleGraph.Iso.refl, Subsingleton.elim u v⟩
  | n + 2 => by
      intro u v
      let sh : Fin (n + 2) := v - u
      let e : Fin (n + 2) ≃ Fin (n + 2) :=
        { toFun := fun x => x + sh
          invFun := fun x => x - sh
          left_inv := fun x => add_sub_cancel_right x sh
          right_inv := fun x => sub_add_cancel x sh }
      refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩
      · intro a b
        change (SimpleGraph.cycleGraph (n + 2)).Adj (a + sh) (b + sh) ↔
          (SimpleGraph.cycleGraph (n + 2)).Adj a b
        simp only [SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]
      · change u + (v - u) = v
        exact add_sub_cancel u v

/-- **Exact Reversible Capacity of All Cycle Graphs `Θ_REV(C_n) = Θ(C_n)`**
(improving Meiburg 2025 Theorem 15 `Θ_REV(C_7) ≥ √10` to `Θ_REV(C_7) = Θ(C_7)`):
For every `n ≥ 1`, the reversible capacity of `C_n` equals its Shannon capacity. -/
theorem reversibleCapacity_cycleGraph (n : ℕ) [NeZero n] :
    reversibleCapacity (SimpleGraph.cycleGraph n) =
      shannonCapacity (SimpleGraph.cycleGraph n) :=
  reversibleCapacity_eq_shannonCapacity_of_isVertexTransitive (isVertexTransitive_cycleGraph n)

end
end TruthMines.ShannonCapacityComputability
