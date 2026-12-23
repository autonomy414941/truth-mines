module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Nat.Find

/-!
# Relativizing invariantization: canonical representatives and non-equivalence certificates

This file records the combinatorial core of an obstruction to one family of attempts at a logic
capturing polynomial time (see `Statement.lean` for the problem).  It is a barrier for a method,
not a result about the conjecture itself.

An *invariantizer* for an equivalence relation `r` (think: isomorphism of encoded structures) is
an oracle procedure `I` such that for **every** oracle `f` the output `I.run f` is `r`-invariant,
and `I.run f = f` whenever `f` itself is `r`-invariant.  A construction of a logic for PTIME that
treats the candidate polynomial-time machine as a black box yields a polynomial-time
invariantizer; a polynomial-time canonical form `c` gives one, namely `f ∘ c`.

In an abstract query model (the output depends only on the oracle positions that were queried) we
prove that every invariantizer already contains

* **certificates of non-equivalence** (`Invariantizer.exists_certificate`): if `¬ r x x'` then
  there is a set `T` of queried members of the class of `x` such that the procedure, run with the
  indicator of `T` as oracle, outputs `true` on `x` and `false` on `x'`.  Since the output is
  invariant for every oracle, no such `T` exists when `r x x'`.  For a polynomial-time `I` this
  puts the complement of `r` in NP.
* **canonical representatives** (`Invariantizer.rel_of_flip`, `Invariantizer.run_thr_congr`,
  `Invariantizer.canon_rel`, `Invariantizer.canon_eq`): for inputs coded by natural numbers, let
  `ψ t` be the output on `x` with the oracle "member of the class of `x` and smaller than `t`".
  Then `ψ` depends only on the class of `x`, `ψ 0 = false`, `ψ N = true` once `N` bounds the
  class, and every `t` with `ψ t = false` and `ψ (t + 1) = true` is a member of the class.  For a
  polynomial-time `I`, such a flip point is found by bisection with an oracle for `r`, so
  canonical forms are computable in polynomial time relative to `r`.

For graph isomorphism both conclusions (non-isomorphism in NP, canonization reducible to
isomorphism) are open problems.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.GurevichLogicForPTIME

/-- An oracle procedure on inputs from `X`: `run f x` is the output on input `x` with oracle `f`,
and it depends only on the values of `f` at the finitely many positions `queries f x`. -/
structure OracleProc (X : Type) where
  /-- output with oracle `f` on input `x` -/
  run : (X → Bool) → X → Bool
  /-- oracle positions inspected with oracle `f` on input `x` -/
  queries : (X → Bool) → X → Finset X
  /-- the output depends only on the inspected positions -/
  run_congr : ∀ (f g : X → Bool) (x : X), (∀ z ∈ queries f x, g z = f z) → run g x = run f x

/-- A relativizing invariantizer for the relation `r`: for every oracle the output is
`r`-invariant, and `r`-invariant oracles are reproduced. -/
structure Invariantizer {X : Type} (r : X → X → Prop) extends OracleProc X where
  /-- for every oracle, the output is invariant -/
  invariant : ∀ (f : X → Bool) (x x' : X), r x x' → run f x = run f x'
  /-- invariant oracles are reproduced -/
  fixes : ∀ f : X → Bool, (∀ x x' : X, r x x' → f x = f x') → ∀ x : X, run f x = f x

/-- Conversely to the results below, a canonical form function gives an invariantizer with a
single query: ask the oracle at the canonical form.  In particular the notion is not vacuous. -/
def Invariantizer.ofCanon {X : Type} {r : X → X → Prop} (c : X → X) (hc : ∀ x, r x (c x))
    (hc' : ∀ x x', r x x' → c x = c x') : Invariantizer r where
  run f x := f (c x)
  queries _ x := {c x}
  run_congr _ _ x h := h (c x) (Finset.mem_singleton_self _)
  invariant f x x' h := by rw [hc' x x' h]
  fixes f hf x := (hf x (c x) (hc x)).symm

section Certificates

variable {X : Type} {r : X → X → Prop}

open Classical in
/-- Indicator of the class of `x`. -/
noncomputable def classInd (r : X → X → Prop) (x : X) : X → Bool :=
  fun z => decide (r x z)

lemma classInd_invariant (hr : Equivalence r) (x : X) :
    ∀ z z' : X, r z z' → classInd r x z = classInd r x z' := by
  intro z z' h
  simp only [classInd]
  exact decide_eq_decide.2 ⟨fun hx => hr.trans hx h, fun hx => hr.trans hx (hr.symm h)⟩

lemma Invariantizer.run_classInd (hr : Equivalence r) (I : Invariantizer r) (x y : X) :
    I.run (classInd r x) y = classInd r x y :=
  I.fixes _ (classInd_invariant hr x) y

open Classical in
/-- **Certificates of non-equivalence.**  If `x` and `x'` are not equivalent, the indicator of a
finite set `T` of queried members of the class of `x` separates them. -/
theorem Invariantizer.exists_certificate (hr : Equivalence r) (I : Invariantizer r) {x x' : X}
    (h : ¬ r x x') :
    ∃ T : Finset X, (∀ z ∈ T, r x z) ∧
      T ⊆ I.queries (classInd r x) x ∪ I.queries (classInd r x) x' ∧
      I.run (fun z => decide (z ∈ T)) x = true ∧ I.run (fun z => decide (z ∈ T)) x' = false := by
  have hfx : I.run (classInd r x) x = true := by
    rw [I.run_classInd hr]
    simp [classInd, hr.refl x]
  have hfx' : I.run (classInd r x) x' = false := by
    rw [I.run_classInd hr]
    simp [classInd, h]
  refine ⟨(I.queries (classInd r x) x ∪ I.queries (classInd r x) x').filter fun z => r x z,
    fun z hz => (Finset.mem_filter.1 hz).2, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [← hfx]
    refine I.run_congr _ _ x fun z hz => ?_
    simp [classInd, Finset.mem_filter, hz]
  · rw [← hfx']
    refine I.run_congr _ _ x' fun z hz => ?_
    simp [classInd, Finset.mem_filter, hz]

/-- Soundness of the certificates: equivalent inputs are separated by no oracle. -/
theorem Invariantizer.not_separated (I : Invariantizer r) {x x' : X} (h : r x x')
    (f : X → Bool) : I.run f x = I.run f x' :=
  I.invariant f x x' h

end Certificates

section Canonical

variable {r : ℕ → ℕ → Prop}

open Classical in
/-- Threshold oracle: members of the class of `x` that are smaller than `t`. -/
noncomputable def thr (r : ℕ → ℕ → Prop) (x t : ℕ) : ℕ → Bool :=
  fun z => decide (r x z ∧ z < t)

lemma thr_congr (hr : Equivalence r) {x x' : ℕ} (h : r x x') (t : ℕ) :
    thr r x t = thr r x' t := by
  funext z
  simp only [thr]
  exact decide_eq_decide.2
    (and_congr_left' ⟨fun hz => hr.trans (hr.symm h) hz, fun hz => hr.trans h hz⟩)

/-- The threshold profile `t ↦ I.run (thr r x t) x` depends only on the class of `x`. -/
theorem Invariantizer.run_thr_congr (hr : Equivalence r) (I : Invariantizer r) {x x' : ℕ}
    (h : r x x') (t : ℕ) : I.run (thr r x t) x = I.run (thr r x' t) x' := by
  rw [thr_congr hr h t]
  exact I.invariant _ x x' h

/-- The threshold profile starts with `false`. -/
theorem Invariantizer.run_thr_zero (I : Invariantizer r) (x : ℕ) :
    I.run (thr r x 0) x = false := by
  have h0 : thr r x 0 = fun _ => false := by
    funext z
    simp [thr]
  rw [h0, I.fixes _ (fun _ _ _ => rfl) x]

/-- The threshold profile is `true` beyond a bound for the class. -/
theorem Invariantizer.run_thr_of_bound (hr : Equivalence r) (I : Invariantizer r) {x N : ℕ}
    (hN : ∀ z, r x z → z < N) : I.run (thr r x N) x = true := by
  have h1 : thr r x N = classInd r x := by
    funext z
    simp only [thr, classInd]
    exact decide_eq_decide.2 ⟨fun h => h.1, fun h => ⟨h, hN z h⟩⟩
  rw [h1, I.run_classInd hr]
  simp [classInd, hr.refl x]

/-- **Flip points are members of the class.** -/
theorem Invariantizer.rel_of_flip (I : Invariantizer r) {x t : ℕ}
    (h0 : I.run (thr r x t) x = false) (h1 : I.run (thr r x (t + 1)) x = true) : r x t := by
  by_contra hxt
  have heq : thr r x (t + 1) = thr r x t := by
    funext z
    simp only [thr]
    refine decide_eq_decide.2 (and_congr_right fun hz => ?_)
    have hzt : z ≠ t := fun hzt => hxt (hzt ▸ hz)
    omega
  rw [heq, h0] at h1
  exact Bool.false_ne_true h1

open Classical in
/-- The least `t` with `ψ (t + 1) = true`, and `0` if there is none. -/
noncomputable def leastFlip (ψ : ℕ → Bool) : ℕ :=
  if h : ∃ t, ψ (t + 1) = true then Nat.find h else 0

/-- If a profile starts with `false` and takes the value `true` somewhere, then `leastFlip` is a
flip point. -/
lemma leastFlip_spec {ψ : ℕ → Bool} (h0 : ψ 0 = false) {N : ℕ} (hN : ψ N = true) :
    ψ (leastFlip ψ) = false ∧ ψ (leastFlip ψ + 1) = true := by
  classical
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hz | hpos
    · rw [hz, h0] at hN
      exact absurd hN Bool.false_ne_true
    · exact hpos
  have hex : ∃ t, ψ (t + 1) = true := by
    refine ⟨N - 1, ?_⟩
    have hN1 : N - 1 + 1 = N := by omega
    rw [hN1]
    exact hN
  have hleast : leastFlip ψ = Nat.find hex := by
    simp only [leastFlip, hex, ↓reduceDIte]
  rw [hleast]
  refine ⟨?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hpos
  · rw [hz]
    exact h0
  · have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    have hmin := Nat.find_min hex hlt
    have hs : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [hs] at hmin
    simpa using hmin

/-- The least flip point of the threshold profile of `x`.  It is a function of the profile
alone. -/
noncomputable def Invariantizer.canon (I : Invariantizer r) (x : ℕ) : ℕ :=
  leastFlip fun t => I.run (thr r x t) x

/-- The least flip point is a member of the class, provided the class is bounded. -/
theorem Invariantizer.canon_rel (hr : Equivalence r) (I : Invariantizer r) {x N : ℕ}
    (hN : ∀ z, r x z → z < N) : r x (I.canon x) := by
  have hspec := leastFlip_spec (ψ := fun t => I.run (thr r x t) x) (I.run_thr_zero x)
    (I.run_thr_of_bound hr hN)
  exact I.rel_of_flip hspec.1 hspec.2

/-- The least flip point depends only on the class. -/
theorem Invariantizer.canon_eq (hr : Equivalence r) (I : Invariantizer r) {x x' : ℕ}
    (h : r x x') : I.canon x = I.canon x' :=
  congrArg leastFlip (funext fun t => I.run_thr_congr hr h t)

end Canonical

end TruthMines.GurevichLogicForPTIME
