module

public import TruthMines.Results.GraphCompleteness.Ordering
public import TruthMines.Results.GraphCompleteness.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A decreasing sequence of countable graphs

In distinguishability convention take the disjoint union of an edge
and selected finite pieces. Piece k is the categorical product of
a triangle with a shift graph of chromatic number greater than k.
Unselected pieces are kept as isolated vertices.
-/

@[expose] public noncomputable section

open TruthMines.Core.Combinatorics.GraphSpectrum Finset
open scoped Classical

namespace TruthMines.Results.GraphCompleteness

abbrev V := Fin 2 ⊕ Σ k : ℕ, Fin 3 × Words k

def label (k : ℕ) (i : Fin 3) (x : Words k) : V := .inr ⟨k,i,x⟩

inductive Arc (P : ℕ → Prop) : V → V → Prop
  | base {a b : Fin 2} (diff : a ≠ b) : Arc P (.inl a) (.inl b)
  | step {k : ℕ} {a b : Fin 3} {x y : Words k} (on : P k)
      (diff : a ≠ b) (e : Shift x y) : Arc P (label k a x) (label k b y)

def tag : V → Fin 3
  | .inl a => a.castSucc
  | .inr ⟨_,i,_⟩ => i

variable {P Q : ℕ → Prop} {u v : V} {k : ℕ} {F : Graph → ℝ}

theorem Arc.tags (e : Arc P u v) : tag u ≠ tag v := by
  cases e with
  | base diff => exact Fin.castSucc_injective _ |>.ne diff
  | step _ diff _ => exact diff

def pieces (P : ℕ → Prop) : Graph where
  V := V
  D := {
    Adj := fun x y => Arc P x y ∨ Arc P y x
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h.elim (fun e => e.tags rfl) (fun e => e.tags rfl)⟩ }

def tail (n : ℕ) : Graph := pieces fun k => n ≤ k

theorem tags (P : ℕ → Prop) : (pieces P).Maps (.clique 3) :=
  ⟨tag, fun _ _ e => Or.elim e Arc.tags (fun h => h.tags.symm)⟩

theorem base (P : ℕ → Prop) : (Graph.clique 2).Maps (pieces P) :=
  ⟨Sum.inl, fun _ _ e => Or.inl (.base e)⟩

theorem eligible (P : ℕ → Prop) : (pieces P).Eligible :=
  ⟨(Cardinal.mk_le_aleph0 (α := V)).trans Cardinal.aleph0_le_continuum, 3, tags P⟩

theorem tail_eligible (n : ℕ) : (tail n).Eligible := eligible _

theorem eval_bounds (s : Spectral Graph.Eligible F) (P : ℕ → Prop) :
    2 ≤ F (pieces P) ∧ F (pieces P) ≤ 3 := by
  constructor
  · simpa [s.norm] using s.mono (Graph.small_clique 2).eligible (eligible P) (base P)
  · simpa [s.norm] using s.mono (eligible P) (Graph.small_clique 3).eligible (tags P)

theorem Arc.mono (e : Arc P u v) (sub : ∀ i, P i → Q i) : Arc Q u v := by
  cases e with
  | base diff => exact .base diff
  | step on diff step => exact .step (sub _ on) diff step

theorem pieces_mono (sub : ∀ i, P i → Q i) : (pieces P).Maps (pieces Q) :=
  ⟨id, fun _ _ e => Or.imp (fun a => a.mono sub) (fun a => a.mono sub) e⟩

/-- Only the component with index k needs a partial colouring.
Every other component is carried along unchanged. -/
def allowed (k : ℕ) : V → Finset (Orders (alphabet k))
  | .inl _ => univ
  | .inr ⟨j,_,x⟩ => if e : j = k then active (e ▸ x : Words k) else univ

def project (k : ℕ) (σ : Orders (alphabet k)) : V → V
  | .inl a => .inl a
  | .inr ⟨j,i,x⟩ =>
    if e : j = k then .inl (bit (e ▸ x : Words k) σ) else label j i x

theorem Arc.project (e : Arc P u v) (sub : ∀ i, P i → i ≠ k → Q i)
    {σ : Orders (alphabet k)} (a : σ ∈ allowed k u) (b : σ ∈ allowed k v) :
    Arc Q (project k σ u) (project k σ v) := by
  cases e with
  | base diff => exact .base diff
  | @step i l r x y on diff step =>
    by_cases h : i = k
    · subst i
      simp only [label, allowed, GraphCompleteness.project, dite_eq_left rfl] at a b ⊢
      exact .base (step.bits a b)
    · simp only [label, GraphCompleteness.project, dite_eq_right h]
      exact .step (sub _ on h) diff step

theorem allowed_bound (k : ℕ) (x : V) :
    blocks k * Fintype.card (Orders (alphabet k)) ≤ (blocks k + 1) * #(allowed k x) := by
  have full : blocks k * Fintype.card (Orders (alphabet k)) ≤
      (blocks k + 1) * #(univ : Finset (Orders (alphabet k))) := by
    rw [card_univ]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  rcases x with a | ⟨j, i, x⟩
  · exact full
  · by_cases e : j = k
    · subst j
      simpa [allowed] using active_bound x
    · simpa only [allowed, dite_eq_right e] using full

theorem blocks_pos (k : ℕ) : 0 < blocks k := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

/-- Removing one piece costs at most a factor `1 + 1/blocks k`
uniformly over the full infinite spectrum. -/
theorem remove_piece (s : Spectral Graph.Eligible F) (sub : ∀ i, P i → i ≠ k → Q i) :
    F (pieces P) ≤ ((blocks k + 1 : ℝ) / blocks k) * F (pieces Q) := by
  let m := Fintype.card (Orders (alphabet k))
  have mp : 0 < m := Fintype.card_pos
  have bp := blocks_pos k
  let b := ⌈(blocks k : ℝ) * m / (blocks k + 1 : ℝ)⌉₊
  have pos : 0 < b := Nat.ceil_pos.mpr (by positivity)
  have size (x : V) : b ≤ #(allowed k x) := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by positivity), mul_comm (#(allowed k x) : ℝ)]
    exact_mod_cast allowed_bound k x
  have upper : b ≤ m := (size (.inl 0)).trans (by simp [allowed, m])
  have fq : 0 < F (pieces Q) := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2)
    (eval_bounds s Q).1
  have cover := partial_bound s (eligible P) (eligible Q) fq (allowed k) (project k)
    pos upper size (by
      rintro x y (e|e) σ a c
      · exact Or.inl (e.project sub a c)
      · exact Or.inr (e.project sub c a))
  apply cover.trans
  apply mul_le_mul_of_nonneg_right _ fq.le
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr bp), mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (blocks k : ℝ) + 1)).mp (Nat.le_ceil _) |>.trans_eq
    (mul_comm _ _)

end TruthMines.Results.GraphCompleteness
