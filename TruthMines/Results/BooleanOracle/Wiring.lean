-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Paint

/-!
# Translating direct and nested questions into a finite network

A fixed direct address is either a constant or one address of the
finite board. The bounded inner questions can all be evaluated after this
substitution. The same wiring handles the headers and the outer machine.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle
open Switch
noncomputable section

variable {n T : ℕ} (P : Library) (A : Table)

def widen (x : Cube (PortAt n T)) : Cube Query
  | .inl p => paint A (fun a ↦ x (.inl a)) p
  | .inr z => if hz : z ∈ keys T then x (.inr ⟨z,hz⟩) else false

lemma widen_short (n T : ℕ) (p : Query) :
    FullQuery 1 (fun x : Cube (PortAt n T) ↦ widen A x p) := by
  cases p with
  | inl a => exact (paint_short A n T a).wire Sum.inl
  | inr z =>
    by_cases hz : z ∈ keys T
    · simp only [widen,dite_eq_left hz]
      exact projection _
    · exact full_const (b := false) 1 (fun _ ↦ by simp [widen,hz])

namespace Library

def checks (n T : ℕ) : Checks (Row n) (Header n T) (Word n) (Inner T) :=
  fun q v ↦ P.check q.val (paint A v)

def headers (n T : ℕ) : Headers (Row n) (Header n T) (Word n) (Inner T) :=
  fun h x ↦ P.head h.val (widen A x)

def rules (n T : ℕ) := compose (P.checks A n T) (P.headers A n T)

theorem short (n T : ℕ) : Short T (P.checks A n T) (P.headers A n T) := by
  constructor
  · intro q
    have h := compose_positive (D := fun p (v : BoardAt n T) ↦ paint A v p)
      (P.positive q.val) (paint_short A n T)
    exact h.up (by rw [mul_one]; exact inner_bound q)
  · intro h x
    have he := (P.full h.val (widen A x)).substitute
      (D := fun a (v : Cube (PortAt n T)) ↦ widen A v a) (x := x) (k := 1)
      (fun a ↦ widen_short A n T a x)
    obtain ⟨s,hs,hc⟩ := he
    rw [mul_one] at hs
    exact ⟨s,hs.trans ((pad_gt _).le.trans (header_bound h).2),hc⟩

theorem wiring {V : Type} {p : Cube Query → V} (hp : Bounded T p) (v : BoardAt n T) :
    p (widen A (augment (P.checks A n T) v)) = p (P.see (paint A v)) := by
  apply hp
  rintro (a|z) h
  · rfl
  · have hz : z ∈ keys T := mem_keys.mpr h
    simp only [widen,dite_eq_left hz]
    rfl

theorem rule_eq (h : Header n T) (v : BoardAt n T) :
    P.rules A n T h v = P.answer h.val (paint A v) := by
  have hp : Bounded T (P.head h.val) := fun u w hu ↦ P.head_dep h.val u w
    (fun a ha ↦ hu a (ha.trans ((pad_gt _).le.trans (header_bound h).2)))
  exact P.wiring A hp v

/-- In particular all direct reads **inside** a bounded inner query respect
the header's own length. -/
theorem stratified {r : Header n T → ℕ}
    (hr : ∀ j h : Header n T, pad j.val.1 ≤ h.val.1 → r j < r h) :
    Stratified r (P.rules A n T) := by
  intro h u v huv
  rw [P.rule_eq,P.rule_eq]
  apply P.answer_eq
  intro p hp
  rcases paint_cases A n T p with ⟨a,rfl,ha⟩|⟨b,hb⟩
  · rw [ha,ha]
    apply huv
    rcases a with ⟨i|⟨j,q⟩,w⟩
    · exact Nat.succ_pos _
    · exact Nat.succ_lt_succ (hr j h hp)
  · rw [hb,hb]

end Library
end
end TruthMines.Results.BooleanOracle.Oracle
