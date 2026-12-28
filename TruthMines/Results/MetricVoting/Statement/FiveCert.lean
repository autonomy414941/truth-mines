module

public import TruthMines.Results.MetricVoting.Statement.Five
public import Mathlib.Data.Fin.VecNotation

/-!
# Definitions for the five-candidate certificate obligation

Pure definitions extracted verbatim from `Five/Rows.lean`, `Five/Fixed.lean`,
`Five/Rays.lean`, and `Five/Certificate.lean` so that `Five.Certificate` can
be stated inside `TruthMines.Results.MetricVoting.Statement`.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

-- From Five/Rows.lean
noncomputable def entry (L : ℝ) (r : C → ℕ) (x : C → ℝ) (j : C) : ℝ :=
  suffix r x j - L * drop r x

-- From Five/Fixed.lean
abbrev Equation := (C × C) × (C × C)

def Maximal (r : C → ℕ) (x : C → ℝ) (i j : C) : Prop :=
  r i ≤ r j ∧ x i - x j = drop r x

def Active {V : Type} (P : V → C → ℕ) (x : C → ℝ) (e : Equation) : Prop :=
  (x e.1.1 = x e.1.2 ∧ e.2.1 = e.2.2) ∨
    ∃ v, Maximal (P v) x e.1.1 e.1.2 ∧ Maximal (P v) x e.2.1 e.2.2

-- From Five/Rays.lean
abbrev Slot := Fin 5

noncomputable def unit (a j : C) : ℝ := if j = a then 1 else 0

noncomputable def coeff (e : Equation) (i : C) : ℝ :=
  (unit i e.1.1 - unit i e.1.2) - (unit i e.2.1 - unit i e.2.2)

noncomputable def minor (e f g : Equation) (a b c : C) : ℝ :=
  (coeff e b * coeff f c - coeff e c * coeff f b) * coeff g a +
  (coeff e c * coeff f a - coeff e a * coeff f c) * coeff g b +
  (coeff e a * coeff f b - coeff e b * coeff f a) * coeff g c

noncomputable def cofactor (r : Slot ≃ C) (e f g : Equation) (i : C) : ℝ :=
  ![0, -minor e f g (r 4) (r 2) (r 3), -minor e f g (r 1) (r 4) (r 3),
    -minor e f g (r 1) (r 2) (r 4), minor e f g (r 1) (r 2) (r 3)] (r.symm i)

noncomputable def ray (r : Slot ≃ C) (e f g : Equation) (i : C) : ℝ :=
  cofactor r e f g i / ∑ j, cofactor r e f g j

/-- Only the displayed finite family of normalized cofactor vectors is tested. -/
def Required {V : Type} (P : V → C → ℕ) (a : C) (x : C → ℝ) : Prop :=
  Normalized x ∧ (∃! i, x i = 0) ∧ ¬ Single a x ∧
  ∃ (r : Slot ≃ C) (e f g : Equation), x (r 0) = 0 ∧
    Active P x e ∧ Active P x f ∧ Active P x g ∧
    minor e f g (r 1) (r 2) (r 3) ≠ 0 ∧ x = ray r e f g

-- From Five/Certificate.lean
abbrev Generators := Slot → Slot → ℕ
abbrev Tickets := Slot → C → ℕ

noncomputable def value (P : Slot → C → ℕ) (x : C → ℝ) (w : Slot → ℝ) (q : C → ℝ) : ℝ :=
  ∑ c, q c * ∑ t, w t * entry 0.5316 (P t) x c

noncomputable def cross (P : Slot → C → ℕ) (x : C → ℝ) (R : Generators) (Q : Tickets)
    (i j : Slot) : ℝ :=
  value P x (fun t => R i t) (fun c => Q j c)

def PairBound (u : Slot → Slot → ℝ) : Prop :=
  (∀ i, u i i ≤ 0) ∧ ∀ i j, i ≠ j →
    u i j + u j i ≤ 0 ∨ 4 * (u i j + u j i)^2 ≤ u i i * u j j

inductive Covered (P : Slot → C → ℕ) (a : C) : Generators → Prop
  | leaf (R : Generators) (Q : Tickets)
      (positive : ∀ i, ∃ c, 0 < Q i c)
      (rows : ∀ x, Required P a x → PairBound (cross P x R Q)) : Covered P a R
  | split (R : Generators) (i j : Slot) (m : Slot → ℕ)
      (distinct : i ≠ j) (midpoint : ∀ t, 2 * m t = R i t + R j t)
      (left : Covered P a (Function.update R i m))
      (right : Covered P a (Function.update R j m)) : Covered P a R

def root (i t : Slot) : ℕ := if i = t then 2^19 else 0

def Certificate : Prop :=
  ∀ P : Slot → C → ℕ, Valid P → Function.Injective P →
    (∀ i j, i ≠ j → ∃ t, P t i < P t j) → ∀ a : C, Covered P a root

end TruthMines.MetricVoting.Five
