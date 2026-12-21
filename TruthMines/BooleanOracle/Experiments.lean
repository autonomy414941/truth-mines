-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Universal

/-!
# Enumerating randomized computations and coherent queries

For the first family the diagonal includes all binary programs and
polynomial clocks. For the second it may include any specified countable
list of clocked quantum query algorithms, indexed by input length.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle.Stack
open Switch Rates
noncomputable section

def random (z x : Key) (t : ℕ) (u : Cube Query) : ℝ :=
  accepts (fun a : Block t ↦ fun v ↦ acceptsAt (nested v) z x (tape a) t) u

lemma random_dep {z x : Key} {t m : ℕ} (h : x.1+t ≤ m) :
    Bounded m (random z x t) := by
  intro u v he
  have h' (a : Block t) := tape_dep (c := tape a) h z u v he
  simp only [random,accepts,h']

lemma random_bound {z x : Key} {t m : ℕ} (h : t ≤ m) :
    Controlled m (random z x t) := by
  intro I inst b v B hb hc
  exact random_control (f := fun a : Block t ↦ fun u ↦ acceptsAt (nested u) z x (tape a) t)
    (fun _ ↦ (tape_full nested_full _ _ _ _).up h) hb hc

def coins (z : Key) (d : ℕ) : Observer where
  clock n := 2*n+1+duration d n
  polynomial := (((Poly.const 2).mul Poly.id).add (.const 1)).add (duration_poly d)
  covers _ := Nat.le_add_right _ _
  read n := random z (ones n) (duration d n)
  bounded n := random_dep (Nat.add_le_add_right (show n ≤ 2*n+1 by omega) _)
  controlled _ := random_bound (Nat.le_add_left _ _)

def experiments (M : ℕ → Observer) (i : ℕ) : Observer :=
  let e := (Nat.unpair i).2
  if (Nat.unpair i).1 = 0 then coins (machineAt e) (exponent e) else M e

@[simp] lemma experiments_random (M : ℕ → Observer) (z : Key) (d : ℕ) :
    experiments M (Nat.pair 0 (index z d)) = coins z d := by simp [experiments]

@[simp] lemma experiments_other (M : ℕ → Observer) (i : ℕ) :
    experiments M (Nat.pair 1 i) = M i := by simp [experiments]

/-- Addresses in the query register are interpreted as finite binary words
together with the choice of oracle. Padding, aliases and unused addresses
are allowed. Unused addresses can be sent to the malformed empty word. -/
structure Trial where
  letters : ℕ
  space : ℕ
  label : Fin letters → Bool × Key
  steps : ℕ
  machine : Coherent.Machine (Fin letters) (Fin space)

namespace Trial
variable (D : Trial)

def wires (u : Cube Query) (i : Fin D.letters) := nested u (D.label i).1 (D.label i).2

def chance (u : Cube Query) := D.machine.probability D.steps (D.wires u)

lemma chance_bound {t : ℕ} (h : D.steps ≤ t) : Controlled t D.chance := by
  intro I inst b v B hb hc
  have hm : Controlled D.steps (D.machine.probability D.steps) := by
    intro J f u w C hn he
    exact coherent_control D.machine D.steps hn he
  have hh : Controlled D.steps D.chance :=
    hm.rewire (D := D.wires) fun i ↦ nested_full _ _
  exact (hh hb hc).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2)
      (by norm_num)) hb)

lemma chance_dep {t : ℕ} (h : ∀ i, (D.label i).2.1 ≤ t) : Bounded t D.chance := by
  intro u v he
  apply congrArg (D.machine.probability D.steps)
  funext i
  unfold wires nested
  split
  · exact he (.inr _) (h i)
  · exact read_eq (A := fun p ↦ u (.inl p)) (B := fun p ↦ v (.inl p))
      (t := t) (fun p hp ↦ he (.inl p) hp) _ (h i)

end Trial

structure CircuitFamily where
  trial : ℕ → Trial
  time : Seq
  poly : Poly time
  gates : ∀ n, (trial n).steps ≤ time n
  words : ∀ n i, ((trial n).label i).2.1 ≤ time n

def CircuitFamily.observer (C : CircuitFamily) : Observer where
  clock n := 2*n+1+C.time n
  polynomial := (((Poly.const 2).mul Poly.id).add (.const 1)).add C.poly
  covers _ := Nat.le_add_right _ _
  read n := (C.trial n).chance
  bounded n := (C.trial n).chance_dep (fun i ↦ (C.words n i).trans (Nat.le_add_left _ _))
  controlled n := (C.trial n).chance_bound ((C.gates n).trans (Nat.le_add_left _ _))

end
end TruthMines.BooleanOracle.Oracle.Stack
