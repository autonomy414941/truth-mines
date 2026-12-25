module

public import TruthMines.Results.BooleanMinors.Reflection

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
abbrev Input (k : ℕ) := Fin k → Bit
variable {G : Type} [Group G] {k : ℕ}

def delta (i j : Fin k) (x : Input k) := iv (x i + x j)

@[simp] theorem delta_self (i : Fin k) (x : Input k) : delta i i x = 0 := by simp [delta]
theorem delta_comm (i j : Fin k) (x : Input k) : delta i j x = delta j i x := by
  simp [delta,add_comm]

def edge (g : G) (i j : Fin k) (x : Input k) := g ^ delta i j x

/-- A toggle changes the reference variable, a pulse retains it. -/
inductive Walk (E : Alphabet G) : Fin k → Fin k → (Input k → G) → Prop
  | nil (i) : Walk E i i 1
  | move (i j) : Walk E i j (edge E.a i j)
  | tap (i j) : Walk E i i (edge E.b i j)
  | join {i j l p q} : Walk E i j p → Walk E j l q → Walk E i l (p*q)

namespace Walk

variable {E : Alphabet G} {i j l : Fin k} {p q : Input k → G}

theorem word (h : Walk E i j p) (x) : E.W (p x) := by
  induction h with
  | nil => exact .one
  | move => exact E.wzpow .a _
  | tap => exact E.wzpow .b _
  | join _ _ ha hb => exact ha.mul hb

theorem same (h : Walk E i j p) (e : ∀ x, p x = q x) : Walk E i j q := funext e ▸ h

theorem pow (h : Walk E i i p) (m : ℕ) : Walk E i i (p^m) := by
  induction m with
  | zero => rw [pow_zero]; exact .nil _
  | succ m ih => rw [pow_succ]; exact ih.join h

theorem inverse_of_reverse (h : Walk E i j p) (r : Walk E j i p) : Walk E j i p⁻¹ := by
  let m := 2^E.depth - 1
  have he : E.N - 1 = 2*m + 1 := by
    have hu := Nat.one_le_two_pow (n := E.depth)
    unfold Alphabet.N; rw [pow_succ]; unfold m; omega
  apply (((r.join h).pow m).join r).same
  intro x
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.inv_apply]
  rw [E.inverse (h.word x),he,pow_succ,pow_mul,sq]

theorem inv (h : Walk E i j p) : Walk E j i p⁻¹ := by
  induction h with
  | nil i => rw [inv_one]; exact .nil _
  | move i j =>
    exact inverse_of_reverse (.move i j) ((move j i).same (fun x => by
      unfold edge; rw [delta_comm]))
  | tap i j => exact inverse_of_reverse (.tap i j) (.tap i j)
  | join _ _ a b => rw [mul_inv_rev]; exact b.join a

theorem zpow (h : Walk E i i p) (m : ℤ) : Walk E i i (p^m) := by
  cases m with
  | ofNat m => change Walk E i i (p ^ (m : ℤ)); rw [zpow_natCast]; exact h.pow _
  | negSucc m => rw [zpow_negSucc]; exact (h.pow _).inv

theorem weight (g : Input k → G) (m : ℤ) (w : Fin k → Input k → ℤ)
    (h : ∀ j, Walk E i i (fun x => g x ^ w j x)) :
    Walk E i i (fun x => g x ^ (m * ∑ j, w j x)) := by
  classical
  have hs (s : Finset (Fin k)) : Walk E i i (fun x => g x ^ ∑ j ∈ s, w j x) := by
    induction s using Finset.induction_on with
    | empty => exact (nil i).same (by simp)
    | @insert a s ha ih =>
      apply ((h a).join ih).same
      intro x; simp [Finset.sum_insert ha,zpow_add]
  apply ((hs Finset.univ).zpow m).same
  intro x; simp [zpow_mul' (g x) m]

theorem cMove (i j : Fin k) : Walk E i j (edge E.c i j) := by
  apply ((move (E := E) j i).inv.join (tap j i)).same
  intro x
  simp only [Pi.mul_apply,Pi.inv_apply,edge,delta,add_comm (x j) (x i)]
  rcases bits (x i + x j) with e|e <;> simp [e,Alphabet.c]

end Walk

end TruthMines.Results.BooleanMinors
