module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionScalar

/-!
# Pointwise linear differential forms on three input amplitudes
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open Finset

abbrev Table := Fin 3 → ℕ → Code

/-- The only appearance of the unknown derivatives is through this pairing.
The truncation is a degree bound on the operator, never on the input functions. -/
def pair (e : Data) (n : ℕ) (p : Fin 3 → ℕ → A) : A :=
  ∑ i, ∑ j ∈ range (n+1), p i j * higher j (e.input i)

def Form (e : Data) (n : ℕ) (x : A) (t : Table) : Prop :=
  ∃ p, (∀ i j, j ≤ n → Code.represents e (p i j) (t i j)) ∧ pair e n p = x

namespace Form
variable {e : Data} {n : ℕ} {x y : A} {t u : Table}

lemma zero (e : Data) (n : ℕ) : Form e n 0 0 :=
  ⟨0, fun _ _ _ => Code.represents.zero e, by simp [pair]⟩

lemma input (e : Data) (i : Fin 3) (k : ℕ) (hk : k ≤ n) :
    Form e n (higher k (e.input i))
      (fun a b => if a = i ∧ b = k then 1 else 0) := by
  refine ⟨fun a b => if a = i ∧ b = k then 1 else 0, ?_, ?_⟩
  · intro a b _
    dsimp only
    split
    · exact Code.represents.one e
    · exact Code.represents.zero e
  · unfold pair
    rw [sum_eq_single i]
    · simp [mem_range.mpr (Nat.lt_succ_iff.mpr hk)]
    · intro a _ h
      simp [h]
    · simp

lemma add (hx : Form e n x t) (hy : Form e n y u) : Form e n (x+y) (t+u) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  refine ⟨p+q, fun i j h => (hp i j h).add (hq i j h), ?_⟩
  simp [pair, add_mul, sum_add_distrib]

lemma neg (hx : Form e n x t) : Form e n (-x) (-t) := by
  obtain ⟨p,hp,rfl⟩ := hx
  refine ⟨-p, fun i j h => (hp i j h).neg, ?_⟩
  simp [pair, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma scale {a : Code} (hx : Code.represents e x a) (hy : Form e n y t) :
    Form e n (x*y) (fun i j => a*t i j) := by
  obtain ⟨p,hp,rfl⟩ := hy
  refine ⟨fun i j => x*p i j, fun i j h => hx.mul (hp i j h), ?_⟩
  simp [pair, mul_sum, mul_assoc]

lemma sum (k : ℕ) {f : ℕ → A} {c : ℕ → Table}
    (hf : ∀ i < k, Form e n (f i) (c i)) :
    Form e n (∑ i ∈ range k, f i) (fun a b => total (fun i => c i a b) k) := by
  induction k with
  | zero => rw [sum_range_zero]; exact zero e n
  | succ k ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => hf i (by omega))).add (hf k (by omega))

lemma sound (hx : Form e n x t) (h : ∀ i j, j ≤ n → (t i j).check = true) :
    x = 0 := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact sum_eq_zero fun i _ => sum_eq_zero fun j hj => by
    have hle : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [(hp i j hle).sound (h i j hle), zero_mul]

end Form

end TruthMines.SubextremalKerrHorizonGluing.Expansion
