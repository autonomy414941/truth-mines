module

public import TruthMines.Results.SevenTermProgressions.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The quartic digit set

A quartic row is determined modulo the base by its middle five entries.
Both endpoint predictions must land in the alphabet. This happens just
for the eight constant rows. The resulting integer words have exponent
`log 8 / log 266 > 0.372`.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions

private def digits : List ℕ := [0, 1, 7, 95, 101, 102, 120, 248]

def alphabet : Finset ℤ := {0, 1, 7, 95, 101, 102, 120, 248}

private def predict (b c d e f : ℕ) : ℕ :=
  (5*b + 256*c + 10*d + 261*e + f) % 266

private def valid (a : ℕ) : Bool :=
  a == 0 || a == 1 || a == 7 || a == 95 || a == 101 || a == 102 || a == 120 || a == 248

private def test (b c d e f : ℕ) : Bool :=
  !(valid (predict b c d e f) && valid (predict f e d c b)) ||
    (b == c && c == d && d == e && e == f)

set_option maxHeartbeats 3200000 in
private theorem check : (digits.all fun b => digits.all fun c => digits.all fun d =>
    digits.all fun e => digits.all fun f => test b c d e f) = true := by
  decide +kernel

theorem alphabet_card : #alphabet = 8 := by decide +kernel

theorem alphabet_bound : alphabet ⊆ Ico 0 266 := by
  intro x hx
  simp [alphabet] at hx
  simp only [mem_Ico]
  omega

private theorem digits_mem {x : ℤ} (hx : x ∈ alphabet) : x.toNat ∈ digits := by
  simp [alphabet] at hx
  simp [digits]
  omega

private theorem predicted {a b c d e f : ℤ}
    (ha : a ∈ alphabet) (hb : b ∈ alphabet) (hc : c ∈ alphabet)
    (hd : d ∈ alphabet) (he : e ∈ alphabet) (hf : f ∈ alphabet)
    (h : (-a + 5*b - 10*c + 10*d - 5*e + f) % 266 = 0) :
    valid (predict b.toNat c.toNat d.toNat e.toNat f.toNat) = true := by
  have B := mem_Ico.mp (alphabet_bound hb)
  have C := mem_Ico.mp (alphabet_bound hc)
  have D := mem_Ico.mp (alphabet_bound hd)
  have E := mem_Ico.mp (alphabet_bound he)
  have F := mem_Ico.mp (alphabet_bound hf)
  have A := mem_Ico.mp (alphabet_bound ha)
  have eq : predict b.toNat c.toNat d.toNat e.toNat f.toNat = a.toNat := by
    apply Int.ofNat_inj.mp
    unfold predict
    push_cast
    rw [Int.toNat_of_nonneg A.1, Int.toNat_of_nonneg B.1, Int.toNat_of_nonneg C.1,
      Int.toNat_of_nonneg D.1, Int.toNat_of_nonneg E.1, Int.toNat_of_nonneg F.1]
    omega
  rw [eq]
  simp [alphabet] at ha
  simp [valid]
  omega

private theorem constant_row {a b c d e f g : ℤ}
    (ha : a ∈ alphabet) (hb : b ∈ alphabet) (hc : c ∈ alphabet)
    (hd : d ∈ alphabet) (he : e ∈ alphabet) (hf : f ∈ alphabet) (hg : g ∈ alphabet)
    (h : (-a + 5*b - 10*c + 10*d - 5*e + f) % 266 = 0)
    (h' : (-b + 5*c - 10*d + 10*e - 5*f + g) % 266 = 0) :
    a = b ∧ b = c ∧ c = d ∧ d = e ∧ e = f ∧ f = g := by
  have left := predicted ha hb hc hd he hf h
  have right := predicted hg hf he hd hc hb (by omega)
  have tr := check
  simp only [List.all_eq_true] at tr
  have tt := tr _ (digits_mem hb) _ (digits_mem hc) _ (digits_mem hd) _ (digits_mem he)
    _ (digits_mem hf)
  simp [test, left, right] at tt
  have A := mem_Ico.mp (alphabet_bound ha)
  have B := mem_Ico.mp (alphabet_bound hb)
  have C := mem_Ico.mp (alphabet_bound hc)
  have D := mem_Ico.mp (alphabet_bound hd)
  have E := mem_Ico.mp (alphabet_bound he)
  have F := mem_Ico.mp (alphabet_bound hf)
  have G := mem_Ico.mp (alphabet_bound hg)
  omega

/-- All base-266 words over the eight-digit alphabet avoid nonconstant quartic rows. -/
theorem quartic_words (d : ℕ) : NoQuartic (words 266 alphabet d) := by
  intro f hf hp
  induction d generalizing f with
  | zero =>
    simp [InSet, words] at hf
    simp [d4, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide),
      hf 3 (by decide), hf 4 (by decide)]
  | succ d ih =>
    have H := fun i hi => low_high (by decide) alphabet_bound (hf i hi)
    have mem := fun i hi => (H i hi).1
    have H0 := hp 0 (by decide)
    have H1 := hp 1 (by decide)
    norm_num [d5] at H0 H1
    obtain ⟨e0,e1,e2,e3,e4,e5⟩ := constant_row
      (mem 0 (by decide)) (mem 1 (by decide)) (mem 2 (by decide))
      (mem 3 (by decide)) (mem 4 (by decide)) (mem 5 (by decide))
      (mem 6 (by decide)) (by omega) (by omega)
    have hq : Quartic (fun i => f i / 266) := by
      intro i hi
      have hh : i = 0 ∨ i = 1 := by omega
      rcases hh with rfl | rfl <;> norm_num [d5] <;> omega
    have h := ih (fun i => f i / 266) (fun i hi => (H i hi).2) hq
    norm_num [d4] at h ⊢
    omega

end TruthMines.Results.SevenTermProgressions
