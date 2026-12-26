module

public import TruthMines.Results.CyclicTripleBasis.LiftRows

/-! # The row reserved for distinguishing representations -/

@[expose] public section

open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis

lemma three_digits {a b c y : ℕ} (ha : 0 < a) (hb : 0 < b) (h : y < a * b * c) :
    ∃ (i : Fin a) (j : Fin b) (k : Fin c),
      i.val + a * j.val + (a * b) * k.val = y := by
  refine ⟨⟨y % a, Nat.mod_lt _ ha⟩, ⟨y / a % b, Nat.mod_lt _ hb⟩,
    ⟨y / (a * b), Nat.div_lt_of_lt_mul h⟩, ?_⟩
  dsimp
  rw [← Nat.div_div_eq_div_mul, mul_assoc a b, add_assoc, ← mul_add,
    Nat.mod_add_div, Nat.mod_add_div]

namespace Design

variable {V S : Type} {q : ℕ} [Fintype S] {L : ℕ}

noncomputable def slot (e : S) (i : Fin 3) (a : Fin (L+1)) : ℤ :=
  if i = 0 then ((Fintype.equivFin S e).val : ℤ) * (L + 1 : ℤ) ^ 3 + a.val
  else (L + 1 : ℤ) ^ i.val * a.val

lemma slot_cover (y : ℕ) (h : y < width (Fintype.card S) L) :
    ∃ (e : S) (a : Fin 3 → Fin (L+1)), ∑ i, slot e i (a i) = (y : ℤ) := by
  let k := L + 1
  have hk : 0 < k := Nat.succ_pos _
  have hx : y < k * k * (k * Fintype.card S) := by
    convert h using 1
    unfold width k
    ring
  obtain ⟨a, b, c, he⟩ := three_digits hk hk hx
  let j : Fin (Fintype.card S) := ⟨c.val / k, Nat.div_lt_of_lt_mul c.isLt⟩
  let d : Fin k := ⟨c.val % k, Nat.mod_lt _ hk⟩
  refine ⟨(Fintype.equivFin S).symm j, ![a, b, d], ?_⟩
  have hh : d.val + k * j.val = c.val := Nat.mod_add_div _ _
  rw [Fin.sum_univ_three]
  simp [slot]
  rw [← he, ← hh]
  unfold k
  push_cast
  ring

variable (D : Design V S q)

noncomputable def lookup (s : ZMod q) (v : V) (x : Fin (L+1)) : ℤ :=
  if h : ∃ y : S × Fin 3, D.edge s y.1 y.2 = v then slot h.choose.1 h.choose.2 x else 0

lemma lookup_eq {s : ZMod q} (hs : D.good s) (e : S) (i : Fin 3) (x : Fin (L+1)) :
    D.lookup s (D.edge s e i) x = slot e i x := by
  have h : ∃ y : S × Fin 3, D.edge s y.1 y.2 = D.edge s e i := ⟨(e, i), rfl⟩
  have hh : h.choose = (e, i) := D.matching s hs h.choose_spec
  unfold lookup
  rw [dite_eq_left h, hh]

end Design

end TruthMines.Results.CyclicTripleBasis
