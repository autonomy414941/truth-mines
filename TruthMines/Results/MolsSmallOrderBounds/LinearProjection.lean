module

public import TruthMines.Results.MolsSmallOrderBounds.BinaryProjection

/-!
# Unrestricted binary linear maps for signed seeds

A column may use four arbitrary linear forms on the five input bits.
The separation test evaluates each possible nonzero row difference.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MolsSmallOrderBounds.Signed

structure LinearProjection where
  rows : Fin 18 → ℕ × ℕ × ℕ × ℕ
  mask : Fin 18 → ℕ

namespace LinearProjection

variable (P : LinearProjection)

def dot (m : ℕ) (r : Bits) : ZMod 2 :=
  let (a,b,c,d,e) := unpack m
  let (f,g,h,i,j) := r
  a*f + b*g + c*h + d*i + e*j

private lemma dot_sub (m : ℕ) (r s : Bits) : dot m (r - s) = dot m r - dot m s := by
  dsimp [dot]
  ring

def coarse (i : Fin 18) (r : Bits) : High :=
  let (a,b,c,d) := P.rows i
  (dot a r, dot b r, dot c r, dot d r)

lemma coarse_sub (i : Fin 18) (r s : Bits) :
    P.coarse i (r - s) = P.coarse i r - P.coarse i s := by
  simp only [coarse, dot_sub]
  rfl

def bit (i : Fin 18) (r : Bits) : Bool := decide (dot (P.mask i) r ≠ 0)

lemma bit_sub (i : Fin 18) (r s : Bits) :
    P.bit i (r - s) = (P.bit i r ^^ P.bit i s) := by
  have sub : ∀ a b : ZMod 2, decide (a - b ≠ 0) = (decide (a ≠ 0) ^^ decide (b ≠ 0)) := by
    decide +kernel
  simp only [bit, dot_sub, sub]

def accepts (i j : Fin 18) : Bool :=
  (List.range 32).all fun n =>
    n == 0 || decide (P.coarse i (unpack n) ≠ P.coarse j (unpack n)) || P.bit i (unpack n)

lemma unpack_pack : ∀ r : Bits, pack r < 32 ∧ unpack (pack r) = r := by
  decide +kernel

theorem separates_of_accepts {i j : Fin 18} (h : P.accepts i j = true) :
    Separates P.coarse P.bit i j := by
  intro r s he
  have hc : P.coarse i r - P.coarse j r = P.coarse i s - P.coarse j s :=
    congrArg Prod.fst he
  have hb : P.bit i r = P.bit i s := congrArg Prod.snd he
  have hz : P.coarse i (r - s) = P.coarse j (r - s) := by
    rw [coarse_sub, coarse_sub]
    rw [← sub_eq_zero, sub_sub_sub_comm, hc, sub_self]
  obtain ⟨hl,hu⟩ := unpack_pack (r - s)
  have ht := List.all_eq_true.mp h _ (List.mem_range.mpr hl)
  simp [hu, hz, P.bit_sub, hb] at ht
  rw [ht] at hu
  exact sub_eq_zero.mp hu.symm

theorem lower_bound_of_check {q : ℕ} [Fact (Nat.Prime q)] (hq : q % 4 = 3)
    (a : Fin 18 → ZMod q) (ha : checkPairs P.accepts a = true) :
    16 ≤ maxMOLS (16 * q + 1) :=
  lower_bound_of_pairs P.separates_of_accepts hq a ha

end LinearProjection
end TruthMines.Results.MolsSmallOrderBounds.Signed
