module

public import TruthMines.Results.FixedOrderBases.Frame
public import TruthMines.Core.NumberTheory.MixedRadix

/-! # Exact radix decompositions and the reserved row -/

@[expose] public section

open Finset
open TruthMines.Core.NumberTheory.MixedRadix (radix_block)
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {a k c y : ℕ}

namespace Lift

variable {V S : Type} {q L : ℕ} [Fintype S]

noncomputable def slot (e : S) (i : Pos k) (x : Fin (L+1)) : ℤ :=
  (i.elim ((L+1)^k * (x.val + (L+1) * (Fintype.equivFin S e).val))
    (fun j => (L+1)^j.val * x.val) : ℕ)

lemma slot_cover (hy : y < width k (Fintype.card S) L) :
    ∃ (e : S) (x : Pos k → Fin (L+1)), ∑ i, slot e i (x i) = (y : ℤ) := by
  let b := L + 1
  have hb : 0 < b := Nat.succ_pos _
  have ht : y < b ^ k * (b * Fintype.card S) := by
    unfold width at hy
    rwa [← mul_assoc, ← pow_succ, mul_comm]
  obtain ⟨j, x, hx⟩ := radix_block hb ht
  let z : Fin (Fintype.card S) := ⟨j.val / b, Nat.div_lt_of_lt_mul j.isLt⟩
  let u : Fin b := ⟨j.val % b, Nat.mod_lt _ hb⟩
  have hj : u.val + b * z.val = j.val := Nat.mod_add_div ..
  refine ⟨(Fintype.equivFin S).symm z, fun i => i.elim u x, ?_⟩
  rw [Fintype.sum_option]
  simp only [slot, Option.elim_none, Option.elim_some, Equiv.apply_symm_apply]
  rw [← Nat.cast_sum, ← Nat.cast_add, hj]
  exact_mod_cast hx

variable (D : Lift V S q k)

noncomputable def lookup (s : ZMod q) (v : V) (x : Fin (L+1)) : ℤ :=
  if h : ∃ y : S × Pos k, D.edge s y.1 y.2 = v then slot h.choose.1 h.choose.2 x else 0

lemma lookup_eq {s : ZMod q} (hs : D.good s) (e : S) (i : Pos k) (x : Fin (L+1)) :
    D.lookup s (D.edge s e i) x = slot e i x := by
  have h : ∃ y : S × Pos k, D.edge s y.1 y.2 = D.edge s e i := ⟨(e, i), rfl⟩
  have hh : h.choose = (e, i) := D.matching s hs h.choose_spec
  unfold lookup
  rw [dite_eq_left h, hh]

end Lift

end TruthMines.Results.FixedOrderBases
