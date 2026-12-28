module

public import TruthMines.Results.ZetaMultiplicity.CentralTrace
import Mathlib.Algebra.CharP.CharAndCard

/-! # Parity and centralizers in characteristic two -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {K : Subgroup SL(2,F)} {x : SL(2,F)}

theorem even_size (F : Type) [Field F] [Fintype F] [CharP F 2] :
    2 ∣ Fintype.card F :=
  (CharP.cast_eq_zero_iff F 2 _).mp (Nat.cast_card_eq_zero F)

theorem odd_size (ho : ∀ y ∈ K, y ≠ 1 → tr y ≠ 0) : ¬2 ∣ Nat.card K := by
  rw [Nat.card_eq_fintype_card]
  intro h
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card (G := K) 2 h
  have hn : y.val ≠ 1 := fun e => by
    have : y = (1:K) := Subtype.ext e
    simp [this] at hy
  exact ho y y.prop hn ((tr_zero _).mpr (congrArg Subtype.val
    (show y*y = 1 by simpa only [hy,sq] using pow_orderOf_eq_one y)))

abbrev cent (x : SL(2,F)) := Subgroup.centralizer ({x} : Set SL(2,F))

omit [Fintype F] [CharP F 2] in
theorem mem_cent {y : SL(2,F)} : y ∈ cent x ↔ Commute x y :=
  Subgroup.mem_centralizer_singleton_iff.trans eq_comm

omit [Fintype F] [CharP F 2] in
theorem tr_conj (g x : SL(2,F)) : tr (MulAut.conj g x) = tr x := by
  rw [MulAut.conj_apply, tr, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
    Matrix.one_mul]

end TruthMines.ZetaMultiplicity.Split
