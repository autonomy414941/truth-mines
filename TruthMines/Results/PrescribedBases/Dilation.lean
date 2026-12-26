module

public import TruthMines.Results.FixedOrderBases.Clean
public import TruthMines.Results.PrescribedBases.Statement

/-! # Varying a cyclic unit in the upper digit -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {q d b : ℕ} [NeZero q]

/-- Every step of this form is invertible, with no restriction on z. -/
def step (z : ZMod q) : ZMod (q*q) := 1 + up q q z

lemma step_inv (z : ZMod q) : step z * step (-z) = 1 := by
  have hh : (q : ZMod (q*q)) * q = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
  have hs : up q q z * up q q z = 0 := by
    change ((q : ZMod (q*q)) * z.val) * ((q : ZMod (q*q)) * z.val) = 0
    rw [mul_mul_mul_comm, hh, zero_mul]
  rw [step, step, map_neg]
  linear_combination -hs

def scale (z : ZMod q) : ZMod (q*q) ≃ ZMod (q*q) where
  toFun x := step (-z) * x
  invFun x := step z * x
  left_inv x := by dsimp; rw [← mul_assoc, step_inv, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, mul_comm (step (-z)), step_inv, one_mul]

/-- A nonzero integer step can lose at most its size in a density bound. -/
theorem rare_multiple (hd : 0 < d) (hb : d ≤ b) {ε : ℝ} {P : ZMod q → Prop} (hp : Rare ε P) :
    Rare (b * ε) (fun z : ZMod q => P (d * z)) := by
  let S := univ.filter (fun z : ZMod q => P (d * z))
  let T := univ.filter P
  let f (z : S) : Fin b × T :=
    (⟨d * z.val.val / q, Nat.div_lt_of_lt_mul (by
      rw [mul_comm q]
      exact (Nat.mul_lt_mul_of_pos_left z.val.val_lt hd).trans_le (Nat.mul_le_mul_right q hb))⟩,
      ⟨d * z.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp z.2).2⟩⟩)
  have he (z : ZMod q) : (d * z : ZMod q).val = (d * z.val) % q := by
    rw [← ZMod.natCast_zmod_val z] -- use the integer product
    rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.natCast_zmod_val]
  have hi : Function.Injective f := by
    intro x y h
    have h₁ : d * x.val.val / q = d * y.val.val / q := congrArg (fun t => t.1.val) h
    have h₂ : (d * x.val : ZMod q).val = (d * y.val : ZMod q).val :=
      congrArg (fun t => t.2.val.val) h
    rw [he, he] at h₂
    have h₃ := Nat.mod_add_div (d * x.val.val) q
    rw [h₁, h₂, Nat.mod_add_div] at h₃
    exact Subtype.ext (ZMod.val_injective q (Nat.mul_left_cancel hd h₃.symm))
  have hc : S.card ≤ b * T.card := by
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective f hi
  rw [Rare, hits_filter] at hp ⊢
  rw [mul_assoc]
  exact (show (S.card : ℝ) ≤ b * (T.card : ℝ) by exact_mod_cast hc).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))

variable {T I : Type} {h : ℕ} [Fintype T] [Fintype I] {D : Layer T h}

lemma stacked_slice {P : I → Finset T} {b : Finset I} {ε : ℝ}
    (hp : Critical h P) (hs : Sparse D.A P b ε) (hε : 0 ≤ ε)
    (v : I → ZMod (D.q * D.q)) :
    Rare ((h : ℝ) ^ h * ε)
      (fun z : ZMod D.q => Concurrent (D.join D).A P b v (up D.q D.q z)) := by
  choose l w hw using fun i => stack_exists (a := D.q) (b := D.q) (v i)
  let Q (c : Layer.Carries P) := Concurrent D.A P b (fun i => w i + ((c i).val : ℕ))
  have hu := Rare.union (P := Q) (ε := ε) (fun _ => hs _)
  have hc : Fintype.card (Layer.Carries P) ≤ h ^ h := by
    unfold Layer.Carries
    rw [Fintype.card_pi]
    apply le_trans (b := ∏ _i : I, h)
    · apply prod_le_prod
      intro i _
      rw [Fintype.card_fin]
      exact hp.small i
    · rw [prod_const, card_univ]
      exact Nat.pow_le_pow_right (by have := hp.many; have := hp.bound; omega) hp.bound
  have ht : Rare ((h : ℝ) ^ h * ε) (fun z => ∃ c, Q c z) :=
    le_trans hu (by gcongr; exact_mod_cast hc)
  apply ht.of_imp
  rintro x ⟨y, hy⟩
  obtain ⟨l', y', rfl⟩ := stack_exists (a := D.q) (b := D.q) y
  choose u hu using hy
  have hh (i) := carry_stack (P i) (l i) (w i) (if i ∈ b then x else 0)
    (fun j => D.A j (u i j).1) (fun j => D.A j (u i j).2) (l' := l') (y := y') (by
      rw [hw, hu i]
      by_cases hi : i ∈ b <;> simp [hi, Layer.join])
  choose c hc' using hh
  exact ⟨c, y', fun i => ⟨fun j => (u i j).2, hc' i⟩⟩

end TruthMines.Results.PrescribedBases
