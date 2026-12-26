module

public import TruthMines.Results.PrescribedBases.Congruence

/-! # Uniform bounds for all linear coefficients and offsets -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

lemma abs_total {I : Type} [Fintype I] (f : I → ℤ) {c : ℤ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ (Fintype.card I : ℤ) * c := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_univ, nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun i => |f i|) c (fun i _ => h i)

namespace Plan

variable {V S : Type} {q b k P B W L : ℕ} [Fintype V] [NeZero q] (D : Plan V S q b k)

noncomputable def maxEntry : ℕ :=
  univ.sup (fun a : V × Addr q k × Input q k => (D.coef a.1 a.2.1 a.2.2).natAbs)

lemma act_bound (v : V) {X : Batch q k} (hX : Frame.Within W X) (hw : W ≤ 2*P)
    (i : Pos k) (a : Addr q k) :
    |D.act v (X i) a| ≤ ((blocks q k * D.maxEntry : ℕ) : ℤ) * P := by
  rw [Nat.cast_mul, mul_assoc, ← card_input]
  apply abs_total
  intro u
  rw [abs_mul]
  have hc : (D.coef v a u).natAbs ≤ D.maxEntry :=
    le_sup (s := univ) (f := fun z : V × Addr q k × Input q k =>
      (D.coef z.1 z.2.1 z.2.2).natAbs) (mem_univ (v,a,u))
  have hx := hX i u
  exact mul_le_mul (by rw [← Int.natCast_natAbs]; exact_mod_cast hc)
    (by omega) (abs_nonneg _) (by positivity)

noncomputable def rowBound : ℕ :=
  (k+1) * (blocks q k * D.maxEntry + 2 * dim q k)

namespace Frame

variable [Fintype S] {D} (F : D.Frame P B)

lemma bias_bound (n : ℕ) (v : V) (x : Fin (L+1)) (j : Pos k) (r : Row q k) :
    |F.bias n v x j r| ≤ 2 * (P : ℤ) := by
  rcases r with _ | ⟨r, _ | i⟩
  · simp [bias]
  · have hh (z : ZMod (F.m (reserved r j))) : |(z.val : ℤ)| ≤ 2 * (P : ℤ) := by
      have := z.val_lt.trans_le (F.high _)
      have := F.gap
      rw [abs_of_nonneg (by positivity)]
      omega
    rw [bias]
    apply hh
  · simp [bias]

lemma offset_bound (n : ℕ) (v : V) (x : Fin (L+1)) (a : Addr q k) :
    |F.offset n v x a| ≤ ((2 * dim q k : ℕ) : ℤ) * P := by
  have hh : (1 : ℤ) ≤ dim q k := by unfold dim; omega
  rcases a with _ | ⟨j,r⟩
  · rw [offset, abs_neg]
    apply le_trans (abs_total _ (fun j => abs_total _ (F.bias_bound n v x j)))
    rw [← mul_assoc, ← Nat.cast_mul, ← Fintype.card_prod]
    have hc : Fintype.card (Pos k × Row q k) + 1 = dim q k := by
      simpa only [Addr, Fintype.card_option] using (card_addr (q := q) (k := k))
    push_cast
    nlinarith
  · rw [offset]
    apply (F.bias_bound n v x j r).trans
    push_cast
    nlinarith

lemma out_bound (n : ℕ) (s : ZMod q) (e : Fin b × S) (x : Pos k → Fin (L+1))
    {X : Batch q k} (hX : Within W X) (hw : W ≤ 2*P) (a : Addr q k) :
    |F.out n s e x X a| ≤ (D.rowBound : ℤ) * P := by
  rw [out, total, extra, ← sum_add_distrib, rowBound, Nat.cast_mul,
    show k + 1 = Fintype.card (Pos k) by simp [Pos], mul_assoc]
  apply abs_total
  intro i
  rw [Nat.cast_add, add_mul]
  exact (abs_add_le ..).trans (add_le_add (D.act_bound _ hX hw i a) (F.offset_bound _ _ _ a))

end Frame
end Plan

end TruthMines.Results.PrescribedBases
