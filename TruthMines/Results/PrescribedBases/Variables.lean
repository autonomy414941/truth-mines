module

public import TruthMines.Results.PrescribedBases.Wrap
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Centering the free position while fixing all other positions -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Plan.Frame

variable {V S : Type} {q b k P B : ℕ} [Fintype V] [NeZero q]
    {D : Plan V S q b k} (F : D.Frame P B)

variable {L : ℕ}

noncomputable def posDigit (s : ZMod q) (y : ℤ) (i : Fin k) : ℤ :=
  (F.digit (reserved s (some i)) y).valMinAbs

lemma posDigit_bound (s : ZMod q) (y : ℤ) (i : Fin k) :
    2 * |F.posDigit s y i| ≤ (P : ℤ) + B := by
  have hh := ZMod.natAbs_valMinAbs_le (F.digit (reserved s (some i)) y)
  have := F.high (reserved s (some i))
  unfold posDigit
  rw [← Int.natCast_natAbs]
  omega

lemma signed_bound {a : ℕ} (u : Fin a) : 2 * |signed u| ≤ (a : ℤ) := by
  unfold signed
  rw [← Int.natCast_natAbs]
  omega

noncomputable def start (s : ZMod q) (y c : ℤ) : Batch q k :=
  fun i u => u.elim (i.elim c (F.posDigit s y)) fun _ => 0

def Within (W : ℕ) (X : Batch q k) := ∀ i u, 2 * |X i u| < (W : ℤ)

lemma scatter_bound {W R : ℕ} (hW : P+B+2*R < W) (s : ZMod q) (y c : ℤ) (hc : |c| ≤ (R : ℤ))
    (x : Rect q k → Fin (P+B)) :
    Within W (F.start s y c + scatter (signed ∘ x)) := by
  rintro (_ | i) (_ | ⟨j,r⟩)
  · change 2 * |c + signed (x none)| < (W : ℤ)
    have hh := abs_add_le c (signed (x none))
    have := signed_bound (x none)
    omega
  · change 2 * |0 + signed (x (some (j,r,none)))| < (W : ℤ)
    rw [zero_add]
    have := signed_bound (x (some (j,r,none)))
    omega
  · change 2 * |F.posDigit s y i + 0| < (W : ℤ)
    rw [add_zero]
    have := F.posDigit_bound s y i
    omega
  · change 2 * |0 + signed (x (some (j,r,some i)))| < (W : ℤ)
    rw [zero_add]
    have := signed_bound (x (some (j,r,some i)))
    omega

variable [Fintype S]

noncomputable def extra (n : ℕ) (s : ZMod q) (e : Fin b × S) (x : Pos k → Fin (L+1))
    (a : Addr q k) := ∑ i, F.offset n (D.edge s e i) (x i) a

noncomputable def out (n : ℕ) (s : ZMod q) (e : Fin b × S) (x : Pos k → Fin (L+1))
    (X : Batch q k) (a : Addr q k) := D.total s e X a + F.extra n s e x a

lemma out_sum (n : ℕ) (s : ZMod q) (e : Fin b × S) (x : Pos k → Fin (L+1)) (X : Batch q k) :
    ∑ a, F.out n s e x X a = ∑ i, X i none := by
  unfold out extra
  rw [sum_add_distrib, total_balance, sum_comm (f := fun a i =>
    F.offset n (D.edge s e i) (x i) a)]
  simp only [offset_sum, sum_const_zero, add_zero]

lemma fill_regular (n : ℕ) {s : ZMod q} (hs : D.good s) (e : Fin b × S)
    (x : Pos k → Fin (L+1)) (Y : Batch q k) (z : ℤ) :
    ∃ u : Rect q k → Fin (P+B), ∀ r, let a := regular s r
      (F.out n s e x (Y + scatter (signed ∘ u)) a : ZMod (F.m a)) = F.digit a z := by
  let f (a) := ((F.digit a z).val : ℤ) - F.out n s e x Y a
  obtain ⟨u, hu⟩ := F.fits s hs e (f ∘ regular s)
  refine ⟨u, fun r => ?_⟩
  let a := regular s r
  have he : (((F.digit a z).val : ℤ) : ZMod (F.m a)) = F.digit a z := by simp
  apply Eq.trans _ he
  symm
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  change (F.m a : ℤ) ∣ D.total s e (Y + scatter (signed ∘ u)) a +
    F.extra n s e x a - ((F.digit a z).val : ℤ)
  rw [total_add, show D.total s e (scatter (signed ∘ u)) a = _ from D.scatter_total s e _ r]
  convert hu r using 1
  · rfl
  · simp only [Function.comp_apply, f, out, a]
    abel

end TruthMines.Results.PrescribedBases.Plan.Frame
