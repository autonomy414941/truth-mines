module

public import TruthMines.Results.PrescribedBases.Exact

/-! # From compensated congruences to exact integer sums -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Plan.Frame

variable {V S : Type} {q b k P B : ℕ} [Fintype V] [NeZero q]
    {D : Plan V S q b k} (F : D.Frame P B)

variable [Fintype S] {n L R : ℕ}

structure Accurate (n L R : ℕ) : Prop where
  upper : n ≤ q * F.M
  near : 4 * (k+1) * (q * F.M - n) * P ≤ F.M * R
  small : 4 * R ≤ P
  large : 4 * (dim q k * B * D.rowBound + B + 1) ≤ R
  space : P + B + 2 * R < Lift.width k (Fintype.card S) L
  compact : Lift.width k (Fintype.card S) L ≤ 2 * P

variable {F}

lemma Accurate.wrap_error (hF : F.Accurate n L R) (s : ZMod q) (e : Fin b × S) :
    4 * |(D.carry s e : ℤ) * (q * (F.M : ℤ) - n) * P| ≤ (F.M : ℤ) * R := by
  have hc : 4 * D.carry s e * (q * F.M - n) * P ≤ F.M * R := by
    apply le_trans _ hF.near
    gcongr
    exact D.carry_le _ _
  rw [← Nat.cast_mul q F.M, ← Nat.cast_sub hF.upper, abs_of_nonneg (by positivity)]
  rw [← mul_assoc, ← mul_assoc]
  exact_mod_cast hc

theorem Accurate.align (hF : F.Accurate n L R) {s : ZMod q} (hs : D.good s)
    (y : ℕ) (e : Fin b × S) (x : Pos k → Fin (L+1)) {X : Batch q k}
    (hX : Within (Lift.width k (Fintype.card S) L) X)
    (ht : ∀ i, X (some i) none = F.posDigit s y i)
    (hz : 2 * |F.target s y e.1| ≤ F.M * (P : ℤ))
    (hlast : 2 * |X none none - center R (F.target s y e.1)| ≤ (P : ℤ) + B)
    (hmod : (F.M : ℤ) ∣ F.pack (F.out n s e x X) - ((y : ℤ) + D.carry s e * n)) :
    F.M * (↑(∑ i, (D.point (D.edge s e i)).val) : ℤ) + F.pack (F.out n s e x X) =
      (y : ℤ) + D.carry s e * n := by
  apply sub_eq_zero.mp
  apply exact_multiple (by exact_mod_cast F.pos) (by exact_mod_cast F.P_pos)
    (Nat.cast_nonneg R) (by exact_mod_cast hF.small)
    (by exact_mod_cast hF.large) (Nat.cast_nonneg B) hz hlast
    (F.estimate n s e x hX hF.compact) (hF.wrap_error s e)
  · rw [D.wrap hs, Fintype.sum_option, show (∑ i, X (some i) none) =
        ∑ i, F.posDigit s y i from sum_congr rfl fun i _ => ht i]
    unfold target
    push_cast
    ring
  · rw [add_sub_assoc]
    exact dvd_add (dvd_mul_right ..) hmod

theorem Accurate.cell (hF : F.Accurate n L R) (y : ℕ)
    (hy : Interior D.ok b (k+2) (y / F.M)) :
    ∃ (s : ZMod q) (e : Fin b × S) (x : Pos k → Fin (L+1)) (X : Batch q k),
      Within (Lift.width k (Fintype.card S) L) X ∧
      F.M * (↑(∑ i, (D.point (D.edge s e i)).val) : ℤ) + F.pack (F.out n s e x X) =
        (y : ℤ) + D.carry s e * n := by
  obtain ⟨s,hs,hl,hu⟩ := hy
  obtain ⟨j,hj⟩ := F.locate s y hl hu
  obtain ⟨a,x,X,hX,ht,he,hm⟩ := F.fill n hs j y (center R (F.target s y j)) hF.space
    (abs_center _ _ (Nat.cast_nonneg _))
  exact ⟨s,(j,a),x,X,hX,hF.align hs y _ x hX ht hj he hm⟩

end TruthMines.Results.PrescribedBases.Plan.Frame
