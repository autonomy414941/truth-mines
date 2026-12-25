module

public import TruthMines.Results.OddFuglede.Cyclic

/-!
# Weighted Fourier inversion on residue classes
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

def partSum (m : ℕ) (B : J → ℤ) (x : ZMod m) (f : J → K) :=
  ∑ j ∈ univ with (B j : ZMod m) = x, f j

lemma partSum_sub (m : ℕ) (B : J → ℤ) (x : ZMod m) (f : J → K) :
    partSum m B x f = ∑ j : Class m B x, f j.val :=
  sum_subtype _ (fun j => by simp) _

lemma partSum_all [NeZero m] (B : J → ℤ) (f : J → K) :
    ∑ x, partSum m B x f = ∑ j, f j :=
  sum_fiberwise univ _ _

lemma weighted {w : K} (hw : IsPrimitiveRoot w m) (hm : m ≠ 0) (B : J → ℤ)
    (f : J → K) (x : ZMod m) :
    ∑ t ∈ range m, w ^ ((t : ℤ) * (-x.cast : ℤ)) * ∑ j, f j * w ^ ((t : ℤ) * B j) =
      (m : K) * partSum m B x f := by
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold partSum
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro j _
  calc
    _ = f j * ∑ t ∈ range m, w ^ ((t : ℤ) * (B j - (x.cast : ℤ))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      rw [mul_left_comm, ← zpow_add₀ (hw.ne_zero hm)]
      congr 2
      ring
    _ = _ := by
      simp only [sum_root hw, same_iff, ZMod.intCast_zmod_cast]
      split <;> ring

def siblings (m : ℕ) {N : ℕ} (x y : ZMod N) := (m : ℤ) ∣ (x.cast : ℤ) - y.cast

lemma weighted_equal (hw : IsPrimitiveRoot z (p*m)) (hn : ((p*m : ℕ) : K) ≠ 0)
    (B : J → ℤ) (f : J → K)
    (h : ∀ t : ℕ, ¬p ∣ t → ∑ j, f j * z ^ ((t : ℤ) * B j) = 0)
    {x y : ZMod (p*m)} (e : siblings m x y) :
    partSum (p*m) B x f = partSum (p*m) B y f := by
  apply mul_left_cancel₀ hn
  rw [← weighted hw (cast_ne hn), ← weighted hw (cast_ne hn)]
  refine sum_congr rfl fun t _ => ?_
  by_cases hd : p ∣ t
  · congr 1
    apply phase_eq hw (cast_ne hn)
    obtain ⟨v, rfl⟩ := hd
    obtain ⟨a, ha⟩ := e
    push_cast
    refine ⟨-v*a, ?_⟩
    linear_combination -(p : ℤ) * v * ha
  · rw [h _ hd, mul_zero, mul_zero]

lemma weighted_zero (hz : IsPrimitiveRoot z p) (hp : (p : K) ≠ 0)
    (A : I → ℤ) (f : I → K) (u : ZMod p)
    (h : ∀ t : ℕ, ∑ i, f i * z ^ ((t : ℤ) * A i) = 0) :
    ∑ i : Class p A u, f i.val = 0 := by
  rw [← partSum_sub]
  apply mul_left_cancel₀ hp
  rw [← weighted hz (cast_ne hp), mul_zero]
  simp [h]

lemma coprime_cast {a : ℤ} : IsCoprime a (m : ℤ) ↔ a.natAbs.Coprime m := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]

lemma cop_int (hc : p.Coprime b) : IsCoprime (p : ℤ) b := by
  simpa only [coprime_cast, Int.natAbs_natCast]

lemma splitter (hc : p.Coprime b) : ∃ c : ℤ, (p : ℤ) ∣ c ∧ (b : ℤ) ∣ c - 1 := by
  obtain ⟨x, y, he⟩ := cop_int hc
  exact ⟨x*p, dvd_mul_left _ _, -y, by linear_combination he⟩

end TruthMines.Results.OddFuglede
