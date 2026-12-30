module

public import TruthMines.Results.DyadicFractions.Contraction

/-!
# Rigidity of bounded orbits under the squaring substitution

All digit changes along backward edges act trivially. Without the
mixing, a difference in the sum of degree and level would double
at every step. Thus all the minors have the same total weight,
so transport by the diagonal factor also fixes their projective class.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {O : Type} {A : J → Prop} {t : K} {D : ℕ}

variable {R : Set (Packet O J K)} {P Q : Packet O J K} {r : J → ℝ} {w : ℝ}

variable [CharZero K]

theorem Family.stretch (f : Family t D R) (n : ℕ) (hp : P ∈ R)
    {o o' : O} {k k' : ℕ} {b b' : Bits J}
    (hu : layerAt P o k b ≠ 0) (hv : layerAt P o' k' b' ≠ 0) :
    2^n * (k + level b) ≤ 2^n * (k' + level b') + (D + Fintype.card J) := by
  induction n generalizing P k k' with
  | zero =>
    simp only [pow_zero,one_mul]
    have := f.bounds hp hu
    have := level_le b
    omega
  | succ n ih =>
    obtain ⟨A,Q,hq,hs⟩ := f.step _ hp
    have hl := f.stable hp hq hs
    obtain ⟨h,hh⟩ := hs
    obtain ⟨l,hl',hl''⟩ := hh o k b (by rw [(hl o k).shock_eq]; exact hu)
    obtain ⟨m,hm',hm''⟩ := hh o' k' b' (by rw [(hl o' k').shock_eq]; exact hv)
    have he := Nat.add_le_add_right (ih hq hl'' hm'') (2^n*h)
    rw [add_right_comm _ (D+_),← Nat.mul_add,← Nat.mul_add,
      show l + level b + h = 2 * (k + level b) by omega,
      show m + level b' + h = 2 * (k' + level b') by omega,
      ← Nat.mul_assoc,← Nat.mul_assoc,← pow_succ] at he
    exact he

theorem Family.total (f : Family t D R) (hp : P ∈ R) :
    ∃ H, ∀ o k b, layerAt P o k b ≠ 0 → k + level b = H := by
  by_cases hn : ∃ o k b, layerAt P o k b ≠ 0
  · obtain ⟨o,k,b,hb⟩ := hn
    have hc {u v : O} {i j : ℕ} {a c : Bits J}
        (ha : layerAt P u i a ≠ 0) (hc : layerAt P v j c ≠ 0) : i + level a ≤ j + level c := by
      by_contra! h
      let n := D + Fintype.card J
      have ht := Nat.mul_le_mul_left (2^n) h
      rw [Nat.mul_succ] at ht
      have hi := f.stretch n hp ha hc
      have hh : n < 2 ^ n := Nat.lt_two_pow_self
      dsimp [n] at ht hi hh
      omega
    exact ⟨k + level b,fun _ _ _ h => le_antisymm (hc h hb) (hc hb h)⟩
  · exact ⟨0,fun o k b h => (hn ⟨o,k,b,h⟩).elim⟩

def atPoint (P : Packet O J K) (z : K) (o : O) (b : Bits J) := (P o b).eval z

theorem Family.scales (f : Family t D R) (hp : P ∈ R) :
    ∃ H : ℕ, ∀ (z : K) o b, z ^ level b * atPoint P (z^2) o b =
      z ^ H * atPoint P z o b := by
  obtain ⟨H,hH⟩ := f.total hp
  refine ⟨H,fun z o b => ?_⟩
  rw [atPoint,atPoint,Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,
    Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hn : (P o b).coeff k = 0
  · simp [hn]
  · rw [mul_left_comm,mul_left_comm (z^H),← pow_mul,← pow_add,← pow_add,
      show level b + 2*k = H + k by have := hH o k b hn; omega]

theorem Family.fixes (f : Family t D R) (hp : P ∈ R) (hq : Q ∈ R)
    (hs : Travels t A P Q) (z : K) (o : O) : Stable A (atPoint P z o) := by
  have he : atPoint P z o = ∑ k ∈ range (D+1), z^k • layerAt P o k := by
    funext b
    rw [atPoint,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (f.degree _ hp o b)),
      Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,layerAt,mul_comm]
  intro x s
  rw [he,mulVec_sum]
  exact sum_congr rfl fun k _ => by rw [mulVec_smul,f.stable hp hq hs o k x s]

end TruthMines.DyadicFractions
