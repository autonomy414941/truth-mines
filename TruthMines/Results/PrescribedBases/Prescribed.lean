module

public import TruthMines.Results.PrescribedBases.Scale

/-! # The counting constant with the group order prescribed -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis TruthMines.Core.Combinatorics.PowerScaleCounting
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {V S : Type} {q b k t : ℕ}

theorem Plan.large [Fintype V] [Fintype S] [Nonempty S] [NeZero q] (D : Plan V S q b k)
    (hk : 0 < k) (ht : 0 < t) (hV : Fintype.card V ^ (k+1) ≤ t ^ (k+1) * q)
    {H : Finset ℕ} (hq : allowance k (Fintype.card S) * H.card ≤ q)
    (hH : ∀ j < q, j ∉ H → Interior D.ok b (k+2) j)
    {u v : ℝ} (hu : 0 < u) (hv : u < v)
    (htg : (t + 1 : ℝ) ^ (k+1) ≤ u * Fintype.card S) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset (ZMod n), Restricted (k+1) A ∧
      (A.card : ℝ) ^ (k+1) ≤ v * n := by
  obtain ⟨d,B,hd,hframe⟩ := D.frames
  let g := Fintype.card S
  let E := enlargement q k d B
  have hg : 0 < g := Fintype.card_pos
  obtain ⟨m, hm⟩ := absorb ((k+1) * dim q k) (d+E+1) hu hv
  let K := B + H.card + shifts (k+1) * (2 * Fintype.card V + 1) +
    4 * padding q k d B + 4 * (dim q k * B * D.rowBound + B + 1) +
    2 * (k+1) * (E+1) + m + 1
  obtain ⟨N,hN⟩ := bracket (NeZero.pos q) hg hd k K
  refine ⟨N + 2 * shifts (k+1) + 1, fun n hn => ?_⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨x,hx,hdiv,h₁,h₂⟩ := hN n (by omega)
  unfold K at hx
  have hp : B < g * (x+d)^(k+1) + 1 :=
    (show B ≤ x+d by omega).trans_lt (Nat.lt_succ_of_le
      ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans (Nat.le_mul_of_pos_left _ hg)))
  have hd' : d ∣ g * (x+d)^(k+1) + 1 - 1 :=
    dvd_mul_of_dvd_right (dvd_pow (dvd_add hdiv (dvd_refl _)) (Nat.succ_ne_zero _)) _
  obtain ⟨F⟩ := hframe _ hp hd'
  have hF := Frame.accurate_of_size hk rfl F h₁ h₂ (by omega) (by omega)
    (by change 2 * (k+1) * (E+1) ≤ x+d; omega)
  obtain ⟨A,hA,hsize⟩ := hF.finite ht hV (by omega) (by omega) (by omega) hq hH
  refine ⟨A,hA,compare (y := x+d+E+1) (hu.trans hv) hg htg ?_ h₁ hsize (by omega)⟩
  rw [show x+d+E+1 = x+(d+E+1) by omega, Nat.cast_add]
  exact hm x (by omega)

/-- At every fixed order the counting bound is asymptotically attainable
for every sufficiently large modulus, even with distinct summands. -/
theorem sharp_prescribed_proof (h : ℕ) (hh : 2 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset (ZMod n), Restricted h A ∧
      (A.card : ℝ) ^ h ≤ ((h.factorial : ℝ) + ε) * n := by
  cases h with
  | zero => omega
  | succ k =>
    let u := ((k+1).factorial : ℝ) + ε / 2
    have hu : ((k+1).factorial : ℝ) < u := by unfold u; linarith
    have hu₀ : 0 < u := lt_trans (by exact_mod_cast Nat.factorial_pos (k+1)) hu
    obtain ⟨t, ht, ht'⟩ := choose_labels (k+1) hu
    let S := Band (Fin t) (k+1)
    have hg : Fintype.card S = t.choose (k+1) := by rw [card_band, Fintype.card_fin]
    have : Nonempty S := Fintype.card_pos_iff.mp (hg ▸ Nat.choose_pos ht)
    obtain ⟨B,b,D,H,hH,hh'⟩ := plan (Fin t) (by omega : 0 < k) (allowance k (Fintype.card S))
    apply D.large (t := t) (by omega) (by omega) _ hH hh' hu₀ (by unfold u; linarith)
    · rwa [hg]
    · unfold Layer.Vertex
      rw [Fintype.card_prod, Fintype.card_fin, mul_pow]
      exact Nat.mul_le_mul_left _ (B.join B).size

end TruthMines.Results.PrescribedBases
