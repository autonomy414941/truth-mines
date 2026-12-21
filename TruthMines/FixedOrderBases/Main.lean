module

public import TruthMines.FixedOrderBases.Limit

/-! # The counting constant for directed circulants at every fixed diameter -/

@[expose] public section

namespace TruthMines.FixedOrderBases

/-- At every sufficiently large size budget and every fixed order at least two,
there are cyclic additive bases attaining the counting constant asymptotically. -/
theorem sharp_fixed_order (h : ℕ) (hh : 2 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ n : ℕ, 0 < n ∧ (d : ℝ) ^ h ≤ ((h.factorial : ℝ) + ε) * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ IsBasis h A := by
  classical
  cases h with
  | zero => omega
  | succ k =>
    let u := ((k+1).factorial : ℝ) + ε / 2
    have hu : ((k+1).factorial : ℝ) < u := by unfold u; linarith
    have hu₀ : 0 < u := lt_trans (by exact_mod_cast Nat.factorial_pos (k+1)) hu
    obtain ⟨t, ht, ht'⟩ := choose_labels (k+1) hu
    let g := Fintype.card (Band (Fin t) (k+1))
    have hg : g = t.choose (k+1) := by rw [show g = _ from card_band, Fintype.card_fin]
    have hg₀ : 0 < g := hg ▸ Nat.choose_pos ht
    have : Nonempty (Band (Fin t) (k+1)) := Fintype.card_pos_iff.mp hg₀
    let η := 1 / ((expense k : ℝ) * g)
    have he : (0 : ℝ) < expense k := by exact_mod_cast expense_pos k
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨B, a, ha⟩ := Layer.clean_layer (T := Fin t) hh hη
    let e : Pos k ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by simp [Pos])
    obtain ⟨D, hd⟩ := B.design a e
    obtain ⟨E, hD⟩ := D.extend
    apply lift_to_constant E (t := t) (u := u) (by omega) (by omega) _ _ hu₀
      (by unfold u; linarith) _
    · unfold Layer.Vertex
      rw [Fintype.card_prod, Fintype.card_fin, mul_pow]
      exact Nat.mul_le_mul_left _ B.size
    · change (expense k : ℝ) * (CyclicTripleBasis.hits (fun s => ¬E.toDesign.good s) * g) ≤
        (B.q : ℝ)
      rw [hD, hd]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (by positivity)) he.le)
      unfold η
      have hg' : (0 : ℝ) < g := by exact_mod_cast hg₀
      exact le_of_eq (by field_simp)
    · change (t + 1 : ℝ) ^ (k+1) ≤ u * g
      rwa [hg]

end TruthMines.FixedOrderBases
