module

public import TruthMines.Results.CyclicTripleBasis.Statement
import TruthMines.Results.CyclicTripleBasis.Limit

/-! # The sharp leading constant for cyclic three-fold bases -/

open TruthMines.Core.Combinatorics.PowerScaleCounting

namespace TruthMines.Results.CyclicTripleBasis

/-- The counting constant for three-summand cyclic bases is attained
asymptotically at every sufficiently large size budget. -/
public theorem sharp_triple_degree : Claim.sharp_triple_degree := by
  intro ε hε
  classical
  let u := 6 + ε / 2
  obtain ⟨t, ht, h⟩ := choose_labels 3 (u := u) (by norm_num [u, Nat.factorial] <;> linarith)
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let g := Fintype.card (Triple (Fin t))
  have hg : g = t.choose 3 := by rw [show g = _ from card_triple, Fintype.card_fin]
  have hg0 : 0 < g := hg ▸ Nat.choose_pos ht
  have : Nonempty (Triple (Fin t)) := Fintype.card_pos_iff.mp hg0
  let η := 1 / (512 * (g : ℝ))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨B, a, ha⟩ := Block.clean_block (T := Fin t) hη
  obtain ⟨D, hd⟩ := B.design_of_usable a
  apply lift_to_constant D (t := t) (u := u) (by omega) _ _ (by unfold u; linarith)
    (by unfold u; linarith) _
  · unfold Block.Vertex
    rw [Fintype.card_prod, Fintype.card_fin, mul_pow]
    exact Nat.mul_le_mul_left _ B.size
  · rw [hd]
    change 512 * (hits (fun s => ¬B.usable a s) * g) ≤ (B.q : ℝ)
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (by positivity))
      (show (0 : ℝ) ≤ 512 by norm_num))
    unfold η
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg0
    exact le_of_eq (by field_simp)
  · change (t + 1 : ℝ) ^ 3 ≤ u * g
    rwa [hg]

/-- In particular, arbitrarily large cyclic groups admit three-fold
additive bases attaining the counting bound up to a factor tending to one. -/
public theorem sharp_triple_basis : Claim.sharp_triple_basis := by
  intro ε hε N
  obtain ⟨D, hD⟩ := sharp_triple_degree ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((6 + ε) * N)
  let d := max D m
  obtain ⟨n, _, hn, A, ha, he⟩ := hD d (le_max_left _ _)
  have hl : (6 + ε) * N < (6 + ε) * n := by
    have hu : (m : ℝ) ≤ (d : ℝ) ^ 3 := by
      exact_mod_cast (le_max_right D m).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    exact hm.trans_le (hu.trans hn)
  have h : (N : ℝ) < n := lt_of_mul_lt_mul_left hl (by positivity)
  exact ⟨n, by exact_mod_cast h, A, he, le_trans (by gcongr) hn⟩

end TruthMines.Results.CyclicTripleBasis
