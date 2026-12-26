module

public import TruthMines.Results.StanleyLimits.Grid
import Mathlib.Tactic.Ring

/-!
# A single dilation forcing both upper bounds

The grid has one more degree of growth than the number of codes
available in any partition violating either bound.
-/

@[expose] public section

namespace TruthMines.Results.StanleyLimits

open Module AnalyticSpread

private theorem scale (d B C : ℕ) :
    ∃ H : ℕ, 0 < H ∧ (d ≠ 0 → B * ((d+1)*H*C+1)^(d-1) < H^d) := by
  let L := (d+1)*C+1
  let H := B*L^(d-1)+1
  have hh : 0 < H := Nat.succ_pos _
  refine ⟨H, hh, fun hd => ?_⟩
  have hl : (d+1)*H*C+1 ≤ L * H := by
    calc
      _ ≤ (d+1)*H*C+H := Nat.add_le_add_left hh _
      _ = L * H := by unfold L; ring
  calc
    _ ≤ B * (L * H)^(d-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ = B * L^(d-1) * H^(d-1) := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ < H * H^(d-1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos hh)
    _ = H^d := by rw [← Nat.pow_succ', show (d-1).succ = d by omega]

variable {W : Type} [Fintype W]

theorem upper_once (G : Finset (W → ℕ)) (hG : G.Nonempty)
    (h₀ : (0 : W → ℝ) ∉ newton G) {d : ℕ} (hd : spread G = d+1) :
    ∃ m : ℕ, 0 < m ∧ Ceiling (lattice G m) d ∧ Ceiling (lattice G m)ᶜ (d+1) := by
  classical
  obtain ⟨F, hf, he⟩ := largest_face hG
  obtain ⟨ι, _, _, g, hc, hg, hi⟩ := generators_basis hf
  rw [← he, hd] at hc
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨H, hh, hs⟩ := scale d (overhead W) (cap G)
  obtain ⟨w, hw, hw'⟩ := grid_weights i₀ H
  let m := Fintype.card ι * H
  have hm : 0 < m := Nat.mul_pos Fintype.card_pos hh
  let A := {i : ι // i ≠ i₀} → Fin H
  have : Nonempty A := ⟨fun _ => ⟨0,hh⟩⟩
  have ha : Fintype.card A = H^d := by
    have hc' : Fintype.card {i : ι // i ≠ i₀} = d := by
      rw [Fintype.card_subtype_compl (· = i₀), Fintype.card_subtype_eq, hc]
      exact Nat.add_sub_cancel _ _
    rw [Fintype.card_fun, Fintype.card_fin, hc']
  have hl : Large (lattice G m) d A (fun a => mix g (w a)) (m * cap G) :=
    ⟨fun a b e => hw (mix_injective hi (hw' a) (hw' b) e),
      fun a => mix_minimal hf hg hm (hw' a), fun a => mix_bound hf hg (hw' a),
      fun h => by rw [ha]; unfold m; rw [hc]; exact hs h⟩
  exact ⟨m, hm, hl.ideal, hl.quotient (lattice_up G (Nat.cast_pos.mpr hm)) (lattice_proper h₀ _)⟩

end TruthMines.Results.StanleyLimits
