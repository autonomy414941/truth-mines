module

public import TruthMines.Results.FesenkoCentralZeros.Statement
public import TruthMines.Results.FesenkoCentralZeros.Supply
public import TruthMines.Results.FesenkoCentralZeros.Comparison
public import TruthMines.Results.FesenkoCentralZeros.Vertical
public import TruthMines.Results.FesenkoCentralZeros.Boundary

/-!
# Failure of the pole comparison and the cost of division after projection
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

theorem centralAnnihilation : Claim.centralAnnihilation := by
  intro K _ _ _ _ a b c _ A C t D J q F ha hb hc hq hD W hf ht h u H V I I₀
  obtain ⟨l, hl, hh, ho⟩ := horizontal_exact h ht
  rw [mul_assoc 4] at hl
  obtain ⟨m, hm, hu⟩ := order_bound ha hb hf
  have hh' : 0 < h := Nat.succ_pos _
  have hp : 0 < D*h := Nat.mul_pos hD hh'
  obtain ⟨han, ho', hi₀, hi⟩ := first_orders ha hc hq (hf.1.analyticAt 1) hm hh ho
  refine ⟨no_log_density hc ha hf hq, l, m, ho, hl, hm, hu, ?_⟩
  intro p
  refine ⟨ho', ?_, ?_, ?_⟩
  · intro hr hpos U T hU hT
    exact pole_gap han ho' (by omega) (congrArg Nat.succ hr) hpos hU hT
  · intro X P Q r hx hd hk R
    have hs : R ≤ Module.finrank ℤ W.toAffine.Point := section_supply hx hd hk
    have hd' : D*(R+1) ≤ D*h := Nat.mul_le_mul_left _ (Nat.succ_le_succ hs)
    refine ⟨hs, ?_⟩
    intro he
    have hl' : p + 2*(D*h) ≤ l := by dsimp [p]; omega
    exact ⟨hl', (ENat.natCast_le_natCast.mpr (by omega : 2*(D*h) ≤ l-p)).trans
      (hi₀ (by change p < l; omega))⟩
  · intro N hN
    have hb' : ↑N ≤ analyticOrderAt I 1 := hi (by change p < l + 2*u; dsimp [N] at hN; omega)
    refine ⟨hb', vertical_threshold hh ho hN hb', ?_⟩
    intro μ _ _ hμ hv ω
    have hpos : (0 : ℕ∞) < ↑N := by exact_mod_cast hN
    obtain ⟨hω, hneg, hdiv⟩ := boundary_pole hμ hv hh ho (hpos.trans_le hb')
    exact ⟨hω, hneg, hdiv, fun _ h ↦ match_cost hμ hv hh ho hN hb' h⟩

end TruthMines.Results.FesenkoCentralZeros
