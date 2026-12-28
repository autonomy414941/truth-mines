module

public import TruthMines.Results.SquarefulTriples.RootGrowth
public import TruthMines.Results.SquarefulTriples.SlopeDoubling

/-!
# The cost of the local choices and exclusions is subpolynomial
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Slope

variable {f : Form} {C ε : ℝ}

private lemma root_cost (hC : 0 < C) (h : f.Coprime) (hf : f.Reduced)
    (hc : ∀ m : ℕ, 0 < m → (4:ℝ)^(#m.primeFactors) ≤ C * m^ε) :
    (Nat.card (Roots f.cube) : ℝ) ≤ C^3 * (f.weight : ℝ)^ε := by
  have hu : ((f.b:ℤ)*f.c).natAbs.Coprime f.a := by
    simpa [Int.natAbs_mul] using Nat.coprime_mul_iff_left.mpr ⟨h.ab.symm,h.ac.symm⟩
  have hv : ((f.a:ℤ)*f.c).natAbs.Coprime f.b := by
    simpa [Int.natAbs_mul] using Nat.coprime_mul_iff_left.mpr ⟨h.ab,h.bc.symm⟩
  have hw : (-(f.a:ℤ)*f.b).natAbs.Coprime f.c := by
    simpa [Int.natAbs_mul] using Nat.coprime_mul_iff_left.mpr ⟨h.ac,h.bc⟩
  rw [card_roots h,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ C*(f.a:ℝ)^ε*(C*(f.b:ℝ)^ε*(C*(f.c:ℝ)^ε)) := by
      exact mul_le_mul ((roots_bound hf.1 hu).trans (hc _ f.ha))
        (mul_le_mul ((roots_bound hf.2.1 hv).trans (hc _ f.hb))
          ((roots_bound hf.2.2 hw).trans (hc _ f.hc)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [TruthMines.Core.NumberTheory.Campana.Form.weight,Nat.cast_mul,Nat.cast_mul,
        mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity)]
      ring

theorem cost (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : Form, f.Coprime → f.Reduced → factor f ≤ K * f.weight^ε := by
  obtain ⟨C,hC,hc⟩ := four_count (half_pos hε)
  refine ⟨120*C^4,by positivity,?_⟩
  intro f h hf
  have hh : (2:ℝ)^(#f.odds) ≤ C * f.weight^(ε/2) := by
    refine le_trans ?_ (hc _ f.weight_pos)
    have he : #f.odds ≤ #f.weight.primeFactors := card_le_card (erase_subset _ _)
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) _).trans
      (pow_le_pow_right₀ (by norm_num) he)
  calc
    _ ≤ C^3 * (f.weight:ℝ)^(ε/2) * (120 * (C * f.weight^(ε/2))) := by
      unfold factor
      exact mul_le_mul (root_cost hC h hf hc) (by gcongr) (by positivity) (by positivity)
    _ = _ := by
      have hw := f.weight_pos
      rw [show (f.weight : ℝ)^ε = (f.weight:ℝ)^(ε/2) * (f.weight:ℝ)^(ε/2) by
        rw [← rpow_add (by positivity),add_halves]]
      ring

end SquarefulTriples.Form.Slope
