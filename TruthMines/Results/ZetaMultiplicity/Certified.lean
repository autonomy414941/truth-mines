module

public import TruthMines.Results.ZetaMultiplicity.Counting

/-!
# Density bounds by pointwise minorants

We keep track of the mechanism producing a positive lower proportion.
The same minorants can be tested locally, even though a global density
alone need not give any control of gaps.
-/

@[expose] public noncomputable section

open Filter

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

def minorants : Set ℝ :=
  {b | ∃ (m : ℂ → ℤ) (w : ℝ) (k : ℕ), HasMass m w ∧ 0 < k ∧
    (∀ z, m z ≤ (k : ℤ) * large n (multiplicity K) z) ∧
      b = w / ((k : ℝ) * Module.finrank ℚ K)}

/-- Best lower proportion obtainable from signed zeta-order minorants. -/
def certifiedDensity : ℝ := sSup (minorants K n)

private theorem minorant_le {b : ℝ} (hb : b ∈ minorants K n) :
    b ≤ liminf (proportion K n) atTop := by
  obtain ⟨_,_,_,hm,hk,hle,rfl⟩ := hb
  exact hm.bound K hk hle

private theorem minorants_nonempty : (minorants K n).Nonempty := by
  refine ⟨0,fun _ => 0,0,1,.zero,Nat.one_pos,fun z => ?_,by simp⟩
  have := multiplicity_nonneg K z
  simp only [large,Nat.cast_one,one_mul]
  split <;> omega

theorem certified_le : certifiedDensity K n ≤ liminf (proportion K n) atTop := by
  exact csSup_le (minorants_nonempty K n) fun _ => minorant_le K n

theorem certified_positive (h : 0 < certifiedDensity K n) :
    ∃ (m : ℂ → ℤ) (w : ℝ) (k : ℕ), HasMass m w ∧ 0 < k ∧ 0 < w ∧
      ∀ z, m z ≤ (k : ℤ) * large n (multiplicity K) z := by
  obtain ⟨b,⟨m,w,k,hm,hk,hle,rfl⟩,hp⟩ := exists_lt_of_lt_csSup (minorants_nonempty K n) h
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  exact ⟨m,w,k,hm,hk,(div_pos_iff_of_pos_right (by positivity)).mp hp,hle⟩

theorem HasMass.certify {m : ℂ → ℤ} {w : ℝ} (hm : HasMass m w)
    (K : Type) [Field K] [NumberField K]
    {n k : ℕ} (hk : 0 < k) (hle : ∀ z, m z ≤ (k : ℤ) * large n (multiplicity K) z) :
    w / ((k : ℝ) * Module.finrank ℚ K) ≤ certifiedDensity K n :=
  le_csSup ⟨_,fun _ => minorant_le K n⟩ ⟨m,w,k,hm,hk,hle,rfl⟩

end TruthMines.ZetaMultiplicity
