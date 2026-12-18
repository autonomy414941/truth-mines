import TruthMines.RationalTwists.Positive

/-!
# Granville's conjecture on rational points on quadratic twists

For every separable polynomial F over the integers of degree at least
five, let n be the smallest even integer at least the degree. The
number of signed squarefree d with |d| ≤ D for which d y² = F(x)
has a rational solution with y ≠ 0 is asymptotic to a positive
constant times D^(2/n).

This proves Conjecture 1(ii) in A. Granville, *Rational and integral
points on quadratic twists of a given hyperelliptic curve* (preprint
numbering). No splitting or local-solubility assumptions are used.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists

/-- The degree of the binary form, including the root at infinity
when the affine model has odd degree. -/
def binaryDegree (F : ℤ[X]) := F.natDegree + F.natDegree % 2

/-- Distinct signed twists with a nontrivial affine rational point,
with no restriction on the height of that point. -/
theorem rational_twists {F : ℤ[X]} (hf : (F.map (algebraMap ℤ ℚ)).Separable)
    (hd : 5 ≤ F.natDegree) :
    ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun D : ℝ => (#(twists F D) : ℝ) / D^(2/(binaryDegree F : ℝ))) atTop (𝓝 κ) := by
  let n := binaryDegree F
  have hn : F.natDegree ≤ n := Nat.le_add_right ..
  have hu : n ≤ F.natDegree+1 := by unfold n binaryDegree; omega
  have he : Even n := by rw [Nat.even_iff]; unfold n binaryDegree; omega
  have h6 : 6 ≤ n := by rw [Nat.even_iff] at he; omega
  have hp : 0 < n := by omega
  obtain ⟨f⟩ := Simple.cover hf
  obtain ⟨κ,hκ⟩ := twist_density f hf hn hu h6 he
  obtain ⟨c,hc,h⟩ := many_twists f hf hn hu h6 he
  have hle : c ≤ κ := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hκ ?_
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with X hx hX
    exact (le_div_iff₀ (by positivity)).mpr hx
  refine ⟨κ,hc.trans_le hle,?_⟩
  apply (hκ.comp (tendsto_rpow_atTop (by positivity : 0 < (n:ℝ)⁻¹))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with D hD
  change (#(twists F ((D^((n:ℝ)⁻¹))^n)) : ℝ) / (D^((n:ℝ)⁻¹))^2 = _
  rw [rpow_inv_natCast_pow hD.le hp.ne',← rpow_mul_natCast hD.le,
    show (n:ℝ)⁻¹ * (↑(2:ℕ):ℝ) = 2/(binaryDegree F:ℝ) by simp only [n,Nat.cast_ofNat]; ring]

end RationalTwists
