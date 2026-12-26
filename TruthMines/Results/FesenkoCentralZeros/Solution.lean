module

public import TruthMines.Results.FesenkoCentralZeros.Statement
public import TruthMines.Results.FesenkoCentralZeros.Rank
public import TruthMines.Results.FesenkoCentralZeros.Horizontal

/-!
# The pole cannot survive the horizontal zeros
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

private theorem quotient (z v w t : ℂ) (hz : z ≠ 0) (D h m J k : ℕ)
    (hk : m + J + 1 + k = D*h) :
    v * (z^(2*D) * w)^h / (z^(J+1) * (z^m * t)) =
      z^(D*h) * (z^k * v * w^h / t) := by
  have he : 2*D*h = D*h + k + (m+J+1) := by rw [mul_assoc]; omega
  rw [mul_pow, ← pow_mul, he, pow_add, pow_add, ← mul_assoc (z^(J+1)), ← pow_add z (J+1) m,
    show J+1+m = m+J+1 by omega]
  rw [show v * (z^(D*h) * z^k * z^(m+J+1) * w^h) =
    z^(m+J+1) * (z^(D*h) * (z^k * v * w^h)) by ring]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hz), mul_div_assoc]

theorem centralAnnihilation : Claim.centralAnnihilation := by
  intro K _ _ W _ A b D h J F Z U hA hB hf hp hu hb
  obtain ⟨m, hm, hle⟩ := order_bound hA hB hf
  obtain ⟨g, hg, hg0, hge⟩ := (hf.1.analyticAt 1).analyticOrderAt_eq_natCast.mp hm
  obtain ⟨R, hR, he⟩ := horizontal_order hp
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m + J + 1 ≤ D*h by omega)
  refine ⟨fun s ↦ U s * (((s-1)^k * Z s * (R s)^h / g s)^2), ?_, ?_⟩
  · have hl : AnalyticAt ℂ (fun s : ℂ ↦ s - 1) 1 := analyticAt_id.sub analyticAt_const
    exact hu.mul (((((hl.pow k).mul (hp.1.analyticAt 1)).mul (hR.pow h)).div hg hg0).pow 2)
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds he,
      eventually_nhdsWithin_of_eventually_nhds hge, self_mem_nhdsWithin] with s hs hs' hs0
    have hn : s - 1 ≠ 0 := sub_ne_zero.mpr hs0
    rw [surfaceIntegral, hs, hs', smul_eq_mul,
      quotient (s-1) (Z s) (R s) (g s) hn D h m J k hk.symm,
      mul_pow, ← pow_mul, show D*h*2 = 2*D*h by ring]
    ring

end TruthMines.Results.FesenkoCentralZeros
