module

public import TruthMines.Results.FesenkoCentralZeros.Statement
public import TruthMines.Results.FesenkoCentralZeros.Orders

/-!
# The analytic order and the failed pole prediction
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

theorem centralAnnihilation : Claim.centralAnnihilation := by
  intro K _ _ _ W _ a b c d e hu ht hr ha hb hc hd he na nb zc nc zd nd ne heq r expected
  let L := a * b * c * d * e^2
  have hL : Differentiable ℂ L := (((ha.mul hb).mul hc).mul hd).mul (he.pow _)
  have h2 : analyticOrderAt L 1 = 2 := by
    have A := ha.analyticAt 1
    have B := hb.analyticAt 1
    have C := hc.analyticAt 1
    have D := hd.analyticAt 1
    have E := he.analyticAt 1
    dsimp only [L]
    rw [analyticOrderAt_mul (((A.mul B).mul C).mul D) (E.pow 2),
      analyticOrderAt_mul ((A.mul B).mul C) D, analyticOrderAt_mul (A.mul B) C,
      analyticOrderAt_mul A B, analyticOrderAt_pow E, A.analyticOrderAt_eq_zero.mpr na,
      B.analyticOrderAt_eq_zero.mpr nb, C.analyticOrderAt_eq_one_of_zero_deriv_ne_zero zc nc,
      D.analyticOrderAt_eq_one_of_zero_deriv_ne_zero zd nd, E.analyticOrderAt_eq_zero.mpr ne]
    norm_num
  refine ⟨L, hL, fun s hs ↦ (heq s hs).symm,h2,?_⟩
  intro I
  change 2 ≤ r at hr
  have hp : 8 ≤ expected := by dsimp [expected]; omega
  obtain ⟨g,hg,hge⟩ := horizontal_zeros (r+1) ht
  obtain ⟨han,hord⟩ := vanishing hg hge
  have hI : ↑(4 * (r-1)) ≤ analyticOrderAt I 1 := by
    have h := first_orders (m := 2) (c := 11^40) (q := fun _ : Fin 8 ↦ 11^4)
      (by positivity) (by intro i; norm_num) (hL.analyticAt 1) (by simpa) han hord (by omega)
    exact le_trans (ENat.natCast_le_natCast.mpr (by omega)) h
  refine ⟨hp,fun h ↦ by dsimp [expected]; omega,hI,?_⟩
  intro T hT
  have hi : AnalyticAt ℂ I 1 := by
    by_contra hh
    rw [analyticOrderAt_of_not_analyticAt hh] at hI
    have hpos : (0 : ℕ∞) < ↑(4 * (r-1)) := by exact_mod_cast (by omega : 0 < 4 * (r-1))
    exact hpos.not_ge hI
  have hω := hi.sub hT
  exact ⟨hω, ne_of_gt (lt_of_lt_of_le
    (WithTop.coe_lt_coe.mpr (by omega : -(expected : ℤ) < 0)) hω.meromorphicOrderAt_nonneg)⟩

end TruthMines.Results.FesenkoCentralZeros
