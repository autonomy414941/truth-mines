module

public import TruthMines.Results.LowComplexityNumbers.ScaleChoice
public import TruthMines.Results.LowComplexityNumbers.Noncancellation
public import TruthMines.Results.LowComplexityNumbers.RationalPoints

/-!
# Excluding a minimally dependent family of rationally approximable numbers

Pick the largest error and choose a new digit scale so that the
error has depth D. The derivative at the approximating point is a
nonzero rational, large enough to give a visible weighted error.
The quadratic estimate forces every such error to be smaller.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open Core.Combinatorics.Words MvPolynomial

variable [Sampling] {I : Type} [Fintype I] [Nonempty I] {a : I → ℕ} {x : I → ℝ}

theorem exclusion (ha : ∀ i, 1 < a i) (hi : Pairwise fun i j => Independent (a i) (a j))
    (hx : ∀ i, Irrational (x i)) (hw : ∀ i, ∃ k, LinearBound (a i) (x i) k)
    (hb : ∀ i, real (x i) ∈ blocks) {p : MvPolynomial I ℚ} (hp : aeval x p = 0)
    (hp' : ∀ j, aeval x (pderiv j p) ≠ 0) : False := by
  obtain ⟨i,r,H,hH,he,hr⟩ := rational_points hb hp hp'
  obtain ⟨C,hC,hq⟩ := on_fiber p hp
  obtain ⟨W,hW⟩ := noncancellation (i := i) ha (fun _ h => hi h.symm) hw 2
  obtain ⟨D,h₁,hD,h₂⟩ := (hW.and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop (W+1)))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₁
  have ht := scale_tendsto.const_mul_atTop hH
  obtain ⟨m,⟨hz,hn,hu⟩,ht',hm,hN',hD',hC'⟩ := (hr.and ((he (-(D*(H+1)))).and
    ((scale_tendsto.eventually (eventually_ge_atTop 1)).and
    ((ht.eventually (eventually_ge_atTop (N:ℝ))).and
    ((ht.eventually (eventually_ge_atTop D)).and
    (ht.eventually (eventually_ge_atTop (log C)))))))).exists
  let e := |x i - (r m i:ℝ)|
  have hpos : 0 < e := abs_pos.mpr (sub_ne_zero.mpr ((hx i).ne_rat _))
  obtain ⟨n,hg,hl,hh⟩ := choose_scale hD hH hm hpos ht'
  have he' : e ≤ 1 := hh.trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (Nat.cast_nonneg _)))
  have hs := (hq (r m) e hz hpos.le he' fun j => (hu j).2.2).trans
    (quadratic_small h₂ hC (hC'.trans hg.le) hpos.le hh)
  have hc := hN n (Nat.cast_le.mp (hN'.trans hg.le)) (r m) (derivativeAt p (r m))
    (fun j => ⟨(hu j).1.trans hg.le,(hu j).2.1.trans hg.le,(hu j).2.2.trans hh⟩) hs
  rw [abs_mul] at hc
  exact (weighted_large (hD'.trans hg.le) hl hn ((hu i).2.1.trans hg.le)).not_ge hc

end TruthMines.LowComplexityNumbers
