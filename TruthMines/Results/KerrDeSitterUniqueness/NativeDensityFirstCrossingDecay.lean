/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Positive density decay after a strict sublevel crossing

A positive C¹ density with nonvanishing derivative in the sublevel
region cannot rise after crossing from above the threshold. An increase
would force an interior minimum below the threshold. The integrating
factor then gives the quantitative decay on the entire later tail.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The scalar crossing and decay argument, with the actual crossing and
differential inequality as explicit inputs. -/
theorem positive_density_first_crossing_decay {D : ℝ→ℝ} {T₀ L d C : ℝ}
    (_hL : 0≤L) (_hd : 0<d) (hD : ContDiff ℝ 1 D)
    (hpos : ∀ t≥T₀, 0<D t) (hinit : d<D T₀) (hC : D T₀≤C)
    (hder : ∀ t≥T₀, D t≤d → D t≤|deriv D t|)
    (hcross : ∃ s∈Icc T₀ (T₀+L), D s<d) :
    ∀ t≥T₀+L, deriv D t≤-D t ∧ D t≤C*Real.exp (T₀+L-t) := by
  obtain ⟨s,hs,hslow⟩ := hcross
  have hdif : Differentiable ℝ D := hD.differentiable_one
  have noRise (a b : ℝ) (ha : T₀≤a) (hab : a≤b) (had : D a<d) :
      D b≤D a := by
    by_contra! hbad
    have htab : T₀≤b := ha.trans hab
    obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr htab) hD.continuous.continuousOn
    have hxa : D x≤D a := hmin ⟨ha,hab⟩
    have hxint : x∈Ioo T₀ b := by
      constructor
      · refine lt_of_le_of_ne hx.1 ?_
        intro e
        rw [←e] at hxa
        linarith
      · refine lt_of_le_of_ne hx.2 ?_
        intro e
        rw [e] at hxa
        linarith
    have hzero : deriv D x=0 := (hmin.isLocalMin (Icc_mem_nhds_iff.mpr hxint)).deriv_eq_zero
    have hbound := hder x hx.1 (hxa.trans had.le)
    rw [hzero,abs_zero] at hbound
    exact not_le_of_gt (hpos x hx.1) hbound
  have hbelow (t : ℝ) (ht : s≤t) : D t<d :=
    (noRise s t hs.1 ht hslow).trans_lt hslow
  have hanti : AntitoneOn D (Ici s) := by
    intro a ha b _hb hab
    exact noRise a b (hs.1.trans ha) hab (hbelow a ha)
  have hdecay (t : ℝ) (ht : s≤t) : deriv D t≤-D t := by
    have hnon : deriv D t≤0 := by
      rw [← (hdif t).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici s t ht)]
      exact hanti.derivWithin_nonpos
    have hle := hder t (hs.1.trans ht) (hbelow t ht).le
    rw [abs_of_nonpos hnon] at hle
    linarith
  let F (t : ℝ) := Real.exp t * D t
  have hf (t : ℝ) : HasDerivAt F (Real.exp t*(D t+deriv D t)) t := by
    convert (Real.hasDerivAt_exp t).mul (hdif t).hasDerivAt using 1
    ring
  have hFanti : AntitoneOn F (Ici (T₀+L)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t _=>(hf t).continuousAt.continuousWithinAt
    · exact fun t _=>(hf t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : T₀+L≤t := interior_subset ht
      rw [(hf t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (by linarith [hdecay t (hs.2.trans ht')])
  intro t ht
  have hTC : D (T₀+L)≤C := (hbelow _ hs.2).le.trans
    (le_trans hinit.le hC)
  have hFT : F t≤F (T₀+L) :=
    hFanti (show T₀+L∈Ici (T₀+L) from le_rfl) ht ht
  have hF : Real.exp t*D t≤Real.exp (T₀+L)*C :=
    hFT.trans (mul_le_mul_of_nonneg_left hTC (Real.exp_nonneg _))
  refine ⟨hdecay t (hs.2.trans ht),?_⟩
  calc
    D t≤(Real.exp (T₀+L)*C)/Real.exp t :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm (D t)])
    _=C*Real.exp (T₀+L-t) := by rw [Real.exp_sub]; ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
