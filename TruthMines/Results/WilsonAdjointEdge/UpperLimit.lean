module
public import TruthMines.Results.WilsonAdjointEdge.Choice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The matching upper exponential rate for arbitrary joint large-volume sequences. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


open Gibbs Real

variable {L : ℕ → ℕ+} {E β : ℕ → ℝ} {B a : ℝ}

theorem limit_upper (he : ∀ j, 0 < E j) (he' : Tendsto E atTop (𝓝 0))
    (B M K q δ z Y : ℝ) :
    Tendsto (fun j => upperBound B M K q δ z Y (E j)) atTop
      (𝓝 (-3*retained q δ z 0 + Y)) := by
  have ht : Tendsto (fun j => retained q δ z (E j)) atTop (𝓝 (retained q δ z 0)) := by
    have h : Continuous (retained q δ z) := by unfold retained; fun_prop
    exact (h.tendsto 0).comp he'
  have hr := limit_reciprocal he he'
  have h := (((hr.const_mul ((2*log 2+3)*M)).add
      (((hr.const_mul (price B K)).sub_const 3).mul ht)).add
    (((hr.const_mul (log (alphabet K))).add_const 1).mul_const Y))
  simpa [upperBound] using h

theorem eventual_upper (hb : ∀ j, β j ∈ Icc 0 B) (he : ∀ j, 0 < E j)
    (he' : Tendsto E atTop (𝓝 0))
    (hl : Tendsto (fun j => ((L j).val : ℝ)^2 * E j) atTop atTop)
    (hp : ∀ᶠ j in atTop, 0 < density (L j) (β j) (E j))
    (ha : -3*ballConstant < a) :
    ∀ᶠ j in atTop, scaled (L j) (β j) (E j) < a := by
  obtain ⟨δ,hd,hpos,hb'⟩ := choose_delta ha
  obtain ⟨ρ,lam,M,t,hρ,hlam,hvol,hm,hq',ht,ht'⟩ := choose_window hd
  let q := 1+δ
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨n,K,z,hn,hk,hz,hfin⟩ := choose_cost hq hm ht hb'
  have hsmall : Tendsto (fun j => 5*(n:ℝ)*(K*√(E j))) atTop (𝓝 0) := by
    simpa using (he'.sqrt.const_mul K).const_mul (5*(n:ℝ))
  have hδ : Tendsto (fun j => 1-3*δ-512*(q*E j)/δ) atTop (𝓝 (1-3*δ)) := by
    simpa using (((he'.const_mul q).const_mul 512).div_const δ).const_sub (1-3*δ)
  filter_upwards [admits_eventually he he' hl hρ hlam hvol,hp,he'.eventually_lt_const zero_lt_one,
    hsmall.eventually_lt_const zero_lt_one,hδ.eventually_const_lt hpos,
    (limit_log he he').eventually (eventually_lt_atBot (-price B K/3)),
    (limit_upper he he' B M K q δ z (z+16*M/n)).eventually_lt_const hfin]
    with j hw hp' h1 h2 h3 h4 h5
  have hc : price B (K*√(E j)) ≤ 0 := by rw [price_log B hk (he j)]; linarith
  exact lt_of_le_of_lt (hw.log_upper (hb j) (he j) h1 hp' hq hq' hd ht hk ht' hz hn
    h3.le h2 hc) h5

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
