module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismStarPayment
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPairTrial
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpectralMixture
import Mathlib.Tactic

/-!
# A full-density terminal budget for the six-edge star estimate

The two inequalities on the transfer step use a lower trial from
single squares and all unordered pairs, and an upper mixed cubic
trace. The input bounds on the separate sectors are kept explicit.
No spectral positivity assumption is made about a remaining term
of indefinite sign after regrouping the kinetic expansion.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar

open _root_.MeasureTheory Matrix

theorem channels :
    (17184:ℝ)/0.24902^8 + 1152*(1+3/0.0364)/(4*0.24902^6) ≤ 1263000000 := by
  norm_num

theorem single_floor : (192:ℝ)*47.624 ≤ (192*(2*0.24902))^2 := by norm_num

/-- Relative to a probability on the spatial slice. The physical estimate
on the pair coordinate is supplied as an upper bound on its square. -/
structure Trial {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (f : I → Ω → ℝ) (A Y : ℝ) : Prop where
  count : Fintype.card I = 192
  integrable : ∀ i, Integrable (f i) μ
  square : Integrable (fun x => (∑ i, f i x)^2) μ
  single : 192*(2*0.24902) ≤ ∑ i, ∫ x, f i x ∂μ
  variance : ∑ i, ((∫ x, (f i x)^2 ∂μ) - (∫ x, f i x ∂μ)^2) ≤ 192*1.40
  pair : PairTrial.pair μ f ^ 2 ≤ 1263000000 * Y
  kinetic : (1-192/10^9)*(1+0.24902^4*PairTrial.energy μ f+Y) ≤ A

theorem Trial.bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : I → Ω → ℝ} {A Y : ℝ}
    (h : Trial μ f A Y) : 1.19855 ≤ A := by
  have hu := single_floor.trans (pow_le_pow_left₀ (by norm_num) h.single 2)
  have hy := PairTrial.lower f h.integrable h.square (by rw [h.count]; norm_num)
    (0.24902^4) 1263000000 47.624 (192*1.40) Y 4413.68 (by norm_num)
    (by norm_num) (by norm_num) (by rw [h.count]; norm_num at hu ⊢; exact hu)
    h.variance (by rw [h.count]; norm_num) h.pair
  linarith only [hy,h.kinetic]

/-- Finite positive low and middle operators in the same space. The
matrix U changes orthonormal eigenbases. The real numbers c and n
bound the norm of the sum and that of the full compression. -/
structure Mixture {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (U : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) (c n : ℝ) : Prop where
  cols : Uᵀ * U = 1
  rows : U * Uᵀ = 1
  low : ∀ i, 0 ≤ a i ∧ a i ≤ 0.023819
  mid : ∀ j, 0 ≤ b j
  third : ∑ i, (a i)^3 ≤ 0.076903^3
  second : 0.96^2 * ∑ j, (b j)^2 ≤ 0.009789
  cube : c^3 ≤ trace ((diagonal a + SpectralMixture.rotated U b)^3)
  full : n ≤ 0.96 * (c+0.027748+0.039905+0.003609)

theorem Mixture.bound {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {U : Matrix I J ℝ} {a : I → ℝ} {b : J → ℝ}
    {c n : ℝ} (h : Mixture U a b c n) : n ≤ 0.202426 := by
  have hs : (∑ j, (b j)^2) ≤ 0.103062^2 := by linarith only [h.second]
  have ht := SpectralMixture.trace_bound U h.cols h.rows a b 0.023819 0.103062
    0.076903 (by norm_num) (by norm_num) h.low h.mid h.third hs
  have hc : c^3 ≤ 0.139598^3 :=
    h.cube.trans (ht.trans (by norm_num [SpectralMixture.price]))
  have hm : c ≤ 0.139598 := by
    by_contra! hn
    exact hc.not_gt (pow_lt_pow_left₀ hn (by norm_num) (by decide))
  linarith only [hm,h.full]

theorem comparison {n A : ℝ} (hn : 0 ≤ n) (hs : n ≤ 0.202426) (ha : 1.19855 ≤ A) :
    n^3 ≤ 0.004818 * A^3 := by
  have hn' := pow_le_pow_left₀ hn hs 3
  have ha' := pow_le_pow_left₀ (by norm_num) ha 3
  linarith only [hn',ha']

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar
