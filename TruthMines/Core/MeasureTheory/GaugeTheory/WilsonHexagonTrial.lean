module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPairTrial
public import TruthMines.Core.MeasureTheory.GaugeTheory.GramOrbitRows
public import TruthMines.Core.MeasureTheory.GaugeTheory.CommonOutputParity
import Mathlib.Tactic

/-!
# The constant trial with all 1152 neighboring pairs

Split the shared edge into its scalar and triplet parts. Using the
scalar part once as a separate trial vector removes half the sum of
the corresponding hexagons from the pair coordinate. A tangent bound
handles errors in both first-moment lower bounds simultaneously.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.HexagonTrial

open _root_.MeasureTheory Finset PairTrial

variable {s t J U B N V K C A P Y : ℝ}

theorem tangent (hj : 0 < J) (ht : 0 ≤ t)
    (hk : 0 ≤ K) (hs : K ≤ J*s) (hb : K ≤ 2*t*B*J)
    (hn : U ≤ N) (hc : B ≤ C) (hl : 2*K+U+B ≤ 2*P+N)
    (hy : (P-C/2)^2 ≤ J*Y) :
    s*U+t*B^2+K^2/J ≤ s*N+t*C^2+Y := by
  have v := mul_nonneg (mul_nonneg hj.le ht) (sq_nonneg (C-B))
  have k := mul_le_mul_of_nonneg_left hl hk
  have a := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hn)
  have b := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)
  rw [← le_sub_iff_add_le', div_le_iff₀ hj]
  linarith only [v,k,a,b,hy,sq_nonneg (P-C/2-K)]

structure Price where
  q : ℝ
  J : ℝ
  U : ℝ
  V : ℝ
  B : ℝ
  K : ℝ
  floor : ℝ

def Price.Valid (p : Price) : Prop :=
  0 < p.J ∧ 0 ≤ p.K ∧ p.K ≤ p.J*p.q^4 ∧ p.K ≤ 2*(p.q^6/1152)*p.B*p.J ∧
  2*p.K+p.U+p.B+p.V ≤ 192*p.U ∧
  p.floor ≤ (1-192/10^9)*(1+p.q^4*p.U+p.q^6/1152*p.B^2+p.K^2/p.J)

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

structure Trial (p : Price) (μ : Measure Ω) (f : I → Ω → ℝ)
    (A C Y : ℝ) : Prop where
  count : Fintype.card I = 192
  integrable : ∀ i, Integrable (f i) μ
  square : Integrable (fun x => (∑ i, f i x)^2) μ
  single : 192*p.U ≤ (∑ i, ∫ x, f i x ∂μ)^2
  variance : ∑ i, ((∫ x, (f i x)^2 ∂μ) - (∫ x, f i x ∂μ)^2) ≤ p.V
  hexagons : p.B ≤ C
  rest : (pair μ f-C/2)^2 ≤ p.J*Y
  kinetic : (1-192/10^9)*(1+p.q^4*energy μ f+p.q^6/1152*C^2+Y) ≤ A

theorem Trial.lower {p : Price} {μ : Measure Ω} [IsProbabilityMeasure μ] {f : I → Ω → ℝ}
    (h : Trial p μ f A C Y) (hp : p.Valid) : p.floor ≤ A := by
  obtain ⟨hj,hk,hs,hb,hl,ha⟩ := hp
  have hn : p.U ≤ energy μ f := by
    have m := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ))
      (fun i => ∫ x, f i x ∂μ)
    simp only [one_pow, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one, h.count] at m
    push_cast at m
    unfold energy
    linarith only [h.single,m]
  have he : 2*p.K + p.U + p.B ≤ 2*pair μ f+energy μ f := by
    have hi := integral_finsetSum univ (fun i (_ : i ∈ univ) => h.integrable i)
    have hm := mean_sq (integrable_finsetSum univ (fun i _ => h.integrable i)) h.square
    rw [hi] at hm
    have hv := h.variance
    rw [sum_sub_distrib] at hv
    unfold pair energy
    linarith only [h.single,hm,hv,hl]
  have e := tangent hj (by positivity : 0 ≤ p.q^6/1152) hk hs hb hn h.hexagons he h.rest
  linarith only [ha,h.kinetic,e]

end TruthMines.Core.MeasureTheory.GaugeTheory.HexagonTrial
