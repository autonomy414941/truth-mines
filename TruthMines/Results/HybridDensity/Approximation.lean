module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.Product
public import TruthMines.Results.HybridDensity.Parameters
public import TruthMines.Results.HybridDensity.EdgeShift
public import TruthMines.Results.HybridDensity.Scale

/-! # Uniform approximation across the edge by a single polynomial length -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff poly)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (intBound intBound_nonneg)

open HybridDensity Complex Filter
open scoped Topology

variable {d k : ℕ} {F : Family d} {a D ξ T : ℝ}

def approximate (F : Family d) (p : Parameters d k a D ξ) (T : ℝ) : Prop :=
  ∀ Y : ℝ, T^D ≤ Y → Y ≤ T^(D+a) →
    ∀ x ∈ F.twists, ∀ s : ℂ, 1-ξ/2 ≤ s.re → s.re ≤ 1+ξ/2 →
      (x.q:ℝ) * (1 + |s.im|) ≤ 4*T →
    ‖poly (twist x (coeff F p.apos (Real.log T))) (length a D T) (cutoff k Y) s -
      product F p.apos T x s‖ ≤ 1/8

theorem eventually_power_small {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, C * T^(-u) ≤ δ := by
  have he : Tendsto (fun t : ℝ => C * t^(-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hu).const_mul C
  exact he.eventually (ge_mem_nhds hδ)

theorem eventually_approximate (hf : F.Admissible) (p : Parameters d k a D ξ) :
    ∀ᶠ T : ℝ in atTop, approximate F p T := by
  obtain ⟨B,hB,hg⟩ := product_bound hf p.apos p.xpos p.xsmall
  have hb : 0 < B := by linarith
  have hc := edgeConstant_pos k p.xpos
  let C := intBound * 2 * B * edgeConstant k ξ
  have hC : 0 ≤ C := by have := intBound_nonneg; unfold C; positivity
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_power_small p.apos (by norm_num : (0:ℝ) < 1/8) C] with T hT he
  intro Y hY hY' x hx s hs hs' ht
  have ht0 : 0 < T := by linarith
  have hN := (scale_bounds p.apos p.ale hT).2.2.2
  have hy : 1 ≤ Y :=
    (Real.one_le_rpow (by linarith : 1 ≤ T) (p.apos.le.trans p.ale)).trans hY
  refine (edge_smooth (differentiable_product hf p.apos T hx)
    (by simp [twist]) (product_series hf p.apos hT hx) p.smooth hy (hY'.trans hN)
    p.xpos p.xsmall hs hs' (by positivity) (hg T hT x hx s hs' ht)).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (p.error_power hT hY hs) hC).trans he)
  unfold C
  exact le_of_eq (by ring)

structure Ready (F : Family d) (p : Parameters d k a D ξ) (T : ℝ) : Prop where
  height : 2 ≤ T
  log_ge : 16 ≤ Real.log T
  long : 2 * (k : ℝ) ≤ T^D
  approx : approximate F p T

theorem eventually_ready (hf : F.Admissible) (p : Parameters d k a D ξ) :
    ∀ᶠ T : ℝ in atTop, Ready F p T := by
  have hu := tendsto_rpow_atTop (p.apos.trans_le p.ale)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16:ℝ)),
    hu.eventually (eventually_ge_atTop (2*(k:ℝ))),eventually_approximate hf p] with T ht hl hy he
  exact ⟨ht,hl,hy,he⟩

end TruthMines.Results.HybridDensity.LogFree
