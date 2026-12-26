module

public import TruthMines.Results.PhaseOverlap.FrameTests

/-!
# Combining the two charts

The swapped test records the same observation with the complementary
weight. The sum of the two squared testing costs has density
1/(1+t²), the arc length on the projective circle in slope coordinates.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {F : (E × E) × ℝ → ℝ≥0∞}

def first (F : (E × E) × ℝ → ℝ≥0∞) (z : (E × E) × ℝ) :=
  weight z.2 * F z

def second (F : (E × E) × ℝ → ℝ≥0∞) (z : (E × E) × ℝ) :=
  weight z.2 * F (z.1.swap,z.2⁻¹)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_first (hf : Measurable F) : Measurable (first F) :=
  (weight_measurable.comp measurable_snd).mul hf

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_second (hf : Measurable F) : Measurable (second F) :=
  (weight_measurable.comp measurable_snd).mul
    (hf.comp ((measurable_swap.comp measurable_fst).prodMk measurable_snd.inv))

variable {n : ℕ} (hd : Module.finrank ℝ E = n+3)
include hd

private lemma observe_both (hf : Measurable F) {ρ : E × E → Measure ℝ}
    (hm : ∀ {H : (E × E) × ℝ → ℝ≥0∞}, Measurable H → Measurable (observe ρ H))
    (ht : ∀ p : E × E, (ρ p).map Inv.inv = ρ p.swap) :
    (∫⁻ p, observe ρ (first F) p ∂law E) + (∫⁻ p, observe ρ (second F) p ∂law E) =
      ∫⁻ p, observe ρ F p ∂law E := by
  rw [← swap (n := n+1) hd (hm (measurable_second hf)),
    ← lintegral_add_left (hm (measurable_first hf))]
  apply lintegral_congr
  intro p
  have hm' : Measurable fun t => second F (p.swap,t) :=
    (measurable_second hf).comp measurable_prodMk_left
  have h₁ : Measurable fun t => first F (p,t) :=
    (measurable_first hf).comp measurable_prodMk_left
  rw [observe, observe, ← ht p, lintegral_map hm' measurable_inv, ← lintegral_add_left h₁]
  apply lintegral_congr
  intro t
  simp only [first, second, Prod.swap_swap, inv_inv, ← add_mul, weight_add, one_mul]

lemma cost_both (hf : Measurable F) :
    (∫⁻ p, cost (first F) p ∂law E) + (∫⁻ p, cost (second F) p ∂law E) =
      ∫⁻ p, ∫⁻ t, weight t * F (p,t)^2 ∂volume ∂law E := by
  rw [← swap (n := n+1) hd (measurable_cost (measurable_second hf)),
    ← lintegral_add_left (measurable_cost (measurable_first hf))]
  apply lintegral_congr
  intro p
  simp only [cost, first, second, Prod.swap_swap, mul_pow]
  exact weight_merge (F := fun t => F (p,t)^2)
    ((hf.comp measurable_prodMk_left).pow_const (2 : ℕ))

omit hd in
private lemma combine {a b c d e f g : ℝ≥0∞} (h : 2*a ≤ 2*c+e+g)
    (k : 2*b ≤ 2*d+f+g) : 2*(a+b) ≤ 2*(c+d)+(e+f)+2*g := by
  rw [mul_add]
  exact (add_le_add h k).trans_eq (by ring)

theorem two_charts (μ ν : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (l r : Label (sphere (0 : E) 1)) (hf : Measurable F) :
    2 * (∫⁻ p, observe (common μ ν) F p ∂law E) ≤
      2 * (∫⁻ p, observe (paid μ ν l r) F p ∂law E) +
        (∫⁻ p, ∫⁻ t, weight t * F (p,t)^2 ∂volume ∂law E) +
          2 * (correction n * averageEnergy μ ν l r) := by
  have h := combine (frame_tests hd μ ν l r (measurable_first hf))
    (frame_tests hd μ ν l r (measurable_second hf))
  rwa [observe_both hd hf (ρ := common μ ν) (fun {_} => measurable_observe μ ν)
      (fun p => (transport_swap (μ := μ) (ν := ν) l r p).1),
    observe_both hd hf (ρ := paid μ ν l r) (fun {_} => measurable_payment μ ν l r)
      (fun p => (transport_swap l r p).2), cost_both hd hf] at h

end TruthMines.PhaseOverlap.Frame
