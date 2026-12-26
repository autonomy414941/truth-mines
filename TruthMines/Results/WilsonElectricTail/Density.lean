module

public import TruthMines.Results.WilsonElectricTail.Relative

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {F : Frame X}

def fill (b : ℝ) (K : X → X → ℝ) (F : Frame X) (z : G) (p : (X × X) × Star) :=
  K p.1.1 p.1.2 * weight b F p.1.1 p.1.2 (replace p.2 z)

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem fill_cont (b : ℝ) (h : RP K) (j : Regular F) :
    Continuous (Function.uncurry (fill b K F)) := by
  let T := G × (X × X) × Star
  have h1 : Continuous (fun p : T => K p.2.1.1 p.2.1.2) := h.cont.comp continuous_snd.fst
  have h2 : Continuous (fun p : T => (p.2.1, replace p.2.2 p.1)) :=
    continuous_snd.fst.prodMk (replacement_cont.comp (continuous_snd.snd.prodMk continuous_fst))
  exact h1.mul ((j.weight_cont b).comp h2)

/-- Density of the relative link variable, without the partition function. -/
def density (b : ℝ) (h : RP K) (j : Regular F) : FunG :=
  ⟨fun z => ∫ p, fill b K F z p ∂(μ.prod μ).prod du,
    cAv (f := fill b K F) (fill_cont b h j)⟩

theorem density_one (b : ℝ) (h : RP K) (j : Regular F) :
    density μ b h j 1 = assemble μ K (ordinary b F) := by
  have he : Continuous (fill b K F 1) := (fill_cont b h j).comp (continuous_const.prodMk continuous_id)
  change (∫ p, fill b K F 1 p ∂(μ.prod μ).prod du) = _
  rw [integral_prod _ (cInt he)]
  apply int_eq
  intro p
  dsimp only [fill]
  rw [integral_const_mul]
  simp_rw [weight_one]
  congr 1
  have ht : Continuous (ordinary b F p.1 p.2) := by
    unfold ordinary outer sides fan; fun_prop
  have hv : Continuous (fun u : Star => ordinary b F p.1 p.2 (u.1,u.2.1.swap,u.2.2)) := by
    fun_prop
  rw [integral_prod _ (cInt (by exact hv)), integral_prod _ (cInt ht)]
  apply int_eq
  intro s
  rw [integral_prod_symm _ (cInt (by fun_prop)),
    integral_prod_symm (fun z : Ends × Ends => ordinary b F p.1 p.2 (s,z)) (cInt (by fun_prop))]
  apply int_eq
  intro t
  exact integral_prod_swap (fun x => ordinary b F p.1 p.2 (s,x,t))

theorem density_moment (b : ℝ) (h : RP K) (j : Regular F) (n : ℕ) :
    moment (density μ b h j) n = assemble μ K (inserted b n F) := by
  let T := (X × X) × Star
  let J := fun (x : G) (p : T) => fill b K F x p * χ n x
  have hc : Continuous (Function.uncurry J) :=
    (fill_cont b h j).mul ((cχ n).comp continuous_fst)
  change ((n : ℝ)+1) * (∫ x, (∫ p, fill b K F x p ∂(μ.prod μ).prod du) * χ n x ∂dg) = _
  simp_rw [← integral_mul_const]
  rw [cSwap hc]
  have hi : Continuous (fun p => ∫ x, J x p ∂dg) :=
    cAv (f := fun p x => J x p) (hc.comp continuous_swap)
  rw [integral_prod _ (cInt hi), ← integral_const_mul]
  apply int_eq
  intro p
  dsimp only [J,fill]
  simp_rw [mul_assoc, integral_const_mul]
  rw [mul_left_comm, weight_moment]

end TruthMines.Results.WilsonElectricTail
