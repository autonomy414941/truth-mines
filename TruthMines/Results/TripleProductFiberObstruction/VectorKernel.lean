/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.VectorTests

/-!
# The Fourier transform preserves the common level

Translation in the input controls support in the output. Translation
in the output is controlled by support in the input.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Filter Topology
open scoped Classical

variable (D : InducingData) {b : Kˣ} {f : V → ℂ}

public lemma phase_cts : Continuous D.ψ := by
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [Metric.mem_ball,dist_eq_norm] at hy
  exact (by rw [← one_mul (D.ψ x),← D.level.1 _ hy,← AddChar.map_add_eq_mul,sub_add_cancel])

public lemma pairing_cts : Continuous (fun p : V × V => pairing p.1 p.2) := by
  unfold pairing
  fun_prop

private lemma transform_support
    (h : ∀ x, ∀ u ∈ lattice b, f (x+u) = f x)
    (y : V) (hy : integralTransform D f y ≠ 0) : y ∈ lattice b⁻¹ := by
  by_contra hn
  obtain ⟨v,hv,hd⟩ := pairing_detect D hn
  let g (x : V) := D.ψ (pairing x y) * f x
  have he (x : V) : g (x+v) = D.ψ (pairing v y) * g x := by
    dsimp only [g]
    rw [pairing_add,AddChar.map_add_eq_mul,h x _ hv,mul_comm (D.ψ _),mul_assoc]
  have hi := integral_add_right_eq_self (μ := vectorMass) g v
  simp only [he,integral_const_mul] at hi
  exact hd (mul_right_cancel₀ hy (hi.trans (one_mul _).symm))

public lemma Adapted.transform (h : Adapted b f) : Adapted b (integralTransform D f) := by
  refine ⟨transform_support D h.invariant,?_⟩
  intro y v hv
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f x = 0
  · rw [hx,mul_zero,mul_zero]
  · have ht := pairing_tiny D (h.support x hx) (by rw [inv_inv]; exact hv :
      v ∈ lattice (b⁻¹)⁻¹)
    rw [pairing_right,AddChar.map_add_eq_mul,ht,mul_one]

public lemma lattice_test {a : Kˣ} (ha : lattice a ⊆ lattice b⁻¹)
    (hb : lattice b ⊆ lattice a) : Adapted b ((lattice a).indicator fun _ => (1 : ℂ)) := by
  constructor
  · intro x hx
    exact ha (by by_contra h; exact hx (Set.indicator_of_notMem h _))
  · intro x u hu
    simp only [Set.indicator, lattice_add (hb hu)]

public lemma lattice_transform (b : Kˣ) (y : V) :
    integralTransform D ((lattice b).indicator fun _ => 1) y =
      (lattice b⁻¹).indicator (fun _ => (vectorMass.real (lattice b) : ℂ)) y := by
  by_cases hy : y ∈ lattice b⁻¹
  · rw [Set.indicator_of_mem hy,integralTransform]
    have he (x : V) : D.ψ (pairing x y) * (lattice b).indicator (fun _ => (1 : ℂ)) x =
        (lattice b).indicator (fun _ => (1 : ℂ)) x := by
      by_cases hx : x ∈ lattice b
      · rw [pairing_tiny D hx hy,one_mul]
      · rw [Set.indicator_of_notMem hx,mul_zero]
    simp_rw [he]
    rw [integral_indicator (lattice_open b).measurableSet,setIntegral_const,Complex.real_smul,mul_one]
  · rw [Set.indicator_of_notMem hy]
    by_contra hn
    exact hy (transform_support D (b := b) (fun x u hu => by
      simp only [Set.indicator,lattice_add hu]) y hn)

end TruthMines.Results.TripleProductFiberObstruction.Chart
