module

public import TruthMines.Results.WilsonElectricTail.Vanish

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

abbrev FunG := C(G, ℝ)

/-- Dual definition of a weighted polynomial decomposition. A component of degree
k costs its supremum norm times r^k. The dual form avoids making any choices of
decompositions when taking integrals. -/
structure Cost (r M : ℝ) (f : FunG) : Prop where
  radius : 0 ≤ r
  nonneg : 0 ≤ M
  test : ∀ (L : FunG →L[ℝ] ℝ) (c : ℝ), 0 ≤ c →
    (∀ k (g : FunG), Band k g → |L g| ≤ c * r^k * ‖g‖) → |L f| ≤ c * M

namespace Cost

variable {r s M N : ℝ} {f g : FunG}

theorem pair (h : Cost r M f) (j : Cost s N g) (L : FunG →L[ℝ] FunG →L[ℝ] ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ k l (u v : FunG), Band k u → Band l v →
      |L u v| ≤ c * (r^k * s^l) * (‖u‖ * ‖v‖)) :
    |L f g| ≤ c * (M*N) := by
  have hr := h.radius
  have hN := j.nonneg
  rw [mul_comm M N, ← mul_assoc]
  apply h.test (L.flip g) _ (mul_nonneg hc hN)
  intro k u hu
  rw [show c * N * r^k * ‖u‖ = (c * r^k * ‖u‖) * N by ring]
  apply j.test (L u) _ (by positivity)
  intro l v hv
  exact (ht k l u v hu hv).trans_eq (by ring)

theorem mul (h : Cost r M f) (j : Cost r N g) : Cost r (M*N) (f*g) := by
  refine ⟨h.radius, mul_nonneg h.nonneg j.nonneg, fun L c hc ht => ?_⟩
  let T := (ContinuousLinearMap.compL ℝ FunG FunG ℝ L).comp (ContinuousLinearMap.mul ℝ FunG)
  apply h.pair j T hc
  intro k l u v hu hv
  have he := ht (k+l) (u*v) (hu.mul hv)
  rw [pow_add] at he
  have hr := h.radius
  exact he.trans (mul_le_mul_of_nonneg_left (norm_mul_le u v) (by positivity))

theorem one (hr : 0 ≤ r) : Cost r 1 1 := by
  refine ⟨hr, zero_le_one, fun L c _ ht => ?_⟩
  simpa using ht 0 1 (Band.const 1)

theorem prod {ι : Type*} (hr : 0 ≤ r) (I : Finset ι) (f : ι → FunG) (a : ι → ℝ)
    (h : ∀ i ∈ I, Cost r (a i) (f i)) : Cost r (∏ i ∈ I, a i) (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using one hr
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem right (h : Cost r M f) (b : G) :
    Cost r M ⟨fun x => f (x*b⁻¹), by fun_prop⟩ := by
  let t : C(G,G) := ⟨fun x => x*b⁻¹, by fun_prop⟩
  refine ⟨h.radius, h.nonneg, fun L c hc ht => ?_⟩
  apply h.test (L.comp (ContinuousMap.compCLM ℝ ℝ t)) c hc
  intro k u hu
  have hr := h.radius
  apply (ht k (u.comp t) (hu.right b)).trans
  exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ (norm_nonneg u)).mpr
    fun x => u.norm_coe_le_norm (t x)) (by positivity)

end Cost

end TruthMines.Results.WilsonElectricTail
