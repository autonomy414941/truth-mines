module

public import TruthMines.PlaquetteInfrared.Gram

/-!
# Sections and perturbations of a positive kernel
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.PlaquetteInfrared

open MeasureTheory Filter Topology

variable {X : Type} [TopologicalSpace X] {K : X → X → ℝ}

namespace Gram

/-- Linear combinations of kernel sections may be subtracted with
sufficiently small coefficient, still in the positive cone. -/
def tests (h : Gram K) : Submodule ℝ C(X, ℝ) where
  carrier := {f | ∃ C : ℝ, 0 < C ∧ Gram (fun x y => C * K x y - f x * f y)}
  zero_mem' := ⟨1, zero_lt_one, h.congr fun x y => by simp⟩
  add_mem' := by
    rintro f g ⟨A, ha, hf⟩ ⟨B, hb, hg⟩
    refine ⟨2*(A+B), by positivity, ?_⟩
    exact (((hf.add hg).scale (by norm_num : (0:ℝ) ≤ 2)).add (rank fun x => f x - g x)).congr
      fun x y => by simp only [ContinuousMap.add_apply]; ring
  smul_mem' := by
    rintro c f ⟨A, ha, hf⟩
    refine ⟨1 + c^2*A, by positivity, ?_⟩
    exact (h.add (hf.scale (sq_nonneg c))).congr fun x y => by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      ring

theorem mem_tests (h : Gram K) (z : X) (hz : 0 < K z z)
    (hc : Continuous (fun x => K x z)) : ⟨_, hc⟩ ∈ h.tests := by
  refine ⟨K z z, hz, ((h.section_sub z hz).scale hz.le).congr ?_⟩
  intro x y
  simp only [ContinuousMap.coe_mk]
  field_simp

/-- Both the residual and the subtracted rank-one operator are positive. -/
theorem perturb {h : Gram K} {f : C(X, ℝ)} (hf : f ∈ h.tests) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ →
      Gram (fun x y => K x y - t * (f x * f y)) := by
  obtain ⟨C, hc, hC⟩ := hf
  refine ⟨C⁻¹, by positivity, fun t ht ht' => ?_⟩
  have h0 : 0 ≤ 1 - t*C := sub_nonneg.mpr (by
    apply (le_div_iff₀ hc).mp
    simpa only [one_div] using ht')
  exact ((h.scale h0).add (hC.scale ht)).congr fun x y => by ring

omit [TopologicalSpace X] in
theorem sub_prod {ι : Type} (s : Finset ι) (K L : ι → X → X → ℝ)
    (hk : ∀ i ∈ s, Gram (K i)) (hl : ∀ i ∈ s, Gram (L i))
    (hd : ∀ i ∈ s, Gram (fun x y => K i x y - L i x y)) :
    Gram (fun x y => (∏ i ∈ s, K i x y) - ∏ i ∈ s, L i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (X := X) 0 le_rfl)
  | @insert i s hi ih =>
    have h₁ := hk i (Finset.mem_insert_self ..)
    have h₂ := hd i (Finset.mem_insert_self ..)
    have hk' := fun j (hj : j ∈ s) => hk j (Finset.mem_insert_of_mem hj)
    have hl' := fun j (hj : j ∈ s) => hl j (Finset.mem_insert_of_mem hj)
    have hd' := fun j (hj : j ∈ s) => hd j (Finset.mem_insert_of_mem hj)
    refine ((h₁.mul (ih hk' hl' hd')).add (h₂.mul (prod s L hl'))).congr ?_
    intro x y
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    ring

end Gram

end TruthMines.PlaquetteInfrared
