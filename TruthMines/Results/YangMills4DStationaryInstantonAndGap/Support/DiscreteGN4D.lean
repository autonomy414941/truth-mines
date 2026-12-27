/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.DiscreteGN

/-! Four-dimensional lattice Gagliardo–Nirenberg by pairing coordinate planes. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Results.YangMills4DStationaryGap
namespace DiscreteGN

open scoped BigOperators

abbrev L4 := L2 × L2

def outerStep1 : L4 ≃ L4 := Equiv.prodCongr step1Equiv (Equiv.refl L2)
def outerStep2 : L4 ≃ L4 := Equiv.prodCongr step2Equiv (Equiv.refl L2)
def innerStep1 : L4 ≃ L4 := Equiv.prodCongr (Equiv.refl L2) step1Equiv
def innerStep2 : L4 ≃ L4 := Equiv.prodCongr (Equiv.refl L2) step2Equiv
def eqDiff {α : Type*} (e : α ≃ α) (u : α → ℝ) (x : α) : ℝ := u (e x)-u x

theorem summable_eqDiff {α : Type*} (e : α ≃ α) {u : α → ℝ}
    (hu : Summable fun x => u x^2) : Summable fun x => eqDiff e u x^2 :=
  summable_sq_sub (summable_sq_equiv e hu) hu

noncomputable def outerEnergy (u : L4 → ℝ) : ℝ :=
  sqSum (eqDiff outerStep1 u)+sqSum (eqDiff outerStep2 u)
noncomputable def innerEnergy (u : L4 → ℝ) : ℝ :=
  sqSum (eqDiff innerStep1 u)+sqSum (eqDiff innerStep2 u)

theorem outerEnergy_nonneg (u : L4 → ℝ) : 0 ≤ outerEnergy u :=
  add_nonneg (sqSum_nonneg _) (sqSum_nonneg _)
theorem innerEnergy_nonneg (u : L4 → ℝ) : 0 ≤ innerEnergy u :=
  add_nonneg (sqSum_nonneg _) (sqSum_nonneg _)

noncomputable def fiberNorm (u : L4 → ℝ) (y : L2) : ℝ :=
  Real.sqrt (sqSum (fun x => u (y,x)))
noncomputable def fiberEnergy (u : L4 → ℝ) (y : L2) : ℝ :=
  sqSum (pairDiff1 (fun x => u (y,x))) + sqSum (pairDiff2 (fun x => u (y,x)))

theorem fiberNorm_nonneg (u : L4 → ℝ) (y : L2) : 0 ≤ fiberNorm u y := Real.sqrt_nonneg _
theorem fiberEnergy_nonneg (u : L4 → ℝ) (y : L2) : 0 ≤ fiberEnergy u y :=
  add_nonneg (sqSum_nonneg _) (sqSum_nonneg _)
theorem fiberNorm_sq (u : L4 → ℝ) (y : L2) :
    fiberNorm u y^2 = sqSum (fun x => u (y,x)) := Real.sq_sqrt (sqSum_nonneg _)

theorem fiberNorm_summable_sq {u : L4 → ℝ} (hu : Summable fun x => u x^2) :
    Summable (fun y => fiberNorm u y^2) ∧ sqSum (fiberNorm u) = sqSum u := by
  obtain ⟨_,hs,he⟩ := sqSum_fibers hu
  simp_rw [← fiberNorm_sq u] at hs he
  exact ⟨hs,he⟩

theorem fiberEnergy_sum {u : L4 → ℝ} (hu : Summable fun x => u x^2) :
    Summable (fiberEnergy u) ∧ (∑' y, fiberEnergy u y) = innerEnergy u := by
  obtain ⟨_,hs1,he1⟩ := sqSum_fibers (summable_eqDiff innerStep1 hu)
  obtain ⟨_,hs2,he2⟩ := sqSum_fibers (summable_eqDiff innerStep2 hu)
  change Summable (fun y => sqSum (pairDiff1 (fun x => u (y,x)))) at hs1
  change Summable (fun y => sqSum (pairDiff2 (fun x => u (y,x)))) at hs2
  change (∑' y, sqSum (pairDiff1 (fun x => u (y,x)))) = sqSum (eqDiff innerStep1 u) at he1
  change (∑' y, sqSum (pairDiff2 (fun x => u (y,x)))) = sqSum (eqDiff innerStep2 u) at he2
  refine ⟨hs1.add hs2,?_⟩
  unfold fiberEnergy innerEnergy
  rw [Summable.tsum_add hs1 hs2,he1,he2]

theorem fiberNorm_energy_le {u : L4 → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hu : Summable fun x => u x^2) :
    sqSum (pairDiff1 (fiberNorm u))+sqSum (pairDiff2 (fiberNorm u)) ≤ outerEnergy u := by
  have hf := (fiberNorm_summable_sq hu).1
  have hr := (sqSum_fibers hu).1
  have hb1 (y : L2) : (pairDiff1 (fiberNorm u) y)^2 ≤
      sqSum (fun x => eqDiff outerStep1 u (y,x)) :=
    sqNorm_reverse (fun x => hu0 (step1 y,x)) (fun x => hu0 (y,x)) (hr (step1 y)) (hr y)
  have hb2 (y : L2) : (pairDiff2 (fiberNorm u) y)^2 ≤
      sqSum (fun x => eqDiff outerStep2 u (y,x)) :=
    sqNorm_reverse (fun x => hu0 (step2 y,x)) (fun x => hu0 (y,x)) (hr (step2 y)) (hr y)
  obtain ⟨_,hs1,he1⟩ := sqSum_fibers (summable_eqDiff outerStep1 hu)
  obtain ⟨_,hs2,he2⟩ := sqSum_fibers (summable_eqDiff outerStep2 hu)
  have h1 := (summable_pairDiff1 hf).tsum_le_tsum hb1 hs1
  have h2 := (summable_pairDiff2 hf).tsum_le_tsum hb2 hs2
  rw [he1] at h1
  rw [he2] at h2
  exact add_le_add h1 h2

theorem fiber_cube_le {u : L4 → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hu : Summable fun x => u x^2) (y : L2) :
    Summable (fun x : L2 => u (y,x)^3) ∧
      (∑' x : L2, u (y,x)^3) ≤ fiberNorm u y^2 * Real.sqrt (fiberEnergy u y/2) := by
  let v (x : L2) := u (y,x)
  have hv := (sqSum_fibers hu).1 y
  obtain ⟨h4,h4le⟩ := ladyzhenskaya2 hv
  have hv' : Summable fun x => (v x^2)^2 := by
    simpa [v, ← pow_mul] using h4
  obtain ⟨hs,hcs⟩ := cauchy_nonneg (f := v) (g := fun x => v x^2)
    (fun x => hu0 (y,x)) (fun _ => sq_nonneg _) hv hv'
  have hcube : (fun x => v x*v x^2) = fun x : L2 => u (y,x)^3 := by funext x; dsimp[v]; ring
  rw [hcube] at hs hcs
  have h4sum : sqSum (fun x => v x^2) = ∑' x, v x^4 := by
    unfold sqSum; simp [← pow_mul]
  rw [h4sum] at hcs
  refine ⟨hs,hcs.trans ?_⟩
  have hbound : (∑' x, v x^4) ≤ sqSum v*(fiberEnergy u y/2) := by
    simpa [fiberEnergy,v,mul_div_assoc] using h4le
  calc
    _ ≤ Real.sqrt (sqSum v)*Real.sqrt (sqSum v*(fiberEnergy u y/2)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (sqSum_nonneg v), ← mul_assoc]
      simp only [fiberNorm,v,fiberEnergy,pow_two]

/-- The product-plane inequality sum u³ ≤ (1/4)||u||₂ sum |Δu|²
on the full lattice, without a finite support hypothesis. -/
theorem gagliardoNirenberg4 {u : L4 → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hu : Summable fun x => u x^2) :
    Summable (fun x => u x^3) ∧
      (∑' x, u x^3) ≤ Real.sqrt (sqSum u)*(outerEnergy u+innerEnergy u)/4 := by
  let q := fiberNorm u
  let e := fiberEnergy u
  obtain ⟨hq,hqsq⟩ := fiberNorm_summable_sq hu
  obtain ⟨he,hesum⟩ := fiberEnergy_sum hu
  obtain ⟨hq4,hq4le⟩ := ladyzhenskaya2 hq
  have hf : Summable (fun y => (q y^2)^2) := by simpa [← pow_mul] using hq4
  have hg : Summable (fun y => (Real.sqrt (e y/2))^2) :=
    (he.div_const 2).congr fun y => (Real.sq_sqrt (div_nonneg (fiberEnergy_nonneg u y) (by norm_num))).symm
  obtain ⟨hs,hcs⟩ := cauchy_nonneg (f := fun y => q y^2) (g := fun y => Real.sqrt (e y/2))
    (fun _ => sq_nonneg _) (fun _ => Real.sqrt_nonneg _) hf hg
  have hslices := fiber_cube_le hu0 hu
  have hsumSlices : Summable (fun y => ∑' x : L2, u (y,x)^3) :=
    Summable.of_nonneg_of_le (fun y => tsum_nonneg fun x => pow_nonneg (hu0 (y,x)) 3)
      (fun y => (hslices y).2) hs
  have hsum : Summable (fun x => u x^3) :=
    (summable_prod_of_nonneg (fun x => pow_nonneg (hu0 x) 3)).mpr
      ⟨fun y => (hslices y).1,hsumSlices⟩
  refine ⟨hsum,?_⟩
  rw [hsum.tsum_prod' (fun y => (hslices y).1)]
  have h1 := hsumSlices.tsum_le_tsum (fun y => (hslices y).2) hs
  have hq4b : sqSum (fun y => q y^2) ≤ sqSum u*(outerEnergy u/2) := by
    have h0 : sqSum (fun y => q y^2) = ∑' y, q y^4 := by unfold sqSum; simp [← pow_mul]
    rw [h0]
    refine hq4le.trans ?_
    rw [hqsq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (fiberNorm_energy_le hu0 hu) (by norm_num))
      (sqSum_nonneg u)
  have heq : sqSum (fun y => Real.sqrt (e y/2)) = innerEnergy u/2 := by
    unfold sqSum
    have hh (y : L2) : (Real.sqrt (e y/2))^2 = e y/2 :=
      Real.sq_sqrt (div_nonneg (fiberEnergy_nonneg u y) (by norm_num))
    simp_rw [hh]
    rw [tsum_div_const,hesum]
  have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq4b)
    (Real.sqrt_nonneg (sqSum (fun y => Real.sqrt (e y/2))))
  rw [heq] at h2 hcs
  have h3 : Real.sqrt (sqSum u*(outerEnergy u/2))*Real.sqrt (innerEnergy u/2) ≤
      Real.sqrt (sqSum u)*(outerEnergy u+innerEnergy u)/4 := by
    rw [Real.sqrt_mul (sqSum_nonneg u),mul_assoc,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    nlinarith [Real.sq_sqrt (div_nonneg (outerEnergy_nonneg u) (by norm_num : (0:ℝ) ≤ 2)),
      Real.sq_sqrt (div_nonneg (innerEnergy_nonneg u) (by norm_num : (0:ℝ) ≤ 2)),
      sq_nonneg (Real.sqrt (outerEnergy u/2)-Real.sqrt (innerEnergy u/2))]
  exact ((h1.trans hcs).trans h2).trans h3

end DiscreteGN
end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support
