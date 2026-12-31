/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularGreen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.DenselyOrdered

/-! # Exact kernel of the weighted angular operator

Green's identity, positivity on the genuine polar rectangle and the true
period/reflection constraints imply the expected constant kernel and
strictly shifted uniqueness.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ
variable {m : ℕ} {α : ℝ≥0}

private theorem angle_representative (x : ℝ) :
    ∃ y ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ → ℝ,
      Function.Periodic f (2*Real.pi) → Function.Even f → f x = f y := by
  let P := 2*Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  let l := ⌊x/P⌋
  let t := x-(l:ℝ)*P
  have ht0 : 0 ≤ t := Int.sub_floor_div_mul_nonneg _ hP
  have htP : t < P := Int.sub_floor_div_mul_lt _ hP
  by_cases h : t ≤ Real.pi
  · exact ⟨t,⟨ht0,h⟩,fun f hp _ => (hp.sub_int_mul_eq (x := x) l).symm⟩
  · refine ⟨P-t,⟨by linarith,by dsimp [P]; linarith⟩,?_⟩
    intro f hp he
    calc
      f x = f t := (hp.sub_int_mul_eq (x := x) l).symm
      _ = f (-t) := (he t).symm
      _ = f (P-t) := by simpa only [sub_eq_add_neg,add_comm P (-t)] using (hp (-t)).symm

/-- Every value of an actual even periodic function has a representative
on the closed polar rectangle. -/
theorem exists_polarRepresentative (z : Plane) :
    ∃ w ∈ polarRectangle, ∀ u : EvenPeriodic2 m α, u z = u w := by
  obtain ⟨x,hx,heX⟩ := angle_representative z.1
  obtain ⟨y,hy,heY⟩ := angle_representative z.2
  refine ⟨(x,y),⟨hx,hy⟩,?_⟩
  intro u
  exact (heX (fun t => u (t,z.2)) (fun t => u.period_x t z.2)
    (fun t => u.even_x t z.2)).trans
    (heY (fun t => u (x,t)) (fun t => u.period_y x t) (fun t => u.even_y x t))

private theorem polarInterior_closure : closure polarInterior = polarRectangle := by
  rw [polarInterior,closure_prod_eq,closure_Ioo Real.pi_pos.ne,polarRectangle]

private theorem constant_of_polarConstant (u : EvenPeriodic2 m α) (c : ℝ)
    (h : EqOn u (fun _ => c) polarInterior) : ∀ z : Plane, u z = c := by
  have h' := h.closure u.contDiff.continuous continuous_const
  rw [polarInterior_closure] at h'
  intro z
  obtain ⟨w,hw,he⟩ := exists_polarRepresentative (m := m) (α := α) z
  exact (he u).trans (h' hw)

private theorem energy_zero (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    {k ν : ℝ} (hk : 0 < k) (hν : 0 ≤ ν) (u : EvenPeriodic2 (m+2) α)
    (hu : weightedAngularOperator hα hα₁ i j k ν u = 0) :
    angularIntegral i j (fun z => partialX u z^2) = 0 ∧
      angularIntegral i j (fun z => partialY u z^2) = 0 ∧
      ν*angularIntegral i j (fun z => u z^2) = 0 := by
  have h := weightedAngularOperator_energy hα hα₁ i j k ν u
  rw [hu] at h
  simp only [show ∀ z : Plane, (0 : EvenPeriodic2 m α) z = 0 from fun _ => rfl,mul_zero,
    show angularIntegral i j (fun _ => 0)=0 by simp [angularIntegral]] at h
  have hX := angularIntegral_nonneg i j (f := fun z => partialX u z^2) (fun _ _ => sq_nonneg _)
  have hY := angularIntegral_nonneg i j (f := fun z => partialY u z^2) (fun _ _ => sq_nonneg _)
  have hU := mul_nonneg hν (angularIntegral_nonneg i j (f := fun z => u z^2) (fun _ _ => sq_nonneg _))
  have hk0 : 0 < k^2 := sq_pos_of_pos hk
  have hXX : 0 ≤ k^2*angularIntegral i j (fun z => partialX u z^2) := mul_nonneg hk0.le hX
  have hz : k^2*angularIntegral i j (fun z => partialX u z^2) = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hz).resolve_left hk0.ne',by linarith,by linarith⟩

/-- For positive shift the actual bounded angular operator is injective. -/
theorem weightedAngularOperator_ker_pos (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    {k ν : ℝ} (hk : 0 < k) (hν : 0 < ν) (u : EvenPeriodic2 (m+2) α)
    (hu : weightedAngularOperator hα hα₁ i j k ν u = 0) : u = 0 := by
  have he := (energy_zero hα hα₁ i j hk hν.le u hu).2.2
  have hv := angularIntegral_eq_zero_of_nonneg i j (u.contDiff.continuous.pow 2)
    (fun _ _ => sq_nonneg _) ((mul_eq_zero.mp he).resolve_left hν.ne')
  have hz : EqOn u (fun _ => 0) polarInterior := by
    intro z hz
    have hh : u z^2 = 0 := hv hz
    exact sq_eq_zero_iff.mp hh
  ext z
  exact constant_of_polarConstant u 0 hz z

/-- For zero shift its kernel consists only of genuine constants. -/
theorem weightedAngularOperator_ker_zero (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    {k : ℝ} (hk : 0 < k) (u : EvenPeriodic2 (m+2) α)
    (hu : weightedAngularOperator hα hα₁ i j k 0 u = 0) :
    ∃ c : ℝ, ∀ z : Plane, u z = c := by
  have he := energy_zero hα hα₁ i j hk le_rfl u hu
  have hcD := u.contDiff.continuous_fderiv (by simp)
  have hcx : Continuous (partialX u) := hcD.clm_apply continuous_const
  have hcy : Continuous (partialY u) := hcD.clm_apply continuous_const
  have hX := angularIntegral_eq_zero_of_nonneg i j (hcx.pow 2) (fun _ _ => sq_nonneg _) he.1
  have hY := angularIntegral_eq_zero_of_nonneg i j (hcy.pow 2) (fun _ _ => sq_nonneg _) he.2.1
  have hD (z : Plane) (hz : z ∈ polarInterior) : fderiv ℝ u z = 0 := by
    have hx : partialX u z = 0 := sq_eq_zero_iff.mp (hX hz)
    have hy : partialY u z = 0 := sq_eq_zero_iff.mp (hY hz)
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ u z w = 0
    have hw : w = w.1 • ((1:ℝ),(0:ℝ)) + w.2 • ((0:ℝ),(1:ℝ)) := by
      apply Prod.ext <;> simp
    rw [hw,map_add,map_smul,map_smul]
    change w.1 • partialX u z + w.2 • partialY u z = 0
    rw [hx,hy,smul_zero,smul_zero,add_zero]
  let p : Plane := (Real.pi/2,Real.pi/2)
  have hp : p ∈ polarInterior := by
    dsimp [p,polarInterior]
    exact ⟨⟨by positivity,by linarith [Real.pi_pos]⟩,
    ⟨by positivity,by linarith [Real.pi_pos]⟩⟩
  refine ⟨u p,constant_of_polarConstant u (u p) ?_⟩
  intro z hz
  have hconv : Convex ℝ polarInterior := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le
    (C := 0) (fun x _ => u.contDiff.differentiable (by simp) x)
    (fun x hx => by rw [hD x hx,norm_zero]) hp hz
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
