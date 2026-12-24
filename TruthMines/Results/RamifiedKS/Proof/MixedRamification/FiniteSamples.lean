module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaSections

/-!
# Finitely many samples determine a theta section
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

open Metric

variable [FiniteDimensional ℂ V]

def Stable (n : ℕ) (a : V) (r : ℝ) : Prop :=
  ∀ z ∈ ball a r, ‖gauge H n z‖ ≤ 2*‖gauge H n a‖ ∧
    ‖gauge H n a‖ ≤ 2*‖gauge H n z‖

theorem stable_radius (n : ℕ) (a : V) : ∃ r : ℝ, 0 < r ∧ Stable H n a r := by
  have hc : Continuous (gauge H n) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_size H)))
  have he : 0 < ‖gauge H n a‖ := norm_pos_iff.mpr (gauge_ne H n a)
  have h : ∀ᶠ z in 𝓝 a, ‖gauge H n z‖ ≤ 2*‖gauge H n a‖ ∧
      ‖gauge H n a‖ ≤ 2*‖gauge H n z‖ := by
    filter_upwards [hc.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖gauge H n a‖ < 2*‖gauge H n a‖ by linarith)),
      hc.norm.continuousAt.eventually
        (lt_mem_nhds (show ‖gauge H n a‖/2 < ‖gauge H n a‖ by linarith))] with z hz hz'
    exact ⟨hz.le,by linarith⟩
  exact Metric.eventually_nhds_iff.mp h

variable {H} {n : ℕ} {f : V → ℂ}

omit [FiniteDimensional ℂ V] in
theorem no_near_max {a x : V} {r : ℝ} (hr : 0 < r) (ha : Stable H n a r)
    (hf : f ∈ sections H n) (hz : f a = 0) (hm : ∀ z, ‖f z‖ ≤ ‖f x‖)
    (hx : x ∈ ball a (r/5)) : f x = 0 := by
  let g := fun z => gauge H n z * f z
  have h₀ : g a = 0 := by simp [g,hz]
  have hg : DifferentiableOn ℂ g (ball a r) :=
    fun z _ => (hf.1 z).differentiableAt.differentiableWithinAt
  let b := 2 * ‖gauge H n a‖ * ‖f x‖
  have hb : 0 ≤ b := by unfold b;positivity
  have hmap : Set.MapsTo g (ball a r) (closedBall (g a) b) := by
    intro y hy
    rw [mem_closedBall,h₀,dist_zero_right]
    unfold g b
    rw [norm_mul]
    exact mul_le_mul (ha y hy).1 (hm y) (norm_nonneg _) (by positivity)
  have he := ball_subset_ball (show r/5 ≤ r by linarith) hx
  have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hmap he
  rw [h₀,dist_zero_right] at e
  have u := e.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le (div_nonneg hb hr.le))
  rw [show b / r * (r / 5) = b/5 by field_simp] at u
  unfold g b at u
  rw [norm_mul] at u
  by_contra hn
  nlinarith [mul_le_mul_of_nonneg_right (ha x he).2 (norm_nonneg (f x)),
    mul_pos (norm_pos_iff.mpr (gauge_ne H n x)) (norm_pos_iff.mpr hn)]

variable (H)

theorem samples (hL : Covered L) (n : ℕ) :
    ∃ T : Finset V, ∀ f ∈ sections H n, (∀ a ∈ T, f a = 0) → f = 0 := by
  classical
  obtain ⟨s,hs,h⟩ := hL
  choose r hr ha using stable_radius H n
  obtain ⟨T,hT⟩ := hs.elim_finite_subcover (fun x => ball x (r x/5))
    (fun _ => isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_ball_self (by
      linarith [hr x])⟩)
  refine ⟨T,fun f hf hv => ?_⟩
  obtain ⟨x,hx⟩ := section_max ⟨s,hs,h⟩ hf
  obtain ⟨y,hy,hw⟩ := h x
  have e : ‖f x‖ = ‖f y‖ := by
    have e := hf.2 y ⟨x-y,hw⟩
    change f (y+(x-y)) = _ at e
    rw [add_sub_cancel] at e
    rw [e,norm_mul,factor_norm,one_mul]
  simp_rw [e] at hx
  obtain ⟨a,ha'⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha'
  have hn := no_near_max (hr a) (ha a) hf (hv a i) hx hi
  funext z
  exact norm_le_zero_iff.mp (by simpa [hn] using hx z)

theorem finite_sections (hL : Covered L) (n : ℕ) : FiniteDimensional ℂ (sections H n) := by
  obtain ⟨T,hT⟩ := samples H hL n
  let f : sections H n →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun x i => x.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact hT _ ((sections H n).sub_mem x.property y.property)
    (fun a ha => sub_eq_zero.mpr (congrFun he ⟨a,ha⟩))

end Theta

end

end TruthMines.MixedRamification
