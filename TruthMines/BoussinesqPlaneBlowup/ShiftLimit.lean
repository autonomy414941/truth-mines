import TruthMines.BoussinesqPlaneBlowup.Shift

/-!
# Series of smooth vectors, products, and time-dependent vectors
-/

set_option autoImplicit false

open Finset
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

section Series

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] [CompleteSpace B]

omit [CompleteSpace B] in
/-- Derivatives of an orbit have the same size everywhere. -/
theorem norm_iteratedFDeriv_orb (x : B) (n : ℕ) (hx : IsSmooth x) (v : Shifts) :
    ‖iteratedFDeriv ℝ n (orb x) v‖ = ‖iteratedFDeriv ℝ n (orb x) 0‖ := by
  have h1 : iteratedFDeriv ℝ n (fun w => orb x (v + w)) 0 = iteratedFDeriv ℝ n (orb x) v := by
    rw [iteratedFDeriv_comp_add_left, add_zero]
  have h2 : (fun w => orb x (v + w)) = shift v ∘ orb x := funext fun w => orb_add x v w
  rw [← h1, h2]
  exact (shift v).norm_iteratedFDeriv_comp_left (n := ∞) (ContDiff.contDiffAt hx)
    (by exact_mod_cast le_top)

variable {x : ℕ → B} {ρ : ℝ≥0}

omit [CompleteSpace B] in
theorem summable_iteratedFDeriv (hρ : 0 < ρ) (h : ∑' n, anorm ρ (x n) ≠ ⊤) (k : ℕ) :
    Summable fun n => ‖iteratedFDeriv ℝ k (orb (x n)) 0‖ := by
  have hw : (orbitWeight ρ k : ℝ≥0∞) ≠ 0 := by
    have : 0 < orbitWeight ρ k := by unfold orbitWeight; positivity
    exact_mod_cast this.ne'
  have h1 : ∑' n, ‖iteratedFDeriv ℝ k (orb (x n)) 0‖ₑ ≠ ⊤ := by
    have h2 : (∑' n, ‖iteratedFDeriv ℝ k (orb (x n)) 0‖ₑ) * orbitWeight ρ k ≤
        ∑' n, anorm ρ (x n) := by
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum fun n => enorm_iteratedFDeriv_le ρ _ k
    intro h3
    rw [h3, ENNReal.top_mul hw] at h2
    exact h (top_le_iff.mp h2)
  have h4 : Summable fun n => ‖iteratedFDeriv ℝ k (orb (x n)) 0‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp h1
  exact NNReal.summable_coe.mpr h4

theorem summable_of_anorm (hρ : 0 < ρ) (h : ∑' n, anorm ρ (x n) ≠ ⊤) : Summable x := by
  refine Summable.of_norm ?_
  refine (summable_iteratedFDeriv hρ h 0).congr fun n => ?_
  rw [norm_iteratedFDeriv_zero, orb_zero]

omit [CompleteSpace B] in
theorem orb_tsum (hx : Summable x) : orb (∑' n, x n) = fun v => ∑' n, orb (x n) v :=
  funext fun v => (shift v).toContinuousLinearMap.map_tsum hx

theorem isSmooth_tsum (hρ : 0 < ρ) (h : ∑' n, anorm ρ (x n) ≠ ⊤) (hs : ∀ n, IsSmooth (x n)) :
    IsSmooth (∑' n, x n) := by
  rw [IsSmooth, orb_tsum (summable_of_anorm hρ h)]
  exact contDiff_tsum (N := ⊤) hs (fun k _ => summable_iteratedFDeriv hρ h k)
    (fun k n v _ => (norm_iteratedFDeriv_orb (x n) k (hs n) v).le)

theorem anorm_tsum_le (hρ : 0 < ρ) (h : ∑' n, anorm ρ (x n) ≠ ⊤) (hs : ∀ n, IsSmooth (x n)) :
    anorm ρ (∑' n, x n) ≤ ∑' n, anorm ρ (x n) := by
  have h1 : ∀ k, ‖iteratedFDeriv ℝ k (orb (∑' n, x n)) 0‖ₑ ≤
      ∑' n, ‖iteratedFDeriv ℝ k (orb (x n)) 0‖ₑ := by
    intro k
    have h2 := iteratedFDeriv_tsum_apply (N := ⊤) hs (fun k _ => summable_iteratedFDeriv hρ h k)
      (fun k n v _ => (norm_iteratedFDeriv_orb (x n) k (hs n) v).le) (k := k) le_top 0
    rw [orb_tsum (summable_of_anorm hρ h), h2]
    exact enorm_tsum_le_tsum_enorm (f := fun n => iteratedFDeriv ℝ k (orb (x n)) 0)
  calc _ ≤ ∑' k, (∑' n, ‖iteratedFDeriv ℝ k (orb (x n)) 0‖ₑ) * orbitWeight ρ k :=
        ENNReal.tsum_le_tsum fun k => by gcongr; exact h1 k
    _ = ∑' k, ∑' n, ‖iteratedFDeriv ℝ k (orb (x n)) 0‖ₑ * orbitWeight ρ k := by
        simp only [ENNReal.tsum_mul_right]
    _ = _ := ENNReal.tsum_comm

theorem dir_tsum (hρ : 0 < ρ) (h : ∑' n, anorm ρ (x n) ≠ ⊤) (hs : ∀ n, IsSmooth (x n))
    (e : Shifts) : dir e (∑' n, x n) = ∑' n, dir e (x n) := by
  have hsum := summable_of_anorm hρ h
  have hb : ∀ n v, ‖fderiv ℝ (orb (x n)) v‖ ≤ ‖iteratedFDeriv ℝ 1 (orb (x n)) 0‖ := fun n v => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_orb (x n) 1 (hs n)]
  have h1 := hasFDerivAt_tsum (summable_iteratedFDeriv hρ h 1)
    (fun n v => (hs n).hasFDerivAt v) hb (x₀ := 0) (by simpa only [orb_zero] using hsum) 0
  have hs1 : Summable fun n => fderiv ℝ (orb (x n)) 0 :=
    .of_norm_bounded (summable_iteratedFDeriv hρ h 1) fun n => hb n 0
  rw [dir_eq (by rw [orb_tsum hsum]; exact h1)]
  exact (ContinuousLinearMap.apply ℝ B e).map_tsum hs1

end Series

section Instances

variable {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Shift B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [Shift B₂]

/-- Translations act on pairs. -/
noncomputable instance : Shift (B₁ × B₂) where
  shift v :=
    { toLinearMap := (shift v : B₁ →ₗᵢ[ℝ] B₁).toLinearMap.prodMap
        (shift v : B₂ →ₗᵢ[ℝ] B₂).toLinearMap
      norm_map' := fun x => by
        change max ‖shift v x.1‖ ‖shift v x.2‖ = max ‖x.1‖ ‖x.2‖
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map] }
  shift_zero x := Prod.ext (shift_zero x.1) (shift_zero x.2)
  shift_add v w x := Prod.ext (shift_add v w x.1) (shift_add v w x.2)

theorem shift_prod (v : Shifts) (x : B₁ × B₂) : shift v x = (shift v x.1, shift v x.2) := rfl

variable {τ : ℝ}

/-- Translations act on time-dependent vectors. -/
noncomputable instance : Shift C(Time τ, B₁) where
  shift v :=
    { toLinearMap := (mapTime τ (shift v : B₁ →ₗᵢ[ℝ] B₁).toContinuousLinearMap).toLinearMap
      norm_map' := fun x => by
        have h : ∀ t, ‖(mapTime τ (shift v : B₁ →ₗᵢ[ℝ] B₁).toContinuousLinearMap x) t‖ = ‖x t‖ :=
          fun t => (shift v).norm_map (x t)
        refine le_antisymm ?_ ?_
        · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
            (h t).le.trans (x.norm_coe_le_norm t)
        · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
          rw [← h t]
          exact ContinuousMap.norm_coe_le_norm _ t }
  shift_zero x := by ext t; exact shift_zero (x t)
  shift_add v w x := by ext t; exact shift_add v w (x t)

theorem shift_apply (v : Shifts) (x : C(Time τ, B₁)) (t : Time τ) :
    shift v x t = shift v (x t) := rfl

end Instances

end TruthMines.BoussinesqPlaneBlowup
