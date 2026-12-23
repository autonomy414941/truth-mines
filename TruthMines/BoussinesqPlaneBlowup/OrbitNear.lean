import TruthMines.BoussinesqPlaneBlowup.ShiftLimit

/-!
# Distance of an orbit from a fixed vector

The analytic norm of the orbit of `x` minus a fixed vector `x₀`. It is subadditive, compatible with
bounded linear and bilinear maps, and small for `x₀ = x` when the radius is small.
-/

set_option autoImplicit false

open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {B B₁ B₂ B₃ : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Shift B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [Shift B₂]
  [NormedAddCommGroup B₃] [NormedSpace ℝ B₃] [Shift B₃]

/-- The distance of the orbit of `x` from `x₀`. -/
noncomputable def near (ρ : ℝ≥0) (x x₀ : B) : ℝ≥0∞ := orbitNorm ρ (fun v => shift v x - x₀)

theorem IsSmooth.contDiff_sub {x : B} (hx : IsSmooth x) (x₀ : B) :
    ContDiff ℝ ∞ (fun v => shift v x - x₀) := ContDiff.sub hx contDiff_const

theorem near_mono {ρ' ρ : ℝ≥0} (h : ρ' ≤ ρ) (x x₀ : B) : near ρ' x x₀ ≤ near ρ x x₀ :=
  orbitNorm_mono h _

theorem near_add_le (ρ : ℝ≥0) {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) (x₀ y₀ : B) :
    near ρ (x + y) (x₀ + y₀) ≤ near ρ x x₀ + near ρ y y₀ := by
  refine le_trans (le_of_eq ?_) (orbitNorm_add_le ρ (hx.contDiff_sub x₀) (hy.contDiff_sub y₀))
  refine congrArg (orbitNorm ρ) (funext fun v => ?_)
  rw [map_add]; abel

theorem near_add_right_le (ρ : ℝ≥0) {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) (x₀ : B) :
    near ρ (x + y) x₀ ≤ near ρ x x₀ + anorm ρ y := by
  refine le_trans (le_of_eq ?_) (orbitNorm_add_le ρ (hx.contDiff_sub x₀) hy)
  refine congrArg (orbitNorm ρ) (funext fun v => ?_)
  rw [map_add]; change _ = _ + shift v y; abel

theorem near_sum_le {ι : Type*} (ρ : ℝ≥0) (s : Finset ι) {x x₀ : ι → B}
    (hx : ∀ i ∈ s, IsSmooth (x i)) :
    near ρ (∑ i ∈ s, x i) (∑ i ∈ s, x₀ i) ≤ ∑ i ∈ s, near ρ (x i) (x₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, near, map_zero, sub_zero]
    rw [orbitNorm_const]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : ∀ i ∈ s, IsSmooth (x i) := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have h2 : IsSmooth (∑ i ∈ s, x i) := by
      have h3 : orb (∑ i ∈ s, x i) = fun v => ∑ i ∈ s, orb (x i) v :=
        funext fun v => map_sum (shift v) _ _
      rw [IsSmooth, h3]; exact ContDiff.sum h1
    exact (near_add_le ρ (hx a (Finset.mem_insert_self a s)) h2 _ _).trans
      (add_le_add le_rfl (ih h1))

theorem near_map_le (ρ : ℝ≥0) (L : B₁ →L[ℝ] B₂) (hL : ∀ v x, L (shift v x) = shift v (L x))
    {x : B₁} (hx : IsSmooth x) (x₀ : B₁) : near ρ (L x) (L x₀) ≤ ‖L‖ₑ * near ρ x x₀ := by
  refine le_trans (le_of_eq ?_) (orbitNorm_clm_comp_le ρ L (hx.contDiff_sub x₀))
  refine congrArg (orbitNorm ρ) (funext fun v => ?_)
  rw [← hL, map_sub]

theorem near_map₂_le (ρ : ℝ≥0) (L : B₁ →L[ℝ] B₂ →L[ℝ] B₃)
    (hL : ∀ v x y, L (shift v x) (shift v y) = shift v (L x y)) {x : B₁} {y : B₂}
    (hx : IsSmooth x) (hy : IsSmooth y) (x₀ : B₁) (y₀ : B₂) :
    near ρ (L x y) (L x₀ y₀) ≤
      ‖L‖ₑ * near ρ x x₀ * anorm ρ y + ‖L‖ₑ * ‖x₀‖ₑ * near ρ y y₀ := by
  have h1 : (fun v => shift v (L x y) - L x₀ y₀) = fun v =>
      L (shift v x - x₀) (orb y v) + L x₀ (shift v y - y₀) := funext fun v => by
    rw [← hL, map_sub, sub_apply, map_sub]
    change _ = L (shift v x) (shift v y) - L x₀ (shift v y) + _
    abel
  have c1 : ContDiff ℝ ∞ (fun v => L (shift v x - x₀) (orb y v)) :=
    (L.contDiff.comp (hx.contDiff_sub x₀)).clm_apply hy
  have c2 : ContDiff ℝ ∞ (fun v => L x₀ (shift v y - y₀)) :=
    (L x₀).contDiff.comp (hy.contDiff_sub y₀)
  rw [near, h1]
  refine (orbitNorm_add_le ρ c1 c2).trans (add_le_add
    (orbitNorm_bilin_le ρ L (hx.contDiff_sub x₀) hy)
    ((orbitNorm_clm_comp_le ρ (L x₀) (hy.contDiff_sub y₀)).trans ?_))
  refine mul_le_mul' ?_ le_rfl
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, enorm_eq_nnnorm]
  exact_mod_cast L.le_opNNNorm x₀

theorem anorm_le_near_add (ρ : ℝ≥0) {x : B} (hx : IsSmooth x) (x₀ : B) :
    anorm ρ x ≤ near ρ x x₀ + ‖x₀‖ₑ := by
  have h := orbitNorm_add_le ρ (hx.contDiff_sub x₀) (contDiff_const (c := x₀))
  rw [orbitNorm_const] at h
  refine le_trans (le_of_eq ?_) h
  refine congrArg (orbitNorm ρ) (funext fun v => ?_)
  change shift v x = _
  abel

theorem near_self_le {ρ' ρ : ℝ≥0} (hρ : 0 < ρ) (h : ρ' ≤ ρ) {x : B} (hx : IsSmooth x) :
    near ρ' x x ≤ (ρ' / ρ : ℝ≥0) * anorm ρ x := by
  have h1 := orbitNorm_sub_const_le hρ h hx
  rw [orb_zero] at h1
  exact h1

end TruthMines.BoussinesqPlaneBlowup
