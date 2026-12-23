import TruthMines.BoussinesqPlaneBlowup.SmoothSolver

/-!
# The linear two-point problem for fields

The solution of the linear problem with both time endpoints prescribed, in terms of fields: a
divergence-free displacement `w` that vanishes at both endpoints and a curl-free `q` with
`w'' + m₀ w'' + 2 m₁ w' + m₂ w + q = g`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ} (hτ : 0 < τ) (d : Fin 2 → Shifts)

/-- The time-dependent pair with given components. -/
noncomputable def pairL2 (g : Fin 2 → TF τ) : TH τ := ∑ i, inclT i (toL2 (g i))

theorem coordT_pairL2 (g : Fin 2 → TF τ) (i : Fin 2) : coordT i (pairL2 g) = toL2 (g i) := by
  simp only [pairL2, map_sum, coordT_inclT]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp

theorem isSmooth_toL2 {f : TF τ} (hf : IsSmooth f) : IsSmooth (toL2 f) := hf.map toL2 toL2_shift

theorem isSmooth_pairL2 {g : Fin 2 → TF τ} (hg : ∀ i, IsSmooth (g i)) : IsSmooth (pairL2 g) :=
  isSmooth_sum _ fun i _ => (isSmooth_toL2 (hg i)).map (inclT i) (inclT_shift i)

theorem anorm_map_le_one {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Shift B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [Shift B₂] (ρ : ℝ≥0) (L : B₁ →L[ℝ] B₂)
    (hL : ∀ v x, L (shift v x) = shift v (L x)) (h1 : ∀ x, ‖L x‖ ≤ ‖x‖) {x : B₁}
    (hx : IsSmooth x) : anorm ρ (L x) ≤ anorm ρ x := by
  refine (anorm_map_le ρ L hL hx).trans ?_
  refine (mul_le_mul' ?_ le_rfl).trans (one_mul _).le
  rw [enorm_eq_nnnorm]
  exact_mod_cast (show ‖L‖₊ ≤ 1 from
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => (h1 x).trans (one_mul _).ge)

theorem anorm_pairL2_le (ρ : ℝ≥0) {g : Fin 2 → TF τ} (hg : ∀ i, IsSmooth (g i)) :
    anorm ρ (pairL2 g) ≤ ∑ i, anorm ρ (g i) := by
  refine (anorm_sum_le ρ _ fun i _ =>
    (isSmooth_toL2 (hg i)).map (inclT i) (inclT_shift i)).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (anorm_map_le_one ρ (inclT i) (inclT_shift i) (norm_inclT_le i)
    (isSmooth_toL2 (hg i))).trans (anorm_map_le_one ρ toL2 toL2_shift norm_toL2_le (hg i))

theorem toL2_d0_greenJet (y : TF τ) :
    toL2 (d0 (greenJet hτ y)) = (show TL τ from green hτ (toL2 y)) :=
  mapTime_green hτ WaveField.l2 y.toC

theorem toL2_d1_greenJet (y : TF τ) :
    toL2 (d1 (greenJet hτ y)) = (show TL τ from greenDeriv hτ (toL2 y)) :=
  mapTime_greenDeriv hτ WaveField.l2 y.toC

theorem coordT_timeOp (k : Fin 3) (j : Fin 2) (y : TH τ) {W : TF τ}
    (hW : toL2 W = coordT j y) :
    coordT j (timeOp hτ k y) = toL2 (if k = 0 then d2 (greenJet hτ W) else
      if k = 1 then (2 : ℝ) • d1 (greenJet hτ W) else d0 (greenJet hτ W)) := by
  fin_cases k
  · exact hW.symm
  · change coordT j ((2 : ℝ) • (show TH τ from greenDeriv hτ y)) =
      toL2 ((2 : ℝ) • d1 (greenJet hτ W))
    rw [map_smul, map_smul, toL2_d1_greenJet, hW]
    exact congrArg (fun z : TL τ => (2 : ℝ) • z) (mapTime_greenDeriv hτ (coord j) y)
  · change coordT j (show TH τ from green hτ y) = toL2 (d0 (greenJet hτ W))
    rw [toL2_d0_greenJet, hW]
    exact mapTime_green hτ (coord j) y

theorem dir_atL {u : TL τ} (hu : IsSmooth u) (e : Shifts) (t : Time τ) :
    atL t (dir e u) = dir e (atL t u) := (dir_map (atL t) (atL_shift t) hu e).symm

theorem isSmooth_atH {h : TH τ} (hh : IsSmooth h) (t : Time τ) : IsSmooth (atH t h) :=
  hh.map (atH t) fun _ _ => rfl

/-- **The linear problem with both time endpoints prescribed.** -/
theorem exists_field_solution (h1 : τ ≤ 1) {m m₀ : Coef τ} (hm : ∀ k i j, IsSmooth (m k i j))
    (e : TH τ ≃L[ℝ] TH τ) (he : (e : TH τ →L[ℝ] TH τ) = opOf hτ d m₀) {K ρ ρ' σ η : ℝ≥0}
    (hK : ‖(e.symm : TH τ →L[ℝ] TH τ)‖₊ ≤ K)
    (hη : ∀ k i j, orbitNorm ρ (fun v => shift v (m k i j) - m₀ k i j) ≤ η)
    (hsmall : 96 * K * η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hρ : ρ' + 3 * σ ≤ ρ)
    {g : Fin 2 → TF τ} (hg : ∀ i, IsSmooth (g i)) :
    ∃ (w : Fin 2 → Jet τ) (q : Fin 2 → TF τ), (∀ i, IsSmooth (w i)) ∧ (∀ i, IsSmooth (q i)) ∧
      (∀ i, w i ∈ nullJets hτ) ∧
      (∀ i, d2 (w i) + ∑ j, (m 0 i j ⋆ d2 (w j) + (2 : ℝ) • (m 1 i j ⋆ d1 (w j)) +
        m 2 i j ⋆ d0 (w j)) + q i = g i) ∧
      dir (d 0) (w 0) + dir (d 1) (w 1) = 0 ∧ dir (d 0) (q 1) - dir (d 1) (q 0) = 0 ∧
      ∀ i, anorm ρ' (w i) ≤ (4 * K * sobConst * σ⁻¹ ^ 3 : ℝ≥0) * ∑ i, anorm ρ (g i) := by
  obtain ⟨h, hh, hTh, hn⟩ := exists_smooth_solution_L2 hτ d h1 hm e he hK hη hsmall
    (isSmooth_pairL2 hg)
  set y := projT d h with hy
  have hys : IsSmooth y := hh.map (projT d) (projT_shift d)
  have hyi : ∀ i, IsSmooth (coordT i y) := fun i => hys.map (coordT i) (coordT_shift i)
  have hqi : ∀ i, IsSmooth (coordT i (h - y)) := fun i =>
    (hh.sub hys).map (coordT i) (coordT_shift i)
  set W : Fin 2 → TF τ := fun i => sobT (coordT i y) with hW
  have hWs : ∀ i, IsSmooth (W i) := fun i => isSmooth_sobT (hyi i)
  have hWl : ∀ i, toL2 (W i) = coordT i y := fun i => toL2_sobT (hyi i)
  have hdiv : dir (d 0) (W 0) + dir (d 1) (W 1) = 0 := by
    refine toL2_injective (TL.ext fun t => ?_)
    rw [map_add, ← dir_map toL2 toL2_shift (hWs 0), ← dir_map toL2 toL2_shift (hWs 1), hWl, hWl,
      map_add, dir_atL (hyi 0), dir_atL (hyi 1), map_zero, map_zero]
    exact div_eq_zero (d 0) (d 1) (leray_mem (d 0) (d 1) (atH t h)) (isSmooth_atH hys t)
  refine ⟨fun i => greenJet hτ (W i), fun i => sobT (coordT i (h - y)),
    fun i => (hWs i).map (greenJet hτ) (greenJet_shift hτ), fun i => isSmooth_sobT (hqi i),
    fun i => greenJet_mem hτ (W i), fun i => ?_, ?_, ?_, fun i => ?_⟩
  · refine toL2_injective ?_
    have h2 := congrArg (coordT i) hTh
    rw [coordT_opOf, coordT_pairL2] at h2
    rw [← h2, map_add, map_add, toL2_sobT (hqi i), d2_greenJet, hWl]
    have h3 : ∀ k j, mulT (m k i j) (coordT j (timeOp hτ k (projT d h))) =
        toL2 (m k i j ⋆ (if k = 0 then d2 (greenJet hτ (W j)) else
          if k = 1 then (2 : ℝ) • d1 (greenJet hτ (W j)) else d0 (greenJet hτ (W j)))) :=
      fun k j => by rw [← hy, coordT_timeOp hτ k j y (hWl j), toL2_tmul]
    simp only [h3]
    rw [Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, map_sum]
    have n20 : ((2 : Fin 3) = 0) = False := by simp
    have n21 : ((2 : Fin 3) = 1) = False := by simp
    simp only [map_add, map_smul, map_sub, ite_true, one_ne_zero, ite_false, n20, n21]
    abel
  · rw [dir_map (greenJet hτ) (greenJet_shift hτ) (hWs 0),
      dir_map (greenJet hτ) (greenJet_shift hτ) (hWs 1), ← map_add, hdiv, map_zero]
  · refine toL2_injective (TL.ext fun t => ?_)
    rw [map_sub, ← dir_map toL2 toL2_shift (isSmooth_sobT (hqi 1)),
      ← dir_map toL2 toL2_shift (isSmooth_sobT (hqi 0)), toL2_sobT (hqi 1), toL2_sobT (hqi 0),
      map_sub, dir_atL (hqi 1), dir_atL (hqi 0), map_zero, map_zero]
    exact curl_eq_zero (d 0) (d 1) (sub_leray_mem (d 0) (d 1) (atH t h))
      (isSmooth_atH (hh.sub hys) t)
  · have e1 : anorm ρ' (greenJet hτ (W i)) ≤ 2 * anorm ρ' (W i) := by
      refine (anorm_map_le ρ' (greenJet hτ) (greenJet_shift hτ) (hWs i)).trans ?_
      gcongr
      rw [enorm_eq_nnnorm]
      exact_mod_cast (show ‖greenJet hτ‖₊ ≤ 2 from
        ContinuousLinearMap.opNorm_le_bound _ zero_le_two (norm_greenJet_le hτ h1))
    have e2 := anorm_sobT_le hσ hσ1 hρ (hyi i)
    have e3 : anorm ρ (coordT i y) ≤ anorm ρ h :=
      (anorm_map_le_one ρ (coordT i) (coordT_shift i) (norm_coordT_le i) hys).trans
        (anorm_map_le_one ρ (projT d) (projT_shift d) (norm_projT_le d) hh)
    have e4 := hn.trans (mul_le_mul' le_rfl (anorm_pairL2_le ρ hg))
    calc _ ≤ 2 * ((sobConst * σ⁻¹ ^ 3 : ℝ≥0) * (2 * K * ∑ i, anorm ρ (g i))) :=
          e1.trans (mul_le_mul' le_rfl (e2.trans (mul_le_mul' le_rfl (e3.trans e4))))
      _ = _ := by push_cast; ring

end TruthMines.BoussinesqPlaneBlowup
