import TruthMines.BoussinesqPlaneBlowup.EntryOperator

/-!
# Smooth solutions of the linear two-point problem

If the two-point operator is invertible for one choice of coefficients, then the problem is solvable
in smooth vectors for all nearby smooth coefficients, with an estimate in analytic norms.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ} (hτ : 0 < τ) (d : Fin 2 → Shifts)

/-- A translation as an equivalence. -/
noncomputable def shiftEquiv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]
    (v : Shifts) : B ≃L[ℝ] B :=
  ContinuousLinearEquiv.equivOfInverse (shift v : B →ₗᵢ[ℝ] B).toContinuousLinearMap
    (shift (-v) : B →ₗᵢ[ℝ] B).toContinuousLinearMap
    (fun x => by
      change shift (-v) (shift v x) = x
      rw [← shift_add, neg_add_cancel, shift_zero])
    (fun x => by
      change shift v (shift (-v) x) = x
      rw [← shift_add, add_neg_cancel, shift_zero])

theorem orbitNorm_sum_le {W E ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : ℝ≥0) (s : Finset ι) {u : ι → W → E}
    (hu : ∀ i ∈ s, ContDiff ℝ ∞ (u i)) :
    orbitNorm ρ (fun v => ∑ i ∈ s, u i v) ≤ ∑ i ∈ s, orbitNorm ρ (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [orbitNorm_const]; simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 : ∀ i ∈ s, ContDiff ℝ ∞ (u i) := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    exact (orbitNorm_add_le ρ (hu a (Finset.mem_insert_self a s)) (ContDiff.sum h1)).trans
      (add_le_add le_rfl (ih h1))

theorem exists_smooth_solution_L2 (h1 : τ ≤ 1) {m m₀ : Coef τ} (hm : ∀ k i j, IsSmooth (m k i j))
    (e : TH τ ≃L[ℝ] TH τ) (he : (e : TH τ →L[ℝ] TH τ) = opOf hτ d m₀) {K ρ η : ℝ≥0}
    (hK : ‖(e.symm : TH τ →L[ℝ] TH τ)‖₊ ≤ K)
    (hη : ∀ k i j, orbitNorm ρ (fun v => shift v (m k i j) - m₀ k i j) ≤ η)
    (hsmall : 96 * K * η ≤ 1) {g : TH τ} (hg : IsSmooth g) :
    ∃ h : TH τ, IsSmooth h ∧ opOf hτ d m h = g ∧ anorm ρ h ≤ 2 * K * anorm ρ g := by
  set T : Shifts → TH τ →L[ℝ] TH τ := fun v => opOf hτ d (fun k i j => shift v (m k i j)) with hT
  have hsm : ∀ k i j, ContDiff ℝ ∞ (fun v => shift v (m k i j)) := hm
  have hTsm : ContDiff ℝ ∞ T :=
    contDiff_const.add (ContDiff.sum fun k _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (entry hτ d k i j).contDiff.comp (hsm k i j))
  have hdiff : (fun v => T v - (e : TH τ →L[ℝ] TH τ)) = fun v =>
      ∑ k, ∑ i, ∑ j, entry hτ d k i j (shift v (m k i j) - m₀ k i j) := by
    funext v
    rw [he, hT]
    simp only [opOf, map_sub, Finset.sum_sub_distrib]
    abel
  have hent : ∀ k i j, orbitNorm ρ (fun v => entry hτ d k i j (shift v (m k i j) - m₀ k i j)) ≤
      4 * η := fun k i j => by
    refine (orbitNorm_clm_comp_le ρ (entry hτ d k i j) ((hsm k i j).sub contDiff_const)).trans ?_
    gcongr
    · have := norm_entry_le hτ d h1 k i j
      rw [enorm_eq_nnnorm]
      exact_mod_cast (show ‖entry hτ d k i j‖₊ ≤ 4 from this)
    · exact hη k i j
  have hcd : ∀ k i j, ContDiff ℝ ∞
      (fun v => entry hτ d k i j (shift v (m k i j) - m₀ k i j)) := fun k i j =>
    (entry hτ d k i j).contDiff.comp ((hsm k i j).sub contDiff_const)
  have hbd : orbitNorm ρ (fun v => T v - (e : TH τ →L[ℝ] TH τ)) ≤ 48 * η := by
    rw [hdiff]
    refine (orbitNorm_sum_le ρ _ fun k _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      hcd k i j).trans ?_
    refine (Finset.sum_le_sum fun k _ => (orbitNorm_sum_le ρ _ fun i _ => ContDiff.sum fun j _ =>
      hcd k i j).trans (Finset.sum_le_sum fun i _ => (orbitNorm_sum_le ρ _ fun j _ =>
        hcd k i j).trans (Finset.sum_le_sum fun j _ => hent k i j))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine le_of_eq ?_
    push_cast; ring
  have hhalf : (K : ℝ≥0∞) * orbitNorm ρ (fun v => T v - (e : TH τ →L[ℝ] TH τ)) ≤ 1 / 2 := by
    refine (mul_le_mul' le_rfl hbd).trans ?_
    have h2 : K * (48 * η) ≤ 1 / 2 := by
      rw [le_div_iff₀ two_pos]
      calc K * (48 * η) * 2 = 96 * K * η := by ring
        _ ≤ 1 := hsmall
    have h3 : ((K * (48 * η) : ℝ≥0) : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h2
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · push_cast; ring
    · rw [ENNReal.coe_div two_ne_zero]; simp
  have hT0 : ∃ e₀ : TH τ ≃L[ℝ] TH τ, (e₀ : TH τ →L[ℝ] TH τ) = T 0 := by
    refine exists_equiv_of_near e hK ?_
    have h2 := enorm_le_orbitNorm ρ (fun v => T v - (e : TH τ →L[ℝ] TH τ))
    have h3 : ((K * ‖T 0 - (e : TH τ →L[ℝ] TH τ)‖₊ : ℝ≥0) : ℝ≥0∞) ≤ 1 / 2 := by
      push_cast
      exact (mul_le_mul' le_rfl h2).trans hhalf
    have h4 : ((K * ‖T 0 - (e : TH τ →L[ℝ] TH τ)‖₊ : ℝ≥0) : ℝ≥0∞) < 1 :=
      h3.trans_lt (by rw [one_div]; exact ENNReal.one_half_lt_one)
    exact_mod_cast h4
  have hconj : ∀ v (h : TH τ), T v (shift v h) = shift v (T 0 h) := fun v h => by
    have h2 : T 0 h = opOf hτ d m h := by
      rw [hT]; simp only [shift_zero]
    rw [h2]; exact opOf_shift hτ d m v h
  have hinv : ∀ v, ∃ e' : TH τ ≃L[ℝ] TH τ, (e' : TH τ →L[ℝ] TH τ) = T v := fun v => by
    obtain ⟨e₀, he₀⟩ := hT0
    refine ⟨((shiftEquiv v).symm.trans e₀).trans (shiftEquiv v), ?_⟩
    ext1 h
    have h2 : T v (shift v ((shiftEquiv v).symm h)) = shift v (T 0 ((shiftEquiv v).symm h)) :=
      hconj v _
    rw [← he₀] at h2
    have h3 : shift v ((shiftEquiv v).symm h) = h := (shiftEquiv (B := TH τ) v).apply_symm_apply h
    rw [h3] at h2
    exact h2.symm
  obtain ⟨u, hu, hTu, hn⟩ := exists_orbit_solution e hK hTsm hinv hhalf (g := orb g) hg
  have horb : orb (u 0) = u := by
    funext v
    obtain ⟨e', he'⟩ := hinv v
    refine e'.injective ?_
    have h2 : (e' : TH τ →L[ℝ] TH τ) (orb (u 0) v) = (e' : TH τ →L[ℝ] TH τ) (u v) := by
      rw [he', hTu v]
      change T v (shift v (u 0)) = shift v g
      rw [hconj, hTu 0, orb_zero]
    exact h2
  refine ⟨u 0, ?_, ?_, ?_⟩
  · rw [IsSmooth, horb]; exact hu
  · have h2 := hTu 0
    rw [orb_zero, hT] at h2
    simpa only [shift_zero] using h2
  · rw [anorm, horb]; exact hn

end TruthMines.BoussinesqPlaneBlowup
