import TruthMines.SelfSimilarVacuumTwist.IncomingConeVanishing
import TruthMines.SelfSimilarVacuumTwist.W1Interpolation

/-!
# Quantitative 3+1D Double-Null `W₁` Transport, Biweighted Hardy, and Axial Curl Wave Energies

This module establishes the global `L²(W₁)` functional inequalities and degenerate wave/transport
energy estimates needed for the 3+1D double-null persistence cascade in the negative resolution of
**Question 1** of Yakov Shlapentokh-Rothman (*Twisted Self-Similarity and the Einstein Vacuum
Equations*, *Commun. Math. Phys.* **401**(2) (2023), 2269–2325, §1.3, pp. 9–10;
`arXiv:2205.11715v2`):

1. **`BoundedCkWithinRec` Operator Closure, 1D Taylor Bounds, and `(1 + x₀)²` Cancellation**:
   Proves quantitative `C^k(W₁)` bounds for `dtWithin`, `dt2Within`, `so3DerivWithin`,
   `sphereLapWithin`, and `sphereProjDerivWithin`, together with 1st- and 2nd-order
   `IncomingNullCone` Taylor bounds and continuous `(1 + x₀)²` boundary cancellation on
   `UnitRadiusDoubleConeSlice`.
2. **Polar Transport Energy and Biweighted Hardy Inequalities on `W₁`**:
   Establishes `w1_polar_transport_energy` for `(1 - x₀) ∂_t W + W` and the outgoing-boundary-free
   biweighted Hardy estimates `w1_biweighted_hardy_quot_max` and `w1_biweighted_hardy`
   (`w1L2Sq F ≤ 4 * w1L2Sq ((1 - x₀) ∂_t F)`).
3. **Global `W₁` Axial Curl Degenerate Wave and `SO(3)` Gradient Energy (`w1_axial_curl_wave_energy`)**:
   Proves quantitative `L²(W₁)` bounds for `Ψ`, `dtWithin Ψ`, and `so3DerivWithin m Ψ` from the
   degenerate axial curl wave equation `(1 + x₀)(1 - x₀²) ∂_t² Ψ + 2(1 + x₀) ∂_t Ψ - 2 Ψ - (1 + x₀) Δ_{S²} Ψ`
   under incoming `1`-jet vanishing (`Ψ|_{t = -r} = ∂_t Ψ|_{t = -r} = 0`) and outgoing vanishing
   (`Ψ|_{t = +r} = 0`).
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: `BoundedCkWithinRec` Closure, 1D Taylor Bounds, and `W₁` Functional Inequalities -/

theorem BoundedCkWithinRec.dt {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec (k + 1) f B) :
    BoundedCkWithinRec k (dtWithin f) B :=
  hf.pd 0

theorem BoundedCkWithinRec.dt2 {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec (k + 2) f B) :
    BoundedCkWithinRec k (dt2Within f) B :=
  (hf.pd 0).pd 0

theorem boundedCkWithinRec_coord (k : ℕ) (μ : Fin 4) :
    BoundedCkWithinRec k (fun x : Spacetime4 => x μ) 1 := by
  have hsup : ∀ x ∈ UnitRadiusDoubleConeSlice, |x μ| ≤ 1 := by
    intro x hx
    have hr := hx.1; unfold spatialRadiusSq at hr
    fin_cases μ <;> simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three]
    · exact hx.2
    · rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    · rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
    · rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  induction k with
  | zero => exact ⟨contDiffOn_coord 0 μ, hsup⟩
  | succ n _ =>
      refine ⟨contDiffOn_coord ((n + 1 : ℕ) : WithTop ℕ∞) μ, hsup, fun α => ?_⟩
      refine ((BoundedCkWithinRec.const n (if α = μ then (1 : ℝ) else 0)).mono ?_).congr
        fun y hy => ?_
      · split_ifs <;> norm_num
      · symm
        exact partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone y hy) μ α

theorem boundedCkWithinRec_so3Gen (k : ℕ) (m : Fin 3) (α : Fin 4) :
    BoundedCkWithinRec k (fun x => so3Gen m x α) 1 := by
  fin_cases m <;> fin_cases α
  all_goals
    simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
      fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
      so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  · exact (BoundedCkWithinRec.const k 0).mono (by norm_num)
  · exact (BoundedCkWithinRec.const k 0).mono (by norm_num)
  · exact (boundedCkWithinRec_coord k 3).neg
  · exact boundedCkWithinRec_coord k 2
  · exact (BoundedCkWithinRec.const k 0).mono (by norm_num)
  · exact boundedCkWithinRec_coord k 3
  · exact (BoundedCkWithinRec.const k 0).mono (by norm_num)
  · exact (boundedCkWithinRec_coord k 1).neg
  · exact (BoundedCkWithinRec.const k 0).mono (by norm_num)
  · exact (boundedCkWithinRec_coord k 2).neg
  · exact boundedCkWithinRec_coord k 1
  · exact (BoundedCkWithinRec.const k 0).mono (by norm_num)

theorem BoundedCkWithinRec.so3 {k : ℕ} (m : Fin 3) {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec (k + 1) f B) :
    BoundedCkWithinRec k (so3DerivWithin m f) (4 * ((2 : ℝ) ^ k * B)) := by
  have hterm : ∀ α : Fin 4,
      BoundedCkWithinRec k (fun x => so3Gen m x α * partialDerivWithin SelfSimilarDoubleCone f α x)
        ((2 : ℝ) ^ k * B) := by
    intro α
    simpa [one_mul] using (boundedCkWithinRec_so3Gen k m α).mul (hf.pd α)
  exact BoundedCkWithinRec.fin4_sum hterm

theorem BoundedCkWithinRec.sphereLap {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec (k + 2) f B) :
    BoundedCkWithinRec k (sphereLapWithin f)
      (3 * (4 * ((2 : ℝ) ^ k * (4 * ((2 : ℝ) ^ (k + 1) * B))))) :=
  BoundedCkWithinRec.fin3_sum fun m => (hf.so3 m).so3 m

theorem BoundedCkWithinRec.sphereProj {k : ℕ} (i : Fin 3) {M_pr : ℝ}
    (hpr : ∀ α : Fin 4, BoundedCkWithinRec k (fun x => sphereProjVec i x α) M_pr)
    {f : Spacetime4 → ℝ} {B : ℝ} (hf : BoundedCkWithinRec (k + 1) f B) :
    BoundedCkWithinRec k (sphereProjDerivWithin i f) (4 * ((2 : ℝ) ^ k * M_pr * B)) :=
  BoundedCkWithinRec.fin4_sum fun α => (hpr α).mul (hf.pd α)

/-! ### 1D Taylor Bounds from `s = -1` and `(1 + x₀)²` Cancellation on `W₁` -/

theorem abs_le_one_add_mul_1d {f f' : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf'_cont : ContinuousOn f' (Set.Icc (-1 : ℝ) 1))
    (hderiv : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (h0 : f (-1) = 0)
    (hB : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, |f' τ| ≤ M) :
    ∀ s ∈ Set.Icc (-1 : ℝ) 1, |f s| ≤ (1 + s) * M := by
  intro s hs
  have hftc : (∫ τ in (-1 : ℝ)..s, f' τ) = f s - f (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hf_cont.mono (Set.Icc_subset_Icc_right hs.2))
      (fun τ hτ => hderiv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩)
      (intervalIntegrable_of_continuousOn_Icc hs.1
        (hf'_cont.mono (Set.Icc_subset_Icc_right hs.2)))
  rw [h0, sub_zero] at hftc
  rw [← hftc]
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := f') hs.1
  have h2 := intervalIntegral.integral_mono_on hs.1
    (intervalIntegrable_of_continuousOn_Icc hs.1
      (hf'_cont.abs.mono (Set.Icc_subset_Icc_right hs.2)))
    intervalIntegrable_const
    (fun τ hτ => hB τ ⟨hτ.1, le_trans hτ.2 hs.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 : (s - -1) * M = (1 + s) * M := by ring
  rw [h3] at h2
  exact le_trans h1 h2

theorem abs_le_sq_one_add_mul_1d {f f' f'' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf'_cont : ContinuousOn f' (Set.Icc (-1 : ℝ) 1))
    (hf''_cont : ContinuousOn f'' (Set.Icc (-1 : ℝ) 1))
    (hderiv1 : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (hderiv2 : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f' (f'' τ) τ)
    (h0 : f (-1) = 0) (h1 : f' (-1) = 0)
    (hB : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, |f'' τ| ≤ M) :
    ∀ s ∈ Set.Icc (-1 : ℝ) 1, |f s| ≤ (1 + s) ^ 2 * M := by
  have hf'_bound := abs_le_one_add_mul_1d hM hf'_cont hf''_cont hderiv2 h1 hB
  intro s hs
  have hftc : (∫ τ in (-1 : ℝ)..s, f' τ) = f s - f (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hf_cont.mono (Set.Icc_subset_Icc_right hs.2))
      (fun τ hτ => hderiv1 τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩)
      (intervalIntegrable_of_continuousOn_Icc hs.1
        (hf'_cont.mono (Set.Icc_subset_Icc_right hs.2)))
  rw [h0, sub_zero] at hftc
  rw [← hftc]
  have ha1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := f') hs.1
  have ha2 := intervalIntegral.integral_mono_on hs.1
    (intervalIntegrable_of_continuousOn_Icc hs.1
      (hf'_cont.abs.mono (Set.Icc_subset_Icc_right hs.2)))
    (intervalIntegrable_const (c := (1 + s) * M))
    (fun τ hτ => le_trans (hf'_bound τ ⟨hτ.1, le_trans hτ.2 hs.2⟩)
      (mul_le_mul_of_nonneg_right (by linarith [hτ.2]) hM))
  rw [intervalIntegral.integral_const, smul_eq_mul] at ha2
  calc |∫ τ in (-1 : ℝ)..s, f' τ|
      ≤ (s - -1) * ((1 + s) * M) := le_trans ha1 ha2
    _ = (1 + s) ^ 2 * M := by ring

theorem unitSlice_ray_mem {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    fin4Select s (x 1) (x 2) (x 3) ∈ UnitRadiusDoubleConeSlice :=
  ⟨by simpa [spatialRadiusSq, fin4Select] using hx.1,
   by simpa [fin4Select] using abs_le.mpr hs⟩

theorem unitSlice_neg_one_mem_incomingNullCone {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) :
    fin4Select (-1) (x 1) (x 2) (x 3) ∈ IncomingNullCone := by
  have hr2 : spatialRadiusSq (fin4Select (-1) (x 1) (x 2) (x 3)) = 1 := by
    simpa [spatialRadiusSq, fin4Select] using hx.1
  refine ⟨show 0 < spatialRadiusSq (fin4Select (-1) (x 1) (x 2) (x 3)) by rw [hr2]; norm_num, ?_⟩
  simp [spatialRadius, hr2, fin4Select]

theorem hasDerivAt_unitSlice_ray {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s => F (fin4Select s (x 1) (x 2) (x 3)))
      (dtWithin F (fin4Select τ (x 1) (x 2) (x 3))) τ := by
  let γ : ℝ → Spacetime4 := fun s => fin4Select s (x 1) (x 2) (x 3)
  have hγ_int : γ τ ∈ SelfSimilarDoubleConeInterior := by
    have hr2 : spatialRadiusSq (γ τ) = 1 := by simpa [spatialRadiusSq, γ] using hx.1
    refine ⟨show 0 < spatialRadiusSq (γ τ) by rw [hr2]; norm_num, ?_⟩
    show (γ τ 0) ^ 2 < spatialRadiusSq (γ τ)
    rw [hr2]; dsimp [γ]; nlinarith [hτ.1, hτ.2]
  have hγ_deriv : HasDerivAt γ (Pi.single 0 (1 : ℝ)) τ := by
    rw [hasDerivAt_pi]; intro μ; fin_cases μ
    · simpa [γ] using hasDerivAt_id' τ
    · simpa [γ] using hasDerivAt_const τ (x 1)
    · simpa [γ] using hasDerivAt_const τ (x 2)
    · simpa [γ] using hasDerivAt_const τ (x 3)
  have hF_diff : DifferentiableAt ℝ F (γ τ) :=
    (hF.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hγ_int)).differentiableAt one_ne_zero
  have hd := hF_diff.hasFDerivAt.comp_hasDerivAt τ hγ_deriv
  rw [dtWithin, partialDerivWithin_eq_partialDeriv_on_interior F 0 hγ_int]
  exact hd

theorem abs_le_one_add_mul_on_unitSlice {F : Spacetime4 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    (hIn : ∀ y ∈ UnitRadiusDoubleConeSlice, y ∈ IncomingNullCone → F y = 0)
    (hB : ∀ y ∈ UnitRadiusDoubleConeSlice, |dtWithin F y| ≤ M) :
    ∀ x ∈ UnitRadiusDoubleConeSlice, |F x| ≤ (1 + x 0) * M := by
  intro x hx
  let γ : ℝ → Spacetime4 := fun s => fin4Select s (x 1) (x 2) (x 3)
  have hγ_cont : Continuous γ := by
    rw [continuous_pi_iff]; intro μ; fin_cases μ <;> (simp [γ]; fun_prop)
  have hγ_cone : ∀ s ∈ Set.Icc (-1 : ℝ) 1, γ s ∈ SelfSimilarDoubleCone :=
    fun s hs => unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone (unitSlice_ray_mem hx hs)
  have hf_cont : ContinuousOn (fun s => F (γ s)) (Set.Icc (-1 : ℝ) 1) :=
    hF.continuousOn.comp hγ_cont.continuousOn hγ_cone
  have hf'_cont : ContinuousOn (fun s => dtWithin F (γ s)) (Set.Icc (-1 : ℝ) 1) :=
    (contDiffOn_dtWithin (n := 0) hF).continuousOn.comp hγ_cont.continuousOn hγ_cone
  have hx0_mem : x 0 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx.2
  have hγ_x : γ (x 0) = x := by ext μ; fin_cases μ <;> rfl
  have h1d := abs_le_one_add_mul_1d hM hf_cont hf'_cont
    (fun τ hτ => hasDerivAt_unitSlice_ray hF hx hτ)
    (hIn (γ (-1)) (unitSlice_ray_mem hx ⟨le_rfl, by norm_num⟩)
      (unitSlice_neg_one_mem_incomingNullCone hx))
    (fun τ hτ => hB (γ τ) (unitSlice_ray_mem hx hτ))
    (x 0) hx0_mem
  simpa [hγ_x] using h1d

theorem abs_le_sq_one_add_mul_on_unitSlice {F : Spacetime4 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ContDiffOn ℝ 2 F SelfSimilarDoubleCone)
    (hIn0 : ∀ y ∈ UnitRadiusDoubleConeSlice, y ∈ IncomingNullCone → F y = 0)
    (hIn1 : ∀ y ∈ UnitRadiusDoubleConeSlice, y ∈ IncomingNullCone → dtWithin F y = 0)
    (hB : ∀ y ∈ UnitRadiusDoubleConeSlice, |dt2Within F y| ≤ M) :
    ∀ x ∈ UnitRadiusDoubleConeSlice, |F x| ≤ (1 + x 0) ^ 2 * M := by
  intro x hx
  let γ : ℝ → Spacetime4 := fun s => fin4Select s (x 1) (x 2) (x 3)
  have hγ_cont : Continuous γ := by
    rw [continuous_pi_iff]; intro μ; fin_cases μ <;> (simp [γ]; fun_prop)
  have hγ_cone : ∀ s ∈ Set.Icc (-1 : ℝ) 1, γ s ∈ SelfSimilarDoubleCone :=
    fun s hs => unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone (unitSlice_ray_mem hx hs)
  have hF1 : ContDiffOn ℝ 1 F SelfSimilarDoubleCone := hF.of_le (by norm_num)
  have hdt1 : ContDiffOn ℝ 1 (dtWithin F) SelfSimilarDoubleCone := contDiffOn_dtWithin (n := 1) hF
  have hf_cont : ContinuousOn (fun s => F (γ s)) (Set.Icc (-1 : ℝ) 1) :=
    hF1.continuousOn.comp hγ_cont.continuousOn hγ_cone
  have hf'_cont : ContinuousOn (fun s => dtWithin F (γ s)) (Set.Icc (-1 : ℝ) 1) :=
    hdt1.continuousOn.comp hγ_cont.continuousOn hγ_cone
  have hf''_cont : ContinuousOn (fun s => dt2Within F (γ s)) (Set.Icc (-1 : ℝ) 1) :=
    (contDiffOn_dt2Within (n := 0) hF).continuousOn.comp hγ_cont.continuousOn hγ_cone
  have hx0_mem : x 0 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx.2
  have hγ_x : γ (x 0) = x := by ext μ; fin_cases μ <;> rfl
  have hneg_slice : γ (-1) ∈ UnitRadiusDoubleConeSlice :=
    unitSlice_ray_mem hx ⟨le_rfl, by norm_num⟩
  have hneg_in : γ (-1) ∈ IncomingNullCone := unitSlice_neg_one_mem_incomingNullCone hx
  have h1d := abs_le_sq_one_add_mul_1d hM hf_cont hf'_cont hf''_cont
    (fun τ hτ => hasDerivAt_unitSlice_ray hF1 hx hτ)
    (fun τ hτ => hasDerivAt_unitSlice_ray hdt1 hx hτ)
    (hIn0 (γ (-1)) hneg_slice hneg_in)
    (hIn1 (γ (-1)) hneg_slice hneg_in)
    (fun τ hτ => hB (γ τ) (unitSlice_ray_mem hx hτ))
    (x 0) hx0_mem
  simpa [hγ_x] using h1d

/-- Boundary cancellation of `(1 + x₀)²` on `UnitRadiusDoubleConeSlice`: if `L` is continuous on
`SelfSimilarDoubleCone` and `|(1 + x₀)² * L x| ≤ (1 + x₀)² * M` on `W₁`, then `|L x| ≤ M`
everywhere on `W₁` (including at `x₀ = -1`). -/
theorem abs_le_of_sq_one_add_mul_le_on_unitSlice {L : Spacetime4 → ℝ} {M : ℝ}
    (hL : ContinuousOn L SelfSimilarDoubleCone)
    (hB : ∀ y ∈ UnitRadiusDoubleConeSlice, |(1 + y 0) ^ 2 * L y| ≤ (1 + y 0) ^ 2 * M) :
    ∀ x ∈ UnitRadiusDoubleConeSlice, |L x| ≤ M := by
  have hgt : ∀ y ∈ UnitRadiusDoubleConeSlice, -1 < y 0 → |L y| ≤ M := by
    intro y hy hgt0
    have hpos : 0 < (1 + y 0) ^ 2 := sq_pos_of_pos (by linarith)
    have hb := hB y hy
    rw [abs_mul, abs_of_pos hpos] at hb
    exact le_of_mul_le_mul_left hb hpos
  intro x hx
  by_cases hx0 : -1 < x 0
  · exact hgt x hx hx0
  · have hx0_eq : x 0 = -1 := le_antisymm (by linarith) (abs_le.mp hx.2).1
    let γ : ℕ → Spacetime4 := fun n =>
      fin4Select (-1 + 1 / ((n : ℝ) + 1)) (x 1) (x 2) (x 3)
    have hγ_slice : ∀ n : ℕ, γ n ∈ UnitRadiusDoubleConeSlice := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_of_lt hn_pos)
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn_pos
      exact unitSlice_ray_mem hx ⟨by linarith, by linarith⟩
    have hγ_cone : ∀ n : ℕ, γ n ∈ SelfSimilarDoubleCone :=
      fun n => unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone (hγ_slice n)
    have hγ_le : ∀ n : ℕ, |L (γ n)| ≤ M := by
      intro n
      refine hgt (γ n) (hγ_slice n) ?_
      dsimp [γ]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn_pos
      linarith
    have hγ_tend : Tendsto γ atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]; intro μ; fin_cases μ
      · dsimp [γ]; rw [hx0_eq]
        simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
    have hγ_nhdsW : Tendsto γ atTop (𝓝[SelfSimilarDoubleCone] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hγ_tend, Eventually.of_forall hγ_cone⟩
    have hL_lim : Tendsto (fun n => |L (γ n)|) atTop (𝓝 |L x|) :=
      ((hL.abs x (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx)).tendsto).comp
        hγ_nhdsW
    exact le_of_tendsto' hL_lim hγ_le

/-! ### `w1L2Sq` Linear Combination Helpers and Subinterval Fubini Swap -/

theorem unitRadiusEmbed_mem_unitSlice {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    unitRadiusEmbed s u φ ∈ UnitRadiusDoubleConeSlice :=
  ⟨spatialRadiusSq_unitRadiusEmbed s hu φ, abs_le.mpr hs⟩

theorem w1L2Sq_congr_unitSlice {A B : Spacetime4 → ℝ}
    (hEq : ∀ x ∈ UnitRadiusDoubleConeSlice, A x = B x) :
    w1L2Sq A = w1L2Sq B := by
  unfold w1L2Sq sphereAvg azimuthalAvg
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  dsimp
  rw [hEq _ (unitRadiusEmbed_mem_unitSlice hs hu φ)]

theorem w1L2Sq_const_mul (c : ℝ) (F : Spacetime4 → ℝ) :
    w1L2Sq (fun x => c * F x) = c ^ 2 * w1L2Sq F := by
  unfold w1L2Sq
  have h1 : ∀ s : ℝ,
      sphereAvg (fun t u φ => (c * F (unitRadiusEmbed t u φ)) ^ 2) s =
        c ^ 2 * sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s := by
    intro s
    have hrew : (fun t u φ => (c * F (unitRadiusEmbed t u φ)) ^ 2) =
        fun t u φ => (fun _ => c ^ 2) t * F (unitRadiusEmbed t u φ) ^ 2 := by
      funext t u φ; ring
    rw [hrew, sphereAvg_s_mul]
  simp_rw [h1]
  exact intervalIntegral.integral_const_mul (c ^ 2) _

theorem w1L2Sq_pointwise_sq_le {A B : Spacetime4 → ℝ} {K : ℝ}
    (hA : ContinuousOn A SelfSimilarDoubleCone)
    (hB : ContinuousOn B SelfSimilarDoubleCone)
    (hpt : ∀ x ∈ UnitRadiusDoubleConeSlice, A x ^ 2 ≤ K * B x ^ 2) :
    w1L2Sq A ≤ K * w1L2Sq B := by
  have hAc : ContOnCube (fun s u φ => A (unitRadiusEmbed s u φ) ^ 2) := (ContOnCube.embed hA).pow 2
  have hBc : ContOnCube (fun s u φ => K * B (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.const K).mul ((ContOnCube.embed hB).pow 2)
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hmain := hAc.integral_sphereAvg_le_of_fiber_le hBc fun u hu φ hφ => by
    refine intervalIntegral.integral_mono_on hle
      (intervalIntegrable_of_continuousOn_Icc hle (hAc.continuousOn_s hu hφ))
      (intervalIntegrable_of_continuousOn_Icc hle (hBc.continuousOn_s hu hφ))
      fun s hs => hpt _ (unitRadiusEmbed_mem_unitSlice hs hu φ)
  have hpull : (∫ s in (-1 : ℝ)..1,
      sphereAvg (fun t u φ => K * B (unitRadiusEmbed t u φ) ^ 2) s) = K * w1L2Sq B := by
    have h1 : ∀ s : ℝ,
        sphereAvg (fun t u φ => K * B (unitRadiusEmbed t u φ) ^ 2) s =
          K * sphereAvg (fun t u φ => B (unitRadiusEmbed t u φ) ^ 2) s :=
      fun s => sphereAvg_s_mul (fun _ => K) (fun t u φ => B (unitRadiusEmbed t u φ) ^ 2) s
    simp_rw [h1]
    exact intervalIntegral.integral_const_mul K _
  rw [hpull] at hmain
  exact hmain

theorem w1L2Sq_add_le {A B : Spacetime4 → ℝ}
    (hA : ContinuousOn A SelfSimilarDoubleCone)
    (hB : ContinuousOn B SelfSimilarDoubleCone) :
    w1L2Sq (fun x => A x + B x) ≤ 2 * w1L2Sq A + 2 * w1L2Sq B := by
  have hAc : ContOnCube (fun s u φ => A (unitRadiusEmbed s u φ) ^ 2) := (ContOnCube.embed hA).pow 2
  have hBc : ContOnCube (fun s u φ => B (unitRadiusEmbed s u φ) ^ 2) := (ContOnCube.embed hB).pow 2
  have hSumc : ContOnCube (fun s u φ => (A (unitRadiusEmbed s u φ) + B (unitRadiusEmbed s u φ)) ^ 2) :=
    ((ContOnCube.embed hA).add (ContOnCube.embed hB)).pow 2
  have hRhsc : ContOnCube (fun s u φ =>
      2 * A (unitRadiusEmbed s u φ) ^ 2 + 2 * B (unitRadiusEmbed s u φ) ^ 2) :=
    ((ContOnCube.const 2).mul hAc).add ((ContOnCube.const 2).mul hBc)
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hmain := hSumc.integral_sphereAvg_le_of_fiber_le hRhsc fun u hu φ hφ => by
    refine intervalIntegral.integral_mono_on hle
      (intervalIntegrable_of_continuousOn_Icc hle (hSumc.continuousOn_s hu hφ))
      (intervalIntegrable_of_continuousOn_Icc hle (hRhsc.continuousOn_s hu hφ))
      fun s _ => by nlinarith [sq_nonneg (A (unitRadiusEmbed s u φ) - B (unitRadiusEmbed s u φ))]
  have hsplit : (∫ s in (-1 : ℝ)..1,
      sphereAvg (fun t u φ =>
        2 * A (unitRadiusEmbed t u φ) ^ 2 + 2 * B (unitRadiusEmbed t u φ) ^ 2) s) =
      2 * w1L2Sq A + 2 * w1L2Sq B := by
    have hcongr : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        sphereAvg (fun t u φ =>
          2 * A (unitRadiusEmbed t u φ) ^ 2 + 2 * B (unitRadiusEmbed t u φ) ^ 2) s =
        2 * sphereAvg (fun t u φ => A (unitRadiusEmbed t u φ) ^ 2) s +
          2 * sphereAvg (fun t u φ => B (unitRadiusEmbed t u φ) ^ 2) s := by
      intro s hs; rw [Set.uIcc_of_le hle] at hs
      rw [((ContOnCube.const 2).mul hAc).sphereAvg_add ((ContOnCube.const 2).mul hBc) hs,
        sphereAvg_s_mul (fun _ => (2 : ℝ)), sphereAvg_s_mul (fun _ => (2 : ℝ))]
    have hiA : IntervalIntegrable
        (fun x => 2 * sphereAvg (fun t u φ => A (unitRadiusEmbed t u φ) ^ 2) x) volume (-1 : ℝ) 1 :=
      (intervalIntegrable_of_continuousOn_Icc hle hAc.continuousOn_sphereAvg).const_mul 2
    have hiB : IntervalIntegrable
        (fun x => 2 * sphereAvg (fun t u φ => B (unitRadiusEmbed t u φ) ^ 2) x) volume (-1 : ℝ) 1 :=
      (intervalIntegrable_of_continuousOn_Icc hle hBc.continuousOn_sphereAvg).const_mul 2
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add hiA hiB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hsplit] at hmain; exact hmain

theorem w1L2Sq_sub_le {A B : Spacetime4 → ℝ}
    (hA : ContinuousOn A SelfSimilarDoubleCone)
    (hB : ContinuousOn B SelfSimilarDoubleCone) :
    w1L2Sq (fun x => A x - B x) ≤ 2 * w1L2Sq A + 2 * w1L2Sq B := by
  have hrew : (fun x => A x - B x) = fun x => A x + (-1 : ℝ) * B x := by funext x; ring
  rw [hrew]
  have h := w1L2Sq_add_le (B := fun x => (-1 : ℝ) * B x) hA (continuousOn_const.mul hB)
  rw [w1L2Sq_const_mul (-1 : ℝ) B] at h
  linarith

theorem w1L2Sq_fin3_sum_le {F : Fin 3 → Spacetime4 → ℝ}
    (hF : ∀ i : Fin 3, ContinuousOn (F i) SelfSimilarDoubleCone) :
    w1L2Sq (fun x => ∑ i : Fin 3, F i x) ≤ 4 * ∑ i : Fin 3, w1L2Sq (F i) := by
  have hrew : (fun x => ∑ i : Fin 3, F i x) = fun x => (F 0 x + F 1 x) + F 2 x := by
    funext x; simp [Fin.sum_univ_three]
  rw [hrew]
  have h1 := w1L2Sq_add_le (A := fun x => F 0 x + F 1 x) ((hF 0).add (hF 1)) (hF 2)
  have h2 := w1L2Sq_add_le (hF 0) (hF 1)
  have hnn2 : 0 ≤ w1L2Sq (F 2) := w1L2Sq_nonneg (hF 2)
  rw [Fin.sum_univ_three]
  linarith

theorem integral_sphereAvg_swap_subinterval {a b : ℝ}
    (_ha : -1 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2)
      ((Set.Icc a b ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi))) :
    (∫ s in a..b, sphereAvg F s) =
      ∫ u in (-1 : ℝ)..1, azimuthalAvg (fun φ => ∫ s in a..b, F s u φ) := by
  have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
  have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have haz : ContinuousOn (fun p : ℝ × ℝ => azimuthalAvg (fun φ => F p.1 p.2 φ))
      (Set.Icc a b ×ˢ Set.Icc (-1 : ℝ) 1) := by
    unfold azimuthalAvg
    exact continuousOn_const.mul
      (continuousOn_parametric_intervalIntegral
        (f := fun (p : ℝ × ℝ) φ => F p.1 p.2 φ) hle_phi hF)
  unfold sphereAvg
  rw [swap_intervalIntegral_of_continuousOn hab hle_u haz]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hle_u] at hu
  unfold azimuthalAvg
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hsphi : ContinuousOn (fun q : ℝ × ℝ => F q.1 u q.2)
      (Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    hF.comp ((continuous_fst.prodMk (continuous_const (y := u))).prodMk continuous_snd).continuousOn
      fun q hq => ⟨⟨hq.1, hu⟩, hq.2⟩
  exact swap_intervalIntegral_of_continuousOn hab hle_phi hsphi

theorem w1L2Sq_le_of_subinterval_delta {F : Spacetime4 → ℝ} {K C_δ : ℝ}
    (hF : ContinuousOn F SelfSimilarDoubleCone)
    (hsub : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫ s in (-1 + δ : ℝ)..1,
        sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s) ≤ K + C_δ * δ) :
    w1L2Sq F ≤ K := by
  have hFc : ContOnCube (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) :=
    (ContOnCube.embed hF).pow 2
  have hsp_cont : ContinuousOn
      (sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2)) (Set.Icc (-1 : ℝ) 1) :=
    hFc.continuousOn_sphereAvg
  obtain ⟨M_sp, hM_sp⟩ := isCompact_Icc.exists_bound_of_continuousOn hsp_cont
  let B_sp := max M_sp 0
  have hB_nn : 0 ≤ B_sp := le_max_right _ _
  have hC_nn : 0 ≤ max C_δ 0 := le_max_right _ _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let D := B_sp + max C_δ 0 + 1
  have hD_pos : 0 < D := by positivity
  let δ := min 1 (ε / D)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hD_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (-1 : ℝ)) (b := -1 + δ) (c := 1)
    (intervalIntegrable_of_continuousOn_Icc (by linarith)
      (hsp_cont.mono (Set.Icc_subset_Icc_right (by linarith))))
    (intervalIntegrable_of_continuousOn_Icc (by linarith)
      (hsp_cont.mono (Set.Icc_subset_Icc_left (by linarith))))
  have hhead : (∫ s in (-1 : ℝ)..(-1 + δ),
      sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s) ≤ B_sp * δ := by
    have hm := intervalIntegral.integral_mono_on (by linarith : (-1 : ℝ) ≤ -1 + δ)
      (intervalIntegrable_of_continuousOn_Icc (by linarith)
        (hsp_cont.mono (Set.Icc_subset_Icc_right (by linarith))))
      (intervalIntegrable_const (c := B_sp))
      fun s hs => le_trans (le_abs_self _)
        (le_trans (by simpa [Real.norm_eq_abs] using hM_sp s ⟨hs.1, by linarith [hs.2]⟩)
          (le_max_left _ _))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    calc (∫ s in (-1 : ℝ)..(-1 + δ),
            sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s)
        ≤ (-1 + δ - -1) * B_sp := hm
      _ = B_sp * δ := by ring
  have htail := hsub δ hδ_pos hδ_le1
  have hC_le : C_δ * δ ≤ max C_δ 0 * δ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hδ_pos)
  have hD_δ : D * δ ≤ ε := by
    calc D * δ ≤ D * (ε / D) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hD_pos)
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hD_pos)
  unfold w1L2Sq
  rw [← hsplit]
  calc (∫ s in (-1 : ℝ)..(-1 + δ),
          sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s) +
        (∫ s in (-1 + δ : ℝ)..1,
          sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s)
      ≤ B_sp * δ + (K + max C_δ 0 * δ) := by linarith
    _ ≤ K + D * δ := by dsimp [D]; nlinarith [hδ_pos]
    _ ≤ K + ε := by linarith

/-! ### Polar Transport Energy and Biweighted Hardy Inequalities on `W₁` -/

theorem polar_transport_1d_sq_le {w w' : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc (-1 : ℝ) 1))
    (hw'_cont : ContinuousOn w' (Set.Icc (-1 : ℝ) 1))
    (hderiv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt w (w' s) s)
    (h0 : w (-1) = 0) :
    (∫ s in (-1 : ℝ)..1, w s ^ 2) ≤
      ∫ s in (-1 : ℝ)..1, ((1 - s) * w' s + w s) ^ 2 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  let H : ℝ → ℝ := fun s => (1 / 2 : ℝ) * (1 - s) * w s ^ 2
  let H' : ℝ → ℝ := fun s => ((1 - s) * w' s + w s) * w s - (3 / 2 : ℝ) * w s ^ 2
  have hH_cont : ContinuousOn H (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_const.mul (continuousOn_const.sub continuous_id.continuousOn)).mul (hw_cont.pow 2)
  have hH'_cont : ContinuousOn H' (Set.Icc (-1 : ℝ) 1) :=
    ((((continuousOn_const.sub continuous_id.continuousOn).mul hw'_cont).add hw_cont).mul hw_cont).sub
      (continuousOn_const.mul (hw_cont.pow 2))
  have hH_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt H (H' s) s := by
    intro s hs
    have hd1 : HasDerivAt (fun τ => (1 / 2 : ℝ) * (1 - τ)) (-(1 / 2 : ℝ)) s := by
      have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).const_mul (1 / 2 : ℝ)
      convert h using 1; ring
    have hd2 : HasDerivAt (fun τ => w τ ^ 2) (2 * w s * w' s) s := by
      have h := (hderiv s hs).pow 2
      convert h using 1; ring
    convert hd1.mul hd2 using 1
    dsimp [H']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hH_cont hH_deriv
    (intervalIntegrable_of_continuousOn_Icc hle hH'_cont)
  have hH_end : H 1 - H (-1) = 0 := by simp [H, h0]
  rw [hH_end] at hftc
  let L : ℝ → ℝ := fun s => (1 - s) * w' s + w s
  have hL_cont : ContinuousOn L (Set.Icc (-1 : ℝ) 1) :=
    ((continuousOn_const.sub continuous_id.continuousOn).mul hw'_cont).add hw_cont
  have hi_Lw : IntervalIntegrable (fun s => L s * w s) volume (-1 : ℝ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hle (hL_cont.mul hw_cont)
  have hi_3w2 : IntervalIntegrable (fun s => (3 / 2 : ℝ) * w s ^ 2) volume (-1 : ℝ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hle (continuousOn_const.mul (hw_cont.pow 2))
  have hi_hL2 : IntervalIntegrable (fun s => (1 / 2 : ℝ) * L s ^ 2) volume (-1 : ℝ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hle (continuousOn_const.mul (hL_cont.pow 2))
  have hi_hw2 : IntervalIntegrable (fun s => (1 / 2 : ℝ) * w s ^ 2) volume (-1 : ℝ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hle (continuousOn_const.mul (hw_cont.pow 2))
  change (∫ s in (-1 : ℝ)..1, (L s * w s - (3 / 2 : ℝ) * w s ^ 2)) = 0 at hftc
  rw [intervalIntegral.integral_sub hi_Lw hi_3w2, intervalIntegral.integral_const_mul] at hftc
  have hyoung := intervalIntegral.integral_mono_on hle hi_Lw (hi_hL2.add hi_hw2)
    fun s _ => show L s * w s ≤ (1 / 2 : ℝ) * L s ^ 2 + (1 / 2 : ℝ) * w s ^ 2 by
      nlinarith [sq_nonneg (L s - w s)]
  change (∫ s in (-1 : ℝ)..1, L s * w s) ≤
      ∫ s in (-1 : ℝ)..1, ((1 / 2 : ℝ) * L s ^ 2 + (1 / 2 : ℝ) * w s ^ 2) at hyoung
  rw [intervalIntegral.integral_add hi_hL2 hi_hw2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hyoung
  have hL2_nn : 0 ≤ ∫ s in (-1 : ℝ)..1, L s ^ 2 :=
    intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
  dsimp only [L] at hyoung hL2_nn
  linarith

theorem w1_polar_transport_energy {W : Spacetime4 → ℝ}
    (hW : ContDiffOn ℝ 1 W SelfSimilarDoubleCone)
    (hIn : ∀ x ∈ IncomingNullCone, W x = 0) :
    w1L2Sq W ≤ w1L2Sq (fun x => (1 - x 0) * dtWithin W x + W x) := by
  let CW : ConeJet1 (fun _ => 0) := ConeJet1.ofScalar hW
  have hWc : ContOnCube (fun s u φ => W (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.embed hW.continuousOn).pow 2
  have hLc : ContOnCube (fun s u φ =>
      ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin W (unitRadiusEmbed s u φ) +
        W (unitRadiusEmbed s u φ)) ^ 2) :=
    (ContOnCube.embed
      ((((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
        (contDiffOn_dtWithin (n := 0) hW).continuousOn)).add hW.continuousOn)).pow 2
  exact hWc.integral_sphereAvg_le_of_fiber_le hLc fun u hu φ hφ => by
    have hw_cont : ContinuousOn (fun s => W (unitRadiusEmbed s u φ)) (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed hW.continuousOn).continuousOn_s hu hφ
    have hw'_cont : ContinuousOn (fun s => dtWithin W (unitRadiusEmbed s u φ)) (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed (contDiffOn_dtWithin (n := 0) hW).continuousOn).continuousOn_s hu hφ
    have h0 : W (unitRadiusEmbed (-1) u φ) = 0 :=
      hIn _ (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ)
    have h1d := polar_transport_1d_sq_le hw_cont hw'_cont
      (fun s hs => CW.hasDerivAt_s hs hu φ) h0
    simpa [unitRadiusEmbed, fin4Select] using h1d

theorem biweighted_hardy_1d_delta {f f' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf'_cont : ContinuousOn f' (Set.Icc (-1 : ℝ) 1))
    (hderiv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' s) s)
    (h0 : f (-1) = 0)
    (hB : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |f' s| ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ s in (-1 + δ : ℝ)..1, (f s / (1 + s)) ^ 2) ≤
      (∫ s in (-1 : ℝ)..1, ((1 - s) * f' s) ^ 2) + 2 * M ^ 2 * δ := by
  have hab : -1 + δ ≤ (1 : ℝ) := by linarith
  have hsub_Icc : Set.Icc (-1 + δ : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
    Set.Icc_subset_Icc_left (by linarith)
  have h1ps_ne : ∀ s ∈ Set.Icc (-1 + δ : ℝ) 1, (1 + s : ℝ) ≠ 0 :=
    fun s hs => ne_of_gt (by linarith [hs.1])
  let q : ℝ → ℝ := fun s => f s / (1 + s)
  let H : ℝ → ℝ := fun s => -(1 - s ^ 2) * q s ^ 2
  let H' : ℝ → ℝ := fun s => 2 * q s ^ 2 - 2 * q s * ((1 - s) * f' s)
  have hq_cont : ContinuousOn q (Set.Icc (-1 + δ : ℝ) 1) :=
    (hf_cont.mono hsub_Icc).div (continuousOn_const.add continuous_id.continuousOn) h1ps_ne
  have hH_cont : ContinuousOn H (Set.Icc (-1 + δ : ℝ) 1) :=
    (continuousOn_const.sub (continuous_id.pow 2).continuousOn).neg.mul (hq_cont.pow 2)
  have hH'_cont : ContinuousOn H' (Set.Icc (-1 + δ : ℝ) 1) :=
    (continuousOn_const.mul (hq_cont.pow 2)).sub
      ((continuousOn_const.mul hq_cont).mul
        ((continuousOn_const.sub continuous_id.continuousOn).mul (hf'_cont.mono hsub_Icc)))
  have hH_deriv : ∀ s ∈ Set.Ioo (-1 + δ : ℝ) 1, HasDerivAt H (H' s) s := by
    intro s hs
    have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have h1ps : 1 + s ≠ 0 := ne_of_gt (by linarith [hs.1])
    -- Note H s = -((1 - s) / (1 + s)) * f s ^ 2:
    have hH_eq : ∀ τ : ℝ, 1 + τ ≠ 0 → H τ = (τ - 1) * f τ ^ 2 / (1 + τ) := by
      intro τ hτ; dsimp [H, q]; field_simp [hτ]; ring
    have hev : H =ᶠ[𝓝 s] fun τ => (τ - 1) * f τ ^ 2 / (1 + τ) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with τ hτ
      exact hH_eq τ (ne_of_gt (by linarith [hτ.1]))
    have hd_num : HasDerivAt (fun τ => (τ - 1) * f τ ^ 2)
        (1 * f s ^ 2 + (s - 1) * (2 * f s * f' s)) s := by
      have h1 : HasDerivAt (fun τ => τ - 1) 1 s := by
        simpa using (hasDerivAt_id' s).sub_const (1 : ℝ)
      have h2 : HasDerivAt (fun τ => f τ ^ 2) (2 * f s * f' s) s := by
        convert (hderiv s hs_oo).pow 2 using 1; ring
      exact h1.mul h2
    have hd_den : HasDerivAt (fun τ => 1 + τ) 1 s := by
      simpa using (hasDerivAt_id' s).const_add (1 : ℝ)
    have hd_div := hd_num.div hd_den h1ps
    refine (hd_div.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp [H', q]
    field_simp [h1ps]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hH_cont hH_deriv
    (intervalIntegrable_of_continuousOn_Icc hab hH'_cont)
  have hH1 : H 1 = 0 := by simp [H]
  have hq_δ : |q (-1 + δ)| ≤ M := by
    have hf_δ := abs_le_one_add_mul_1d hM hf_cont hf'_cont hderiv h0 hB (-1 + δ)
      ⟨by linarith, by linarith⟩
    have h1p : 1 + (-1 + δ) = δ := by ring
    rw [h1p] at hf_δ
    dsimp [q]; rw [h1p, abs_div, abs_of_pos hδ0]
    exact (div_le_iff₀ hδ0).mpr (by linarith)
  have hH_δ : -H (-1 + δ) ≤ 2 * M ^ 2 * δ := by
    have h1 : -H (-1 + δ) = (2 * δ - δ ^ 2) * q (-1 + δ) ^ 2 := by dsimp [H]; ring
    rw [h1]
    have hq2 : q (-1 + δ) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq_δ 2
    have h2δ : 2 * δ - δ ^ 2 ≤ 2 * δ := by nlinarith [sq_nonneg δ]
    have h2δ_nn : 0 ≤ 2 * δ - δ ^ 2 := by nlinarith
    calc (2 * δ - δ ^ 2) * q (-1 + δ) ^ 2
        ≤ (2 * δ - δ ^ 2) * M ^ 2 := mul_le_mul_of_nonneg_left hq2 h2δ_nn
      _ ≤ (2 * δ) * M ^ 2 := mul_le_mul_of_nonneg_right h2δ (sq_nonneg M)
      _ = 2 * M ^ 2 * δ := by ring
  have hlow := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_of_continuousOn_Icc hab
      ((hq_cont.pow 2).sub
        ((((continuous_const (y := (1 : ℝ))).sub continuous_id).continuousOn.mul
          (hf'_cont.mono hsub_Icc)).pow 2)))
    (intervalIntegrable_of_continuousOn_Icc hab hH'_cont)
    fun s _ => show q s ^ 2 - ((1 - s) * f' s) ^ 2 ≤ H' s by
      dsimp [H']; nlinarith [sq_nonneg (q s - (1 - s) * f' s)]
  change (∫ s in (-1 + δ : ℝ)..1, (q s ^ 2 - ((1 - s) * f' s) ^ 2)) ≤ _ at hlow
  have hi_q2 : IntervalIntegrable (fun s => q s ^ 2) volume (-1 + δ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hab (hq_cont.pow 2)
  have hi_g2 : IntervalIntegrable (fun s => ((1 - s) * f' s) ^ 2) volume (-1 + δ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hab
      ((((continuous_const (y := (1 : ℝ))).sub continuous_id).continuousOn.mul
        (hf'_cont.mono hsub_Icc)).pow 2)
  rw [intervalIntegral.integral_sub hi_q2 hi_g2] at hlow
  dsimp only [q] at hlow
  have hfull_ge : (∫ s in (-1 + δ : ℝ)..1, ((1 - s) * f' s) ^ 2) ≤
      ∫ s in (-1 : ℝ)..1, ((1 - s) * f' s) ^ 2 := by
    let g2 : ℝ → ℝ := fun s => ((1 - s) * f' s) ^ 2
    have hg2 : ContinuousOn g2 (Set.Icc (-1 : ℝ) 1) :=
      (((continuous_const (y := (1 : ℝ))).sub continuous_id).continuousOn.mul hf'_cont).pow 2
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (a := (-1 : ℝ)) (b := -1 + δ) (c := 1)
      (intervalIntegrable_of_continuousOn_Icc (by linarith)
        (hg2.mono (Set.Icc_subset_Icc_right (by linarith))))
      (intervalIntegrable_of_continuousOn_Icc hab (hg2.mono hsub_Icc))
    have hnn : 0 ≤ ∫ s in (-1 : ℝ)..(-1 + δ), g2 s :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    linarith
  linarith [hftc, hH1, hH_δ, hlow, hfull_ge]

theorem biweighted_hardy_1d_max {f f' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf'_cont : ContinuousOn f' (Set.Icc (-1 : ℝ) 1))
    (hderiv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' s) s)
    (h0 : f (-1) = 0)
    (hB : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |f' s| ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ s in (-1 : ℝ)..1, (f s / max (1 + s) δ) ^ 2) ≤
      (∫ s in (-1 : ℝ)..1, ((1 - s) * f' s) ^ 2) + 3 * M ^ 2 * δ := by
  let qm : ℝ → ℝ := fun s => (f s / max (1 + s) δ) ^ 2
  have hqm_cont : ContinuousOn qm (Set.Icc (-1 : ℝ) 1) :=
    (hf_cont.div
      ((((continuous_const (y := (1 : ℝ))).add continuous_id).max
        (continuous_const (y := δ))).continuousOn)
      fun s _ => ne_of_gt (lt_of_lt_of_le hδ0 (le_max_right _ _))).pow 2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (-1 : ℝ)) (b := -1 + δ) (c := 1)
    (intervalIntegrable_of_continuousOn_Icc (by linarith)
      (hqm_cont.mono (Set.Icc_subset_Icc_right (by linarith))))
    (intervalIntegrable_of_continuousOn_Icc (by linarith)
      (hqm_cont.mono (Set.Icc_subset_Icc_left (by linarith))))
  have hhead : (∫ s in (-1 : ℝ)..(-1 + δ), qm s) ≤ M ^ 2 * δ := by
    have hm := intervalIntegral.integral_mono_on (by linarith : (-1 : ℝ) ≤ -1 + δ)
      (intervalIntegrable_of_continuousOn_Icc (by linarith)
        (hqm_cont.mono (Set.Icc_subset_Icc_right (by linarith))))
      (intervalIntegrable_const (c := M ^ 2))
      fun s hs => by
        have hs_all : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
        have hf_s := abs_le_one_add_mul_1d hM hf_cont hf'_cont hderiv h0 hB s hs_all
        have hmax : max (1 + s) δ = δ := max_eq_right (by linarith [hs.2])
        have habs : |f s / max (1 + s) δ| ≤ M := by
          rw [hmax, abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]
          calc |f s| ≤ (1 + s) * M := hf_s
            _ ≤ δ * M := mul_le_mul_of_nonneg_right (by linarith [hs.2]) hM
            _ = M * δ := mul_comm _ _
        dsimp [qm]; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    calc (∫ s in (-1 : ℝ)..(-1 + δ), qm s) ≤ (-1 + δ - -1) * M ^ 2 := hm
      _ = M ^ 2 * δ := by ring
  have htail_eq : (∫ s in (-1 + δ : ℝ)..1, qm s) =
      ∫ s in (-1 + δ : ℝ)..1, (f s / (1 + s)) ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith)] at hs
    dsimp [qm]
    rw [max_eq_left (by linarith [hs.1])]
  have htail := biweighted_hardy_1d_delta hM hf_cont hf'_cont hderiv h0 hB hδ0 hδ1
  linarith [hsplit, hhead, htail_eq, htail]

theorem w1_biweighted_hardy_quot_max {F : Spacetime4 → ℝ} {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    (hIn : ∀ x ∈ IncomingNullCone, F x = 0)
    (hB₁ : ∀ x ∈ UnitRadiusDoubleConeSlice, |dtWithin F x| ≤ M₁)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    w1L2Sq (fun x => F x / max (1 + x 0) δ) ≤
      w1L2Sq (fun x => (1 - x 0) * dtWithin F x) + 6 * M₁ ^ 2 * δ := by
  let CF : ConeJet1 (fun _ => 0) := ConeJet1.ofScalar hF
  have hQ_cont : ContinuousOn (fun x => F x / max (1 + x 0) δ) SelfSimilarDoubleCone :=
    hF.continuousOn.div
      (((continuous_const (y := (1 : ℝ))).add (continuous_apply 0)).max
        (continuous_const (y := δ))).continuousOn
      fun _ _ => ne_of_gt (lt_of_lt_of_le hδ0 (le_max_right _ _))
  have hQc : ContOnCube (fun s u φ => (F (unitRadiusEmbed s u φ) / max (1 + (unitRadiusEmbed s u φ) 0) δ) ^ 2) :=
    (ContOnCube.embed hQ_cont).pow 2
  have hRc : ContOnCube (fun s u φ =>
      ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin F (unitRadiusEmbed s u φ)) ^ 2 +
        (3 / 2 : ℝ) * M₁ ^ 2 * δ) :=
    ((ContOnCube.embed
      ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
        (contDiffOn_dtWithin (n := 0) hF).continuousOn)).pow 2).add
      (ContOnCube.const ((3 / 2 : ℝ) * M₁ ^ 2 * δ))
  have hmain := hQc.integral_sphereAvg_le_of_fiber_le hRc fun u hu φ hφ => by
    have hf_cont : ContinuousOn (fun s => F (unitRadiusEmbed s u φ)) (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed hF.continuousOn).continuousOn_s hu hφ
    have hf'_cont : ContinuousOn (fun s => dtWithin F (unitRadiusEmbed s u φ))
        (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed (contDiffOn_dtWithin (n := 0) hF).continuousOn).continuousOn_s hu hφ
    have h1d := biweighted_hardy_1d_max hM₁ hf_cont hf'_cont
      (fun s hs => CF.hasDerivAt_s hs hu φ)
      (hIn _ (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ))
      (fun s hs => hB₁ _ (unitRadiusEmbed_mem_unitSlice hs hu φ))
      hδ0 hδ1
    have hrhs : (∫ s in (-1 : ℝ)..1,
        (((1 - s) * dtWithin F (unitRadiusEmbed s u φ)) ^ 2 + (3 / 2 : ℝ) * M₁ ^ 2 * δ)) =
        (∫ s in (-1 : ℝ)..1, ((1 - s) * dtWithin F (unitRadiusEmbed s u φ)) ^ 2) +
          3 * M₁ ^ 2 * δ := by
      have hg_int : IntervalIntegrable
          (fun s => ((1 - s) * dtWithin F (unitRadiusEmbed s u φ)) ^ 2) volume (-1 : ℝ) 1 :=
        intervalIntegrable_of_continuousOn_Icc (by norm_num)
          ((((continuous_const (y := (1 : ℝ))).sub continuous_id).continuousOn.mul hf'_cont).pow 2)
      rw [intervalIntegral.integral_add hg_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h1d' : (∫ s in (-1 : ℝ)..1, (F (unitRadiusEmbed s u φ) / max (1 + s) δ) ^ 2) ≤
        ∫ s in (-1 : ℝ)..1,
          (((1 - s) * dtWithin F (unitRadiusEmbed s u φ)) ^ 2 + (3 / 2 : ℝ) * M₁ ^ 2 * δ) := by
      rw [hrhs]; exact h1d
    simpa [unitRadiusEmbed, fin4Select] using h1d'
  let R0 : ContOnCube (fun s u φ =>
      ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin F (unitRadiusEmbed s u φ)) ^ 2) :=
    (ContOnCube.embed
      ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
        (contDiffOn_dtWithin (n := 0) hF).continuousOn)).pow 2
  have hconst_sp : ∀ s : ℝ, sphereAvg (fun _ _ _ => (3 / 2 : ℝ) * M₁ ^ 2 * δ) s =
      3 * M₁ ^ 2 * δ := by
    intro s; unfold sphereAvg azimuthalAvg
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]; ring
  have hrhs_sp : (∫ s in (-1 : ℝ)..1,
      sphereAvg (fun t u φ =>
        ((1 - (unitRadiusEmbed t u φ) 0) * dtWithin F (unitRadiusEmbed t u φ)) ^ 2 +
          (3 / 2 : ℝ) * M₁ ^ 2 * δ) s) =
      w1L2Sq (fun x => (1 - x 0) * dtWithin F x) + 6 * M₁ ^ 2 * δ := by
    have hcongr : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        sphereAvg (fun t u φ =>
          ((1 - (unitRadiusEmbed t u φ) 0) * dtWithin F (unitRadiusEmbed t u φ)) ^ 2 +
            (3 / 2 : ℝ) * M₁ ^ 2 * δ) s =
        sphereAvg (fun t u φ =>
          ((1 - (unitRadiusEmbed t u φ) 0) * dtWithin F (unitRadiusEmbed t u φ)) ^ 2) s +
          3 * M₁ ^ 2 * δ := by
      intro s hs; rw [Set.uIcc_of_le (by norm_num)] at hs
      rw [R0.sphereAvg_add (ContOnCube.const _) hs, hconst_sp]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add
        (intervalIntegrable_of_continuousOn_Icc (by norm_num) R0.continuousOn_sphereAvg)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold w1L2Sq; ring
  change w1L2Sq (fun x => F x / max (1 + x 0) δ) ≤ _ at hmain
  rw [hrhs_sp] at hmain
  exact hmain

theorem w1_biweighted_hardy {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    (hIn : ∀ x ∈ IncomingNullCone, F x = 0) :
    w1L2Sq F ≤ 4 * w1L2Sq (fun x => (1 - x 0) * dtWithin F x) := by
  obtain ⟨M₁, hM₁_ge1, hdt_rec⟩ :=
    exists_boundedCkWithinRec_of_contDiffOn 0 (contDiffOn_dtWithin (n := 0) hF)
  have hM₁_nn : 0 ≤ M₁ := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let D := 24 * M₁ ^ 2 + 1
  have hD_pos : 0 < D := by positivity
  let δ := min 1 (ε / D)
  have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos hε hD_pos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hquot := w1_biweighted_hardy_quot_max hM₁_nn hF hIn (fun x hx => hdt_rec.abs_le hx) hδ0 hδ1
  have hQ_cont : ContinuousOn (fun x => F x / max (1 + x 0) δ) SelfSimilarDoubleCone :=
    hF.continuousOn.div
      (((continuous_const (y := (1 : ℝ))).add (continuous_apply 0)).max
        (continuous_const (y := δ))).continuousOn
      fun _ _ => ne_of_gt (lt_of_lt_of_le hδ0 (le_max_right _ _))
  have hpt : w1L2Sq F ≤ 4 * w1L2Sq (fun x => F x / max (1 + x 0) δ) := by
    refine w1L2Sq_pointwise_sq_le hF.continuousOn hQ_cont fun x hx => ?_
    have hm_pos : 0 < max (1 + x 0) δ := lt_of_lt_of_le hδ0 (le_max_right _ _)
    have hm_le2 : max (1 + x 0) δ ≤ 2 :=
      max_le (by linarith [(abs_le.mp hx.2).2]) (by linarith)
    have hEq : F x ^ 2 = (max (1 + x 0) δ) ^ 2 * (F x / max (1 + x 0) δ) ^ 2 := by
      field_simp [ne_of_gt hm_pos]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hD_δ : D * δ ≤ ε := by
    calc D * δ ≤ D * (ε / D) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hD_pos)
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hD_pos)
  have h24 : 24 * M₁ ^ 2 * δ ≤ D * δ := by dsimp [D]; nlinarith [hδ0]
  linarith

/-! ## Part 2A: Global `W₁` Axial Curl Wave and `SO(3)` Gradient Energy Estimate -/

private lemma poincare_from_one_subinterval {q q' : ℝ → ℝ} {a : ℝ}
    (ha : -1 ≤ a) (hab : a ≤ 1)
    (hq_cont : ContinuousOn q (Set.Icc a 1))
    (hq'_cont : ContinuousOn q' (Set.Icc a 1))
    (hderiv : ∀ s ∈ Set.Ioo a 1, HasDerivAt q (q' s) s)
    (h1 : q 1 = 0) :
    (∫ s in a..1, q s ^ 2) ≤ 4 * ∫ s in a..1, q' s ^ 2 := by
  have hpt : ∀ s ∈ Set.Icc a 1, q s ^ 2 ≤ 2 * ∫ τ in a..1, q' τ ^ 2 := by
    intro s hs
    have hftc : (∫ τ in s..1, q' τ) = q 1 - q s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
        (hq_cont.mono (Set.Icc_subset_Icc_left hs.1))
        (fun τ hτ => hderiv τ ⟨lt_of_le_of_lt hs.1 hτ.1, hτ.2⟩)
        (intervalIntegrable_of_continuousOn_Icc hs.2
          (hq'_cont.mono (Set.Icc_subset_Icc_left hs.1)))
    rw [h1, zero_sub] at hftc
    have hsq_eq : q s ^ 2 = (∫ τ in s..1, q' τ) ^ 2 := by rw [hftc]; ring
    rw [hsq_eq]
    have hcs := intervalIntegral_sq_le hs.2 (hq'_cont.mono (Set.Icc_subset_Icc_left hs.1))
    have hq'2 : ContinuousOn (fun τ => q' τ ^ 2) (Set.Icc a 1) := hq'_cont.pow 2
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc hs.1 (hq'2.mono (Set.Icc_subset_Icc_right hs.2)))
      (intervalIntegrable_of_continuousOn_Icc hs.2 (hq'2.mono (Set.Icc_subset_Icc_left hs.1)))
    have hnn1 : 0 ≤ ∫ τ in a..s, q' τ ^ 2 :=
      intervalIntegral.integral_nonneg hs.1 fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ τ in s..1, q' τ ^ 2 :=
      intervalIntegral.integral_nonneg hs.2 fun _ _ => sq_nonneg _
    have hlen : 1 - s ≤ 2 := by linarith [hs.1, ha]
    nlinarith [hcs, hsp, hnn1, hnn2, hlen]
  have hm := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_of_continuousOn_Icc hab (hq_cont.pow 2))
    (intervalIntegrable_const (c := 2 * ∫ τ in a..1, q' τ ^ 2)) hpt
  change (∫ s in a..1, q s ^ 2) ≤ ∫ _ in a..1, (2 * ∫ τ in a..1, q' τ ^ 2) at hm
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hnn : 0 ≤ ∫ τ in a..1, q' τ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hlen : 1 - a ≤ 2 := by linarith [ha]
  nlinarith [hm, hnn, hlen]

private lemma axial_curl_1d_energy_delta
    {ψ ψ' ψ'' : ℝ → ℝ} {g g' : Fin 3 → ℝ → ℝ} {M₂ M_g : ℝ}
    (hM₂ : 0 ≤ M₂) (hMg : 0 ≤ M_g)
    (hψ_c : ContinuousOn ψ (Set.Icc (-1 : ℝ) 1))
    (hψ'_c : ContinuousOn ψ' (Set.Icc (-1 : ℝ) 1))
    (hψ''_c : ContinuousOn ψ'' (Set.Icc (-1 : ℝ) 1))
    (hg_c : ∀ k, ContinuousOn (g k) (Set.Icc (-1 : ℝ) 1))
    (hg'_c : ∀ k, ContinuousOn (g' k) (Set.Icc (-1 : ℝ) 1))
    (hd_ψ : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt ψ (ψ' s) s)
    (hd_ψ' : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt ψ' (ψ'' s) s)
    (hd_g : ∀ k, ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (g k) (g' k s) s)
    (hψ_n1 : ψ (-1) = 0) (hψ'_n1 : ψ' (-1) = 0) (hψ_1 : ψ 1 = 0)
    (hg_n1 : ∀ k, g k (-1) = 0)
    (hB_ψ'' : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |ψ'' s| ≤ M₂)
    (hB_g' : ∀ k, ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g' k s| ≤ (1 + s) * M_g)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let q : ℝ → ℝ := fun s => ψ s / (1 + s)
    let q' : ℝ → ℝ := fun s => ((1 + s) * ψ' s - ψ s) / (1 + s) ^ 2
    let I_lhs := ∫ s in (-1 + δ : ℝ)..1,
      (((1 + s) * (1 - s ^ 2) * ψ'' s + 2 * (1 + s) * ψ' s - 2 * ψ s) * q' s / (1 + s) ^ 2 +
        ∑ k : Fin 3, (g k s * g' k s / (1 + s) ^ 2 - g k s ^ 2 / (1 + s) ^ 3))
    (∫ s in (-1 + δ : ℝ)..1, (4 - s) * q' s ^ 2) - (4 * M₂ ^ 2 + 3 * M_g ^ 2) * δ ≤ I_lhs ∧
    (∫ s in (-1 + δ : ℝ)..1, q s ^ 2) ≤ 4 * (∫ s in (-1 + δ : ℝ)..1, q' s ^ 2) ∧
    (∫ s in (-1 + δ : ℝ)..1, ψ s ^ 2) ≤ 16 * (∫ s in (-1 + δ : ℝ)..1, q' s ^ 2) ∧
    (∫ s in (-1 + δ : ℝ)..1, ψ' s ^ 2) ≤ 16 * (∫ s in (-1 + δ : ℝ)..1, q' s ^ 2) := by
  intro q q' I_lhs
  have hab : -1 + δ ≤ (1 : ℝ) := by linarith
  have hsub : Set.Icc (-1 + δ : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
    Set.Icc_subset_Icc_left (by linarith)
  have h1ps_ne : ∀ s ∈ Set.Icc (-1 + δ : ℝ) 1, (1 + s : ℝ) ≠ 0 :=
    fun s hs => ne_of_gt (by linarith [hs.1])
  have h1ps2_ne : ∀ s ∈ Set.Icc (-1 + δ : ℝ) 1, ((1 + s : ℝ) ^ 2) ≠ 0 :=
    fun s hs => pow_ne_zero 2 (h1ps_ne s hs)
  have h1ps3_ne : ∀ s ∈ Set.Icc (-1 + δ : ℝ) 1, ((1 + s : ℝ) ^ 3) ≠ 0 :=
    fun s hs => pow_ne_zero 3 (h1ps_ne s hs)
  have hq_c : ContinuousOn q (Set.Icc (-1 + δ : ℝ) 1) :=
    (hψ_c.mono hsub).div (continuousOn_const.add continuous_id.continuousOn) h1ps_ne
  have hq'_c : ContinuousOn q' (Set.Icc (-1 + δ : ℝ) 1) :=
    (((continuousOn_const.add continuous_id.continuousOn).mul (hψ'_c.mono hsub)).sub
      (hψ_c.mono hsub)).div ((continuousOn_const.add continuous_id.continuousOn).pow 2) h1ps2_ne
  have hd_q : ∀ s ∈ Set.Ioo (-1 + δ : ℝ) 1, HasDerivAt q (q' s) s := by
    intro s hs
    have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hne : 1 + s ≠ 0 := ne_of_gt (by linarith [hs.1])
    have hd1 : HasDerivAt (fun τ => 1 + τ) 1 s := by
      simpa using (hasDerivAt_id' s).const_add (1 : ℝ)
    convert (hd_ψ s hs_oo).div hd1 hne using 1
    dsimp [q']; ring
  let E : ℝ → ℝ := fun s =>
    (1 / 2 : ℝ) * (1 - s ^ 2) * q' s ^ 2 + ∑ k : Fin 3, g k s ^ 2 / (2 * (1 + s) ^ 2)
  let F_lhs : ℝ → ℝ := fun s =>
    ((1 + s) * (1 - s ^ 2) * ψ'' s + 2 * (1 + s) * ψ' s - 2 * ψ s) * q' s / (1 + s) ^ 2 +
      ∑ k : Fin 3, (g k s * g' k s / (1 + s) ^ 2 - g k s ^ 2 / (1 + s) ^ 3)
  let E' : ℝ → ℝ := fun s => F_lhs s - (4 - s) * q' s ^ 2
  have hE_c : ContinuousOn E (Set.Icc (-1 + δ : ℝ) 1) := by
    refine ((continuousOn_const.mul (continuousOn_const.sub (continuous_id.pow 2).continuousOn)).mul
      (hq'_c.pow 2)).add (continuousOn_finsetSum _ fun k _ => ?_)
    exact ((hg_c k).mono hsub |>.pow 2).div
      (continuousOn_const.mul ((continuousOn_const.add continuous_id.continuousOn).pow 2))
      fun s hs => mul_ne_zero two_ne_zero (h1ps2_ne s hs)
  have hFlhs_c : ContinuousOn F_lhs (Set.Icc (-1 + δ : ℝ) 1) := by
    refine (((((((continuousOn_const.add continuous_id.continuousOn).mul
        (continuousOn_const.sub (continuous_id.pow 2).continuousOn)).mul (hψ''_c.mono hsub)).add
      ((continuousOn_const.mul (continuousOn_const.add continuous_id.continuousOn)).mul
        (hψ'_c.mono hsub))).sub (continuousOn_const.mul (hψ_c.mono hsub))).mul hq'_c).div
      ((continuousOn_const.add continuous_id.continuousOn).pow 2) h1ps2_ne).add
      (continuousOn_finsetSum _ fun k _ => ?_)
    exact ((((hg_c k).mono hsub).mul ((hg'_c k).mono hsub)).div
        ((continuousOn_const.add continuous_id.continuousOn).pow 2) h1ps2_ne).sub
      ((((hg_c k).mono hsub).pow 2).div
        ((continuousOn_const.add continuous_id.continuousOn).pow 3) h1ps3_ne)
  have hE'_c : ContinuousOn E' (Set.Icc (-1 + δ : ℝ) 1) :=
    hFlhs_c.sub ((continuousOn_const.sub continuous_id.continuousOn).mul (hq'_c.pow 2))
  have hd_E : ∀ s ∈ Set.Ioo (-1 + δ : ℝ) 1, HasDerivAt E (E' s) s := by
    intro s hs
    have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hne : 1 + s ≠ 0 := ne_of_gt (by linarith [hs.1])
    have hd_1ps : HasDerivAt (fun τ => 1 + τ) 1 s := by
      simpa using (hasDerivAt_id' s).const_add (1 : ℝ)
    -- Derivative of q' s = ((1+s) ψ' s - ψ s) / (1+s)^2:
    have hd_num_q' : HasDerivAt (fun τ => (1 + τ) * ψ' τ - ψ τ) ((1 + s) * ψ'' s) s := by
      have h1 := (hd_1ps.mul (hd_ψ' s hs_oo)).sub (hd_ψ s hs_oo)
      convert h1 using 1; ring
    have hd_den2 : HasDerivAt (fun τ => (1 + τ) ^ 2) (2 * (1 + s)) s := by
      convert hd_1ps.pow 2 using 1; ring
    have hd_q' : HasDerivAt q'
        (((1 + s) * ψ'' s * (1 + s) ^ 2 - ((1 + s) * ψ' s - ψ s) * (2 * (1 + s))) /
          ((1 + s) ^ 2) ^ 2) s :=
      hd_num_q'.div hd_den2 (pow_ne_zero 2 hne)
    have hd_part1 : HasDerivAt (fun τ => (1 / 2 : ℝ) * (1 - τ ^ 2) * q' τ ^ 2)
        (-s * q' s ^ 2 + (1 - s ^ 2) * q' s *
          (((1 + s) * ψ'' s * (1 + s) ^ 2 - ((1 + s) * ψ' s - ψ s) * (2 * (1 + s))) /
            ((1 + s) ^ 2) ^ 2)) s := by
      have hw : HasDerivAt (fun τ => (1 / 2 : ℝ) * (1 - τ ^ 2)) (-s) s := by
        have h := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).pow 2)).const_mul (1 / 2 : ℝ)
        convert h using 1; ring
      have hq2 : HasDerivAt (fun τ => q' τ ^ 2)
          (2 * q' s * (((1 + s) * ψ'' s * (1 + s) ^ 2 - ((1 + s) * ψ' s - ψ s) * (2 * (1 + s))) /
            ((1 + s) ^ 2) ^ 2)) s := by
        convert hd_q'.pow 2 using 1; ring
      convert hw.mul hq2 using 1; ring
    have hd_part2 : HasDerivAt (fun τ => ∑ k : Fin 3, g k τ ^ 2 / (2 * (1 + τ) ^ 2))
        (∑ k : Fin 3, (g k s * g' k s / (1 + s) ^ 2 - g k s ^ 2 / (1 + s) ^ 3)) s := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hnum : HasDerivAt (fun τ => g k τ ^ 2) (2 * g k s * g' k s) s := by
        convert (hd_g k s hs_oo).pow 2 using 1; ring
      have hden : HasDerivAt (fun τ => 2 * (1 + τ) ^ 2) (4 * (1 + s)) s := by
        convert hd_den2.const_mul 2 using 1; ring
      have hdiv := hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))
      refine hdiv.congr_deriv ?_
      field_simp [hne]; try ring
    refine (hd_part1.add hd_part2).congr_deriv ?_
    dsimp [E', F_lhs, q']
    field_simp [hne]; try ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hE_c hd_E
    (intervalIntegrable_of_continuousOn_Icc hab hE'_c)
  have hE1_nn : 0 ≤ E 1 := by
    dsimp [E]
    have h0 : (1 / 2 : ℝ) * (1 - 1 ^ 2) * q' 1 ^ 2 = 0 := by ring
    rw [h0, zero_add]
    exact Finset.sum_nonneg fun k _ => by positivity
  -- Bound E (-1 + δ):
  have hE_δ : E (-1 + δ) ≤ (4 * M₂ ^ 2 + 3 * M_g ^ 2) * δ := by
    have hs_δ : -1 + δ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1p_δ : 1 + (-1 + δ) = δ := by ring
    have hψ_δ := abs_le_sq_one_add_mul_1d hM₂ hψ_c hψ'_c hψ''_c hd_ψ hd_ψ' hψ_n1 hψ'_n1 hB_ψ''
      (-1 + δ) hs_δ
    have hψ'_δ := abs_le_one_add_mul_1d hM₂ hψ'_c hψ''_c hd_ψ' hψ'_n1 hB_ψ'' (-1 + δ) hs_δ
    rw [h1p_δ] at hψ_δ hψ'_δ
    have hq'_δ : |q' (-1 + δ)| ≤ 2 * M₂ := by
      dsimp [q']; rw [h1p_δ, abs_div, abs_of_pos (sq_pos_of_pos hδ0), div_le_iff₀ (sq_pos_of_pos hδ0)]
      have htri : |δ * ψ' (-1 + δ) - ψ (-1 + δ)| ≤ δ * |ψ' (-1 + δ)| + |ψ (-1 + δ)| := by
        calc |δ * ψ' (-1 + δ) - ψ (-1 + δ)|
            ≤ |δ * ψ' (-1 + δ)| + |ψ (-1 + δ)| := abs_sub _ _
          _ = δ * |ψ' (-1 + δ)| + |ψ (-1 + δ)| := by rw [abs_mul, abs_of_pos hδ0]
      nlinarith
    have hterm1 : (1 / 2 : ℝ) * (1 - (-1 + δ) ^ 2) * q' (-1 + δ) ^ 2 ≤ 4 * M₂ ^ 2 * δ := by
      have hq'2 : q' (-1 + δ) ^ 2 ≤ (2 * M₂) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq'_δ 2
      have hw_le : (1 / 2 : ℝ) * (1 - (-1 + δ) ^ 2) ≤ δ := by nlinarith [sq_nonneg δ]
      have hw_nn : 0 ≤ (1 / 2 : ℝ) * (1 - (-1 + δ) ^ 2) := by nlinarith
      calc (1 / 2 : ℝ) * (1 - (-1 + δ) ^ 2) * q' (-1 + δ) ^ 2
          ≤ (1 / 2 : ℝ) * (1 - (-1 + δ) ^ 2) * (2 * M₂) ^ 2 :=
            mul_le_mul_of_nonneg_left hq'2 hw_nn
        _ ≤ δ * (2 * M₂) ^ 2 := mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
        _ = 4 * M₂ ^ 2 * δ := by ring
    have hterm2 : (∑ k : Fin 3, g k (-1 + δ) ^ 2 / (2 * (1 + (-1 + δ)) ^ 2)) ≤ 3 * M_g ^ 2 * δ := by
      have hk_le : ∀ k : Fin 3, g k (-1 + δ) ^ 2 / (2 * (1 + (-1 + δ)) ^ 2) ≤ M_g ^ 2 * δ := by
        intro k
        have hgk_ftc : (∫ τ in (-1 : ℝ)..(-1 + δ), g' k τ) = g k (-1 + δ) - g k (-1) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
            ((hg_c k).mono (Set.Icc_subset_Icc_right (by linarith)))
            (fun τ hτ => hd_g k τ ⟨hτ.1, by linarith [hτ.2]⟩)
            (intervalIntegrable_of_continuousOn_Icc (by linarith)
              ((hg'_c k).mono (Set.Icc_subset_Icc_right (by linarith))))
        rw [hg_n1 k, sub_zero] at hgk_ftc
        have hgk_abs : |g k (-1 + δ)| ≤ δ ^ 2 * M_g := by
          rw [← hgk_ftc]
          have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := g' k)
            (by linarith : (-1 : ℝ) ≤ -1 + δ)
          have h2 := intervalIntegral.integral_mono_on (by linarith : (-1 : ℝ) ≤ -1 + δ)
            (intervalIntegrable_of_continuousOn_Icc (by linarith)
              ((hg'_c k).abs.mono (Set.Icc_subset_Icc_right (by linarith))))
            (intervalIntegrable_const (c := δ * M_g))
            fun τ hτ => le_trans (hB_g' k τ ⟨hτ.1, by linarith [hτ.2]⟩)
              (mul_le_mul_of_nonneg_right (by linarith [hτ.2]) hMg)
          rw [intervalIntegral.integral_const, smul_eq_mul] at h2
          calc |∫ τ in (-1 : ℝ)..(-1 + δ), g' k τ|
              ≤ (-1 + δ - -1) * (δ * M_g) := le_trans h1 h2
            _ = δ ^ 2 * M_g := by ring
        rw [h1p_δ, div_le_iff₀ (by positivity : 0 < 2 * δ ^ 2)]
        have hsq : g k (-1 + δ) ^ 2 ≤ (δ ^ 2 * M_g) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgk_abs 2
        have hpow : δ ^ 4 ≤ 2 * δ ^ 3 := by nlinarith [pow_pos hδ0 3]
        nlinarith [hsq, hpow, sq_nonneg M_g]
      rw [Fin.sum_univ_three]
      linarith [hk_le 0, hk_le 1, hk_le 2]
    dsimp [E]
    linarith
  have hi_F : IntervalIntegrable F_lhs volume (-1 + δ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hab hFlhs_c
  have hi_4q : IntervalIntegrable (fun s => (4 - s) * q' s ^ 2) volume (-1 + δ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hab
      ((continuousOn_const.sub continuous_id.continuousOn).mul (hq'_c.pow 2))
  change (∫ s in (-1 + δ : ℝ)..1, (F_lhs s - (4 - s) * q' s ^ 2)) = E 1 - E (-1 + δ) at hftc
  rw [intervalIntegral.integral_sub hi_F hi_4q] at hftc
  have hpoin := poincare_from_one_subinterval (by linarith) hab hq_c hq'_c hd_q
    (by dsimp [q]; rw [hψ_1, zero_div])
  have hψ_le : (∫ s in (-1 + δ : ℝ)..1, ψ s ^ 2) ≤ 4 * ∫ s in (-1 + δ : ℝ)..1, q s ^ 2 := by
    have hm := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_of_continuousOn_Icc hab ((hψ_c.mono hsub).pow 2))
      ((intervalIntegrable_of_continuousOn_Icc hab (hq_c.pow 2)).const_mul 4)
      fun s hs => show ψ s ^ 2 ≤ 4 * q s ^ 2 by
        have hne := h1ps_ne s hs
        have hEq : ψ s ^ 2 = (1 + s) ^ 2 * q s ^ 2 := by dsimp [q]; field_simp [hne]
        have h1ps2 : (1 + s) ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2, hδ0]
        rw [hEq]; exact mul_le_mul_of_nonneg_right h1ps2 (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm
  have hψ'_le : (∫ s in (-1 + δ : ℝ)..1, ψ' s ^ 2) ≤
      8 * (∫ s in (-1 + δ : ℝ)..1, q' s ^ 2) + 2 * (∫ s in (-1 + δ : ℝ)..1, q s ^ 2) := by
    have hi1 : IntervalIntegrable (fun s => 8 * q' s ^ 2) volume (-1 + δ) 1 :=
      (intervalIntegrable_of_continuousOn_Icc hab (hq'_c.pow 2)).const_mul 8
    have hi2 : IntervalIntegrable (fun s => 2 * q s ^ 2) volume (-1 + δ) 1 :=
      (intervalIntegrable_of_continuousOn_Icc hab (hq_c.pow 2)).const_mul 2
    have hm := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_of_continuousOn_Icc hab ((hψ'_c.mono hsub).pow 2))
      (hi1.add hi2)
      fun s hs => show ψ' s ^ 2 ≤ 8 * q' s ^ 2 + 2 * q s ^ 2 by
        have hne := h1ps_ne s hs
        have hEq : ψ' s = (1 + s) * q' s + q s := by dsimp [q, q']; field_simp [hne]; ring
        have h1ps2 : (1 + s) ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2, hδ0]
        rw [hEq]
        have h2 : ((1 + s) * q' s + q s) ^ 2 ≤ 2 * ((1 + s) ^ 2 * q' s ^ 2) + 2 * q s ^ 2 := by
          nlinarith [sq_nonneg ((1 + s) * q' s - q s)]
        nlinarith [sq_nonneg (q' s)]
    change (∫ s in (-1 + δ : ℝ)..1, ψ' s ^ 2) ≤
        ∫ s in (-1 + δ : ℝ)..1, (8 * q' s ^ 2 + 2 * q s ^ 2) at hm
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    exact hm
  refine ⟨?_, hpoin, by linarith, by linarith⟩
  dsimp [I_lhs, F_lhs] at hftc ⊢
  linarith

private lemma axial_curl_1d_grad_ibp_delta
    {ψ ψ' ψ'' : ℝ → ℝ} {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hψ_c : ContinuousOn ψ (Set.Icc (-1 : ℝ) 1))
    (hψ'_c : ContinuousOn ψ' (Set.Icc (-1 : ℝ) 1))
    (hψ''_c : ContinuousOn ψ'' (Set.Icc (-1 : ℝ) 1))
    (hd_ψ : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt ψ (ψ' s) s)
    (hd_ψ' : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt ψ' (ψ'' s) s)
    (hψ_n1 : ψ (-1) = 0) (hψ_1 : ψ 1 = 0)
    (hB_ψ' : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |ψ' s| ≤ M₁)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    -(∫ s in (-1 + δ : ℝ)..1,
      ((1 + s) * (1 - s ^ 2) * ψ'' s + 2 * (1 + s) * ψ' s - 2 * ψ s) *
        (ψ s / (1 + s)) / (1 + s)) ≤
      3 * M₁ ^ 2 * δ + (∫ s in (-1 + δ : ℝ)..1, ψ s ^ 2) +
        3 * (∫ s in (-1 + δ : ℝ)..1, ψ' s ^ 2) +
        4 * (∫ s in (-1 + δ : ℝ)..1, (ψ s / (1 + s)) ^ 2) := by
  let q : ℝ → ℝ := fun s => ψ s / (1 + s)
  have hab : -1 + δ ≤ (1 : ℝ) := by linarith
  have hsub : Set.Icc (-1 + δ : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
    Set.Icc_subset_Icc_left (by linarith)
  have h1ps_ne : ∀ s ∈ Set.Icc (-1 + δ : ℝ) 1, (1 + s : ℝ) ≠ 0 :=
    fun s hs => ne_of_gt (by linarith [hs.1])
  have hq_c : ContinuousOn q (Set.Icc (-1 + δ : ℝ) 1) :=
    (hψ_c.mono hsub).div (continuousOn_const.add continuous_id.continuousOn) h1ps_ne
  let B : ℝ → ℝ := fun s => (1 - s) * ψ' s * ψ s
  let B' : ℝ → ℝ := fun s =>
    (1 - s) * ψ'' s * ψ s - ψ' s * ψ s + (1 - s) * ψ' s ^ 2
  have hB_c : ContinuousOn B (Set.Icc (-1 + δ : ℝ) 1) :=
    ((continuousOn_const.sub continuous_id.continuousOn).mul (hψ'_c.mono hsub)).mul
      (hψ_c.mono hsub)
  have hB'_c : ContinuousOn B' (Set.Icc (-1 + δ : ℝ) 1) :=
    ((((continuousOn_const.sub continuous_id.continuousOn).mul (hψ''_c.mono hsub)).mul
        (hψ_c.mono hsub)).sub ((hψ'_c.mono hsub).mul (hψ_c.mono hsub))).add
      ((continuousOn_const.sub continuous_id.continuousOn).mul ((hψ'_c.mono hsub).pow 2))
  have hd_B : ∀ s ∈ Set.Ioo (-1 + δ : ℝ) 1, HasDerivAt B (B' s) s := by
    intro s hs
    have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hw : HasDerivAt (fun τ => 1 - τ) (-1) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s) using 1; ring
    have h1 := (hw.mul (hd_ψ' s hs_oo)).mul (hd_ψ s hs_oo)
    refine h1.congr_deriv ?_
    dsimp [B']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hB_c hd_B
    (intervalIntegrable_of_continuousOn_Icc hab hB'_c)
  have hB1 : B 1 = 0 := by simp [B, hψ_1]
  have hB_δ : |B (-1 + δ)| ≤ 3 * M₁ ^ 2 * δ := by
    have hs_δ : -1 + δ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hψ_δ := abs_le_one_add_mul_1d hM₁ hψ_c hψ'_c hd_ψ hψ_n1 hB_ψ' (-1 + δ) hs_δ
    have hψ'_δ := hB_ψ' (-1 + δ) hs_δ
    have h1p : 1 + (-1 + δ) = δ := by ring
    rw [h1p] at hψ_δ
    have hw_abs : |1 - (-1 + δ)| ≤ 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have habs_eq : |B (-1 + δ)| = |1 - (-1 + δ)| * |ψ' (-1 + δ)| * |ψ (-1 + δ)| := by
      dsimp [B]; rw [abs_mul, abs_mul]
    have hp1 : |1 - (-1 + δ)| * |ψ' (-1 + δ)| * |ψ (-1 + δ)| ≤ 2 * M₁ * (δ * M₁) := by
      have h12 : |1 - (-1 + δ)| * |ψ' (-1 + δ)| ≤ 2 * M₁ :=
        mul_le_mul hw_abs hψ'_δ (abs_nonneg _) (by norm_num)
      exact mul_le_mul h12 hψ_δ (abs_nonneg _) (by positivity)
    rw [habs_eq]
    nlinarith [hp1, hδ0, sq_nonneg M₁]
  let G_int : ℝ → ℝ := fun s =>
    ((1 + s) * (1 - s ^ 2) * ψ'' s + 2 * (1 + s) * ψ' s - 2 * ψ s) * q s / (1 + s)
  have hG_c : ContinuousOn G_int (Set.Icc (-1 + δ : ℝ) 1) :=
    (((((((continuousOn_const.add continuous_id.continuousOn).mul
        (continuousOn_const.sub (continuous_id.pow 2).continuousOn)).mul (hψ''_c.mono hsub)).add
      ((continuousOn_const.mul (continuousOn_const.add continuous_id.continuousOn)).mul
        (hψ'_c.mono hsub))).sub (continuousOn_const.mul (hψ_c.mono hsub))).mul hq_c).div
      (continuousOn_const.add continuous_id.continuousOn) h1ps_ne)
  have hi_B' : IntervalIntegrable B' volume (-1 + δ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hab hB'_c
  have hi_ψ2 : IntervalIntegrable (fun s => ψ s ^ 2) volume (-1 + δ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hab ((hψ_c.mono hsub).pow 2)
  have hi_3ψ'2 : IntervalIntegrable (fun s => 3 * ψ' s ^ 2) volume (-1 + δ) 1 :=
    (intervalIntegrable_of_continuousOn_Icc hab ((hψ'_c.mono hsub).pow 2)).const_mul 3
  have hi_4q2 : IntervalIntegrable (fun s => 4 * q s ^ 2) volume (-1 + δ) 1 :=
    (intervalIntegrable_of_continuousOn_Icc hab (hq_c.pow 2)).const_mul 4
  have hpt_le : ∀ s ∈ Set.Icc (-1 + δ : ℝ) 1,
      B' s - (ψ s ^ 2 + 3 * ψ' s ^ 2 + 4 * q s ^ 2) ≤ G_int s := by
    intro s hs
    have hne := h1ps_ne s hs
    have hs_all : s ∈ Set.Icc (-1 : ℝ) 1 := hsub hs
    have hident : G_int s - B' s =
        ψ' s * ψ s - (1 - s) * ψ' s ^ 2 + 2 * ψ' s * q s - 2 * q s ^ 2 := by
      dsimp [G_int, B', q]; field_simp [hne]; try ring
    have h1ms : 1 - s ≤ 2 := by linarith [hs_all.1]
    nlinarith [hident, h1ms, sq_nonneg (ψ' s), sq_nonneg (ψ s), sq_nonneg (ψ' s + ψ s),
      sq_nonneg (ψ' s + 2 * q s)]
  have hm := intervalIntegral.integral_mono_on hab
    (hi_B'.sub ((hi_ψ2.add hi_3ψ'2).add hi_4q2))
    (intervalIntegrable_of_continuousOn_Icc hab hG_c) hpt_le
  change (∫ s in (-1 + δ : ℝ)..1, (B' s - ((ψ s ^ 2 + 3 * ψ' s ^ 2) + 4 * q s ^ 2))) ≤
      ∫ s in (-1 + δ : ℝ)..1, G_int s at hm
  rw [intervalIntegral.integral_sub hi_B' ((hi_ψ2.add hi_3ψ'2).add hi_4q2),
    intervalIntegral.integral_add (hi_ψ2.add hi_3ψ'2) hi_4q2,
    intervalIntegral.integral_add hi_ψ2 hi_3ψ'2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  have hB_low : -(3 * M₁ ^ 2 * δ) ≤ B 1 - B (-1 + δ) := by
    rw [hB1]; linarith [(abs_le.mp hB_δ).2]
  dsimp [G_int] at hm
  linarith [hftc, hm, hB_low]

private lemma sphereAvg_const_val (c s : ℝ) : sphereAvg (fun _ _ _ => c) s = 2 * c := by
  unfold sphereAvg azimuthalAvg
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [Real.pi_ne_zero]
  ring

private lemma subinterval_sphereAvg_le_of_fiber_le_add_const {a K : ℝ}
    (ha : -1 ≤ a) (hab : a ≤ 1)
    {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2)
      ((Set.Icc a 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hG : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      ((Set.Icc a 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hfib : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc 0 (2 * Real.pi),
      (∫ s in a..1, F s u φ) ≤ (∫ s in a..1, G s u φ) + K) :
    (∫ s in a..1, sphereAvg F s) ≤ (∫ s in a..1, sphereAvg G s) + 2 * K := by
  have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
  have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [integral_sphereAvg_swap_subinterval ha hab le_rfl hF,
    integral_sphereAvg_swap_subinterval ha hab le_rfl hG]
  have hFi : ContinuousOn (fun q : ℝ × ℝ => ∫ s in a..1, F s q.1 q.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_parametric_intervalIntegral (f := fun (q : ℝ × ℝ) s => F s q.1 q.2) hab
      (hF.comp ((continuous_snd.prodMk (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
        fun p hp => ⟨⟨hp.2, hp.1.1⟩, hp.1.2⟩)
  have hGi : ContinuousOn (fun q : ℝ × ℝ => ∫ s in a..1, G s q.1 q.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_parametric_intervalIntegral (f := fun (q : ℝ × ℝ) s => G s q.1 q.2) hab
      (hG.comp ((continuous_snd.prodMk (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
        fun p hp => ⟨⟨hp.2, hp.1.1⟩, hp.1.2⟩)
  have hi_u_F : IntervalIntegrable
      (fun u => (1 / (2 * Real.pi)) * ∫ φ in 0..(2 * Real.pi), ∫ s in a..1, F s u φ)
      volume (-1 : ℝ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hle_u
      (continuousOn_const.mul
        (continuousOn_parametric_intervalIntegral
          (f := fun u φ => ∫ s in a..1, F s u φ) hle_phi hFi))
  have hi_u_G : IntervalIntegrable
      (fun u => (1 / (2 * Real.pi)) * ∫ φ in 0..(2 * Real.pi), ∫ s in a..1, G s u φ)
      volume (-1 : ℝ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hle_u
      (continuousOn_const.mul
        (continuousOn_parametric_intervalIntegral
          (f := fun u φ => ∫ s in a..1, G s u φ) hle_phi hGi))
  have hi_u_K : IntervalIntegrable (fun _ : ℝ => K) volume (-1 : ℝ) 1 :=
    intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on hle_u hi_u_F (hi_u_G.add hi_u_K) fun u hu => by
    have hi_phi_F : IntervalIntegrable (fun φ => ∫ s in a..1, F s u φ) volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_continuousOn_Icc hle_phi
        (hFi.comp ((continuous_const (y := u)).prodMk continuous_id).continuousOn
          fun _ hφ => ⟨hu, hφ⟩)
    have hi_phi_G : IntervalIntegrable (fun φ => ∫ s in a..1, G s u φ) volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_continuousOn_Icc hle_phi
        (hGi.comp ((continuous_const (y := u)).prodMk continuous_id).continuousOn
          fun _ hφ => ⟨hu, hφ⟩)
    have hm_phi := intervalIntegral.integral_mono_on hle_phi hi_phi_F
      (hi_phi_G.add intervalIntegrable_const) (fun φ hφ => hfib u hu φ hφ)
    change (∫ φ in 0..(2 * Real.pi), ∫ s in a..1, F s u φ) ≤
        ∫ φ in 0..(2 * Real.pi), ((∫ s in a..1, G s u φ) + K) at hm_phi
    rw [intervalIntegral.integral_add hi_phi_G intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm_phi
    have hmul := mul_le_mul_of_nonneg_left hm_phi (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    have hK_eq : (1 / (2 * Real.pi)) * (2 * Real.pi * K) = K := by
      field_simp [Real.pi_ne_zero]
    linarith
  change (∫ u in (-1 : ℝ)..1,
      (1 / (2 * Real.pi)) * ∫ φ in 0..(2 * Real.pi), ∫ s in a..1, F s u φ) ≤
    ∫ u in (-1 : ℝ)..1,
      (((1 / (2 * Real.pi)) * ∫ φ in 0..(2 * Real.pi), ∫ s in a..1, G s u φ) + K) at hm
  rw [intervalIntegral.integral_add hi_u_G hi_u_K,
    intervalIntegral.integral_const, smul_eq_mul] at hm
  unfold azimuthalAvg
  linarith

private lemma subinterval_sphereAvg_le_of_fiber_le {a : ℝ} (ha : -1 ≤ a) (hab : a ≤ 1)
    {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2)
      ((Set.Icc a 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hG : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      ((Set.Icc a 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hfib : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc 0 (2 * Real.pi),
      (∫ s in a..1, F s u φ) ≤ ∫ s in a..1, G s u φ) :
    (∫ s in a..1, sphereAvg F s) ≤ ∫ s in a..1, sphereAvg G s := by
  simpa using subinterval_sphereAvg_le_of_fiber_le_add_const (K := 0) ha hab hF hG
    fun u hu φ hφ => by simpa using hfib u hu φ hφ

private lemma contOnSub_of_contOnCube {a : ℝ} (ha : -1 ≤ a) {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2)
      ((Set.Icc a 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
  hF.comp continuous_id.continuousOn fun _ hp => ⟨⟨⟨le_trans ha hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩

private lemma contOnCube_inv_pow_max_one_add {δ : ℝ} (hδ0 : 0 < δ) (n : ℕ) :
    ContOnCube (fun t _ _ => (1 : ℝ) / max (1 + t) δ ^ n) :=
  continuousOn_const.div
    (((continuousOn_const.add (continuous_fst.comp continuous_fst).continuousOn).sup
      continuousOn_const).pow n)
    fun _ _ => pow_ne_zero n (ne_of_gt (lt_of_lt_of_le hδ0 (le_max_right _ _)))

theorem w1_axial_curl_wave_energy {Ψ : Spacetime4 → ℝ} {M_c : ℝ} (hMc : 0 ≤ M_c)
    (hΨ : ContDiffOn ℝ 3 Ψ SelfSimilarDoubleCone)
    (hIn0 : ∀ x ∈ IncomingNullCone, Ψ x = 0)
    (hIn1 : ∀ x ∈ IncomingNullCone, dtWithin Ψ x = 0)
    (hOut0 : ∀ x ∈ OutgoingNullCone, Ψ x = 0)
    (hEq : ∀ x ∈ UnitRadiusDoubleConeSlice,
      |(1 + x 0) * (1 - x 0 ^ 2) * dt2Within Ψ x + 2 * (1 + x 0) * dtWithin Ψ x -
        2 * Ψ x - (1 + x 0) * sphereLapWithin Ψ x| ≤ (1 + x 0) ^ 2 * M_c) :
    w1L2Sq Ψ ≤ 16 * M_c ^ 2 ∧
    w1L2Sq (dtWithin Ψ) ≤ 16 * M_c ^ 2 ∧
    (∀ m : Fin 3, w1L2Sq (so3DerivWithin m Ψ) ≤ 176 * M_c ^ 2) := by
  have hΨ2 : ContDiffOn ℝ 2 Ψ SelfSimilarDoubleCone := hΨ.of_le (by norm_num)
  have hΨ1 : ContDiffOn ℝ 1 Ψ SelfSimilarDoubleCone := hΨ.of_le (by norm_num)
  have hdt2 : ContDiffOn ℝ 2 (dtWithin Ψ) SelfSimilarDoubleCone := contDiffOn_dtWithin (n := 2) hΨ
  have hdt1 : ContDiffOn ℝ 1 (dtWithin Ψ) SelfSimilarDoubleCone := hdt2.of_le (by norm_num)
  have hd2t1 : ContDiffOn ℝ 1 (dt2Within Ψ) SelfSimilarDoubleCone := contDiffOn_dt2Within (n := 1) hΨ
  have hso3_2 : ∀ k : Fin 3, ContDiffOn ℝ 2 (so3DerivWithin k Ψ) SelfSimilarDoubleCone :=
    fun k => contDiffOn_so3DerivWithin (n := 2) k hΨ
  have hso3_1 : ∀ k : Fin 3, ContDiffOn ℝ 1 (so3DerivWithin k Ψ) SelfSimilarDoubleCone :=
    fun k => (hso3_2 k).of_le (by norm_num)
  obtain ⟨M₁, hM₁_ge1, hdt_rec⟩ := exists_boundedCkWithinRec_of_contDiffOn 0 (hdt1.of_le (by norm_num))
  obtain ⟨M₂, hM₂_ge1, hd2t_rec⟩ := exists_boundedCkWithinRec_of_contDiffOn 0 (hd2t1.of_le (by norm_num))
  choose M_gk hMgk_ge1 hgk2_rec using fun k : Fin 3 =>
    exists_boundedCkWithinRec_of_contDiffOn 0 (contDiffOn_dt2Within (n := 0) (hso3_2 k))
  let M_g : ℝ := M_gk 0 + M_gk 1 + M_gk 2
  have hM₁_nn : 0 ≤ M₁ := by linarith
  have hM₂_nn : 0 ≤ M₂ := by linarith
  have hMg_nn : 0 ≤ M_g := by
    dsimp [M_g]; linarith [hMgk_ge1 0, hMgk_ge1 1, hMgk_ge1 2]
  have hg_in0 : ∀ k : Fin 3, ∀ x ∈ IncomingNullCone, so3DerivWithin k Ψ x = 0 :=
    fun k x hx => so3DerivWithin_eq_zero_on_incomingNullCone k hΨ1 hIn0 hx
  have hg_in1 : ∀ k : Fin 3, ∀ x ∈ IncomingNullCone, dtWithin (so3DerivWithin k Ψ) x = 0 := by
    intro k x hx
    unfold dtWithin
    rw [← so3DerivWithin_comm_dt k hΨ2 x (incomingNullCone_subset_selfSimilarDoubleCone hx)]
    exact so3DerivWithin_eq_zero_on_incomingNullCone k hdt1 hIn1 hx
  have hB_g' : ∀ k : Fin 3, ∀ x ∈ UnitRadiusDoubleConeSlice,
      |dtWithin (so3DerivWithin k Ψ) x| ≤ (1 + x 0) * M_g := by
    intro k x hx
    refine abs_le_one_add_mul_on_unitSlice hMg_nn (contDiffOn_dtWithin (n := 1) (hso3_2 k))
      (fun y _ hy => hg_in1 k y hy) (fun y hy => ?_) x hx
    have hle : M_gk k ≤ M_g := by
      fin_cases k <;> (dsimp [M_g]; linarith [hMgk_ge1 0, hMgk_ge1 1, hMgk_ge1 2])
    exact le_trans ((hgk2_rec k).abs_le hy) hle
  let CΨ := ConeJet1.ofScalar hΨ1
  let Cdt := ConeJet1.ofScalar hdt1
  let Cg : Fin 3 → ConeJet1 (fun _ => 0) := fun k => ConeJet1.ofScalar (hso3_1 k)
  let L_time : Spacetime4 → ℝ := fun x =>
    (1 + x 0) * (1 - x 0 ^ 2) * dt2Within Ψ x + 2 * (1 + x 0) * dtWithin Ψ x - 2 * Ψ x
  let S_ax : Spacetime4 → ℝ := fun x => L_time x - (1 + x 0) * sphereLapWithin Ψ x
  let V_fn : Spacetime4 → ℝ := fun x => (1 + x 0) * dtWithin Ψ x - Ψ x
  have hc0_x0 : ContinuousOn (fun x : Spacetime4 => x 0) SelfSimilarDoubleCone :=
    (contDiffOn_coord 0 0).continuousOn
  have hLtime_c0 : ContinuousOn L_time SelfSimilarDoubleCone :=
    ((((continuousOn_const.add hc0_x0).mul (continuousOn_const.sub (hc0_x0.pow 2))).mul
      hd2t1.continuousOn).add
      ((continuousOn_const.mul (continuousOn_const.add hc0_x0)).mul hdt1.continuousOn)).sub
      (continuousOn_const.mul hΨ1.continuousOn)
  have hSax_c0 : ContinuousOn S_ax SelfSimilarDoubleCone :=
    hLtime_c0.sub ((continuousOn_const.add hc0_x0).mul
      (contDiffOn_sphereLapWithin (n := 0) hΨ2).continuousOn)
  have hV_c0 : ContinuousOn V_fn SelfSimilarDoubleCone :=
    ((continuousOn_const.add hc0_x0).mul hdt1.continuousOn).sub hΨ1.continuousOn
  have hV_c1 : ContDiffOn ℝ 1 V_fn SelfSimilarDoubleCone :=
    ((contDiffOn_const.add (contDiffOn_coord 1 0)).mul hdt1).sub hΨ1
  let C_err : ℝ := 4 * M₂ ^ 2 + 3 * M_g ^ 2
  have hsub_all : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫ s in (-1 + δ : ℝ)..1,
        sphereAvg (fun t u φ => (Ψ (unitRadiusEmbed t u φ) / max (1 + t) δ) ^ 2) s) ≤
        4 * M_c ^ 2 + 8 * C_err * δ ∧
      (∫ s in (-1 + δ : ℝ)..1,
        sphereAvg (fun t u φ => Ψ (unitRadiusEmbed t u φ) ^ 2) s) ≤
        16 * M_c ^ 2 + 32 * C_err * δ ∧
      (∫ s in (-1 + δ : ℝ)..1,
        sphereAvg (fun t u φ => dtWithin Ψ (unitRadiusEmbed t u φ) ^ 2) s) ≤
        16 * M_c ^ 2 + 32 * C_err * δ ∧
      (∀ m : Fin 3,
        (∫ s in (-1 + δ : ℝ)..1,
          sphereAvg (fun t u φ => so3DerivWithin m Ψ (unitRadiusEmbed t u φ) ^ 2) s) ≤
          176 * M_c ^ 2 + (336 * C_err + 12 * M₁ ^ 2) * δ) := by
    intro δ hδ0 hδ1
    have hab : -1 + δ ≤ (1 : ℝ) := by linarith
    have ha : -1 ≤ -1 + δ := by linarith
    have hmax_eq : ∀ s ∈ Set.Icc (-1 + δ : ℝ) 1, max (1 + s) δ = 1 + s :=
      fun s hs => max_eq_left (by linarith [hs.1])
    let Qp : ℝ → ℝ → ℝ → ℝ := fun t u φ => V_fn (unitRadiusEmbed t u φ) / max (1 + t) δ ^ 2
    let Q0 : ℝ → ℝ → ℝ → ℝ := fun t u φ => Ψ (unitRadiusEmbed t u φ) / max (1 + t) δ
    let Fib_lhs : ℝ → ℝ → ℝ → ℝ := fun t u φ =>
      L_time (unitRadiusEmbed t u φ) * Qp t u φ / max (1 + t) δ ^ 2 +
        ∑ k : Fin 3,
          (so3DerivWithin k Ψ (unitRadiusEmbed t u φ) *
              dtWithin (so3DerivWithin k Ψ) (unitRadiusEmbed t u φ) / max (1 + t) δ ^ 2 -
            so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2 / max (1 + t) δ ^ 3)
    let Sax_mult : ℝ → ℝ → ℝ → ℝ := fun t u φ =>
      S_ax (unitRadiusEmbed t u φ) * Qp t u φ / max (1 + t) δ ^ 2
    have hQp_c : ContOnCube Qp := by
      simpa [Qp, div_eq_mul_inv] using
        (ContOnCube.embed hV_c0).mul (contOnCube_inv_pow_max_one_add hδ0 2)
    have hQ0_c : ContOnCube Q0 := by
      simpa [Q0, div_eq_mul_inv] using
        (ContOnCube.embed hΨ1.continuousOn).mul (contOnCube_inv_pow_max_one_add hδ0 1)
    have hFib_c : ContOnCube Fib_lhs := by
      have hp1 : ContOnCube (fun t u φ =>
          L_time (unitRadiusEmbed t u φ) * Qp t u φ / max (1 + t) δ ^ 2) := by
        simpa [div_eq_mul_inv, mul_assoc] using
          ((ContOnCube.embed hLtime_c0).mul hQp_c).mul (contOnCube_inv_pow_max_one_add hδ0 2)
      have hgk_sum : ContOnCube (fun t u φ => ∑ k : Fin 3,
          (so3DerivWithin k Ψ (unitRadiusEmbed t u φ) *
              dtWithin (so3DerivWithin k Ψ) (unitRadiusEmbed t u φ) / max (1 + t) δ ^ 2 -
            so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2 / max (1 + t) δ ^ 3)) := by
        refine continuousOn_finsetSum _ fun k _ => ?_
        have hgk := ContOnCube.embed (hso3_1 k).continuousOn
        have hgk' := ContOnCube.embed (contDiffOn_dtWithin (n := 0) (hso3_1 k)).continuousOn
        have ht1 : ContOnCube (fun t u φ =>
            so3DerivWithin k Ψ (unitRadiusEmbed t u φ) *
              dtWithin (so3DerivWithin k Ψ) (unitRadiusEmbed t u φ) / max (1 + t) δ ^ 2) := by
          simpa [div_eq_mul_inv] using (hgk.mul hgk').mul (contOnCube_inv_pow_max_one_add hδ0 2)
        have ht2 : ContOnCube (fun t u φ =>
            so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2 / max (1 + t) δ ^ 3) := by
          simpa [div_eq_mul_inv] using (hgk.pow 2).mul (contOnCube_inv_pow_max_one_add hδ0 3)
        exact ht1.sub ht2
      exact hp1.add hgk_sum
    have hSax_c : ContOnCube Sax_mult := by
      simpa [Sax_mult, div_eq_mul_inv] using
        ((ContOnCube.embed hSax_c0).mul hQp_c).mul (contOnCube_inv_pow_max_one_add hδ0 2)
    have hΨ2_c : ContOnCube (fun t u φ => Ψ (unitRadiusEmbed t u φ) ^ 2) :=
      (ContOnCube.embed hΨ1.continuousOn).pow 2
    have hdt2_c : ContOnCube (fun t u φ => dtWithin Ψ (unitRadiusEmbed t u φ) ^ 2) :=
      (ContOnCube.embed hdt1.continuousOn).pow 2
    -- Slice equality: sphereAvg Fib_lhs s = sphereAvg Sax_mult s on [-1 + δ, 1]:
    have hslice_eq : ∀ s ∈ Set.uIcc (-1 + δ : ℝ) 1,
        sphereAvg Fib_lhs s = sphereAvg Sax_mult s := by
      intro s hs_u; rw [Set.uIcc_of_le hab] at hs_u
      have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans ha hs_u.1, hs_u.2⟩
      have hne : 1 + s ≠ 0 := ne_of_gt (by linarith [hs_u.1])
      have hms : max (1 + s) δ = 1 + s := hmax_eq s hs_u
      have hlap_ibp := sphereAvg_sphereLapWithin_mul hΨ2 hV_c1 hs
      have hso3_V : ∀ k : Fin 3, ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
          so3DerivWithin k V_fn (unitRadiusEmbed s u φ) =
            (1 + s) * dtWithin (so3DerivWithin k Ψ) (unitRadiusEmbed s u φ) -
              so3DerivWithin k Ψ (unitRadiusEmbed s u φ) := by
        intro k u hu φ
        have hx_c := unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
        dsimp [V_fn]
        rw [so3DerivWithin_sub k ((contDiffOn_const.add (contDiffOn_coord 1 0)).mul hdt1) hΨ1 hx_c,
          so3DerivWithin_mul k (contDiffOn_const.add (contDiffOn_coord 1 0)) hdt1 hx_c]
        have hso3_1pt : so3DerivWithin k (fun y : Spacetime4 => 1 + y 0)
            (unitRadiusEmbed s u φ) = 0 := by
          unfold so3DerivWithin
          refine Finset.sum_eq_zero fun α _ => ?_
          rw [partialDerivWithin_cone_add_fn contDiffOn_const (contDiffOn_coord 1 0) α _ hx_c,
            partialDerivWithin_const,
            partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone _ hx_c) 0 α]
          fin_cases k <;> fin_cases α <;> simp [so3Gen]
        rw [hso3_1pt, zero_mul, zero_add]
        unfold dtWithin
        rw [so3DerivWithin_comm_dt k hΨ2 _ hx_c]
        simp [unitRadiusEmbed]
      have hL_cube : ContOnCube (fun t u φ =>
          L_time (unitRadiusEmbed t u φ) * V_fn (unitRadiusEmbed t u φ)) :=
        (ContOnCube.embed hLtime_c0).mul (ContOnCube.embed hV_c0)
      have hLap_cube : ContOnCube (fun t u φ =>
          sphereLapWithin Ψ (unitRadiusEmbed t u φ) * V_fn (unitRadiusEmbed t u φ)) :=
        (ContOnCube.embed (contDiffOn_sphereLapWithin (n := 0) hΨ2).continuousOn).mul
          (ContOnCube.embed hV_c0)
      have hGk_cube : ∀ k : Fin 3, ContOnCube (fun t u φ =>
          so3DerivWithin k Ψ (unitRadiusEmbed t u φ) *
            so3DerivWithin k V_fn (unitRadiusEmbed t u φ)) := fun k =>
        (ContOnCube.embed (hso3_1 k).continuousOn).mul
          (ContOnCube.embed (contDiffOn_so3DerivWithin (n := 0) k hV_c1).continuousOn)
      have hSumGk_cube : ContOnCube (fun t u φ => ∑ k : Fin 3,
          so3DerivWithin k Ψ (unitRadiusEmbed t u φ) *
            so3DerivWithin k V_fn (unitRadiusEmbed t u φ)) :=
        continuousOn_finsetSum _ fun k _ => hGk_cube k
      have hsax_rew : sphereAvg Sax_mult s =
          (1 / (1 + s) ^ 4) * (sphereAvg (fun t u φ =>
            L_time (unitRadiusEmbed t u φ) * V_fn (unitRadiusEmbed t u φ)) s -
          (1 + s) * sphereAvg (fun t u φ =>
            sphereLapWithin Ψ (unitRadiusEmbed t u φ) * V_fn (unitRadiusEmbed t u φ)) s) := by
        have hr1 : sphereAvg Sax_mult s =
            sphereAvg (fun t u φ => (1 / max (1 + t) δ ^ 4) *
              (L_time (unitRadiusEmbed t u φ) * V_fn (unitRadiusEmbed t u φ) -
                (1 + t) * (sphereLapWithin Ψ (unitRadiusEmbed t u φ) *
                  V_fn (unitRadiusEmbed t u φ)))) s := by
          unfold sphereAvg azimuthalAvg
          refine intervalIntegral.integral_congr fun u _ => ?_
          congr 1; refine intervalIntegral.integral_congr fun φ _ => ?_
          dsimp [Sax_mult, S_ax, Qp, unitRadiusEmbed, fin4Select]
          rw [hms]; field_simp [hne]
        rw [hr1, sphereAvg_s_mul (fun t => 1 / max (1 + t) δ ^ 4), hms,
          hL_cube.sphereAvg_sub (((ContOnCube.const 1).add ContOnCube.s).mul hLap_cube) hs,
          sphereAvg_s_mul (fun t => 1 + t)]
      have hfib_rew : sphereAvg Fib_lhs s =
          (1 / (1 + s) ^ 4) * (sphereAvg (fun t u φ =>
            L_time (unitRadiusEmbed t u φ) * V_fn (unitRadiusEmbed t u φ)) s +
          (1 + s) * sphereAvg (fun t u φ => ∑ k : Fin 3,
            so3DerivWithin k Ψ (unitRadiusEmbed t u φ) *
              so3DerivWithin k V_fn (unitRadiusEmbed t u φ)) s) := by
        have hr1 : sphereAvg Fib_lhs s =
            sphereAvg (fun t u φ => (1 / max (1 + t) δ ^ 4) *
              (L_time (unitRadiusEmbed t u φ) * V_fn (unitRadiusEmbed t u φ) +
                (1 + t) * ∑ k : Fin 3,
                  so3DerivWithin k Ψ (unitRadiusEmbed t u φ) *
                    so3DerivWithin k V_fn (unitRadiusEmbed t u φ))) s := by
          unfold sphereAvg azimuthalAvg
          refine intervalIntegral.integral_congr fun u hu_u => ?_
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu_u
          congr 1; refine intervalIntegral.integral_congr fun φ _ => ?_
          dsimp [Fib_lhs, Qp]
          rw [hms]
          simp only [Fin.sum_univ_three, hso3_V _ u hu_u φ]
          field_simp [hne]
        rw [hr1, sphereAvg_s_mul (fun t => 1 / max (1 + t) δ ^ 4), hms,
          hL_cube.sphereAvg_add (((ContOnCube.const 1).add ContOnCube.s).mul hSumGk_cube) hs,
          sphereAvg_s_mul (fun t => 1 + t)]
      rw [hfib_rew, hsax_rew, hlap_ibp, ContOnCube.sphereAvg_fin3_sum hGk_cube hs]
      ring
    -- Fiber 1D energy inequalities for every (u, φ):
    have hfib_all : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc 0 (2 * Real.pi),
        (∫ s in (-1 + δ : ℝ)..1, 3 * Qp s u φ ^ 2) ≤
          (∫ s in (-1 + δ : ℝ)..1, Fib_lhs s u φ) + C_err * δ ∧
        (∫ s in (-1 + δ : ℝ)..1, Q0 s u φ ^ 2) ≤
          ∫ s in (-1 + δ : ℝ)..1, 4 * Qp s u φ ^ 2 ∧
        (∫ s in (-1 + δ : ℝ)..1, Ψ (unitRadiusEmbed s u φ) ^ 2) ≤
          ∫ s in (-1 + δ : ℝ)..1, 16 * Qp s u φ ^ 2 ∧
        (∫ s in (-1 + δ : ℝ)..1, dtWithin Ψ (unitRadiusEmbed s u φ) ^ 2) ≤
          ∫ s in (-1 + δ : ℝ)..1, 16 * Qp s u φ ^ 2 := by
      intro u hu φ hφ
      have h1d := axial_curl_1d_energy_delta
        (ψ := fun s => Ψ (unitRadiusEmbed s u φ))
        (ψ' := fun s => dtWithin Ψ (unitRadiusEmbed s u φ))
        (ψ'' := fun s => dt2Within Ψ (unitRadiusEmbed s u φ))
        (g := fun k s => so3DerivWithin k Ψ (unitRadiusEmbed s u φ))
        (g' := fun k s => dtWithin (so3DerivWithin k Ψ) (unitRadiusEmbed s u φ))
        hM₂_nn hMg_nn
        ((ContOnCube.embed hΨ1.continuousOn).continuousOn_s hu hφ)
        ((ContOnCube.embed hdt1.continuousOn).continuousOn_s hu hφ)
        ((ContOnCube.embed hd2t1.continuousOn).continuousOn_s hu hφ)
        (fun k => (ContOnCube.embed (hso3_1 k).continuousOn).continuousOn_s hu hφ)
        (fun k => (ContOnCube.embed (contDiffOn_dtWithin (n := 0) (hso3_1 k)).continuousOn).continuousOn_s hu hφ)
        (fun s hs => CΨ.hasDerivAt_s hs hu φ)
        (fun s hs => Cdt.hasDerivAt_s hs hu φ)
        (fun k s hs => (Cg k).hasDerivAt_s hs hu φ)
        (hIn0 _ (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ))
        (hIn1 _ (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ))
        (hOut0 _ (unitRadiusEmbed_one_mem_outgoingNullCone hu φ))
        (fun k => hg_in0 k _ (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ))
        (fun s hs => hd2t_rec.abs_le ⟨spatialRadiusSq_unitRadiusEmbed s hu φ, abs_le.mpr hs⟩)
        (fun k s hs => by
          simpa [unitRadiusEmbed, fin4Select] using
            hB_g' k (unitRadiusEmbed s u φ) ⟨spatialRadiusSq_unitRadiusEmbed s hu φ, abs_le.mpr hs⟩)
        hδ0 hδ1
      have hc_qp : (∫ s in (-1 + δ : ℝ)..1,
          (((1 + s) * dtWithin Ψ (unitRadiusEmbed s u φ) - Ψ (unitRadiusEmbed s u φ)) /
            (1 + s) ^ 2) ^ 2) = ∫ s in (-1 + δ : ℝ)..1, Qp s u φ ^ 2 :=
        intervalIntegral.integral_congr fun s hs_u => by
          rw [Set.uIcc_of_le hab] at hs_u
          dsimp [Qp, V_fn, unitRadiusEmbed, fin4Select]; rw [hmax_eq s hs_u]
      have hc_4s : (∫ s in (-1 + δ : ℝ)..1, 3 * Qp s u φ ^ 2) ≤
          ∫ s in (-1 + δ : ℝ)..1,
            (4 - s) * (((1 + s) * dtWithin Ψ (unitRadiusEmbed s u φ) - Ψ (unitRadiusEmbed s u φ)) /
              (1 + s) ^ 2) ^ 2 := by
        have hm := intervalIntegral.integral_mono_on hab
          (intervalIntegrable_of_continuousOn_Icc hab
            ((((ContOnCube.const 3).mul (hQp_c.pow 2)).continuousOn_s hu hφ).mono
              (Set.Icc_subset_Icc_left ha)))
          (intervalIntegrable_of_continuousOn_Icc hab
            ((((ContOnCube.const 4).sub ContOnCube.s).mul (hQp_c.pow 2)).continuousOn_s hu hφ |>.mono
              (Set.Icc_subset_Icc_left ha)))
          fun s hs => mul_le_mul_of_nonneg_right (by linarith [hs.2]) (sq_nonneg _)
        have hcr : (∫ s in (-1 + δ : ℝ)..1, (4 - s) * Qp s u φ ^ 2) =
            ∫ s in (-1 + δ : ℝ)..1,
              (4 - s) * (((1 + s) * dtWithin Ψ (unitRadiusEmbed s u φ) - Ψ (unitRadiusEmbed s u φ)) /
                (1 + s) ^ 2) ^ 2 :=
          intervalIntegral.integral_congr fun s hs_u => by
            rw [Set.uIcc_of_le hab] at hs_u
            dsimp [Qp, V_fn, unitRadiusEmbed, fin4Select]; rw [hmax_eq s hs_u]
        rw [← hcr]; exact hm
      have hc_q0 : (∫ s in (-1 + δ : ℝ)..1,
          (Ψ (unitRadiusEmbed s u φ) / (1 + s)) ^ 2) =
          ∫ s in (-1 + δ : ℝ)..1, Q0 s u φ ^ 2 :=
        intervalIntegral.integral_congr fun s hs_u => by
          rw [Set.uIcc_of_le hab] at hs_u; dsimp [Q0]; rw [hmax_eq s hs_u]
      have hc_fib : (∫ s in (-1 + δ : ℝ)..1,
          (((1 + s) * (1 - s ^ 2) * dt2Within Ψ (unitRadiusEmbed s u φ) +
              2 * (1 + s) * dtWithin Ψ (unitRadiusEmbed s u φ) -
              2 * Ψ (unitRadiusEmbed s u φ)) *
            (((1 + s) * dtWithin Ψ (unitRadiusEmbed s u φ) - Ψ (unitRadiusEmbed s u φ)) /
              (1 + s) ^ 2) / (1 + s) ^ 2 +
            ∑ k : Fin 3,
              (so3DerivWithin k Ψ (unitRadiusEmbed s u φ) *
                  dtWithin (so3DerivWithin k Ψ) (unitRadiusEmbed s u φ) / (1 + s) ^ 2 -
                so3DerivWithin k Ψ (unitRadiusEmbed s u φ) ^ 2 / (1 + s) ^ 3))) =
          ∫ s in (-1 + δ : ℝ)..1, Fib_lhs s u φ :=
        intervalIntegral.integral_congr fun s hs_u => by
          rw [Set.uIcc_of_le hab] at hs_u
          dsimp [Fib_lhs, L_time, Qp, V_fn, unitRadiusEmbed, fin4Select]
          rw [hmax_eq s hs_u]
      rcases h1d with ⟨h1, h2, h3, h4⟩
      rw [hc_fib] at h1
      rw [hc_q0, hc_qp, ← intervalIntegral.integral_const_mul] at h2
      rw [hc_qp, ← intervalIntegral.integral_const_mul] at h3 h4
      exact ⟨by dsimp [C_err]; linarith, h2, h3, h4⟩
    -- Integrate over S² to bound I_Qp, I_Q0, I_Ψ, I_dtΨ:
    have hI_lhs : 3 * (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Qp t u φ ^ 2) s) ≤
        (∫ s in (-1 + δ : ℝ)..1, sphereAvg Fib_lhs s) + 2 * (C_err * δ) := by
      have hm := subinterval_sphereAvg_le_of_fiber_le_add_const ha hab
        (contOnSub_of_contOnCube ha ((ContOnCube.const 3).mul (hQp_c.pow 2)))
        (contOnSub_of_contOnCube ha hFib_c)
        fun u hu φ hφ => (hfib_all u hu φ hφ).1
      have hp : (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => 3 * Qp t u φ ^ 2) s) =
          3 * ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Qp t u φ ^ 2) s := by
        simp_rw [sphereAvg_s_mul (fun _ => (3 : ℝ))]
        exact intervalIntegral.integral_const_mul 3 _
      rw [hp] at hm; exact hm
    -- Bound ∫ sphereAvg Sax_mult via Young's inequality:
    have hI_rhs : (∫ s in (-1 + δ : ℝ)..1, sphereAvg Sax_mult s) ≤
        (1 / 2 : ℝ) * M_c ^ 2 +
          2 * (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Qp t u φ ^ 2) s) := by
      have hi_sax : IntervalIntegrable (sphereAvg Sax_mult) volume (-1 + δ : ℝ) 1 :=
        intervalIntegrable_of_continuousOn_Icc hab
          (hSax_c.continuousOn_sphereAvg.mono (Set.Icc_subset_Icc_left ha))
      have hi_c : IntervalIntegrable (fun _ : ℝ => (1 / 4 : ℝ) * M_c ^ 2) volume (-1 + δ : ℝ) 1 :=
        intervalIntegrable_const
      have hi_qp : IntervalIntegrable
          (fun s => 2 * sphereAvg (fun t u φ => Qp t u φ ^ 2) s) volume (-1 + δ : ℝ) 1 :=
        (intervalIntegrable_of_continuousOn_Icc hab
          ((hQp_c.pow 2).continuousOn_sphereAvg.mono (Set.Icc_subset_Icc_left ha))).const_mul 2
      have hm := intervalIntegral.integral_mono_on hab hi_sax (hi_c.add hi_qp) fun s hs_sub => by
        have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans ha hs_sub.1, hs_sub.2⟩
        have hms : max (1 + s) δ = 1 + s := hmax_eq s hs_sub
        have hpos : 0 < (1 + s) ^ 2 := sq_pos_of_pos (by linarith [hs_sub.1])
        have hsp := hSax_c.sphereAvg_mono
          ((ContOnCube.const ((1 / 8 : ℝ) * M_c ^ 2)).add
            ((ContOnCube.const 2).mul (hQp_c.pow 2))) hs
          fun u hu φ _ => by
            dsimp [Sax_mult]
            rw [hms]
            have hx_w : unitRadiusEmbed s u φ ∈ UnitRadiusDoubleConeSlice :=
              ⟨spatialRadiusSq_unitRadiusEmbed s hu φ, abs_le.mpr hs⟩
            have hBs : |S_ax (unitRadiusEmbed s u φ)| ≤ (1 + s) ^ 2 * M_c := by
              simpa [S_ax, L_time, unitRadiusEmbed, fin4Select] using hEq _ hx_w
            have hq_div : |S_ax (unitRadiusEmbed s u φ) / (1 + s) ^ 2| ≤ M_c := by
              rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
              linarith
            have hsq_a : (S_ax (unitRadiusEmbed s u φ) / (1 + s) ^ 2) ^ 2 ≤ M_c ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq_div 2
            have heq_div : S_ax (unitRadiusEmbed s u φ) * Qp s u φ / (1 + s) ^ 2 =
                (S_ax (unitRadiusEmbed s u φ) / (1 + s) ^ 2) * Qp s u φ := by ring
            rw [heq_div]
            nlinarith [sq_nonneg (Qp s u φ - (1 / 4 : ℝ) * (S_ax (unitRadiusEmbed s u φ) / (1 + s) ^ 2)),
              hsq_a]
        rw [(ContOnCube.const ((1 / 8 : ℝ) * M_c ^ 2)).sphereAvg_add
            ((ContOnCube.const 2).mul (hQp_c.pow 2)) hs,
          sphereAvg_const_val, sphereAvg_s_mul (fun _ => (2 : ℝ))] at hsp
        linarith
      change (∫ s in (-1 + δ : ℝ)..1, sphereAvg Sax_mult s) ≤
          ∫ s in (-1 + δ : ℝ)..1,
            ((1 / 4 : ℝ) * M_c ^ 2 + 2 * sphereAvg (fun t u φ => Qp t u φ ^ 2) s) at hm
      rw [intervalIntegral.integral_add hi_c hi_qp,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul] at hm
      have hlen : 1 - (-1 + δ) ≤ 2 := by linarith
      nlinarith [hm, hlen, sq_nonneg M_c]
    have hI_eq := intervalIntegral.integral_congr (μ := volume) hslice_eq
    have hQp_bd : (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Qp t u φ ^ 2) s) ≤
        M_c ^ 2 + 2 * C_err * δ := by
      nlinarith [hI_lhs, hI_rhs, hI_eq, sq_nonneg M_c]
    have hQ0_bd : (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Q0 t u φ ^ 2) s) ≤
        4 * M_c ^ 2 + 8 * C_err * δ := by
      have hm := subinterval_sphereAvg_le_of_fiber_le ha hab
        (contOnSub_of_contOnCube ha (hQ0_c.pow 2))
        (contOnSub_of_contOnCube ha ((ContOnCube.const 4).mul (hQp_c.pow 2)))
        fun u hu φ hφ => (hfib_all u hu φ hφ).2.1
      simp_rw [sphereAvg_s_mul (fun _ => (4 : ℝ))] at hm
      rw [intervalIntegral.integral_const_mul] at hm
      linarith
    have hΨ_bd : (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Ψ (unitRadiusEmbed t u φ) ^ 2) s) ≤
        16 * M_c ^ 2 + 32 * C_err * δ := by
      have hm := subinterval_sphereAvg_le_of_fiber_le ha hab
        (contOnSub_of_contOnCube ha hΨ2_c)
        (contOnSub_of_contOnCube ha ((ContOnCube.const 16).mul (hQp_c.pow 2)))
        fun u hu φ hφ => (hfib_all u hu φ hφ).2.2.1
      simp_rw [sphereAvg_s_mul (fun _ => (16 : ℝ))] at hm
      rw [intervalIntegral.integral_const_mul] at hm
      linarith
    have hdt_bd : (∫ s in (-1 + δ : ℝ)..1,
          sphereAvg (fun t u φ => dtWithin Ψ (unitRadiusEmbed t u φ) ^ 2) s) ≤
        16 * M_c ^ 2 + 32 * C_err * δ := by
      have hm := subinterval_sphereAvg_le_of_fiber_le ha hab
        (contOnSub_of_contOnCube ha hdt2_c)
        (contOnSub_of_contOnCube ha ((ContOnCube.const 16).mul (hQp_c.pow 2)))
        fun u hu φ hφ => (hfib_all u hu φ hφ).2.2.2
      simp_rw [sphereAvg_s_mul (fun _ => (16 : ℝ))] at hm
      rw [intervalIntegral.integral_const_mul] at hm
      linarith
    refine ⟨hQ0_bd, hΨ_bd, hdt_bd, fun m => ?_⟩
    -- Step 2: SO(3) gradient bound using test multiplier Q0 / max (1 + t) δ:
    let Sax_q0 : ℝ → ℝ → ℝ → ℝ := fun t u φ =>
      S_ax (unitRadiusEmbed t u φ) * Q0 t u φ / max (1 + t) δ
    let L_q0 : ℝ → ℝ → ℝ → ℝ := fun t u φ =>
      L_time (unitRadiusEmbed t u φ) * Q0 t u φ / max (1 + t) δ
    have hSax_q0_c : ContOnCube Sax_q0 := by
      simpa [Sax_q0, div_eq_mul_inv] using
        ((ContOnCube.embed hSax_c0).mul hQ0_c).mul (contOnCube_inv_pow_max_one_add hδ0 1)
    have hL_q0_c : ContOnCube L_q0 := by
      simpa [L_q0, div_eq_mul_inv] using
        ((ContOnCube.embed hLtime_c0).mul hQ0_c).mul (contOnCube_inv_pow_max_one_add hδ0 1)
    have hgrad_k_c : ∀ k : Fin 3, ContOnCube (fun t u φ =>
        so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2) :=
      fun k => (ContOnCube.embed (hso3_1 k).continuousOn).pow 2
    -- Slice identity: (1 / 2) * sphereAvg ((Ω_m Ψ)^2) s ≤ sphereAvg Sax_q0 s - sphereAvg L_q0 s:
    have hgrad_slice : ∀ s ∈ Set.Icc (-1 + δ : ℝ) 1,
        (1 / 2 : ℝ) * sphereAvg (fun t u φ =>
          so3DerivWithin m Ψ (unitRadiusEmbed t u φ) ^ 2) s ≤
          sphereAvg Sax_q0 s - sphereAvg L_q0 s := by
      intro s hs_sub
      have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans ha hs_sub.1, hs_sub.2⟩
      have hms : max (1 + s) δ = 1 + s := hmax_eq s hs_sub
      have hne : 1 + s ≠ 0 := ne_of_gt (by linarith [hs_sub.1])
      have hpos : 0 < 1 + s := by linarith [hs_sub.1]
      have hle2 : 1 + s ≤ 2 := by linarith [hs.2]
      have hlap_Ψ := sphereAvg_sphereLapWithin_mul hΨ2 hΨ1 hs
      have hdiff_eq : sphereAvg Sax_q0 s - sphereAvg L_q0 s =
          (1 / (1 + s)) * ∑ k : Fin 3, sphereAvg (fun t u φ =>
            so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2) s := by
        rw [← hSax_q0_c.sphereAvg_sub hL_q0_c hs]
        have hr1 : sphereAvg (fun t u φ => Sax_q0 t u φ - L_q0 t u φ) s =
            sphereAvg (fun t u φ => (-(1 / max (1 + t) δ)) *
              (sphereLapWithin Ψ (unitRadiusEmbed t u φ) * Ψ (unitRadiusEmbed t u φ))) s := by
          unfold sphereAvg azimuthalAvg
          refine intervalIntegral.integral_congr fun u _ => ?_
          congr 1; refine intervalIntegral.integral_congr fun φ _ => ?_
          dsimp [Sax_q0, L_q0, S_ax, Q0, unitRadiusEmbed, fin4Select]
          rw [hms]; field_simp [hne]; try ring
        rw [hr1, sphereAvg_s_mul (fun t => -(1 / max (1 + t) δ)), hms, hlap_Ψ]
        have hsq_rew : (∑ k : Fin 3, sphereAvg (fun t u φ =>
            so3DerivWithin k Ψ (unitRadiusEmbed t u φ) *
              so3DerivWithin k Ψ (unitRadiusEmbed t u φ)) s) =
            ∑ k : Fin 3, sphereAvg (fun t u φ =>
              so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2) s := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hfn : (fun t u φ =>
              so3DerivWithin k Ψ (unitRadiusEmbed t u φ) *
                so3DerivWithin k Ψ (unitRadiusEmbed t u φ)) =
              fun t u φ => so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2 := by
            funext t u φ; ring
          rw [hfn]
        rw [hsq_rew]; ring
      rw [hdiff_eq]
      have hnn_k : ∀ k : Fin 3, 0 ≤ sphereAvg (fun t u φ =>
          so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2) s :=
        fun k => (hgrad_k_c k).sphereAvg_nonneg hs fun _ _ _ _ => sq_nonneg _
      have hm_le_sum : sphereAvg (fun t u φ =>
            so3DerivWithin m Ψ (unitRadiusEmbed t u φ) ^ 2) s ≤
          ∑ k : Fin 3, sphereAvg (fun t u φ =>
            so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2) s :=
        Finset.single_le_sum (fun k _ => hnn_k k) (Finset.mem_univ m)
      have hinv_ge : (1 / 2 : ℝ) ≤ 1 / (1 + s) :=
        one_div_le_one_div_of_le hpos hle2
      calc (1 / 2 : ℝ) * sphereAvg (fun t u φ =>
              so3DerivWithin m Ψ (unitRadiusEmbed t u φ) ^ 2) s
          ≤ (1 / (1 + s)) * sphereAvg (fun t u φ =>
              so3DerivWithin m Ψ (unitRadiusEmbed t u φ) ^ 2) s :=
            mul_le_mul_of_nonneg_right hinv_ge (hnn_k m)
        _ ≤ (1 / (1 + s)) * ∑ k : Fin 3, sphereAvg (fun t u φ =>
              so3DerivWithin k Ψ (unitRadiusEmbed t u φ) ^ 2) s :=
            mul_le_mul_of_nonneg_left hm_le_sum (by positivity)
    -- Bound ∫ sphereAvg Sax_q0:
    have hI_sax_q0 : (∫ s in (-1 + δ : ℝ)..1, sphereAvg Sax_q0 s) ≤
        4 * M_c ^ 2 + ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Q0 t u φ ^ 2) s := by
      have hi1 : IntervalIntegrable (sphereAvg Sax_q0) volume (-1 + δ : ℝ) 1 :=
        intervalIntegrable_of_continuousOn_Icc hab
          (hSax_q0_c.continuousOn_sphereAvg.mono (Set.Icc_subset_Icc_left ha))
      have hi2 : IntervalIntegrable (fun _ : ℝ => 2 * M_c ^ 2) volume (-1 + δ : ℝ) 1 :=
        intervalIntegrable_const
      have hi3 : IntervalIntegrable (sphereAvg (fun t u φ => Q0 t u φ ^ 2)) volume (-1 + δ : ℝ) 1 :=
        intervalIntegrable_of_continuousOn_Icc hab
          ((hQ0_c.pow 2).continuousOn_sphereAvg.mono (Set.Icc_subset_Icc_left ha))
      have hm := intervalIntegral.integral_mono_on hab hi1 (hi2.add hi3) fun s hs_sub => by
        have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans ha hs_sub.1, hs_sub.2⟩
        have hms : max (1 + s) δ = 1 + s := hmax_eq s hs_sub
        have hpos : 0 < 1 + s := by linarith [hs_sub.1]
        have hsp := hSax_q0_c.sphereAvg_mono
          ((ContOnCube.const (M_c ^ 2)).add (hQ0_c.pow 2)) hs fun u hu φ _ => by
            dsimp [Sax_q0]
            rw [hms]
            have hx_w : unitRadiusEmbed s u φ ∈ UnitRadiusDoubleConeSlice :=
              ⟨spatialRadiusSq_unitRadiusEmbed s hu φ, abs_le.mpr hs⟩
            have hBs : |S_ax (unitRadiusEmbed s u φ)| ≤ (1 + s) ^ 2 * M_c := by
              simpa [S_ax, L_time, unitRadiusEmbed, fin4Select] using hEq _ hx_w
            have hdiv : |S_ax (unitRadiusEmbed s u φ) / (1 + s)| ≤ 2 * M_c := by
              rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
              have hle2 : 1 + s ≤ 2 := by linarith [hs.2]
              calc |S_ax (unitRadiusEmbed s u φ)|
                  ≤ (1 + s) ^ 2 * M_c := hBs
                _ = ((1 + s) * M_c) * (1 + s) := by ring
                _ ≤ (2 * M_c) * (1 + s) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle2 hMc) (le_of_lt hpos)
            have hsq_a : (S_ax (unitRadiusEmbed s u φ) / (1 + s)) ^ 2 ≤ (2 * M_c) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
            have heq_d : S_ax (unitRadiusEmbed s u φ) * Q0 s u φ / (1 + s) =
                (S_ax (unitRadiusEmbed s u φ) / (1 + s)) * Q0 s u φ := by ring
            rw [heq_d]
            nlinarith [sq_nonneg (Q0 s u φ - (1 / 2 : ℝ) * (S_ax (unitRadiusEmbed s u φ) / (1 + s))),
              hsq_a]
        rw [(ContOnCube.const (M_c ^ 2)).sphereAvg_add (hQ0_c.pow 2) hs,
          sphereAvg_const_val] at hsp
        exact hsp
      change (∫ s in (-1 + δ : ℝ)..1, sphereAvg Sax_q0 s) ≤
          ∫ s in (-1 + δ : ℝ)..1, (2 * M_c ^ 2 + sphereAvg (fun t u φ => Q0 t u φ ^ 2) s) at hm
      rw [intervalIntegral.integral_add hi2 hi3,
        intervalIntegral.integral_const, smul_eq_mul] at hm
      have hlen : 1 - (-1 + δ) ≤ 2 := by linarith
      nlinarith [hm, hlen, sq_nonneg M_c]
    -- Bound -∫ sphereAvg L_q0 via axial_curl_1d_grad_ibp_delta:
    have hI_L_q0 : -(∫ s in (-1 + δ : ℝ)..1, sphereAvg L_q0 s) ≤
        6 * M₁ ^ 2 * δ +
          (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Ψ (unitRadiusEmbed t u φ) ^ 2) s) +
          3 * (∫ s in (-1 + δ : ℝ)..1,
            sphereAvg (fun t u φ => dtWithin Ψ (unitRadiusEmbed t u φ) ^ 2) s) +
          4 * (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Q0 t u φ ^ 2) s) := by
      let R_rhs : ℝ → ℝ → ℝ → ℝ := fun t u φ =>
        Ψ (unitRadiusEmbed t u φ) ^ 2 +
          3 * dtWithin Ψ (unitRadiusEmbed t u φ) ^ 2 +
          4 * Q0 t u φ ^ 2
      have hR_c : ContOnCube R_rhs :=
        (hΨ2_c.add ((ContOnCube.const 3).mul hdt2_c)).add
          ((ContOnCube.const 4).mul (hQ0_c.pow 2))
      have hm := subinterval_sphereAvg_le_of_fiber_le_add_const (K := 3 * M₁ ^ 2 * δ) ha hab
        (contOnSub_of_contOnCube ha hL_q0_c.neg)
        (contOnSub_of_contOnCube ha hR_c) fun u hu φ hφ => by
          have h1d := axial_curl_1d_grad_ibp_delta
            (ψ := fun s => Ψ (unitRadiusEmbed s u φ))
            (ψ' := fun s => dtWithin Ψ (unitRadiusEmbed s u φ))
            (ψ'' := fun s => dt2Within Ψ (unitRadiusEmbed s u φ))
            hM₁_nn
            ((ContOnCube.embed hΨ1.continuousOn).continuousOn_s hu hφ)
            ((ContOnCube.embed hdt1.continuousOn).continuousOn_s hu hφ)
            ((ContOnCube.embed hd2t1.continuousOn).continuousOn_s hu hφ)
            (fun s hs => CΨ.hasDerivAt_s hs hu φ)
            (fun s hs => Cdt.hasDerivAt_s hs hu φ)
            (hIn0 _ (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ))
            (hOut0 _ (unitRadiusEmbed_one_mem_outgoingNullCone hu φ))
            (fun s hs => hdt_rec.abs_le ⟨spatialRadiusSq_unitRadiusEmbed s hu φ, abs_le.mpr hs⟩)
            hδ0 hδ1
          have hc_lhs : (∫ s in (-1 + δ : ℝ)..1, -L_q0 s u φ) =
              -(∫ s in (-1 + δ : ℝ)..1,
                ((1 + s) * (1 - s ^ 2) * dt2Within Ψ (unitRadiusEmbed s u φ) +
                  2 * (1 + s) * dtWithin Ψ (unitRadiusEmbed s u φ) -
                  2 * Ψ (unitRadiusEmbed s u φ)) *
                  (Ψ (unitRadiusEmbed s u φ) / (1 + s)) / (1 + s)) := by
            rw [intervalIntegral.integral_neg]
            congr 1
            exact intervalIntegral.integral_congr fun s hs_u => by
              rw [Set.uIcc_of_le hab] at hs_u
              dsimp [L_q0, L_time, Q0, unitRadiusEmbed, fin4Select]
              rw [hmax_eq s hs_u]
          have hc_rhs : (∫ s in (-1 + δ : ℝ)..1, R_rhs s u φ) =
              (∫ s in (-1 + δ : ℝ)..1, Ψ (unitRadiusEmbed s u φ) ^ 2) +
                3 * (∫ s in (-1 + δ : ℝ)..1, dtWithin Ψ (unitRadiusEmbed s u φ) ^ 2) +
                4 * (∫ s in (-1 + δ : ℝ)..1, (Ψ (unitRadiusEmbed s u φ) / (1 + s)) ^ 2) := by
            have hi1 : IntervalIntegrable (fun s => Ψ (unitRadiusEmbed s u φ) ^ 2)
                volume (-1 + δ : ℝ) 1 :=
              intervalIntegrable_of_continuousOn_Icc hab
                ((hΨ2_c.continuousOn_s hu hφ).mono (Set.Icc_subset_Icc_left ha))
            have hi2 : IntervalIntegrable (fun s => 3 * dtWithin Ψ (unitRadiusEmbed s u φ) ^ 2)
                volume (-1 + δ : ℝ) 1 :=
              (intervalIntegrable_of_continuousOn_Icc hab
                ((hdt2_c.continuousOn_s hu hφ).mono (Set.Icc_subset_Icc_left ha))).const_mul 3
            have hi3 : IntervalIntegrable (fun s => 4 * Q0 s u φ ^ 2) volume (-1 + δ : ℝ) 1 :=
              (intervalIntegrable_of_continuousOn_Icc hab
                (((hQ0_c.pow 2).continuousOn_s hu hφ).mono (Set.Icc_subset_Icc_left ha))).const_mul 4
            change (∫ s in (-1 + δ : ℝ)..1,
                ((Ψ (unitRadiusEmbed s u φ) ^ 2 + 3 * dtWithin Ψ (unitRadiusEmbed s u φ) ^ 2) +
                  4 * Q0 s u φ ^ 2)) = _
            rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
              intervalIntegral.integral_add hi1 hi2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
            have hq0_eq : (∫ s in (-1 + δ : ℝ)..1, Q0 s u φ ^ 2) =
                ∫ s in (-1 + δ : ℝ)..1, (Ψ (unitRadiusEmbed s u φ) / (1 + s)) ^ 2 :=
              intervalIntegral.integral_congr fun s hs_u => by
                rw [Set.uIcc_of_le hab] at hs_u; dsimp [Q0]; rw [hmax_eq s hs_u]
            rw [hq0_eq]
          rw [hc_lhs, hc_rhs]
          linarith
      have hneg_sp : (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => -L_q0 t u φ) s) =
          -(∫ s in (-1 + δ : ℝ)..1, sphereAvg L_q0 s) := by
        have hfn : (fun t u φ => -L_q0 t u φ) = fun t u φ => (-1 : ℝ) * L_q0 t u φ := by
          funext t u φ; ring
        rw [hfn]
        simp_rw [sphereAvg_s_mul (fun _ => (-1 : ℝ))]
        rw [intervalIntegral.integral_const_mul]; ring
      have hr_sp : (∫ s in (-1 + δ : ℝ)..1, sphereAvg R_rhs s) =
          (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Ψ (unitRadiusEmbed t u φ) ^ 2) s) +
          3 * (∫ s in (-1 + δ : ℝ)..1,
            sphereAvg (fun t u φ => dtWithin Ψ (unitRadiusEmbed t u φ) ^ 2) s) +
          4 * (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => Q0 t u φ ^ 2) s) := by
        have hcongr : ∀ s ∈ Set.uIcc (-1 + δ : ℝ) 1,
            sphereAvg R_rhs s =
              (sphereAvg (fun t u φ => Ψ (unitRadiusEmbed t u φ) ^ 2) s +
                3 * sphereAvg (fun t u φ => dtWithin Ψ (unitRadiusEmbed t u φ) ^ 2) s) +
              4 * sphereAvg (fun t u φ => Q0 t u φ ^ 2) s := by
          intro s hs_u; rw [Set.uIcc_of_le hab] at hs_u
          have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans ha hs_u.1, hs_u.2⟩
          dsimp [R_rhs]
          rw [(hΨ2_c.add ((ContOnCube.const 3).mul hdt2_c)).sphereAvg_add
              ((ContOnCube.const 4).mul (hQ0_c.pow 2)) hs,
            hΨ2_c.sphereAvg_add ((ContOnCube.const 3).mul hdt2_c) hs,
            sphereAvg_s_mul (fun _ => (3 : ℝ)), sphereAvg_s_mul (fun _ => (4 : ℝ))]
        have hi1 : IntervalIntegrable
            (sphereAvg (fun t u φ => Ψ (unitRadiusEmbed t u φ) ^ 2)) volume (-1 + δ : ℝ) 1 :=
          intervalIntegrable_of_continuousOn_Icc hab
            (hΨ2_c.continuousOn_sphereAvg.mono (Set.Icc_subset_Icc_left ha))
        have hi2 : IntervalIntegrable
            (fun s => 3 * sphereAvg (fun t u φ => dtWithin Ψ (unitRadiusEmbed t u φ) ^ 2) s)
            volume (-1 + δ : ℝ) 1 :=
          (intervalIntegrable_of_continuousOn_Icc hab
            (hdt2_c.continuousOn_sphereAvg.mono (Set.Icc_subset_Icc_left ha))).const_mul 3
        have hi3 : IntervalIntegrable
            (fun s => 4 * sphereAvg (fun t u φ => Q0 t u φ ^ 2) s) volume (-1 + δ : ℝ) 1 :=
          (intervalIntegrable_of_continuousOn_Icc hab
            ((hQ0_c.pow 2).continuousOn_sphereAvg.mono (Set.Icc_subset_Icc_left ha))).const_mul 4
        rw [intervalIntegral.integral_congr (μ := volume) hcongr,
          intervalIntegral.integral_add (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hneg_sp, hr_sp] at hm
      linarith
    -- Integrate hgrad_slice over [-1 + δ, 1]:
    have hi_gm : IntervalIntegrable
        (fun s => (1 / 2 : ℝ) * sphereAvg (fun t u φ =>
          so3DerivWithin m Ψ (unitRadiusEmbed t u φ) ^ 2) s) volume (-1 + δ : ℝ) 1 :=
      (intervalIntegrable_of_continuousOn_Icc hab
        (((hgrad_k_c m).continuousOn_sphereAvg).mono (Set.Icc_subset_Icc_left ha))).const_mul
        (1 / 2 : ℝ)
    have hi_sax_q0 : IntervalIntegrable (sphereAvg Sax_q0) volume (-1 + δ : ℝ) 1 :=
      intervalIntegrable_of_continuousOn_Icc hab
        (hSax_q0_c.continuousOn_sphereAvg.mono (Set.Icc_subset_Icc_left ha))
    have hi_L_q0 : IntervalIntegrable (sphereAvg L_q0) volume (-1 + δ : ℝ) 1 :=
      intervalIntegrable_of_continuousOn_Icc hab
        (hL_q0_c.continuousOn_sphereAvg.mono (Set.Icc_subset_Icc_left ha))
    have hgm_int := intervalIntegral.integral_mono_on hab hi_gm (hi_sax_q0.sub hi_L_q0) hgrad_slice
    change (∫ s in (-1 + δ : ℝ)..1,
        (1 / 2 : ℝ) * sphereAvg (fun t u φ =>
          so3DerivWithin m Ψ (unitRadiusEmbed t u φ) ^ 2) s) ≤
      ∫ s in (-1 + δ : ℝ)..1, (sphereAvg Sax_q0 s - sphereAvg L_q0 s) at hgm_int
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi_sax_q0 hi_L_q0] at hgm_int
    linarith [hgm_int, hI_sax_q0, hI_L_q0, hQ0_bd, hΨ_bd, hdt_bd]
  exact ⟨w1L2Sq_le_of_subinterval_delta hΨ1.continuousOn
      (fun δ h0 h1 => (hsub_all δ h0 h1).2.1),
    w1L2Sq_le_of_subinterval_delta hdt1.continuousOn
      (fun δ h0 h1 => (hsub_all δ h0 h1).2.2.1),
    fun m => w1L2Sq_le_of_subinterval_delta (hso3_1 m).continuousOn
      (fun δ h0 h1 => (hsub_all δ h0 h1).2.2.2 m)⟩

end

end TruthMines.SelfSimilarVacuumTwist
