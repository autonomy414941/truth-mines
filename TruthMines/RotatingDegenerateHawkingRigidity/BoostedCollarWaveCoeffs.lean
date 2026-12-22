module

public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarQuotients

/-!
# Step 4D: Regular Contravariant `S¹`-Averaged Metric, Meridian Adapter Factorization, and Global `VarCoeffSphereWaveCoeffs` Package

Constructs `avgRotZMat4`, `regInvMetricMat4`, `avgRegInvMetricMat4`, `meridianAdapterMat4`,
`meridianAdapterInvMat4`, `corotGncInvMat4_eq_adapterInv_regInvMetric`,
`phiRR_approx_and_nhek_horizon_on_meridian`, and
`exists_varCoeffSphereWaveCoeffs_of_regFrame_shell` (`0 sorry`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Section C2C: Regular Contravariant `S¹`-Averaged Metric, Meridian Adapter Factorization, and Global `VarCoeffSphereWaveCoeffs` Extraction (`0 sorry`) -/

lemma rotZMat4_add (θ₁ θ₂ : ℝ) :
    rotZMat4 (θ₁ + θ₂) = rotZMat4 θ₁ * rotZMat4 θ₂ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [rotZMat4, Real.cos_add, Real.sin_add] <;> ring

lemma rotZMat4_two_pi : rotZMat4 (2 * Real.pi) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZMat4]

lemma rotZMat4_det (θ : ℝ) : (rotZMat4 θ).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [rotZMat4, Fin.succAbove]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Smoothness of `rotZMat4` in `θ`. -/
lemma contDiff_rotZMat4 (a b : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => rotZMat4 θ a b) := by
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      rotZMat4, and_self, and_false, false_and, ite_true, ite_false]
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.neg
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

/-- General `SO(2)`-conjugated `S¹` average of any `4 × 4` matrix family
`G : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ`:
`avgRotZMat4 G r q = (1 / 2π) ∫_0^{2π} rotZMat4(-α) * G r (rotZ3 α q) * rotZMat4(α) dα`. -/
def avgRotZMat4 (G : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) (q : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b =>
    (1 / (2 * Real.pi)) *
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        (rotZMat4 (-α) * G r (rotZ3 α q) * rotZMat4 α) a b

lemma contDiffOn_avgRotZMat4
    {O_reg : Set Vec3} {r_reg : ℝ}
    {G : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hOpen_O : IsOpen O_reg)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    (hG_sm : ∀ k l : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => G p.1 p.2 k l) (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (a b : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => avgRotZMat4 G p.1 p.2 a b)
      (Ioo (-r_reg) r_reg ×ˢ O_reg) := by
  let S := Ioo (-r_reg) r_reg ×ˢ O_reg
  have hOpenS : IsOpen S := isOpen_Ioo.prod hOpen_O
  let Φ : (ℝ × Vec3) × ℝ → ℝ × Vec3 := fun ps => (ps.1.1, rotZ3 ps.2 ps.1.2)
  have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    have hrew : Φ = fun ps : (ℝ × Vec3) × ℝ =>
        (ps.1.1,
          (Real.cos ps.2 * ps.1.2 0 - Real.sin ps.2 * ps.1.2 1) • basisVec3 0 +
          (Real.sin ps.2 * ps.1.2 0 + Real.cos ps.2 * ps.1.2 1) • basisVec3 1 +
          (ps.1.2 2) • basisVec3 2) := by
      ext ps
      · rfl
      · rename_i i
        fin_cases i <;> simp [Φ, rotZ3, mkVec3, basisVec3, EuclideanSpace.single]
    rw [hrew]
    have cr : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.1) :=
      contDiff_fst.comp contDiff_fst
    have ccos : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => Real.cos ps.2) :=
      Real.contDiff_cos.comp contDiff_snd
    have csin : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => Real.sin ps.2) :=
      Real.contDiff_sin.comp contDiff_snd
    have cq0 : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (contDiff_snd.comp contDiff_fst)
    have cq1 : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (contDiff_snd.comp contDiff_fst)
    have cq2 : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.2 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (contDiff_snd.comp contDiff_fst)
    exact cr.prodMk
      (((((ccos.mul cq0).sub (csin.mul cq1)).smul contDiff_const).add
        (((csin.mul cq0).add (ccos.mul cq1)).smul contDiff_const)).add
        (cq2.smul contDiff_const))
  have hΦ_maps : MapsTo Φ (S ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)) S :=
    fun ps hps => ⟨hps.1.1, hrot_O ps.2 hps.1.2⟩
  let F_int : (ℝ × Vec3) × ℝ → ℝ := fun ps =>
    ∑ k : Fin 4, ∑ l : Fin 4,
      rotZMat4 (-ps.2) a k * G ps.1.1 (rotZ3 ps.2 ps.1.2) k l * rotZMat4 ps.2 l b
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_int (S ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)) := by
    refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ?_
    have hr1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun ps : (ℝ × Vec3) × ℝ => rotZMat4 (-ps.2) a k)
        (S ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)) :=
      ((contDiff_rotZMat4 a k).comp contDiff_snd.neg).contDiffOn
    have hr2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun ps : (ℝ × Vec3) × ℝ => rotZMat4 ps.2 l b)
        (S ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)) :=
      ((contDiff_rotZMat4 l b).comp contDiff_snd).contDiffOn
    have hm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun ps : (ℝ × Vec3) × ℝ => G ps.1.1 (rotZ3 ps.2 ps.1.2) k l)
        (S ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)) :=
      (hG_sm k l).comp hΦ_sm.contDiffOn hΦ_maps
    exact (hr1.mul hm).mul hr2
  have hint := contDiffOn_intervalIntegral_r_vec3 hOpenS
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hF_sm
  have hfn : (fun p : ℝ × Vec3 => avgRotZMat4 G p.1 p.2 a b) =
      fun p => (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int (p, α) := by
    ext p
    unfold avgRotZMat4
    congr 1
    refine intervalIntegral.integral_congr fun α _ => ?_
    simp only [F_int, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfn]
  exact contDiffOn_const.mul hint

lemma avgRotZMat4_isSymm
    {G : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ} {r : ℝ} {q : Vec3}
    (hSymm : ∀ α : ℝ, (G r (rotZ3 α q)).IsSymm) :
    (avgRotZMat4 G r q).IsSymm := by
  change (avgRotZMat4 G r q).transpose = _
  ext a b
  simp only [Matrix.transpose_apply, avgRotZMat4]
  congr 1
  refine intervalIntegral.integral_congr fun α _ => ?_
  have hM : (rotZMat4 (-α) * G r (rotZ3 α q) * rotZMat4 α).transpose =
      rotZMat4 (-α) * G r (rotZ3 α q) * rotZMat4 α := by
    simp only [Matrix.transpose_mul, rotZMat4_transpose, neg_neg, (hSymm α).eq, Matrix.mul_assoc]
  have hab := congr_fun (congr_fun hM a) b
  simpa [Matrix.transpose_apply] using hab

private lemma periodic_two_pi_integral_add_right {f : ℝ → ℝ}
    (hf : Continuous f) (hper : ∀ x : ℝ, f (x + 2 * Real.pi) = f x) (θ : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), f (α + θ)) = ∫ α in (0 : ℝ)..(2 * Real.pi), f α := by
  rw [intervalIntegral.integral_comp_add_right f θ, zero_add]
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 θ) (hi θ (2 * Real.pi + θ))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * Real.pi))
    (hi (2 * Real.pi) (2 * Real.pi + θ))
  have h3 : (∫ x in (2 * Real.pi)..(2 * Real.pi + θ), f x) = ∫ x in (0 : ℝ)..θ, f x := by
    have hsh := intervalIntegral.integral_comp_add_right f (2 * Real.pi) (a := 0) (b := θ)
    simp only [zero_add, add_comm θ (2 * Real.pi)] at hsh
    rw [← hsh]
    exact intervalIntegral.integral_congr fun x _ => hper x
  linarith

lemma avgRotZMat4_rotZ3
    {O_reg : Set Vec3} {r_reg r : ℝ} {q : Vec3}
    {G : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    (hG_cont : ∀ k l : Fin 4,
      ContinuousOn (fun p : ℝ × Vec3 => G p.1 p.2 k l) (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hr : r ∈ Ioo (-r_reg) r_reg) (hq : q ∈ O_reg) (θ : ℝ) :
    avgRotZMat4 G r (rotZ3 θ q) =
      rotZMat4 θ * avgRotZMat4 G r q * rotZMat4 (-θ) := by
  let H_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun β =>
    rotZMat4 (-β) * G r (rotZ3 β q) * rotZMat4 β
  have hrot_q_cont : Continuous (fun β : ℝ => rotZ3 β q) :=
    continuous_mkVec3_of_coords
      ((Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const))
      ((Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const))
      continuous_const
  have hH_cont : ∀ k l : Fin 4, Continuous (fun β => H_mat β k l) := by
    intro k l
    have hmap : Continuous (fun β : ℝ => (r, rotZ3 β q)) :=
      continuous_const.prodMk hrot_q_cont
    have hGkl : ∀ m n : Fin 4, Continuous (fun β => G r (rotZ3 β q) m n) :=
      fun m n => (hG_cont m n).comp_continuous hmap fun β => ⟨hr, hrot_O β hq⟩
    have hfn : (fun β => H_mat β k l) = fun β =>
        ∑ m : Fin 4, ∑ n : Fin 4,
          rotZMat4 (-β) k m * G r (rotZ3 β q) m n * rotZMat4 β n l := by
      ext β; dsimp [H_mat]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    exact continuous_finsetSum univ fun m _ => continuous_finsetSum univ fun n _ =>
      (((contDiff_rotZMat4 k m).continuous.comp continuous_neg).mul (hGkl m n)).mul
        (contDiff_rotZMat4 n l).continuous
  have hH_per : ∀ k l : Fin 4, Function.Periodic (fun β => H_mat β k l) (2 * Real.pi) := by
    intro k l β
    change H_mat (β + 2 * Real.pi) k l = H_mat β k l
    have hr3 : rotZ3 (β + 2 * Real.pi) q = rotZ3 β q := by
      rw [rotZ3_add, rotZ3_two_pi]
    have hm1 : rotZMat4 (-(β + 2 * Real.pi)) = rotZMat4 (-β) := by
      rw [show -(β + 2 * Real.pi) = -β + (-(2 * Real.pi)) by ring, rotZMat4_add]
      have hneg2pi : rotZMat4 (-(2 * Real.pi)) = 1 := by
        rw [← rotZMat4_transpose, rotZMat4_two_pi, Matrix.transpose_one]
      rw [hneg2pi, Matrix.mul_one]
    have hm2 : rotZMat4 (β + 2 * Real.pi) = rotZMat4 β := by
      rw [rotZMat4_add, rotZMat4_two_pi, Matrix.mul_one]
    dsimp [H_mat]; rw [hr3, hm1, hm2]
  ext a b
  have hshift_mat : ∀ α : ℝ,
      rotZMat4 (-α) * G r (rotZ3 α (rotZ3 θ q)) * rotZMat4 α =
        rotZMat4 θ * H_mat (α + θ) * rotZMat4 (-θ) := by
    intro α
    dsimp [H_mat]
    rw [← rotZ3_add α θ q]
    have h1 : rotZMat4 θ * rotZMat4 (-(α + θ)) = rotZMat4 (-α) := by
      rw [show -(α + θ) = -θ + (-α) by ring, rotZMat4_add, ← Matrix.mul_assoc,
          rotZMat4_mul_neg, Matrix.one_mul]
    have h2 : rotZMat4 (α + θ) * rotZMat4 (-θ) = rotZMat4 α := by
      rw [rotZMat4_add, Matrix.mul_assoc, rotZMat4_mul_neg, Matrix.mul_one]
    calc rotZMat4 (-α) * G r (rotZ3 (α + θ) q) * rotZMat4 α
        = (rotZMat4 θ * rotZMat4 (-(α + θ))) * G r (rotZ3 (α + θ) q) *
            (rotZMat4 (α + θ) * rotZMat4 (-θ)) := by rw [h1, h2]
      _ = rotZMat4 θ * (rotZMat4 (-(α + θ)) * G r (rotZ3 (α + θ) q) * rotZMat4 (α + θ)) *
            rotZMat4 (-θ) := by simp only [Matrix.mul_assoc]
  have hLHS : avgRotZMat4 G r (rotZ3 θ q) a b =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        ∑ k : Fin 4, ∑ l : Fin 4, rotZMat4 θ a k * H_mat (α + θ) k l * rotZMat4 (-θ) l b := by
    unfold avgRotZMat4
    congr 1
    refine intervalIntegral.integral_congr fun α _ => ?_
    rw [hshift_mat α]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hLHS]
  have hint_sum :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        ∑ k : Fin 4, ∑ l : Fin 4, rotZMat4 θ a k * H_mat (α + θ) k l * rotZMat4 (-θ) l b) =
      ∑ k : Fin 4, ∑ l : Fin 4,
        rotZMat4 θ a k * (∫ α in (0 : ℝ)..(2 * Real.pi), H_mat α k l) * rotZMat4 (-θ) l b := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hcomp :
            (∫ α in (0 : ℝ)..(2 * Real.pi), H_mat (α + θ) k l) =
              ∫ α in (0 : ℝ)..(2 * Real.pi), H_mat α k l :=
          periodic_two_pi_integral_add_right (hH_cont k l) (hH_per k l) θ
        have hpull :
            (∫ α in (0 : ℝ)..(2 * Real.pi),
              rotZMat4 θ a k * H_mat (α + θ) k l * rotZMat4 (-θ) l b) =
            (rotZMat4 θ a k * rotZMat4 (-θ) l b) *
              ∫ α in (0 : ℝ)..(2 * Real.pi), H_mat (α + θ) k l := by
          have hfn : (fun α => rotZMat4 θ a k * H_mat (α + θ) k l * rotZMat4 (-θ) l b) =
              fun α => (rotZMat4 θ a k * rotZMat4 (-θ) l b) * H_mat (α + θ) k l := by
            ext α; ring
          rw [hfn, intervalIntegral.integral_const_mul]
        rw [hpull, hcomp]; ring
      · intro l _
        exact ((continuous_const.mul ((hH_cont k l).comp (continuous_id.add continuous_const))).mul
          continuous_const).intervalIntegrable _ _
    · intro k _
      exact (continuous_finsetSum univ fun l _ =>
        (continuous_const.mul ((hH_cont k l).comp (continuous_id.add continuous_const))).mul
          continuous_const).intervalIntegrable _ _
  rw [hint_sum]
  dsimp only [H_mat]
  simp only [Matrix.mul_apply, avgRotZMat4, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

/-- Axis quarter-turn identities: at any `z`-axis point `mkVec3 0 0 z ∈ O_reg`,
`(avgRotZMat4 G r (mkVec3 0 0 z)) 0 0 = (avgRotZMat4 G r (mkVec3 0 0 z)) 1 1` and, when
`avgRotZMat4 G r (mkVec3 0 0 z)` is symmetric, `(avgRotZMat4 G r (mkVec3 0 0 z)) 0 1 = 0` (`0 sorry`). -/
lemma avgRotZMat4_axis_entries
    {O_reg : Set Vec3} {r_reg r z : ℝ}
    {G : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    (hG_cont : ∀ k l : Fin 4,
      ContinuousOn (fun p : ℝ × Vec3 => G p.1 p.2 k l) (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hr : r ∈ Ioo (-r_reg) r_reg) (hq : mkVec3 0 0 z ∈ O_reg) :
    avgRotZMat4 G r (mkVec3 0 0 z) 0 0 = avgRotZMat4 G r (mkVec3 0 0 z) 1 1 ∧
    ((avgRotZMat4 G r (mkVec3 0 0 z)).IsSymm → avgRotZMat4 G r (mkVec3 0 0 z) 0 1 = 0) := by
  have hfix : rotZ3 (Real.pi / 2) (mkVec3 0 0 z) = mkVec3 0 0 z := by
    ext i; fin_cases i <;> simp [rotZ3, mkVec3]
  have heq := avgRotZMat4_rotZ3 hrot_O hG_cont hr hq (Real.pi / 2)
  rw [hfix] at heq
  refine ⟨?_, fun hSymm => ?_⟩
  · have h00 := congr_fun (congr_fun heq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at h00
    simp [rotZMat4] at h00
    exact h00
  · have h01 := congr_fun (congr_fun heq 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at h01
    simp [rotZMat4] at h01
    have hsym01 : avgRotZMat4 G r (mkVec3 0 0 z) 1 0 = avgRotZMat4 G r (mkVec3 0 0 z) 0 1 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm.eq 0) 1
    linarith

/-- Regular contravariant metric matrix in the nonsingular collar frame `collarRegFrameMat4`:
`G_reg_inv(r, q) = (M_reg(r, q))⁻¹ * (g(Ψ₀ r q))⁻¹ * ((M_reg(r, q))⁻¹)ᵀ`. -/
def regInvMetricMat4 (g : Sym2Field4) (T Z L₀ : VecField4) (Ω_rot : ℝ)
    (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Minv := (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹
  Minv * (g (Ψ₀ r q))⁻¹ * Minv.transpose

/-- `S¹`-averaged regular contravariant metric matrix `avgRotZMat4 (regInvMetricMat4 ...)`. -/
def avgRegInvMetricMat4 (g : Sym2Field4) (T Z L₀ : VecField4) (Ω_rot : ℝ)
    (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  avgRotZMat4 (regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀) r q

lemma regInvMetricMat4_isSymm
    {g : Sym2Field4} {T Z L₀ : VecField4} {Ω_rot r : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {q : Vec3}
    (hSymm : (g (Ψ₀ r q)).IsSymm) :
    (regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q).IsSymm := by
  change (regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q).transpose = _
  unfold regInvMetricMat4
  have hginv_symm : ((g (Ψ₀ r q))⁻¹).transpose = (g (Ψ₀ r q))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSymm.eq]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hginv_symm, Matrix.mul_assoc]

lemma contDiffOn_regInvMetricMat4
    {U : Set Vec4} {O_S2 O_reg : Set Vec3} {r₀ r_reg Ω_rot : ℝ}
    {g : Sym2Field4} {T Z L₀ : VecField4} {Ψ₀ : ℝ → Vec3 → Vec4}
    (hr_lt : r_reg ≤ r₀) (hO_sub : O_reg ⊆ O_S2)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hg_det : ∀ x ∈ U, (g x).det ≠ 0)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (a b : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ p.1 p.2 a b)
      (Ioo (-r_reg) r_reg ×ˢ O_reg) := by
  let S := Ioo (-r_reg) r_reg ×ˢ O_reg
  have hSub : S ⊆ Ioo (-r₀) r₀ ×ˢ O_S2 :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) hO_sub
  have hMapsU : MapsTo (Function.uncurry Ψ₀) S U :=
    fun p hp => hΨ₀_U p.1 (hSub hp).1 p.2 (hSub hp).2
  have hginv_U : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ μ ν) U :=
    fun μ ν => contDiffOn_matrix4_inv hg_sm hg_det μ ν
  have hginv_S : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (g (Ψ₀ p.1 p.2))⁻¹ μ ν) S :=
    fun μ ν => (hginv_U μ ν).comp (hΨ₀_sm.mono hSub) hMapsU
  have hfn : (fun p : ℝ × Vec3 => regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ p.1 p.2 a b) =
      fun p => ∑ μ : Fin 4, ∑ ν : Fin 4,
        (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ *
          (g (Ψ₀ p.1 p.2))⁻¹ μ ν *
          (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ b ν := by
    ext p
    unfold regInvMetricMat4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfn]
  exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
    ((hMinv_sm a μ).mul (hginv_S μ ν)).mul (hMinv_sm b ν)

/-! ### Exact Action of `collarRegFrameMat4` and Meridian Adapter Factorization (`0 sorry`) -/

lemma collarRegFrameMat4_mulVec_rad
    {T Z L₀ : VecField4} {Ω_rot r : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {q : Vec3}
    (hq : q ∈ unitSphere2) (μ : Fin 4) :
    (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *ᵥ padVec3_4 q) μ = L₀ (Ψ₀ r q) μ := by
  have hsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := unitSphere2_sq_sum hq
  have hin : ∀ k : Fin 3, @inner ℝ Vec3 _ q (basisVec3 k) = q k := fun k => by
    rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    fin_cases k <;> simp [basisVec3, EuclideanSpace.single]
  have hproj_zero :
      q 0 • sphereTangentProj3 q (basisVec3 0) +
      q 1 • sphereTangentProj3 q (basisVec3 1) +
      q 2 • sphereTangentProj3 q (basisVec3 2) = 0 := by
    ext i
    simp only [sphereTangentProj3, hin 0, hin 1, hin 2, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    fin_cases i <;> simp [basisVec3, EuclideanSpace.single]
    · linear_combination -(q 0) * hsq
    · linear_combination -(q 1) * hsq
    · linear_combination -(q 2) * hsq
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
    collarRegFrameMat4, collarRegVec4,
    padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three, mul_zero, add_zero,
    collarTanVec4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let L_clm := fderiv ℝ (Ψ₀ r) q
  have hlin :
      (L_clm (sphereTangentProj3 q (basisVec3 0))) μ * q 0 +
      (L_clm (sphereTangentProj3 q (basisVec3 1))) μ * q 1 +
      (L_clm (sphereTangentProj3 q (basisVec3 2))) μ * q 2 =
      (L_clm (q 0 • sphereTangentProj3 q (basisVec3 0) +
        q 1 • sphereTangentProj3 q (basisVec3 1) +
        q 2 • sphereTangentProj3 q (basisVec3 2))) μ := by
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have htan0 :
      (L_clm (sphereTangentProj3 q (basisVec3 0))) μ * q 0 +
      (L_clm (sphereTangentProj3 q (basisVec3 1))) μ * q 1 +
      (L_clm (sphereTangentProj3 q (basisVec3 2))) μ * q 2 = 0 := by
    rw [hlin, hproj_zero, map_zero]; rfl
  change (L_clm (sphereTangentProj3 q (basisVec3 0)) μ + q 0 * L₀ (Ψ₀ r q) μ) * q 0 +
      (L_clm (sphereTangentProj3 q (basisVec3 1)) μ + q 1 * L₀ (Ψ₀ r q) μ) * q 1 +
      (L_clm (sphereTangentProj3 q (basisVec3 2)) μ + q 2 * L₀ (Ψ₀ r q) μ) * q 2 =
    L₀ (Ψ₀ r q) μ
  linear_combination htan0 + (L₀ (Ψ₀ r q) μ) * hsq

lemma collarRegFrameMat4_mulVec_tan
    {T Z L₀ : VecField4} {Ω_rot r : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {q u : Vec3}
    (hu : @inner ℝ Vec3 _ q u = 0) (μ : Fin 4) :
    (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q *ᵥ padVec3_4 u) μ =
      (fderiv ℝ (Ψ₀ r) q u) μ := by
  have hu_dot : q 0 * u 0 + q 1 * u 1 + q 2 * u 2 = 0 := by
    rwa [vec3_inner_eq_sum, Fin.sum_univ_three] at hu
  have hin : ∀ k : Fin 3, @inner ℝ Vec3 _ q (basisVec3 k) = q k := fun k => by
    rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    fin_cases k <;> simp [basisVec3, EuclideanSpace.single]
  have hproj_u :
      u 0 • sphereTangentProj3 q (basisVec3 0) +
      u 1 • sphereTangentProj3 q (basisVec3 1) +
      u 2 • sphereTangentProj3 q (basisVec3 2) = u := by
    ext i
    simp only [sphereTangentProj3, hin 0, hin 1, hin 2, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [basisVec3, EuclideanSpace.single]
    · linear_combination -(q 0) * hu_dot
    · linear_combination -(q 1) * hu_dot
    · linear_combination -(q 2) * hu_dot
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
    collarRegFrameMat4, collarRegVec4,
    padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three, mul_zero, add_zero,
    collarTanVec4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let L_clm := fderiv ℝ (Ψ₀ r) q
  have hlin :
      (L_clm (sphereTangentProj3 q (basisVec3 0))) μ * u 0 +
      (L_clm (sphereTangentProj3 q (basisVec3 1))) μ * u 1 +
      (L_clm (sphereTangentProj3 q (basisVec3 2))) μ * u 2 =
      (L_clm (u 0 • sphereTangentProj3 q (basisVec3 0) +
        u 1 • sphereTangentProj3 q (basisVec3 1) +
        u 2 • sphereTangentProj3 q (basisVec3 2))) μ := by
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hproj_u] at hlin
  change (L_clm (sphereTangentProj3 q (basisVec3 0)) μ + q 0 * L₀ (Ψ₀ r q) μ) * u 0 +
      (L_clm (sphereTangentProj3 q (basisVec3 1)) μ + q 1 * L₀ (Ψ₀ r q) μ) * u 1 +
      (L_clm (sphereTangentProj3 q (basisVec3 2)) μ + q 2 * L₀ (Ψ₀ r q) μ) * u 2 =
    L_clm u μ
  linear_combination hlin + (L₀ (Ψ₀ r q) μ) * hu_dot

/-- `4 × 4` meridian adapter matrix `A(Γ₀, y)` satisfying
`J_corot(r, y, θ) = M_reg(r, sphereChart2 y θ) * rotZMat4 θ * A(Γ₀, y)` for all `y ∈ (-1, 1)` and
`θ ∈ ℝ`. -/
def meridianAdapterMat4 (Γ₀ y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt (1 - y ^ 2)
  !![0, Γ₀ * s, -y / s, 0;
     0, 0,      0,      s;
     0, Γ₀ * y, 1,      0;
     1, 0,      0,      0]

/-- Explicit inverse `A(Γ₀, y)⁻¹` of `meridianAdapterMat4 Γ₀ y` on `y ∈ (-1, 1)`. -/
def meridianAdapterInvMat4 (Γ₀ y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt (1 - y ^ 2)
  !![0,        0,      0,        1;
     s / Γ₀,   0,      y / Γ₀,   0;
     -s * y,   0,      s ^ 2,    0;
     0,        1 / s,  0,        0]

lemma meridianAdapterInvMat4_mul {Γ₀ y : ℝ} (hΓ : Γ₀ ≠ 0) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    meridianAdapterInvMat4 Γ₀ y * meridianAdapterMat4 Γ₀ y = 1 := by
  have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  have hs_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := hs_pos.ne'
  have hsq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 :=
    Real.sq_sqrt (by nlinarith [hy.1, hy.2])
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [meridianAdapterInvMat4, meridianAdapterMat4] <;>
    field_simp [hΓ, hs_ne] <;>
    nlinarith [hsq]

lemma mul_meridianAdapterInvMat4 {Γ₀ y : ℝ} (hΓ : Γ₀ ≠ 0) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    meridianAdapterMat4 Γ₀ y * meridianAdapterInvMat4 Γ₀ y = 1 := by
  have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  have hs_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := hs_pos.ne'
  have hsq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 :=
    Real.sq_sqrt (by nlinarith [hy.1, hy.2])
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [meridianAdapterInvMat4, meridianAdapterMat4] <;>
    field_simp [hΓ, hs_ne] <;>
    nlinarith [hsq]

/-- Exact meridian adapter factorization
`corotGncJacMat4 T Z L₀ Γ_DL Ω_rot Ψ₀ r y θ = M_reg(r, sphereChart2 y θ) * rotZMat4 θ * A(Γ₀, y)`
for all `y ∈ Ioo (-1, 1)` and `θ ∈ ℝ` (`0 sorry`). -/
theorem corotGncJacMat4_eq_regFrame_mul_adapter
    {T Z L₀ : VecField4} {Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {Ω_rot r y θ : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1)
    (hΓ_rot : Γ_DL (Ψ₀ 0 (sphereChart2 y θ)) =
      Γ_DL (Ψ₀ 0 (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y))) :
    corotGncJacMat4 T Z L₀ Γ_DL Ω_rot Ψ₀ r y θ =
      collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (sphereChart2 y θ) * rotZMat4 θ *
        meridianAdapterMat4 (Γ_DL (Ψ₀ 0 (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y))) y := by
  have hq_S2 : sphereChart2 y θ ∈ unitSphere2 :=
    sphereChart2_mem_unitSphere2 ⟨hy.1.le, hy.2.le⟩ θ
  have hs_ne : Real.sqrt (1 - y ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne'
  have hcol1 := collarRegFrameMat4_mulVec_rad (T := T) (Z := Z) (L₀ := L₀)
    (Ω_rot := Ω_rot) (r := r) (Ψ₀ := Ψ₀) hq_S2
  have hcol2 := collarRegFrameMat4_mulVec_tan (T := T) (Z := Z) (L₀ := L₀)
    (Ω_rot := Ω_rot) (r := r) (Ψ₀ := Ψ₀) (inner_sphereChart2_sphereChartDy3 hy θ)
  have hcol3 := collarRegFrameMat4_mulVec_tan (T := T) (Z := Z) (L₀ := L₀)
    (Ω_rot := Ω_rot) (r := r) (Ψ₀ := Ψ₀) (inner_sphereChart2_sphereChartDphi3 y θ)
  ext μ A
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases A
  · -- Column 0: K
    simp [corotGncJacMat4, meridianAdapterMat4, rotZMat4, collarRegFrameMat4, collarRegVec4]
  · -- Column 1: Γ₀ * L₀
    simp only [Fin.mk_one, Fin.isValue, corotGncJacMat4, hΓ_rot, ← hcol1 μ]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sphereChart2,
      meridianAdapterMat4, rotZMat4]
    ring
  · -- Column 2: d(Ψ₀ r)_q (sphereChartDy3 y θ)
    simp only [Fin.reduceFinMk, Fin.isValue, corotGncJacMat4, ← hcol2 μ]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sphereChartDy3,
      meridianAdapterMat4, rotZMat4]
    field_simp [hs_ne]
  · -- Column 3: d(Ψ₀ r)_q (sphereChartDphi3 y θ)
    simp only [Fin.reduceFinMk, Fin.isValue, corotGncJacMat4, ← hcol3 μ]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sphereChartDphi3, sphereAzimuthVec3,
      meridianAdapterMat4, rotZMat4]
    ring

/-- Pointwise contravariant GNC metric adapter conjugation:
whenever `M_reg(r, sphereChart2 y θ)` and `g(Ψ₀ r (sphereChart2 y θ))` are nonsingular,
`g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0` automatically holds and
`boostedGncInvMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂ = A_inv * (rotZMat4 (-θ) * G_reg_inv(r, sphereChart2 y θ) * rotZMat4 θ) * A_invᵀ`
(`0 sorry`). -/
theorem corotGncInvMat4_eq_adapterInv_regInvMetric
    {g : Sym2Field4} {T Z L₀ : VecField4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {Ω_rot r y θ F h₁ h₂ : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1)
    (hSymm : (g (Ψ₀ r (sphereChart2 y θ))).IsSymm)
    (hdet_g : (g (Ψ₀ r (sphereChart2 y θ))).det ≠ 0)
    (hdet_M : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (sphereChart2 y θ)).det ≠ 0)
    (hΓ_ne : Γ_DL (Ψ₀ 0 (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)) ≠ 0)
    (hΓ_rot : Γ_DL (Ψ₀ 0 (sphereChart2 y θ)) =
      Γ_DL (Ψ₀ 0 (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)))
    (hL₀_null : quadForm4 (g (Ψ₀ r (sphereChart2 y θ))) (L₀ (Ψ₀ r (sphereChart2 y θ))) = 0)
    (hKL₀ : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
      (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
      (L₀ (Ψ₀ r (sphereChart2 y θ))) = 1)
    (hL₀_orth : ∀ u : Vec3, @inner ℝ Vec3 _ (sphereChart2 y θ) u = 0 →
      bilinForm4 (g (Ψ₀ r (sphereChart2 y θ))) (L₀ (Ψ₀ r (sphereChart2 y θ)))
        (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) u) = 0)
    (hKK : quadForm4 (g (Ψ₀ r (sphereChart2 y θ)))
      (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ))) = r ^ 2 * F)
    (hKy : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
      (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
      (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDy3 y θ)) = r * h₁)
    (hKp : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
      (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
      (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDphi3 y θ)) = r * h₂) :
    let q := sphereChart2 y θ
    let x := Ψ₀ r q
    let Γ₀ := Γ_DL (Ψ₀ 0 (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y))
    let Vy := fderiv ℝ (Ψ₀ r) q (sphereChartDy3 y θ)
    let Vp := fderiv ℝ (Ψ₀ r) q (sphereChartDphi3 y θ)
    let g₁₁ := quadForm4 (g x) Vy
    let g₁₂ := bilinForm4 (g x) Vy Vp
    let g₂₂ := quadForm4 (g x) Vp
    let Ainv := meridianAdapterInvMat4 Γ₀ y
    g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0 ∧
    (g x)⁻¹ = corotGncJacMat4 T Z L₀ Γ_DL Ω_rot Ψ₀ r y θ *
      boostedGncInvMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂ *
      (corotGncJacMat4 T Z L₀ Γ_DL Ω_rot Ψ₀ r y θ).transpose ∧
    boostedGncInvMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂ =
      Ainv * (rotZMat4 (-θ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q * rotZMat4 θ) *
        Ainv.transpose := by
  intro q x Γ₀ Vy Vp g₁₁ g₁₂ g₂₂ Ainv
  have hΓ_q_ne : Γ_DL (Ψ₀ 0 q) ≠ 0 := by rwa [hΓ_rot]
  rcases corotGncJacMat4_gram_and_inv_metric_eq (Ω_rot := Ω_rot) (F := F) (h₁ := h₁) (h₂ := h₂)
      hy hSymm hdet_g hΓ_q_ne hL₀_null hKL₀ hL₀_orth hKK hKy hKp with
    ⟨hgram, hginv_imp⟩
  let J := corotGncJacMat4 T Z L₀ Γ_DL Ω_rot Ψ₀ r y θ
  let M := collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q
  let A := meridianAdapterMat4 Γ₀ y
  have hJ_eq : J = M * rotZMat4 θ * A :=
    corotGncJacMat4_eq_regFrame_mul_adapter hy hΓ_rot
  have hA_det : A.det ≠ 0 := by
    intro h0
    have hm := congr_arg Matrix.det (meridianAdapterInvMat4_mul hΓ_ne hy)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hm
    exact zero_ne_one hm
  have hJ_det : J.det ≠ 0 := by
    rw [hJ_eq, Matrix.det_mul, Matrix.det_mul, rotZMat4_det, mul_one]
    exact mul_ne_zero hdet_M hA_det
  have hΔ : g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0 := by
    intro hΔ0
    have hd := congr_arg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, boostedGncMat4_det,
        hΔ0, mul_zero] at hd
    exact mul_ne_zero (mul_ne_zero hJ_det hdet_g) hJ_det hd
  have hginv := hginv_imp hΔ
  have hΓ_rw : Γ_DL (Ψ₀ 0 q) = Γ₀ := hΓ_rot
  rw [hΓ_rw] at hginv
  refine ⟨hΔ, hginv, ?_⟩
  -- Left-inverse L := Ainv * rotZMat4 (-θ) * M⁻¹ satisfies L * J = 1
  let L := Ainv * rotZMat4 (-θ) * M⁻¹
  have hLJ : L * J = 1 := by
    dsimp [L]
    rw [hJ_eq]
    have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_M)
    have hR : rotZMat4 (-θ) * rotZMat4 θ = 1 := rotZMat4_neg_mul θ
    have hAA : Ainv * A = 1 := meridianAdapterInvMat4_mul hΓ_ne hy
    calc Ainv * rotZMat4 (-θ) * M⁻¹ * (M * rotZMat4 θ * A)
        = Ainv * rotZMat4 (-θ) * (M⁻¹ * M) * rotZMat4 θ * A := by simp only [Matrix.mul_assoc]
      _ = Ainv * (rotZMat4 (-θ) * rotZMat4 θ) * A := by
            rw [hMinvM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Ainv * A := by rw [hR, Matrix.mul_one]
      _ = 1 := hAA
  have hJTLT : J.transpose * L.transpose = 1 := by
    rw [← Matrix.transpose_mul, hLJ, Matrix.transpose_one]
  let Ginv := boostedGncInvMat4 r Γ₀ F h₁ h₂ g₁₁ g₁₂ g₂₂
  have hconj : L * (g x)⁻¹ * L.transpose = Ginv := by
    calc L * (g x)⁻¹ * L.transpose
        = L * (J * Ginv * J.transpose) * L.transpose := by rw [hginv]
      _ = (L * J) * Ginv * (J.transpose * L.transpose) := by simp only [Matrix.mul_assoc]
      _ = Ginv := by rw [hLJ, hJTLT, Matrix.one_mul, Matrix.mul_one]
  change Ginv = _
  rw [← hconj]
  dsimp [L, M, x, regInvMetricMat4]
  simp only [Matrix.transpose_mul, rotZMat4_transpose, neg_neg, Matrix.mul_assoc]

lemma regInvMetricMat4_def (g : Sym2Field4) (T Z L₀ : VecField4) (Ω_rot : ℝ)
    (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) :
    regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q =
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹ * (g (Ψ₀ r q))⁻¹ *
        ((collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q)⁻¹).transpose := rfl

attribute [irreducible] regInvMetricMat4

/-- Quadratic / bilinear form `∑ a b, M a b * u a * v b` of a `4 × 4` matrix on `Fin 4 → ℝ`. -/
def quadMat4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, M a b * u a * v b

/-- Polynomial `Fin 4 → ℝ` test vectors extracting the 5 radial/angular wave coefficients from
`avgRegInvMetricMat4` smoothly across `r = 0` and both poles. -/
def wRad4 (q : Vec3) : Fin 4 → ℝ := ![q 0, q 1, q 2, 0]
def vMer4 (q : Vec3) : Fin 4 → ℝ := ![-q 2, 0, q 0, 0]
def vAzi4 : Fin 4 → ℝ := ![0, 1, 0, 0]
def wMerScaled4 (q : Vec3) : Fin 4 → ℝ := ![-q 2 * q 0, -q 2 * q 1, (q 0) ^ 2 + (q 1) ^ 2, 0]
def wAziScaled4 (q : Vec3) : Fin 4 → ℝ := ![-q 1, q 0, 0, 0]

/-- Exact algebraic entries of `A(Γ₀, y)⁻¹ * M * (A(Γ₀, y)⁻¹)ᵀ` at `q₀ = mkVec3 (√(1 - y²)) 0 y`
for any `4 × 4` matrix `M` and any `y ∈ Ioo (-1, 1)` (`0 sorry`). -/
lemma meridianAdapterInvMat4_conj_entries
    (M : Matrix (Fin 4) (Fin 4) ℝ) {Γ₀ y : ℝ} (hΓ : Γ₀ ≠ 0) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
    let Ainv := meridianAdapterInvMat4 Γ₀ y
    let C := Ainv * M * Ainv.transpose
    C 0 0 = M 3 3 ∧
    C 0 1 = (1 / Γ₀) * ∑ b : Fin 4, M 3 b * wRad4 q₀ b ∧
    C 1 0 = (1 / Γ₀) * ∑ a : Fin 4, M a 3 * wRad4 q₀ a ∧
    C 1 1 = (1 / Γ₀ ^ 2) * quadMat4 M (wRad4 q₀) (wRad4 q₀) ∧
    C 1 2 = (1 / Γ₀) * quadMat4 M (wRad4 q₀) (wMerScaled4 q₀) ∧
    C 2 1 = (1 / Γ₀) * quadMat4 M (wMerScaled4 q₀) (wRad4 q₀) ∧
    C 1 3 = (1 / (Γ₀ * (1 - y ^ 2))) * quadMat4 M (wRad4 q₀) (wAziScaled4 q₀) ∧
    C 3 1 = (1 / (Γ₀ * (1 - y ^ 2))) * quadMat4 M (wAziScaled4 q₀) (wRad4 q₀) ∧
    C 2 2 = (1 - y ^ 2) * quadMat4 M (vMer4 q₀) (vMer4 q₀) ∧
    C 2 3 = quadMat4 M (vMer4 q₀) vAzi4 ∧
    C 3 2 = quadMat4 M vAzi4 (vMer4 q₀) ∧
    C 3 3 = (1 / (1 - y ^ 2)) * quadMat4 M vAzi4 vAzi4 := by
  let m : Fin 4 → Fin 4 → ℝ := fun a b => M a b
  change (let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
    let Ainv := meridianAdapterInvMat4 Γ₀ y
    let C := Ainv * Matrix.of m * Ainv.transpose
    C 0 0 = m 3 3 ∧
    C 0 1 = (1 / Γ₀) * ∑ b : Fin 4, m 3 b * wRad4 q₀ b ∧
    C 1 0 = (1 / Γ₀) * ∑ a : Fin 4, m a 3 * wRad4 q₀ a ∧
    C 1 1 = (1 / Γ₀ ^ 2) * quadMat4 (Matrix.of m) (wRad4 q₀) (wRad4 q₀) ∧
    C 1 2 = (1 / Γ₀) * quadMat4 (Matrix.of m) (wRad4 q₀) (wMerScaled4 q₀) ∧
    C 2 1 = (1 / Γ₀) * quadMat4 (Matrix.of m) (wMerScaled4 q₀) (wRad4 q₀) ∧
    C 1 3 = (1 / (Γ₀ * (1 - y ^ 2))) * quadMat4 (Matrix.of m) (wRad4 q₀) (wAziScaled4 q₀) ∧
    C 3 1 = (1 / (Γ₀ * (1 - y ^ 2))) * quadMat4 (Matrix.of m) (wAziScaled4 q₀) (wRad4 q₀) ∧
    C 2 2 = (1 - y ^ 2) * quadMat4 (Matrix.of m) (vMer4 q₀) (vMer4 q₀) ∧
    C 2 3 = quadMat4 (Matrix.of m) (vMer4 q₀) vAzi4 ∧
    C 3 2 = quadMat4 (Matrix.of m) vAzi4 (vMer4 q₀) ∧
    C 3 3 = (1 / (1 - y ^ 2)) * quadMat4 (Matrix.of m) vAzi4 vAzi4)
  generalize (m : Fin 4 → Fin 4 → ℝ) = f
  clear M m
  intro q₀ Ainv C
  have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  have hs_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := hs_pos.ne'
  have hy_ne : 1 - y ^ 2 ≠ 0 := by clear *- hy; nlinarith [hy.1, hy.2]
  have hsq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 :=
    Real.sq_sqrt (by nlinarith [hy.1, hy.2])
  have h3 : (Real.sqrt (1 - y ^ 2)) ^ 3 = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by
    rw [pow_succ, hsq]
  have h4 : (Real.sqrt (1 - y ^ 2)) ^ 4 = (1 - y ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  dsimp only [C, Ainv, q₀]
  clear C Ainv q₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      meridianAdapterInvMat4, quadMat4, wRad4, vMer4, vAzi4, wMerScaled4, wAziScaled4,
      mkVec3_zero, mkVec3_one, mkVec3_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val]
  · ring
  · field_simp [hΓ]; ring
  · field_simp [hΓ]; ring
  · field_simp [hΓ]; ring
  · field_simp [hΓ]; nlinarith [hsq]
  · field_simp [hΓ]; nlinarith [hsq]
  · field_simp [hΓ, hs_ne, hy_ne]; linear_combination -(y * f 2 1) * hsq - (f 0 1) * h3
  · field_simp [hΓ, hs_ne, hy_ne]; linear_combination -(y * f 1 2) * hsq - (f 1 0) * h3
  · linear_combination -(y * (f 2 0 + f 0 2)) * h3 + (f 2 2) * h4 +
      ((y ^ 2 - 1) * f 2 2 + y ^ 2 * f 0 0) * hsq
  · field_simp [hs_ne]; nlinarith [hsq]
  · field_simp [hs_ne]; nlinarith [hsq]
  · field_simp [hs_ne, hy_ne]; linear_combination -(f 1 1) * hsq

/-! ### Smooth Quadratic Wave Coefficient Profiles, `q₀`-Evenness, Axis Vanishing, and Horizon Limits (`0 sorry`) -/

def phiRR (a₀ : ℝ) (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × Vec3) : ℝ :=
  quadMat4 (G_avg p.1 p.2) (wRad4 p.2) (wRad4 p.2) / (a₀ ^ 2 * (1 + (p.2 2) ^ 2))

def alphaRR (a₀ : ℝ) (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) : ℝ × Vec3 → ℝ :=
  hadamardQuotR (hadamardQuotR (phiRR a₀ G_avg))

def phiMA (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × Vec3) : ℝ :=
  quadMat4 (G_avg p.1 p.2) (vMer4 p.2) vAzi4

def phiRM (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × Vec3) : ℝ :=
  quadMat4 (G_avg p.1 p.2) (wRad4 p.2) (wMerScaled4 p.2)

def phiRA (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × Vec3) : ℝ :=
  quadMat4 (G_avg p.1 p.2) (wRad4 p.2) (wAziScaled4 p.2)

def ayyProf (a₀ : ℝ) (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × Vec3) : ℝ :=
  (a₀ ^ 2 * (1 + (p.2 2) ^ 2)) * quadMat4 (G_avg p.1 p.2) (vMer4 p.2) (vMer4 p.2) /
    alphaRR a₀ G_avg p

def wpProf (a₀ : ℝ) (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × Vec3) : ℝ :=
  (a₀ ^ 2 * (1 + (p.2 2) ^ 2)) * quadMat4 (G_avg p.1 p.2) vAzi4 vAzi4 /
    alphaRR a₀ G_avg p

def aypProf (a₀ : ℝ) (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × Vec3) : ℝ :=
  (a₀ ^ 2 * (1 + (p.2 2) ^ 2)) * evenQ0SqQuot (phiMA G_avg) p /
    alphaRR a₀ G_avg p

def ctyProf (a₀ : ℝ) (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × Vec3) : ℝ :=
  evenQ0SqQuot (hadamardQuotR (phiRM G_avg)) p / alphaRR a₀ G_avg p

def kProf (Ω_rot a₀ : ℝ) (G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × Vec3) : ℝ :=
  (-Ω_rot * hadamardQuotR (fun z => alphaRR a₀ G_avg z - 1) p -
    evenQ0SqQuot (hadamardQuotR (phiRA G_avg)) p) / alphaRR a₀ G_avg p

lemma contDiff_testVecs4 :
    (∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => wRad4 q a)) ∧
    (∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => vMer4 q a)) ∧
    (∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun _q : Vec3 => vAzi4 a)) ∧
    (∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => wMerScaled4 q a)) ∧
    (∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => wAziScaled4 q a)) := by
  have c0 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · fin_cases a <;> simp [wRad4, c0, c1, c2, contDiff_const]
  · fin_cases a <;> simp [vMer4, c0, c2.neg, contDiff_const]
  · fin_cases a <;> simp [vAzi4, contDiff_const]
  · fin_cases a
    · simpa [wMerScaled4] using c2.neg.mul c0
    · simpa [wMerScaled4] using c2.neg.mul c1
    · simpa [wMerScaled4] using (c0.pow 2).add (c1.pow 2)
    · simpa [wMerScaled4] using contDiff_const
  · fin_cases a <;> simp [wAziScaled4, c0, c1.neg, contDiff_const]

lemma contDiffOn_quadMat4_of_vecs
    {S : Set (ℝ × Vec3)} {G_avg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    {u v : Vec3 → Fin 4 → ℝ}
    (hG : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => G_avg p.1 p.2 a b) S)
    (hu : ∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => u q a))
    (hv : ∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => v q a)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => quadMat4 (G_avg p.1 p.2) (u p.2) (v p.2)) S := by
  unfold quadMat4
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    ((hG a b).mul ((hu a).comp contDiff_snd).contDiffOn).mul
      ((hv b).comp contDiff_snd).contDiffOn

/-- `q₀`-evenness of all 6 quadratic forms of an `SO(2)`-equivariant matrix family `G_avg` (`0 sorry`). -/
private def flipXYVec4 (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-v 0, -v 1, v 2, v 3]

private lemma quadMat4_rotZMat4_pi_conj (A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) :
    quadMat4 (rotZMat4 Real.pi * A * rotZMat4 (-Real.pi)) u v =
      quadMat4 A (flipXYVec4 u) (flipXYVec4 v) := by
  have hL : ∀ k : Fin 4,
      (rotZMat4 Real.pi * A) 0 k = -A 0 k ∧
      (rotZMat4 Real.pi * A) 1 k = -A 1 k ∧
      (rotZMat4 Real.pi * A) 2 k = A 2 k ∧
      (rotZMat4 Real.pi * A) 3 k = A 3 k := fun k => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_four];
       simp [rotZMat4, Real.cos_pi, Real.sin_pi])
  have hR : ∀ a : Fin 4,
      (rotZMat4 Real.pi * A * rotZMat4 (-Real.pi)) a 0 = -(rotZMat4 Real.pi * A) a 0 ∧
      (rotZMat4 Real.pi * A * rotZMat4 (-Real.pi)) a 1 = -(rotZMat4 Real.pi * A) a 1 ∧
      (rotZMat4 Real.pi * A * rotZMat4 (-Real.pi)) a 2 = (rotZMat4 Real.pi * A) a 2 ∧
      (rotZMat4 Real.pi * A * rotZMat4 (-Real.pi)) a 3 = (rotZMat4 Real.pi * A) a 3 := fun a => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_four];
       simp [rotZMat4, Real.cos_pi, Real.sin_pi])
  unfold quadMat4 flipXYVec4
  simp only [Fin.sum_univ_four,
    (hR _).1, (hR _).2.1, (hR _).2.2.1, (hR _).2.2.2,
    (hL _).1, (hL _).2.1, (hL _).2.2.1, (hL _).2.2.2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma quadMat4_even_q0_of_rotZ3_pi
    {M : Vec3 → Matrix (Fin 4) (Fin 4) ℝ} {u y : ℝ}
    (hpi : M (mkVec3 (-u) 0 y) = rotZMat4 Real.pi * M (mkVec3 u 0 y) * rotZMat4 (-Real.pi)) :
    let q := mkVec3 u 0 y
    let q' := mkVec3 (-u) 0 y
    quadMat4 (M q') (wRad4 q') (wRad4 q') = quadMat4 (M q) (wRad4 q) (wRad4 q) ∧
    quadMat4 (M q') (vMer4 q') (vMer4 q') = quadMat4 (M q) (vMer4 q) (vMer4 q) ∧
    quadMat4 (M q') vAzi4 vAzi4 = quadMat4 (M q) vAzi4 vAzi4 ∧
    quadMat4 (M q') (vMer4 q') vAzi4 = quadMat4 (M q) (vMer4 q) vAzi4 ∧
    quadMat4 (M q') (wRad4 q') (wMerScaled4 q') = quadMat4 (M q) (wRad4 q) (wMerScaled4 q) ∧
    quadMat4 (M q') (wRad4 q') (wAziScaled4 q') = quadMat4 (M q) (wRad4 q) (wAziScaled4 q) := by
  intro q q'
  dsimp only [q, q']
  rw [hpi]
  simp only [quadMat4_rotZMat4_pi_conj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold quadMat4 flipXYVec4;
     simp only [Fin.sum_univ_four, wRad4, vMer4, vAzi4, wMerScaled4, wAziScaled4,
       mkVec3_zero, mkVec3_one, mkVec3_two,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
     ring)

/-- Pure 1D calculus lemma: if `F : ℝ × Vec3 → ℝ` is smooth on `Ioo (-r_reg) r_reg ×ˢ O_reg` and
satisfies `|F (r, q) - r ^ 2| ≤ C * |r| ^ 3` for all `r ∈ Ioo (-r_reg) r_reg` at a point `q ∈ O_reg`,
then `F (0, q) = 0`, `hadamardQuotR F (0, q) = 0`, `hadamardQuotR F (r, q) = F (r, q) / r` for
`r ≠ 0`, `hadamardQuotR (hadamardQuotR F) (0, q) = 1`, and for `r ∈ Ioo (-(r_reg / 3)) (r_reg / 3)`
with `r ≠ 0`, `hadamardQuotR (hadamardQuotR F) (r, q) = F (r, q) / r ^ 2` (`0 sorry`). -/
lemma double_hadamard_of_sq_approx
    {r_reg C : ℝ} (hr_reg : 0 < r_reg) {O_reg : Set Vec3} (hOpen_O : IsOpen O_reg)
    {F : ℝ × Vec3 → ℝ} (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r_reg) r_reg ×ˢ O_reg))
    {q : Vec3} (hq : q ∈ O_reg)
    (happrox : ∀ r ∈ Ioo (-r_reg) r_reg, |F (r, q) - r ^ 2| ≤ C * |r| ^ 3) :
    F (0, q) = 0 ∧
    hadamardQuotR F (0, q) = 0 ∧
    (∀ r ∈ Ioo (-r_reg) r_reg, r ≠ 0 → hadamardQuotR F (r, q) = F (r, q) / r) ∧
    hadamardQuotR (hadamardQuotR F) (0, q) = 1 ∧
    (∀ r ∈ Ioo (-(r_reg / 3)) (r_reg / 3), r ≠ 0 →
      hadamardQuotR (hadamardQuotR F) (r, q) = F (r, q) / r ^ 2) := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-r_reg) r_reg := ⟨by linarith, hr_reg⟩
  have hF0 : F (0, q) = 0 := by
    have h0 := happrox 0 h0_mem
    simp at h0
    exact h0
  have hQ1 := hadamardQuotR_properties hr_reg hOpen_O hF_sm
  have hQ1_div : ∀ r ∈ Ioo (-r_reg) r_reg, r ≠ 0 → hadamardQuotR F (r, q) = F (r, q) / r :=
    fun r hr hr_ne => hQ1.2.1 r hr q hq hF0 hr_ne
  -- Show HasDerivAt (fun r => F (r, q)) 0 0 from |F (r, q) - r^2| ≤ C |r|^3
  have hOpenS : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  have hdF_at0 : HasDerivAt (fun r => F (r, q)) (fderiv ℝ F (0, q) (1, 0)) 0 := by
    have hd : DifferentiableAt ℝ F (0, q) :=
      (hF_sm.contDiffAt (hOpenS.mem_nhds ⟨h0_mem, hq⟩)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun r : ℝ => (r, q)) (1, 0) (0 : ℝ) := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) q).hasFDerivAt).hasDerivAt
    exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  have hdF_zero : HasDerivAt (fun r => F (r, q)) 0 0 := by
    rw [hasDerivAt_iff_tendsto]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    let C' := max C 0 + 1
    have hC'_pos : 0 < C' := by dsimp [C']; positivity
    let δ := min (r_reg / 2) (min (ε / 2) (Real.sqrt (ε / (2 * C'))))
    have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity)))
    refine ⟨δ, hδ_pos, fun r hr_dist => ?_⟩
    rw [Real.dist_eq, sub_zero] at hr_dist ⊢
    simp only [hF0, sub_zero, smul_zero]
    by_cases hr0 : r = 0
    · subst hr0; simp [hF0, hε]
    · have hr_abs_pos : 0 < |r| := abs_pos.mpr hr0
      have hr_mem : r ∈ Ioo (-r_reg) r_reg := by
        have hlt : |r| < r_reg / 2 := lt_of_lt_of_le hr_dist (min_le_left _ _)
        have ha := abs_lt.mp hlt
        exact ⟨by linarith, by linarith⟩
      have hb := happrox r hr_mem
      have hC_le : C ≤ C' := by dsimp [C']; linarith [le_max_left C 0]
      have h1 : |F (r, q)| ≤ |r| ^ 2 + C' * |r| ^ 3 := by
        have htri : |F (r, q)| ≤ |F (r, q) - r ^ 2| + |r ^ 2| := by
          calc |F (r, q)| = |(F (r, q) - r ^ 2) + r ^ 2| := by ring_nf
            _ ≤ |F (r, q) - r ^ 2| + |r ^ 2| := abs_add_le _ _
        have hpow : C * |r| ^ 3 ≤ C' * |r| ^ 3 :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
        rw [abs_pow] at htri
        linarith
      have hdiv : |r|⁻¹ * |F (r, q)| ≤ |r| + C' * |r| ^ 2 := by
        calc |r|⁻¹ * |F (r, q)| ≤ |r|⁻¹ * (|r| ^ 2 + C' * |r| ^ 3) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = |r| + C' * |r| ^ 2 := by field_simp [hr_abs_pos.ne']
      have hr_lt_eps2 : |r| < ε / 2 :=
        lt_of_lt_of_le hr_dist (le_trans (min_le_right _ _) (min_le_left _ _))
      have hr_lt_sq : |r| < Real.sqrt (ε / (2 * C')) :=
        lt_of_lt_of_le hr_dist (le_trans (min_le_right _ _) (min_le_right _ _))
      have hr2_lt : C' * |r| ^ 2 < ε / 2 := by
        have hsq_lt : |r| ^ 2 < ε / (2 * C') := by
          calc |r| ^ 2 < (Real.sqrt (ε / (2 * C'))) ^ 2 :=
                pow_lt_pow_left₀ hr_lt_sq (abs_nonneg _) (by norm_num)
            _ = ε / (2 * C') := Real.sq_sqrt (by positivity)
        calc C' * |r| ^ 2 < C' * (ε / (2 * C')) := mul_lt_mul_of_pos_left hsq_lt hC'_pos
          _ = ε / 2 := by field_simp [hC'_pos.ne']
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      linarith
  have hfderiv0 : fderiv ℝ F (0, q) (1, 0) = 0 := hdF_at0.unique hdF_zero
  have hQ1_0 : hadamardQuotR F (0, q) = 0 := by
    rw [hQ1.2.2.1 0 h0_mem q hq, hfderiv0]
  -- Now apply hadamardQuotR_properties to Q1 := hadamardQuotR F on Ioo (-(r_reg/3)) (r_reg/3) ×ˢ O_reg
  let r_sub := r_reg / 3
  have hr_sub : 0 < r_sub := by dsimp [r_sub]; positivity
  have h0_sub : (0 : ℝ) ∈ Ioo (-r_sub) r_sub := ⟨by linarith, hr_sub⟩
  have hQ2 := hadamardQuotR_properties hr_sub hOpen_O hQ1.1
  have hOpenSub : IsOpen (Ioo (-r_sub) r_sub ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  have hdQ1_at0 : HasDerivAt (fun r => hadamardQuotR F (r, q))
      (fderiv ℝ (hadamardQuotR F) (0, q) (1, 0)) 0 := by
    have hd : DifferentiableAt ℝ (hadamardQuotR F) (0, q) :=
      (hQ1.1.contDiffAt (hOpenSub.mem_nhds ⟨h0_sub, hq⟩)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun r : ℝ => (r, q)) (1, 0) (0 : ℝ) := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) q).hasFDerivAt).hasDerivAt
    exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  have hdQ1_one : HasDerivAt (fun r => hadamardQuotR F (r, q)) 1 0 := by
    rw [hasDerivAt_iff_tendsto]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    let C' := max C 0 + 1
    have hC'_pos : 0 < C' := by dsimp [C']; positivity
    let δ := min (r_sub / 2) (ε / (2 * C'))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    refine ⟨δ, hδ_pos, fun r hr_dist => ?_⟩
    rw [Real.dist_eq, sub_zero] at hr_dist ⊢
    simp only [hQ1_0, sub_zero, smul_eq_mul, mul_one]
    by_cases hr0 : r = 0
    · subst hr0; simp [hQ1_0, hε]
    · have hr_abs_pos : 0 < |r| := abs_pos.mpr hr0
      have hr_mem : r ∈ Ioo (-r_reg) r_reg := by
        have hlt : |r| < r_sub / 2 := lt_of_lt_of_le hr_dist (min_le_left _ _)
        have ha := abs_lt.mp hlt
        dsimp [r_sub] at ha
        exact ⟨by linarith, by linarith⟩
      rw [hQ1_div r hr_mem hr0]
      have hb := happrox r hr_mem
      have hC_le : C ≤ C' := by dsimp [C']; linarith [le_max_left C 0]
      have h1 : |r⁻¹ * (F (r, q) / r - r)| ≤ C' * |r| := by
        have hrw : r⁻¹ * (F (r, q) / r - r) = (F (r, q) - r ^ 2) / r ^ 2 := by
          field_simp [hr0]
        rw [hrw, abs_div, abs_pow, div_le_iff₀ (pow_pos hr_abs_pos 2)]
        calc |F (r, q) - r ^ 2| ≤ C * |r| ^ 3 := hb
          _ ≤ C' * |r| ^ 3 := mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = C' * |r| * |r| ^ 2 := by ring
      have hr_lt : |r| < ε / (2 * C') := lt_of_lt_of_le hr_dist (min_le_right _ _)
      have h2 : C' * |r| < ε / 2 := by
        calc C' * |r| < C' * (ε / (2 * C')) := mul_lt_mul_of_pos_left hr_lt hC'_pos
          _ = ε / 2 := by field_simp [hC'_pos.ne']
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), ← abs_inv, ← abs_mul]
      linarith
  have hfderivQ1 : fderiv ℝ (hadamardQuotR F) (0, q) (1, 0) = 1 := hdQ1_at0.unique hdQ1_one
  have hQ2_0 : hadamardQuotR (hadamardQuotR F) (0, q) = 1 := by
    rw [hQ2.2.2.1 0 h0_sub q hq, hfderivQ1]
  refine ⟨hF0, hQ1_0, hQ1_div, hQ2_0, fun r hr hr_ne => ?_⟩
  have hr_full : r ∈ Ioo (-r_reg) r_reg := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [hQ2.2.1 r hr q hq hQ1_0 hr_ne, hQ1_div r hr_full hr_ne, div_div, ← sq]

/-- On the horizon `r = 0`, `K(Ψ₀ 0 q)` is `g`-orthogonal to `d(Ψ₀ 0)_q u` for every `q ∈ O_S2` and
every `u : Vec3` (`0 sorry`). -/
lemma horizon_gen_orth_psi0
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z : VecField4} {r_fn : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2)
    {Ω_rot r₀ : ℝ} (hr₀ : 0 < r₀)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    {q : Vec3} (hq_O : q ∈ O_S2) (u : Vec3) :
    bilinForm4 (g (Ψ₀ 0 q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ 0 q))
      (fderiv ℝ (Ψ₀ 0) q u) = 0 := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  have hxU : Ψ₀ 0 q ∈ U := hΨ₀_U 0 h0_mem q hq_O
  have hxH : Ψ₀ 0 q ∈ H := hΨ₀_H q hq_O
  rcases hK_norm (Ψ₀ 0 q) hxH with ⟨α, _hα, hK_eq⟩
  have hOpenP : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  have hΨ0_diff : DifferentiableAt ℝ (Ψ₀ 0) q :=
    ((hΨ₀_sm.contDiffAt (hOpenP.mem_nhds ⟨h0_mem, hq_O⟩)).differentiableAt (by simp)).comp q
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) q).differentiableAt
  have hrf_diff : DifferentiableAt ℝ r_fn (Ψ₀ 0 q) :=
    (hrf_sm.contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hcomp_ev : (r_fn ∘ Ψ₀ 0) =ᶠ[nhds q] fun _ => (0 : ℝ) := by
    filter_upwards [hOpen_O.mem_nhds hq_O] with z hz
    exact hΨ₀_rf 0 h0_mem z hz
  have hdf0 : fderiv ℝ (r_fn ∘ Ψ₀ 0) q u = 0 := by
    rw [hcomp_ev.fderiv_eq]; simp
  rw [fderiv_comp q hrf_diff hΨ0_diff, ContinuousLinearMap.comp_apply] at hdf0
  have hgrad_expand :
      fderiv ℝ r_fn (Ψ₀ 0 q) (fderiv ℝ (Ψ₀ 0) q u) =
        ∑ ν : Fin 4, pderiv4 ν r_fn (Ψ₀ 0 q) * (fderiv ℝ (Ψ₀ 0) q u) ν := by
    have hv := vec4_eq_sum_basis (fderiv ℝ (Ψ₀ 0) q u)
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rw [hgrad_expand] at hdf0
  unfold bilinForm4 collarHorizonGen4
  calc ∑ μ : Fin 4, ∑ ν : Fin 4,
          g (Ψ₀ 0 q) μ ν * (T (Ψ₀ 0 q) - Ω_rot • Z (Ψ₀ 0 q)) μ * (fderiv ℝ (Ψ₀ 0) q u) ν
      = ∑ ν : Fin 4, (∑ μ : Fin 4, g (Ψ₀ 0 q) μ ν * (T (Ψ₀ 0 q) - Ω_rot • Z (Ψ₀ 0 q)) μ) *
          (fderiv ℝ (Ψ₀ 0) q u) ν := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_mul]
    _ = α * (∑ ν : Fin 4, pderiv4 ν r_fn (Ψ₀ 0 q) * (fderiv ℝ (Ψ₀ 0) q u) ν) := by
          simp_rw [hK_eq]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
    _ = 0 := by rw [hdf0, mul_zero]

private lemma fderiv_vec4_eq_sum_pderiv4 {f : Vec4 → ℝ} {x v : Vec4} :
    fderiv ℝ f x v = ∑ μ : Fin 4, v μ * pderiv4 μ f x := by
  have hv := vec4_eq_sum_basis v
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

lemma gammaDL_psi0_eq_at_zero
    {U : Set Vec4} (hOpenU : IsOpen U)
    {L₀ : VecField4} {Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {r₀ r : ℝ} {q : Vec3}
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hL₀_Γ : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0)
    (hΨ₀_U : ∀ s ∈ Ioo (-r₀) r₀, ∀ z ∈ O_S2, Ψ₀ s z ∈ U)
    (hΨ₀_deriv : ∀ s ∈ Ioo (-r₀) r₀, ∀ z ∈ O_S2,
      HasDerivAt (fun w => Ψ₀ w z) (Γ_DL (Ψ₀ 0 z) • L₀ (Ψ₀ s z)) s)
    (hr : r ∈ Ioo (-r₀) r₀) (hq : q ∈ O_S2) :
    Γ_DL (Ψ₀ r q) = Γ_DL (Ψ₀ 0 q) := by
  have hr_abs : |r| < r₀ := abs_lt.mpr hr
  have hderiv0 : ∀ s ∈ Icc (-|r|) |r|,
      HasDerivAt (fun w => Γ_DL (Ψ₀ w q) - Γ_DL (Ψ₀ 0 q)) 0 s := by
    intro s hs
    have hs_ioo : s ∈ Ioo (-r₀) r₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hxU : Ψ₀ s q ∈ U := hΨ₀_U s hs_ioo q hq
    have hΓ_d : DifferentiableAt ℝ Γ_DL (Ψ₀ s q) :=
      (hΓ_sm.contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
    have hc := (hΓ_d.hasFDerivAt.comp_hasDerivAt s (hΨ₀_deriv s hs_ioo q hq)).sub_const
      (Γ_DL (Ψ₀ 0 q))
    have hval : fderiv ℝ Γ_DL (Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ s q)) = 0 := by
      rw [map_smul, smul_eq_mul, fderiv_vec4_eq_sum_pderiv4, hL₀_Γ (Ψ₀ s q) hxU, mul_zero]
    rwa [hval] at hc
  have hmvt := (mvt_abs_le_mul_abs (abs_nonneg r) le_rfl hderiv0 (sub_self _)
    (fun _ _ => by simp)).1 r ⟨neg_abs_le r, le_abs_self r⟩
  rw [zero_mul, abs_nonpos_iff] at hmvt
  linarith

/-- Fast opaque-matrix helper: if `G_reg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ` is `C^∞` on
`Ioo (-r_reg) r_reg ×ˢ O_reg` (`O_reg` `rotZ3`-invariant) and for every `θ : ℝ` the curve
`r ↦ quadMat4 (rotZMat4 (-θ) * G_reg r (rotZ3 θ q₀) * rotZMat4 θ) u v` has derivative `0` at
`r = 0`, then `p ↦ quadMat4 (avgRotZMat4 G_reg p.1 p.2) (u_fn p.2) (v_fn p.2)` (when `u_fn q₀ = u`
and `v_fn q₀ = v`) has `hadamardQuotR` equal to `0` at `(0, q₀)` (`0 sorry`). -/
private lemma hadamardQuotR_quadMat4_avg_eq_zero_at_horizon
    {O_reg : Set Vec3} {r_reg : ℝ} (hr_reg : 0 < r_reg)
    (hOpen_O : IsOpen O_reg) (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {G_reg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hG_sm : ∀ k l : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => G_reg p.1 p.2 k l) (Ioo (-r_reg) r_reg ×ˢ O_reg))
    {u_fn v_fn : Vec3 → Fin 4 → ℝ}
    (hu_sm : ∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => u_fn q a))
    (hv_sm : ∀ a : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => v_fn q a))
    {q₀ : Vec3} (hq₀ : q₀ ∈ O_reg)
    (hderiv_θ : ∀ θ : ℝ,
      HasDerivAt (fun r =>
        quadMat4 (rotZMat4 (-θ) * G_reg r (rotZ3 θ q₀) * rotZMat4 θ) (u_fn q₀) (v_fn q₀)) 0 0) :
    let F : ℝ × Vec3 → ℝ := fun p => quadMat4 (avgRotZMat4 G_reg p.1 p.2) (u_fn p.2) (v_fn p.2)
    hadamardQuotR F (0, q₀) = 0 := by
  intro F
  have h0_reg : (0 : ℝ) ∈ Ioo (-r_reg) r_reg := ⟨by linarith, hr_reg⟩
  have hGavg_sm := contDiffOn_avgRotZMat4 hOpen_O hrot_O hG_sm
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    contDiffOn_quadMat4_of_vecs hGavg_sm hu_sm hv_sm
  have hQ := hadamardQuotR_properties hr_reg hOpen_O hF_sm
  rw [hQ.2.2.1 0 h0_reg q₀ hq₀]
  have hOpenR : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  have hd_fderiv : HasDerivAt (fun r => F (r, q₀)) (fderiv ℝ F (0, q₀) (1, 0)) 0 := by
    have hd : DifferentiableAt ℝ F (0, q₀) :=
      (hF_sm.contDiffAt (hOpenR.mem_nhds ⟨h0_reg, hq₀⟩)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun r : ℝ => (r, q₀)) (1, 0) (0 : ℝ) := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).hasFDerivAt.prodMk
        (hasDerivAt_const (0 : ℝ) q₀).hasFDerivAt).hasDerivAt
    exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  let Ψ : ℝ × ℝ → ℝ := fun p =>
    quadMat4 (rotZMat4 (-p.2) * G_reg p.1 (rotZ3 p.2 q₀) * rotZMat4 p.2) (u_fn q₀) (v_fn q₀)
  let Dom : Set (ℝ × ℝ) := Ioo (-r_reg) r_reg ×ˢ (Set.univ : Set ℝ)
  have hOpen_Dom : IsOpen Dom := isOpen_Ioo.prod isOpen_univ
  have hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ Dom := by
    let Φ_p : ℝ × ℝ → ℝ × Vec3 := fun p => (p.1, rotZ3 p.2 q₀)
    have hΦp_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_p := by
      have hrew : Φ_p = fun p : ℝ × ℝ =>
          (p.1,
            (Real.cos p.2 * q₀ 0 - Real.sin p.2 * q₀ 1) • basisVec3 0 +
            (Real.sin p.2 * q₀ 0 + Real.cos p.2 * q₀ 1) • basisVec3 1 +
            (q₀ 2) • basisVec3 2) := by
        ext p
        · rfl
        · rename_i i
          fin_cases i <;> simp [Φ_p, rotZ3, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hrew]
      exact contDiff_fst.prodMk
        ((((((Real.contDiff_cos.comp contDiff_snd).mul contDiff_const).sub
             ((Real.contDiff_sin.comp contDiff_snd).mul contDiff_const)).smul contDiff_const).add
          ((((Real.contDiff_sin.comp contDiff_snd).mul contDiff_const).add
             ((Real.contDiff_cos.comp contDiff_snd).mul contDiff_const)).smul contDiff_const)).add
          contDiff_const)
    have hΦp_maps : MapsTo Φ_p Dom (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      fun p hp => ⟨hp.1, hrot_O p.2 hq₀⟩
    have hfn : Ψ = fun p : ℝ × ℝ =>
        ∑ a : Fin 4, ∑ b : Fin 4,
          (∑ k : Fin 4, ∑ l : Fin 4,
            rotZMat4 (-p.2) a k * G_reg p.1 (rotZ3 p.2 q₀) k l * rotZMat4 p.2 l b) *
            u_fn q₀ a * v_fn q₀ b := by
      ext p; unfold Ψ quadMat4
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      congr 2
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hfn]
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    refine ((ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ?_).mul
      contDiffOn_const).mul contDiffOn_const
    exact ((((contDiff_rotZMat4 a k).comp contDiff_snd.neg).contDiffOn).mul
      ((hG_sm k l).comp hΦp_sm.contDiffOn hΦp_maps)).mul
      (((contDiff_rotZMat4 l b).comp contDiff_snd).contDiffOn)
  let ev_r : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  let Ψ_r : ℝ → ℝ → ℝ := fun r θ => fderiv ℝ Ψ (r, θ) (1, 0)
  have hΨr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ_r) Dom :=
    ev_r.contDiff.comp_contDiffOn (hΨ_sm.fderiv_of_isOpen hOpen_Dom (by simp))
  let δ := r_reg / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hBox_sub : Icc (0 - δ) (0 + δ) ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ Dom :=
    Set.prod_mono (fun r hr => ⟨by dsimp [δ] at hr; linarith [hr.1, hr_reg],
      by dsimp [δ] at hr; linarith [hr.2, hr_reg]⟩) fun _ _ => trivial
  have hd_int := hasDerivAt_intervalIntegral_1d
    (hab := (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hδ_pos
    (φ := fun r θ => Ψ (r, θ)) (φ_t := Ψ_r)
    (hΨ_sm.continuousOn.mono hBox_sub)
    (hΨr_sm.continuousOn.mono hBox_sub)
    (fun r hr θ hθ => by
      have hp_mem : (r, θ) ∈ Dom := hBox_sub ⟨hr, hθ⟩
      have hd : DifferentiableAt ℝ Ψ (r, θ) :=
        (hΨ_sm.contDiffAt (hOpen_Dom.mem_nhds hp_mem)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun z : ℝ => (z, θ)) (1, 0) r := by
        simpa using ((hasDerivAt_id' r).hasFDerivAt.prodMk
          (hasDerivAt_const r θ).hasFDerivAt).hasDerivAt
      exact hd.hasFDerivAt.comp_hasDerivAt r hγ)
  have hΨr_zero : ∀ θ : ℝ, Ψ_r 0 θ = 0 := by
    intro θ
    have hd : DifferentiableAt ℝ Ψ (0, θ) :=
      (hΨ_sm.contDiffAt (hOpen_Dom.mem_nhds ⟨h0_reg, trivial⟩)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun z : ℝ => (z, θ)) (1, 0) (0 : ℝ) := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).hasFDerivAt.prodMk
        (hasDerivAt_const (0 : ℝ) θ).hasFDerivAt).hasDerivAt
    have hdf : HasFDerivAt Ψ (fderiv ℝ Ψ (0, θ)) (0, θ) := hd.hasFDerivAt
    have hd1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hdf hγ
    exact hd1.unique (hderiv_θ θ)
  have hint_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ_r 0 θ) = 0 := by
    have hfn : (fun θ => Ψ_r 0 θ) = fun _ => (0 : ℝ) := by ext θ; exact hΨr_zero θ
    rw [hfn, intervalIntegral.integral_const]; simp
  rw [hint_zero] at hd_int
  have hd_scaled := hd_int.const_mul (1 / (2 * Real.pi))
  rw [mul_zero] at hd_scaled
  have hev_F : (fun r => F (r, q₀)) =ᶠ[nhds 0]
      fun r => (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ (r, θ) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_reg] with r hr
    dsimp only [F, Ψ]
    unfold quadMat4 avgRotZMat4
    have hrot_c : Continuous (fun α : ℝ => (r, rotZ3 α q₀)) :=
      continuous_const.prodMk (continuous_mkVec3_of_coords
        ((Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const))
        ((Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const))
        continuous_const)
    have hentry_c : ∀ a b : Fin 4, Continuous (fun α : ℝ =>
        (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b) := by
      intro a b
      have hfn : (fun α : ℝ => (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b) =
          fun α => ∑ k : Fin 4, ∑ l : Fin 4,
            rotZMat4 (-α) a k * G_reg r (rotZ3 α q₀) k l * rotZMat4 α l b := by
        ext α; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hfn]
      exact continuous_finsetSum univ fun k _ => continuous_finsetSum univ fun l _ =>
        (((contDiff_rotZMat4 a k).continuous.comp continuous_neg).mul
          ((hG_sm k l).continuousOn.comp_continuous hrot_c fun α => ⟨hr, hrot_O α hq₀⟩)).mul
          (contDiff_rotZMat4 l b).continuous
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hpull :
            (∫ α in (0 : ℝ)..(2 * Real.pi),
              (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b * u_fn q₀ a * v_fn q₀ b) =
            (u_fn q₀ a * v_fn q₀ b) * ∫ α in (0 : ℝ)..(2 * Real.pi),
              (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b := by
          have hfn : (fun α =>
              (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b * u_fn q₀ a * v_fn q₀ b) =
              fun α => (u_fn q₀ a * v_fn q₀ b) *
                (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b := by ext α; ring
          rw [hfn, intervalIntegral.integral_const_mul]
        rw [hpull]; ring
      · intro b _
        exact (((hentry_c a b).mul continuous_const).mul continuous_const).intervalIntegrable _ _
    · intro a _
      exact (continuous_finsetSum univ fun b _ =>
        (((hentry_c a b).mul continuous_const).mul continuous_const)).intervalIntegrable _ _
  exact hd_fderiv.unique (hd_scaled.congr_of_eventuallyEq hev_F)

/-- Opaque-matrix integral helper: `quadMat4 (avgRotZMat4 G_reg r q₀) u v` equals the `S¹` average
of `quadMat4 (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) u v`. -/
private lemma quadMat4_avgRotZMat4_eq_integral
    {O_reg : Set Vec3} {r_reg r : ℝ} {q₀ : Vec3}
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {G_reg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hG_cont : ∀ k l : Fin 4,
      ContinuousOn (fun p : ℝ × Vec3 => G_reg p.1 p.2 k l) (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hr : r ∈ Ioo (-r_reg) r_reg) (hq₀ : q₀ ∈ O_reg) (u v : Fin 4 → ℝ) :
    quadMat4 (avgRotZMat4 G_reg r q₀) u v =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        quadMat4 (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) u v := by
  have hrot_c : Continuous (fun α : ℝ => (r, rotZ3 α q₀)) :=
    continuous_const.prodMk (continuous_mkVec3_of_coords
      ((Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const))
      ((Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const))
      continuous_const)
  have hentry_c : ∀ a b : Fin 4, Continuous (fun α : ℝ =>
      (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b) := by
    intro a b
    have hfn : (fun α : ℝ => (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b) =
        fun α => ∑ k : Fin 4, ∑ l : Fin 4,
          rotZMat4 (-α) a k * G_reg r (rotZ3 α q₀) k l * rotZMat4 α l b := by
      ext α; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hfn]
    exact continuous_finsetSum univ fun k _ => continuous_finsetSum univ fun l _ =>
      (((contDiff_rotZMat4 a k).continuous.comp continuous_neg).mul
        ((hG_cont k l).comp_continuous hrot_c fun α => ⟨hr, hrot_O α hq₀⟩)).mul
        (contDiff_rotZMat4 l b).continuous
  unfold quadMat4 avgRotZMat4
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hpull :
          (∫ α in (0 : ℝ)..(2 * Real.pi),
            (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b * u a * v b) =
          (u a * v b) * ∫ α in (0 : ℝ)..(2 * Real.pi),
            (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b := by
        have hfn : (fun α =>
            (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b * u a * v b) =
            fun α => (u a * v b) *
              (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) a b := by ext α; ring
        rw [hfn, intervalIntegral.integral_const_mul]
      rw [hpull]; ring
    · intro b _
      exact (((hentry_c a b).mul continuous_const).mul continuous_const).intervalIntegrable _ _
  · intro a _
    exact (continuous_finsetSum univ fun b _ =>
      (((hentry_c a b).mul continuous_const).mul continuous_const)).intervalIntegrable _ _

/-- Radial square approximation `|phiRR (r, q₀) - r ^ 2| ≤ C_collar * |r| ^ 3` and exact NHEK
horizon evaluation of all 6 profile functions along the open meridian arc `y ∈ Ioo (-1, 1)`
(`0 sorry`). -/
theorem phiRR_approx_and_nhek_horizon_on_meridian
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 O_reg : Set Vec3} (hOpen_S2 : IsOpen O_S2) (hOpen_O : IsOpen O_reg)
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot a₀ r₀ r_reg C_collar : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_reg : 0 < r_reg) (hr_lt : r_reg ≤ r₀)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymmU : ∀ x ∈ U, (g x).IsSymm)
    (hdetU : ∀ x ∈ U, (g x).det ≠ 0)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (ΦT s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ θ x) = r_fn x)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hL₀_Γ : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0)
    (hboost_norm : ∀ x ∈ U, |Γ_DL x * gradNormSq4 g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3)
    (hL₀_null : ∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (g (Ψ₀ r q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    (hMerid_deriv : ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (g (Ψ₀ r q))
          (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u))
        0 0)
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    let G_avg := avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀
    let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
    (∀ r ∈ Ioo (-r_reg) r_reg, |phiRR a₀ G_avg (r, q₀) - r ^ 2| ≤ C_collar * |r| ^ 3) ∧
    alphaRR a₀ G_avg (0, q₀) = 1 ∧
    (∀ r ∈ Ioo (-(r_reg / 3)) (r_reg / 3), r ≠ 0 →
      alphaRR a₀ G_avg (r, q₀) = phiRR a₀ G_avg (r, q₀) / r ^ 2) ∧
    ayyProf a₀ G_avg (0, q₀) = 1 ∧
    wpProf a₀ G_avg (0, q₀) = (1 + y ^ 2) ^ 2 / 4 ∧
    phiMA G_avg (0, q₀) = 0 ∧
    phiRA G_avg (0, q₀) = 0 ∧
    hadamardQuotR (phiRM G_avg) (0, q₀) = 0 := by
  intro G_avg q₀
  have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hq₀_S2 : q₀ ∈ unitSphere2 := meridianArc2_subset_unitSphere2 (mkVec3_sqrt_mem_meridianArc2 hy_cc)
  have hq₀_reg : q₀ ∈ O_reg := hS2_O hq₀_S2
  have hq₀_O : q₀ ∈ O_S2 := hO_sub hq₀_reg
  let Γ₀ : ℝ := a₀ ^ 2 * (1 + y ^ 2)
  have hΓ₀_pos : 0 < Γ₀ := by dsimp [Γ₀]; positivity
  have hΓ₀_ne : Γ₀ ≠ 0 := hΓ₀_pos.ne'
  have hΓ₀_eq : Γ_DL (Ψ₀ 0 q₀) = Γ₀ := by
    simpa [q₀, Γ₀] using hΓ_nhek q₀ hq₀_S2
  have hrot_chart : ∀ θ : ℝ, sphereChart2 y θ = rotZ3 θ q₀ := fun θ => by
    ext i; fin_cases i <;> simp [sphereChart2, rotZ3, q₀, mkVec3] <;> ring
  have hΓ_rot : ∀ θ : ℝ, Γ_DL (Ψ₀ 0 (sphereChart2 y θ)) = Γ_DL (Ψ₀ 0 q₀) := fun θ => by
    have h0_mem : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
    rw [hrot_chart θ, ← hΨ₀_eq θ 0 h0_mem q₀ hq₀_O, hΓ_ΦZ θ (Ψ₀ 0 q₀) (hΨ₀_U 0 h0_mem q₀ hq₀_O)]
  have hGreg_sm := contDiffOn_regInvMetricMat4 hr_lt hO_sub hg_sm hdetU hΨ₀_sm hΨ₀_U hMinv_sm
  have hGavg_sm := contDiffOn_avgRotZMat4 hOpen_O hrot_O hGreg_sm
  have hquad_avg : ∀ {r : ℝ}, r ∈ Ioo (-r_reg) r_reg → ∀ (u v : Fin 4 → ℝ),
      quadMat4 (G_avg r q₀) u v =
        (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
          quadMat4 (rotZMat4 (-α) *
            regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (sphereChart2 y α) * rotZMat4 α) u v := by
    intro r hr u v
    dsimp only [G_avg, avgRegInvMetricMat4]
    rw [quadMat4_avgRotZMat4_eq_integral hrot_O (fun k l => (hGreg_sm k l).continuousOn) hr hq₀_reg u v]
    congr 1
    refine intervalIntegral.integral_congr fun α _ => ?_
    rw [hrot_chart α]
  have hadapt_at : ∀ {r : ℝ}, r ∈ Ioo (-r_reg) r_reg → ∀ θ : ℝ,
      let q_θ := sphereChart2 y θ
      let x := Ψ₀ r q_θ
      let Vy := fderiv ℝ (Ψ₀ r) q_θ (sphereChartDy3 y θ)
      let Vp := fderiv ℝ (Ψ₀ r) q_θ (sphereChartDphi3 y θ)
      let g₁₁ := quadForm4 (g x) Vy
      let g₁₂ := bilinForm4 (g x) Vy Vp
      let g₂₂ := quadForm4 (g x) Vp
      let F_v := if r = 0 then 0 else quadForm4 (g x) (collarHorizonGen4 T Z Ω_rot x) / r ^ 2
      let h₁_v := if r = 0 then 0 else bilinForm4 (g x) (collarHorizonGen4 T Z Ω_rot x) Vy / r
      let h₂_v := if r = 0 then 0 else bilinForm4 (g x) (collarHorizonGen4 T Z Ω_rot x) Vp / r
      let Ainv := meridianAdapterInvMat4 Γ₀ y
      g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0 ∧
      (g x)⁻¹ = corotGncJacMat4 T Z L₀ Γ_DL Ω_rot Ψ₀ r y θ *
        boostedGncInvMat4 r Γ₀ F_v h₁_v h₂_v g₁₁ g₁₂ g₂₂ *
        (corotGncJacMat4 T Z L₀ Γ_DL Ω_rot Ψ₀ r y θ).transpose ∧
      boostedGncInvMat4 r Γ₀ F_v h₁_v h₂_v g₁₁ g₁₂ g₂₂ =
        Ainv * (rotZMat4 (-θ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q_θ * rotZMat4 θ) *
          Ainv.transpose := by
    intro r hr θ
    have hr0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hq_reg : sphereChart2 y θ ∈ O_reg := by
      rw [hrot_chart θ]; exact hrot_O θ hq₀_reg
    have hq_O : sphereChart2 y θ ∈ O_S2 := hO_sub hq_reg
    have hxU : Ψ₀ r (sphereChart2 y θ) ∈ U := hΨ₀_U r hr0 _ hq_O
    have hKK : quadForm4 (g (Ψ₀ r (sphereChart2 y θ)))
        (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ))) =
        r ^ 2 * (if r = 0 then 0 else
          quadForm4 (g (Ψ₀ r (sphereChart2 y θ)))
            (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ))) / r ^ 2) := by
      by_cases hr_z : r = 0
      · subst hr_z; simp [collarHorizonGen4, hK_null _ (hΨ₀_H _ hq_O)]
      · simp [hr_z, mul_div_cancel₀ _ (pow_ne_zero 2 hr_z)]
    have hKy : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
        (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
        (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDy3 y θ)) =
        r * (if r = 0 then 0 else
          bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
            (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
            (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDy3 y θ)) / r) := by
      by_cases hr_z : r = 0
      · subst hr_z
        simp [horizon_gen_orth_psi0 hOpenU hOpen_S2 hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm hq_O]
      · simp [hr_z, mul_div_cancel₀ _ hr_z]
    have hKp : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
        (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
        (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDphi3 y θ)) =
        r * (if r = 0 then 0 else
          bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
            (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
            (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDphi3 y θ)) / r) := by
      by_cases hr_z : r = 0
      · subst hr_z
        simp [horizon_gen_orth_psi0 hOpenU hOpen_S2 hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm hq_O]
      · simp [hr_z, mul_div_cancel₀ _ hr_z]
    have hΓq0_eq : Γ_DL (Ψ₀ 0 (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)) = Γ₀ := hΓ₀_eq
    rcases corotGncInvMat4_eq_adapterInv_regInvMetric (Ω_rot := Ω_rot)
      hy (hSymmU _ hxU) (hdetU _ hxU) (hdet_M r hr _ hq_reg)
      (by rwa [hΓq0_eq]) (hΓ_rot θ)
      (hL₀_null _ hxU) (hKL₀ r hr0 _ hq_O) (hL₀_orth r hr0 _ hq_O) hKK hKy hKp with
      ⟨hΔ_out, hginv_out, hconj_out⟩
    dsimp only at hΔ_out hginv_out hconj_out ⊢
    rw [hΓq0_eq] at hginv_out hconj_out
    exact ⟨hΔ_out, hginv_out, hconj_out⟩
  -- 1. Prove |phiRR (r, q₀) - r ^ 2| ≤ C_collar * |r| ^ 3
  have hphiRR_bd : ∀ r ∈ Ioo (-r_reg) r_reg,
      |phiRR a₀ G_avg (r, q₀) - r ^ 2| ≤ C_collar * |r| ^ 3 := by
    intro r hr
    have hr0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hpt_θ : ∀ θ : ℝ,
        |quadMat4 (rotZMat4 (-θ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (sphereChart2 y θ) *
            rotZMat4 θ) (wRad4 q₀) (wRad4 q₀) / Γ₀ - r ^ 2| ≤ C_collar * |r| ^ 3 := by
      intro θ
      let q_θ := sphereChart2 y θ
      have hq_reg : q_θ ∈ O_reg := by dsimp [q_θ]; rw [hrot_chart θ]; exact hrot_O θ hq₀_reg
      have hq_O : q_θ ∈ O_S2 := hO_sub hq_reg
      let x := Ψ₀ r q_θ
      have hxU : x ∈ U := hΨ₀_U r hr0 q_θ hq_O
      rcases hadapt_at hr θ with ⟨_hΔ, hginv, hGinv_eq⟩
      let J := corotGncJacMat4 T Z L₀ Γ_DL Ω_rot Ψ₀ r y θ
      have hrf_diff : DifferentiableAt ℝ r_fn x :=
        (hrf_sm.contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
      have hJ_dr : ∀ A : Fin 4,
          ∑ μ : Fin 4, J μ A * pderiv4 μ r_fn x = if A = 1 then 1 else 0 := by
        intro A
        fin_cases A
        · have hT_dr : ∑ μ : Fin 4, T x μ * pderiv4 μ r_fn x = 0 := by
            have hγ : HasDerivAt (fun s => ΦT s x) (T x) 0 :=
              hasDerivAt_vec4_of_coords (hΦT_gen x hxU)
            have hrf_d0 : DifferentiableAt ℝ r_fn (ΦT 0 x) := by rwa [hΦT_zero x hxU]
            have hc := hrf_d0.hasFDerivAt.comp_hasDerivAt 0 hγ
            rw [hΦT_zero x hxU] at hc
            have hconst : HasDerivAt (fun s => r_fn (ΦT s x)) 0 0 := by
              have hfn : (fun s => r_fn (ΦT s x)) = fun _ => r_fn x := by
                ext s; exact hrf_ΦT s x hxU
              rw [hfn]; exact hasDerivAt_const 0 (r_fn x)
            have heq := hc.unique hconst
            rwa [fderiv_vec4_eq_sum_pderiv4] at heq
          have hZ_dr : ∑ μ : Fin 4, Z x μ * pderiv4 μ r_fn x = 0 := by
            have hγ : HasDerivAt (fun α => ΦZ α x) (Z x) 0 :=
              hasDerivAt_vec4_of_coords (hΦZ_gen x hxU)
            have hrf_d0 : DifferentiableAt ℝ r_fn (ΦZ 0 x) := by rwa [hΦZ_zero x hxU]
            have hc := hrf_d0.hasFDerivAt.comp_hasDerivAt 0 hγ
            rw [hΦZ_zero x hxU] at hc
            have hconst : HasDerivAt (fun α => r_fn (ΦZ α x)) 0 0 := by
              have hfn : (fun α => r_fn (ΦZ α x)) = fun _ => r_fn x := by
                ext α; exact hrf_ΦZ α x hxU
              rw [hfn]; exact hasDerivAt_const 0 (r_fn x)
            have heq := hc.unique hconst
            rwa [fderiv_vec4_eq_sum_pderiv4] at heq
          simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
            J, corotGncJacMat4, collarHorizonGen4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          calc ∑ μ : Fin 4, (T x μ - Ω_rot * Z x μ) * pderiv4 μ r_fn x
              = (∑ μ : Fin 4, T x μ * pderiv4 μ r_fn x) -
                Ω_rot * (∑ μ : Fin 4, Z x μ * pderiv4 μ r_fn x) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun μ _ => by ring
            _ = 0 := by rw [hT_dr, hZ_dr]; ring
        · have hc := hrf_diff.hasFDerivAt.comp_hasDerivAt r (hΨ₀_deriv r hr0 q_θ hq_O)
          have hlin : HasDerivAt (fun s => r_fn (Ψ₀ s q_θ)) 1 r := by
            have hev : (fun s => r_fn (Ψ₀ s q_θ)) =ᶠ[nhds r] id := by
              filter_upwards [isOpen_Ioo.mem_nhds hr0] with s hs
              exact hΨ₀_rf s hs q_θ hq_O
            exact (hasDerivAt_id' r).congr_of_eventuallyEq hev
          have heq := hc.unique hlin
          rw [fderiv_vec4_eq_sum_pderiv4] at heq
          simpa [J, corotGncJacMat4, PiLp.smul_apply, smul_eq_mul] using heq
        · have hOpenP : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_S2
          have hΨr_d : DifferentiableAt ℝ (Ψ₀ r) q_θ :=
            ((hΨ₀_sm.contDiffAt (hOpenP.mem_nhds ⟨hr0, hq_O⟩)).differentiableAt (by simp)).comp q_θ
              (hasFDerivAt_prodMk_right (𝕜 := ℝ) r q_θ).differentiableAt
          have hev : (r_fn ∘ Ψ₀ r) =ᶠ[nhds q_θ] fun _ => r := by
            filter_upwards [hOpen_S2.mem_nhds hq_O] with z hz
            exact hΨ₀_rf r hr0 z hz
          have hdf : fderiv ℝ (r_fn ∘ Ψ₀ r) q_θ (sphereChartDy3 y θ) = 0 := by
            rw [hev.fderiv_eq]; simp
          rw [fderiv_comp q_θ hrf_diff hΨr_d, ContinuousLinearMap.comp_apply,
              fderiv_vec4_eq_sum_pderiv4] at hdf
          simpa [J, corotGncJacMat4] using hdf
        · have hOpenP : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_S2
          have hΨr_d : DifferentiableAt ℝ (Ψ₀ r) q_θ :=
            ((hΨ₀_sm.contDiffAt (hOpenP.mem_nhds ⟨hr0, hq_O⟩)).differentiableAt (by simp)).comp q_θ
              (hasFDerivAt_prodMk_right (𝕜 := ℝ) r q_θ).differentiableAt
          have hev : (r_fn ∘ Ψ₀ r) =ᶠ[nhds q_θ] fun _ => r := by
            filter_upwards [hOpen_S2.mem_nhds hq_O] with z hz
            exact hΨ₀_rf r hr0 z hz
          have hdf : fderiv ℝ (r_fn ∘ Ψ₀ r) q_θ (sphereChartDphi3 y θ) = 0 := by
            rw [hev.fderiv_eq]; simp
          rw [fderiv_comp q_θ hrf_diff hΨr_d, ContinuousLinearMap.comp_apply,
              fderiv_vec4_eq_sum_pderiv4] at hdf
          simpa [J, corotGncJacMat4] using hdf
      have hgrad_eq : gradNormSq4 g r_fn x =
          (1 / Γ₀ ^ 2) * quadMat4 (rotZMat4 (-θ) *
            regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q_θ * rotZMat4 θ) (wRad4 q₀) (wRad4 q₀) := by
        unfold gradNormSq4
        rw [hginv]
        let Ginv_m := meridianAdapterInvMat4 Γ₀ y *
          (rotZMat4 (-θ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q_θ * rotZMat4 θ) *
          (meridianAdapterInvMat4 Γ₀ y).transpose
        rw [hGinv_eq]
        change (∑ μ : Fin 4, ∑ ν : Fin 4,
            (J * Ginv_m * J.transpose) μ ν * pderiv4 μ r_fn x * pderiv4 ν r_fn x) = _
        have hexp :
            (∑ μ : Fin 4, ∑ ν : Fin 4,
              (J * Ginv_m * J.transpose) μ ν * pderiv4 μ r_fn x * pderiv4 ν r_fn x) =
            ∑ A : Fin 4, ∑ B : Fin 4,
              Ginv_m A B * (∑ μ : Fin 4, J μ A * pderiv4 μ r_fn x) *
                (∑ ν : Fin 4, J ν B * pderiv4 ν r_fn x) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
          ring
        rw [hexp]
        simp only [hJ_dr, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
          ite_true, ite_false, mul_zero, mul_one, zero_add, add_zero]
        exact (meridianAdapterInvMat4_conj_entries _ hΓ₀_ne hy).2.2.2.1
      have hΓ_x : Γ_DL x = Γ₀ := by
        dsimp [x]
        rw [gammaDL_psi0_eq_at_zero hOpenU hΓ_sm hL₀_Γ hΨ₀_U hΨ₀_deriv hr0 hq_O,
            hΓ_rot θ, hΓ₀_eq]
      have hbn := hboost_norm x hxU
      rw [hΓ_x, hΨ₀_rf r hr0 q_θ hq_O, hgrad_eq] at hbn
      have hmul_Γ : Γ₀ * ((1 / Γ₀ ^ 2) * quadMat4 (rotZMat4 (-θ) *
          regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q_θ * rotZMat4 θ) (wRad4 q₀) (wRad4 q₀)) =
          quadMat4 (rotZMat4 (-θ) *
            regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q_θ * rotZMat4 θ) (wRad4 q₀) (wRad4 q₀) / Γ₀ := by
        field_simp [hΓ₀_ne]
      rwa [hmul_Γ] at hbn
    unfold phiRR; dsimp only
    have hq₀2 : q₀ 2 = y := rfl
    rw [hq₀2]
    change |quadMat4 (G_avg r q₀) (wRad4 q₀) (wRad4 q₀) / Γ₀ - r ^ 2| ≤ C_collar * |r| ^ 3
    rw [hquad_avg hr (wRad4 q₀) (wRad4 q₀)]
    let φ_θ : ℝ → ℝ := fun α =>
      quadMat4 (rotZMat4 (-α) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (sphereChart2 y α) *
        rotZMat4 α) (wRad4 q₀) (wRad4 q₀) / Γ₀ - r ^ 2
    have hrot_c : Continuous (fun α : ℝ => (r, rotZ3 α q₀)) :=
      continuous_const.prodMk (continuous_mkVec3_of_coords
        ((Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const))
        ((Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const))
        continuous_const)
    have hφ_c : Continuous φ_θ := by
      dsimp [φ_θ]
      unfold quadMat4
      simp_rw [hrot_chart]
      refine ((continuous_finsetSum univ fun a _ => continuous_finsetSum univ fun b _ => ?_).div_const Γ₀).sub
        continuous_const
      have he : Continuous (fun α : ℝ =>
          (rotZMat4 (-α) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q₀) * rotZMat4 α) a b) := by
        have hfn : (fun α : ℝ =>
            (rotZMat4 (-α) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q₀) * rotZMat4 α) a b) =
            fun α => ∑ k : Fin 4, ∑ l : Fin 4,
              rotZMat4 (-α) a k * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q₀) k l *
                rotZMat4 α l b := by
          ext α; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        rw [hfn]
        exact continuous_finsetSum univ fun k _ => continuous_finsetSum univ fun l _ =>
          (((contDiff_rotZMat4 a k).continuous.comp continuous_neg).mul
            ((hGreg_sm k l).continuousOn.comp_continuous hrot_c fun α => ⟨hr, hrot_O α hq₀_reg⟩)).mul
            (contDiff_rotZMat4 l b).continuous
      exact (he.mul continuous_const).mul continuous_const
    have hrw_int :
        ((1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
          quadMat4 (rotZMat4 (-α) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (sphereChart2 y α) *
            rotZMat4 α) (wRad4 q₀) (wRad4 q₀)) / Γ₀ - r ^ 2 =
        (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), φ_θ α := by
      have hi1 : IntervalIntegrable (fun α =>
          quadMat4 (rotZMat4 (-α) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (sphereChart2 y α) *
            rotZMat4 α) (wRad4 q₀) (wRad4 q₀) / Γ₀) volume 0 (2 * Real.pi) := by
        have hc1 : Continuous (fun α => φ_θ α + r ^ 2) := hφ_c.add continuous_const
        have hfn : (fun α => φ_θ α + r ^ 2) = fun α =>
            quadMat4 (rotZMat4 (-α) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (sphereChart2 y α) *
              rotZMat4 α) (wRad4 q₀) (wRad4 q₀) / Γ₀ := by ext α; dsimp [φ_θ]; ring
        rw [← hfn]; exact hc1.intervalIntegrable _ _
      dsimp only [φ_θ]
      rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const,
          intervalIntegral.integral_div, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
      have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
      field_simp [h2pi_ne, hΓ₀_ne]
    rw [hrw_int, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hin := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := φ_θ) (C := C_collar * |r| ^ 3) fun α _ => by
        rw [Real.norm_eq_abs]; exact hpt_θ α
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi - 0), sub_zero] at hin
    calc (1 / (2 * Real.pi)) * |∫ α in (0 : ℝ)..(2 * Real.pi), φ_θ α|
        ≤ (1 / (2 * Real.pi)) * ((C_collar * |r| ^ 3) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = C_collar * |r| ^ 3 := by
          have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
          field_simp [h2pi_ne]
  have hphiRR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (phiRR a₀ G_avg) (Ioo (-r_reg) r_reg ×ˢ O_reg) := by
    unfold phiRR
    have hnum := contDiffOn_quadMat4_of_vecs hGavg_sm contDiff_testVecs4.1 contDiff_testVecs4.1
    have hq2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 2) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).contDiffOn
    have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => a₀ ^ 2 * (1 + (p.2 2) ^ 2))
        (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
      contDiffOn_const.mul (contDiffOn_const.add (hq2.pow 2))
    exact hnum.div hden fun p _ => by
      have hp : 0 < a₀ ^ 2 * (1 + (p.2 2) ^ 2) := mul_pos (sq_pos_of_pos ha₀) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
      exact hp.ne'
  have hdh := double_hadamard_of_sq_approx hr_reg hOpen_O hphiRR_sm hq₀_reg hphiRR_bd
  have halpha0 : alphaRR a₀ G_avg (0, q₀) = 1 := hdh.2.2.2.1
  -- 2. Evaluate NHEK horizon entries at r = 0
  have h0_reg : (0 : ℝ) ∈ Ioo (-r_reg) r_reg := ⟨by linarith, hr_reg⟩
  have hnhek_θ : ∀ θ : ℝ,
      let q_θ := sphereChart2 y θ
      let M_θ := rotZMat4 (-θ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ 0 q_θ * rotZMat4 θ
      quadMat4 M_θ (vMer4 q₀) (vMer4 q₀) = 1 / Γ₀ ∧
      quadMat4 M_θ vAzi4 vAzi4 = (1 + y ^ 2) / (4 * a₀ ^ 2) ∧
      quadMat4 M_θ (vMer4 q₀) vAzi4 = 0 ∧
      quadMat4 M_θ (wRad4 q₀) (wAziScaled4 q₀) = 0 ∧
      bilinForm4 (g (Ψ₀ 0 q_θ))
        (fderiv ℝ (Ψ₀ 0) q_θ (sphereChartDy3 y θ))
        (fderiv ℝ (Ψ₀ 0) q_θ (sphereChartDphi3 y θ)) = 0 := by
    intro θ
    let q_θ := sphereChart2 y θ
    have hqθ_S2 : q_θ ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_cc θ
    have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
    have hs_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := hs_pos.ne'
    have hy_ne : 1 - y ^ 2 ≠ 0 := by clear *- hy; nlinarith [hy.1, hy.2]
    have h1y_ne : 1 + y ^ 2 ≠ 0 := by positivity
    have hsq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
    have hcs := Real.cos_sq_add_sin_sq θ
    have horth_dy := inner_sphereChart2_sphereChartDy3 hy θ
    have horth_dp := inner_sphereChart2_sphereChartDphi3 y θ
    have hg11 : quadForm4 (g (Ψ₀ 0 (sphereChart2 y θ)))
        (fderiv ℝ (Ψ₀ 0) (sphereChart2 y θ) (sphereChartDy3 y θ)) =
        a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2) := by
      change bilinForm4 _ _ _ = _
      rw [hNHEK q_θ hqθ_S2 _ _ horth_dy horth_dy]
      have hin : @inner ℝ Vec3 _ (sphereChartDy3 y θ) (sphereChartDy3 y θ) = 1 / (1 - y ^ 2) := by
        rw [vec3_inner_eq_sum, Fin.sum_univ_three]
        simp only [sphereChartDy3, PiLp.smul_apply, smul_eq_mul,
          mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hs_ne, hy_ne]
        linear_combination (y ^ 2 - y ^ 4) * hcs - (y ^ 2) * hsq
      have hcross : q_θ 0 * (sphereChartDy3 y θ) 1 - q_θ 1 * (sphereChartDy3 y θ) 0 = 0 := by
        dsimp [q_θ]
        simp only [sphereChart2, sphereChartDy3, PiLp.smul_apply, smul_eq_mul,
          mkVec3_zero, mkVec3_one]
        ring
      have hqθ2 : q_θ 2 = y := rfl
      rw [hin, hcross, hqθ2]; ring
    have hg12 : bilinForm4 (g (Ψ₀ 0 (sphereChart2 y θ)))
        (fderiv ℝ (Ψ₀ 0) (sphereChart2 y θ) (sphereChartDy3 y θ))
        (fderiv ℝ (Ψ₀ 0) (sphereChart2 y θ) (sphereChartDphi3 y θ)) = 0 := by
      rw [hNHEK q_θ hqθ_S2 _ _ horth_dy horth_dp]
      have hin : @inner ℝ Vec3 _ (sphereChartDy3 y θ) (sphereChartDphi3 y θ) = 0 := by
        rw [vec3_inner_eq_sum, Fin.sum_univ_three]
        simp only [sphereChartDy3, sphereChartDphi3, sphereAzimuthVec3,
          PiLp.smul_apply, smul_eq_mul, mkVec3_zero, mkVec3_one, mkVec3_two]
        ring
      have hcross : q_θ 0 * (sphereChartDy3 y θ) 1 - q_θ 1 * (sphereChartDy3 y θ) 0 = 0 := by
        dsimp [q_θ]
        simp only [sphereChart2, sphereChartDy3, PiLp.smul_apply, smul_eq_mul,
          mkVec3_zero, mkVec3_one]
        ring
      rw [hin, hcross]; ring
    have hg22 : quadForm4 (g (Ψ₀ 0 (sphereChart2 y θ)))
        (fderiv ℝ (Ψ₀ 0) (sphereChart2 y θ) (sphereChartDphi3 y θ)) =
        4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
      change bilinForm4 _ _ _ = _
      rw [hNHEK q_θ hqθ_S2 _ _ horth_dp horth_dp]
      have hin : @inner ℝ Vec3 _ (sphereChartDphi3 y θ) (sphereChartDphi3 y θ) = 1 - y ^ 2 := by
        rw [vec3_inner_eq_sum, Fin.sum_univ_three]
        simp only [sphereChartDphi3, sphereAzimuthVec3, PiLp.smul_apply, smul_eq_mul,
          mkVec3_zero, mkVec3_one, mkVec3_two]
        linear_combination (Real.sqrt (1 - y ^ 2)) ^ 2 * hcs + hsq
      have hcross : q_θ 0 * (sphereChartDphi3 y θ) 1 - q_θ 1 * (sphereChartDphi3 y θ) 0 =
          1 - y ^ 2 := by
        dsimp [q_θ]
        simp only [sphereChart2, sphereChartDphi3, sphereAzimuthVec3,
          PiLp.smul_apply, smul_eq_mul, mkVec3_zero, mkVec3_one]
        linear_combination (Real.sqrt (1 - y ^ 2)) ^ 2 * hcs + hsq
      have hqθ2 : q_θ 2 = y := rfl
      rw [hin, hcross, hqθ2]
      field_simp [h1y_ne]
      ring
    rcases hadapt_at h0_reg θ with ⟨_, _, hGinv0⟩
    simp only [↓reduceIte] at hGinv0
    rw [hg11, hg12, hg22] at hGinv0
    let M_θ := rotZMat4 (-θ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ 0 q_θ * rotZMat4 θ
    have hce := meridianAdapterInvMat4_conj_entries M_θ hΓ₀_ne hy
    have e22 : (meridianAdapterInvMat4 Γ₀ y * M_θ * (meridianAdapterInvMat4 Γ₀ y).transpose) 2 2 =
        (1 - y ^ 2) / Γ₀ := by
      have h1 := (congr_fun (congr_fun hGinv0 2) 2).symm
      dsimp only [M_θ, q_θ, Γ₀]
      rw [h1]
      simp [boostedGncInvMat4]
      field_simp [ha₀.ne', hy_ne, h1y_ne]
    have e33 : (meridianAdapterInvMat4 Γ₀ y * M_θ * (meridianAdapterInvMat4 Γ₀ y).transpose) 3 3 =
        (1 + y ^ 2) / (4 * a₀ ^ 2 * (1 - y ^ 2)) := by
      have h1 := (congr_fun (congr_fun hGinv0 3) 3).symm
      dsimp only [M_θ, q_θ]
      rw [h1]
      simp [boostedGncInvMat4]
      field_simp [ha₀.ne', hy_ne, h1y_ne]
    have e23 : (meridianAdapterInvMat4 Γ₀ y * M_θ * (meridianAdapterInvMat4 Γ₀ y).transpose) 2 3 =
        0 := by
      have h1 := (congr_fun (congr_fun hGinv0 2) 3).symm
      dsimp only [M_θ, q_θ]
      rw [h1]
      simp [boostedGncInvMat4]
    have e13 : (meridianAdapterInvMat4 Γ₀ y * M_θ * (meridianAdapterInvMat4 Γ₀ y).transpose) 1 3 =
        0 := by
      have h1 := (congr_fun (congr_fun hGinv0 1) 3).symm
      dsimp only [M_θ, q_θ]
      rw [h1]
      simp [boostedGncInvMat4]
    rw [hce.2.2.2.2.2.2.2.2.1] at e22
    rw [hce.2.2.2.2.2.2.2.2.2.2.2] at e33
    rw [hce.2.2.2.2.2.2.2.2.2.1] at e23
    rw [hce.2.2.2.2.2.2.1] at e13
    refine ⟨?_, ?_, e23, ?_, hg12⟩
    · have hmul : (1 - y ^ 2) * quadMat4 M_θ (vMer4 q₀) (vMer4 q₀) = (1 - y ^ 2) * (1 / Γ₀) := by
        linarith [e22, show (1 - y ^ 2) / Γ₀ = (1 - y ^ 2) * (1 / Γ₀) by ring]
      exact mul_left_cancel₀ hy_ne hmul
    · have hmul : (1 - y ^ 2) * ((1 / (1 - y ^ 2)) * quadMat4 M_θ vAzi4 vAzi4) =
          (1 - y ^ 2) * ((1 + y ^ 2) / (4 * a₀ ^ 2 * (1 - y ^ 2))) := by
        rw [e33]
      field_simp [hy_ne, ha₀.ne'] at hmul ⊢
      linarith
    · have hmul : (Γ₀ * (1 - y ^ 2)) * ((1 / (Γ₀ * (1 - y ^ 2))) *
          quadMat4 M_θ (wRad4 q₀) (wAziScaled4 q₀)) = 0 := by
        rw [e13, mul_zero]
      field_simp [hΓ₀_ne, hy_ne] at hmul
      exact hmul
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hayy0 : ayyProf a₀ G_avg (0, q₀) = 1 := by
    unfold ayyProf; dsimp only
    have hq₀2 : q₀ 2 = y := rfl
    rw [hq₀2, halpha0, div_one, hquad_avg h0_reg (vMer4 q₀) (vMer4 q₀)]
    have hc_int : (∫ α in (0 : ℝ)..(2 * Real.pi),
        quadMat4 (rotZMat4 (-α) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ 0 (sphereChart2 y α) *
          rotZMat4 α) (vMer4 q₀) (vMer4 q₀)) = (2 * Real.pi) * (1 / Γ₀) := by
      have hfn : (fun α => quadMat4 (rotZMat4 (-α) *
          regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ 0 (sphereChart2 y α) * rotZMat4 α)
          (vMer4 q₀) (vMer4 q₀)) = fun _ => 1 / Γ₀ := by
        ext α; exact (hnhek_θ α).1
      rw [hfn, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hc_int]
    change Γ₀ * ((1 / (2 * Real.pi)) * (2 * Real.pi * (1 / Γ₀))) = 1
    field_simp [h2pi_ne, hΓ₀_ne]
  have hwp0 : wpProf a₀ G_avg (0, q₀) = (1 + y ^ 2) ^ 2 / 4 := by
    unfold wpProf; dsimp only
    have hq₀2 : q₀ 2 = y := rfl
    rw [hq₀2, halpha0, div_one, hquad_avg h0_reg vAzi4 vAzi4]
    have hc_int : (∫ α in (0 : ℝ)..(2 * Real.pi),
        quadMat4 (rotZMat4 (-α) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ 0 (sphereChart2 y α) *
          rotZMat4 α) vAzi4 vAzi4) = (2 * Real.pi) * ((1 + y ^ 2) / (4 * a₀ ^ 2)) := by
      have hfn : (fun α => quadMat4 (rotZMat4 (-α) *
          regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ 0 (sphereChart2 y α) * rotZMat4 α)
          vAzi4 vAzi4) = fun _ => (1 + y ^ 2) / (4 * a₀ ^ 2) := by
        ext α; exact (hnhek_θ α).2.1
      rw [hfn, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hc_int]
    field_simp [h2pi_ne, ha₀.ne']
  have hphiMA0 : phiMA G_avg (0, q₀) = 0 := by
    unfold phiMA; dsimp only
    rw [hquad_avg h0_reg (vMer4 q₀) vAzi4]
    have hfn : (fun α => quadMat4 (rotZMat4 (-α) *
        regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ 0 (sphereChart2 y α) * rotZMat4 α)
        (vMer4 q₀) vAzi4) = fun _ => (0 : ℝ) := by
      ext α; exact (hnhek_θ α).2.2.1
    rw [hfn, intervalIntegral.integral_const]; simp
  have hphiRA0 : phiRA G_avg (0, q₀) = 0 := by
    unfold phiRA; dsimp only
    rw [hquad_avg h0_reg (wRad4 q₀) (wAziScaled4 q₀)]
    have hfn : (fun α => quadMat4 (rotZMat4 (-α) *
        regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ 0 (sphereChart2 y α) * rotZMat4 α)
        (wRad4 q₀) (wAziScaled4 q₀)) = fun _ => (0 : ℝ) := by
      ext α; exact (hnhek_θ α).2.2.2.1
    rw [hfn, intervalIntegral.integral_const]; simp
  -- 3. Prove hadamardQuotR (phiRM G_avg) (0, q₀) = 0 via fast opaque-matrix helper
  have hphiRM_q0 : hadamardQuotR (phiRM G_avg) (0, q₀) = 0 := by
    refine hadamardQuotR_quadMat4_avg_eq_zero_at_horizon hr_reg hOpen_O hrot_O hGreg_sm
      contDiff_testVecs4.1 contDiff_testVecs4.2.2.2.1 hq₀_reg fun θ => ?_
    let q_θ := sphereChart2 y θ
    have hqθ_S2 : q_θ ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_cc θ
    have hqθ_reg : q_θ ∈ O_reg := by dsimp [q_θ]; rw [hrot_chart θ]; exact hrot_O θ hq₀_reg
    have hqθ_O : q_θ ∈ O_S2 := hO_sub hqθ_reg
    have hOpenP0 : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_S2
    let Vy_fn : ℝ → Vec4 := fun r => fderiv ℝ (Ψ₀ r) q_θ (sphereChartDy3 y θ)
    let Vp_fn : ℝ → Vec4 := fun r => fderiv ℝ (Ψ₀ r) q_θ (sphereChartDphi3 y θ)
    have hV_sm : ∀ u : Vec3, ∀ μ : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun r => (fderiv ℝ (Ψ₀ r) q_θ u) μ) (Ioo (-r₀) r₀) := by
      intro u μ
      let ev_u : ((ℝ × Vec3) →L[ℝ] Vec4) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) μ).comp (ContinuousLinearMap.apply ℝ Vec4 (0, u))
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun r => ev_u (fderiv ℝ (Function.uncurry Ψ₀) (r, q_θ))) (Ioo (-r₀) r₀) :=
        (ev_u.contDiff.comp_contDiffOn (hΨ₀_sm.fderiv_of_isOpen hOpenP0 (by simp))).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun r hr => ⟨hr, hqθ_O⟩)
      refine h1.congr fun r hr => ?_
      have hd : DifferentiableAt ℝ (Function.uncurry Ψ₀) (r, q_θ) :=
        (hΨ₀_sm.contDiffAt (hOpenP0.mem_nhds ⟨hr, hqθ_O⟩)).differentiableAt (by simp)
      have hcomp : Ψ₀ r = (Function.uncurry Ψ₀) ∘ (fun z : Vec3 => (r, z)) := rfl
      have hpair : HasFDerivAt (fun z : Vec3 => (r, z))
          ((0 : Vec3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec3)) q_θ :=
        (hasFDerivAt_const r q_θ).prodMk (hasFDerivAt_id q_θ)
      rw [hcomp, (hd.hasFDerivAt.comp q_θ hpair).fderiv]
      rfl
    have hψ_r_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun r => Ψ₀ r q_θ) (Ioo (-r₀) r₀) :=
      hΨ₀_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => ⟨hr, hqθ_O⟩)
    have hg_r_sm : ∀ μ ν : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun r => g (Ψ₀ r q_θ) μ ν) (Ioo (-r₀) r₀) :=
      fun μ ν => (hg_sm μ ν).comp hψ_r_sm (fun r hr => hΨ₀_U r hr q_θ hqθ_O)
    have hK_r_sm : ∀ μ : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun r => collarHorizonGen4 T Z Ω_rot (Ψ₀ r q_θ) μ)
          (Ioo (-r₀) r₀) := by
      intro μ
      have hTm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => T x μ) U :=
        (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hT_sm
      have hZm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z x μ) U :=
        (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hZ_sm
      have hKm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => collarHorizonGen4 T Z Ω_rot x μ) U :=
        hTm.sub (contDiffOn_const.mul hZm)
      exact hKm.comp hψ_r_sm (fun r hr => hΨ₀_U r hr q_θ hqθ_O)
    have h0_r0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
    have hbilin_diff : ∀ (u w : ℝ → Vec4),
        (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun r => u r μ) (Ioo (-r₀) r₀)) →
        (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun r => w r μ) (Ioo (-r₀) r₀)) →
        DifferentiableAt ℝ (fun r => bilinForm4 (g (Ψ₀ r q_θ)) (u r) (w r)) 0 := by
      intro u w hu hw
      have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun r => bilinForm4 (g (Ψ₀ r q_θ)) (u r) (w r))
          (Ioo (-r₀) r₀) :=
        ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hg_r_sm μ ν).mul (hu μ)).mul (hw ν)
      exact (hsm.contDiffAt (isOpen_Ioo.mem_nhds h0_r0)).differentiableAt (by simp)
    let g₁₁_fn : ℝ → ℝ := fun r => quadForm4 (g (Ψ₀ r q_θ)) (Vy_fn r)
    let g₁₂_fn : ℝ → ℝ := fun r => bilinForm4 (g (Ψ₀ r q_θ)) (Vy_fn r) (Vp_fn r)
    let g₂₂_fn : ℝ → ℝ := fun r => quadForm4 (g (Ψ₀ r q_θ)) (Vp_fn r)
    let H₁_fn : ℝ → ℝ := fun r =>
      bilinForm4 (g (Ψ₀ r q_θ)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q_θ)) (Vy_fn r)
    let H₂_fn : ℝ → ℝ := fun r =>
      bilinForm4 (g (Ψ₀ r q_θ)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q_θ)) (Vp_fn r)
    let Δ_fn : ℝ → ℝ := fun r => g₁₁_fn r * g₂₂_fn r - (g₁₂_fn r) ^ 2
    have dg11 : DifferentiableAt ℝ g₁₁_fn 0 :=
      hbilin_diff Vy_fn Vy_fn (hV_sm _) (hV_sm _)
    have dg12 : DifferentiableAt ℝ g₁₂_fn 0 :=
      hbilin_diff Vy_fn Vp_fn (hV_sm _) (hV_sm _)
    have dg22 : DifferentiableAt ℝ g₂₂_fn 0 :=
      hbilin_diff Vp_fn Vp_fn (hV_sm _) (hV_sm _)
    have dH2 : DifferentiableAt ℝ H₂_fn 0 :=
      hbilin_diff _ Vp_fn hK_r_sm (hV_sm _)
    have dΔ : DifferentiableAt ℝ Δ_fn 0 :=
      (dg11.fun_mul dg22).fun_sub (dg12.pow 2)
    have hH1_deriv : HasDerivAt H₁_fn 0 0 := by
      have hcross : q_θ 0 * (sphereChartDy3 y θ) 1 - q_θ 1 * (sphereChartDy3 y θ) 0 = 0 := by
        dsimp [q_θ]
        simp only [sphereChart2, sphereChartDy3, PiLp.smul_apply, smul_eq_mul,
          mkVec3_zero, mkVec3_one]
        ring
      exact hMerid_deriv q_θ hqθ_S2 (sphereChartDy3 y θ)
        (inner_sphereChart2_sphereChartDy3 hy θ) hcross
    have hH1_0 : H₁_fn 0 = 0 :=
      horizon_gen_orth_psi0 hOpenU hOpen_S2 hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm hqθ_O _
    have hH2_0 : H₂_fn 0 = 0 :=
      horizon_gen_orth_psi0 hOpenU hOpen_S2 hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm hqθ_O _
    have hg12_0 : g₁₂_fn 0 = 0 := (hnhek_θ θ).2.2.2.2
    have hΔ_0 : Δ_fn 0 ≠ 0 := (hadapt_at h0_reg θ).1
    have hd_num : HasDerivAt (fun r => g₁₂_fn r * H₂_fn r - g₂₂_fn r * H₁_fn r) 0 0 := by
      have hp1 := dg12.hasDerivAt.fun_mul dH2.hasDerivAt
      have hp2 := dg22.hasDerivAt.fun_mul hH1_deriv
      have hs := hp1.fun_sub hp2
      rw [hg12_0, hH2_0, hH1_0] at hs
      convert hs using 1; ring
    have hd_quot : HasDerivAt
        (fun r => (g₁₂_fn r * H₂_fn r - g₂₂_fn r * H₁_fn r) / Δ_fn r) 0 0 := by
      have hq := hd_num.fun_div dΔ.hasDerivAt hΔ_0
      rw [hg12_0, hH2_0, hH1_0] at hq
      convert hq using 1; field_simp [hΔ_0]; ring
    have hev_eq : (fun r =>
        quadMat4 (rotZMat4 (-θ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q₀) * rotZMat4 θ)
          (wRad4 q₀) (wMerScaled4 q₀)) =ᶠ[nhds 0]
        fun r => (g₁₂_fn r * H₂_fn r - g₂₂_fn r * H₁_fn r) / Δ_fn r := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_reg] with r hr
      rcases hadapt_at hr θ with ⟨hΔ_r, _, hGinv_r⟩
      rw [← hrot_chart θ]
      let M_r := rotZMat4 (-θ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (sphereChart2 y θ) * rotZMat4 θ
      have hce := (meridianAdapterInvMat4_conj_entries M_r hΓ₀_ne hy).2.2.2.2.1
      have h12 := (congr_fun (congr_fun hGinv_r 1) 2).symm
      change quadMat4 M_r (wRad4 q₀) (wMerScaled4 q₀) = _
      have hmul : Γ₀ * ((1 / Γ₀) * quadMat4 M_r (wRad4 q₀) (wMerScaled4 q₀)) =
          Γ₀ * (meridianAdapterInvMat4 Γ₀ y * M_r * (meridianAdapterInvMat4 Γ₀ y).transpose) 1 2 := by
        rw [hce]
      field_simp [hΓ₀_ne] at hmul
      rw [hmul]
      dsimp only [M_r]
      rw [h12]
      by_cases hr_z : r = 0
      · subst hr_z
        simp [boostedGncInvMat4, H₁_fn, H₂_fn, g₁₂_fn, g₂₂_fn, Δ_fn, hH1_0, hH2_0]
      · simp only [boostedGncInvMat4, hr_z, ↓reduceIte,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.cons_val]
        change Γ₀ * (r * (g₁₂_fn r * (H₂_fn r / r) - g₂₂_fn r * (H₁_fn r / r)) / (Γ₀ * Δ_fn r)) =
          (g₁₂_fn r * H₂_fn r - g₂₂_fn r * H₁_fn r) / Δ_fn r
        field_simp [hΓ₀_ne, hΔ_r, hr_z]
    exact hd_quot.congr_of_eventuallyEq hev_eq
  exact ⟨hphiRR_bd, halpha0, hdh.2.2.2.2, hayy0, hwp0, hphiMA0, hphiRA0, hphiRM_q0⟩


/-- Continuous extension from `y ∈ Ioo (-1, 1)` to `y ∈ Icc (-1, 1)` along `meridianArc2`. -/
private lemma eq_on_Icc_meridian_of_Ioo
    {O : Set Vec3} (hArc : meridianArc2 ⊆ O)
    {f : Vec3 → ℝ} (hf : ContinuousOn f O) {g : ℝ → ℝ} (hg : Continuous g)
    (heq : ∀ y ∈ Ioo (-1 : ℝ) 1, f (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = g y) :
    ∀ y ∈ Icc (-1 : ℝ) 1, f (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = g y := by
  intro y hy
  let f_cl : ℝ → ℝ := fun z =>
    f (mkVec3 (Real.sqrt (1 - (clampLat1 z) ^ 2)) 0 (clampLat1 z))
  have hf_cl : Continuous f_cl :=
    hf.comp_continuous
      (continuous_mkVec3_of_coords
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_clampLat1.pow 2)))
        continuous_const continuous_clampLat1)
      fun z => hArc (mkVec3_sqrt_mem_meridianArc2 (clampLat1_mem_Icc z))
  have h1 := le_on_Icc_of_le_on_Ioo_continuous hf_cl hg
    (fun z hz => by
      dsimp [f_cl]; rw [clampLat1_eq_of_mem ⟨hz.1.le, hz.2.le⟩]; exact (heq z hz).le) y hy
  have h2 := le_on_Icc_of_le_on_Ioo_continuous hg hf_cl
    (fun z hz => by
      dsimp [f_cl]; rw [clampLat1_eq_of_mem ⟨hz.1.le, hz.2.le⟩]; exact (heq z hz).ge) y hy
  have h := le_antisymm h1 h2
  dsimp [f_cl] at h
  rwa [clampLat1_eq_of_mem hy] at h

/-- Symmetrized tube neighborhood around `meridianArc2` on which a continuous `q₀`-even function
`α` with `α(0, q) = 1` on `meridianArc2` satisfies `3 / 4 < α < 5 / 4`. -/
private lemma exists_symm_meridian_tube_of_eq_one
    {r₁ : ℝ} (hr₁ : 0 < r₁) {O_m : Set Vec3} (hOpen_m : IsOpen O_m)
    (hArc_m : meridianArc2 ⊆ O_m)
    (hSymm_m : ∀ u y : ℝ, mkVec3 u 0 y ∈ O_m → mkVec3 (-u) 0 y ∈ O_m)
    {α : ℝ × Vec3 → ℝ} (hα_cont : ContinuousOn α (Ioo (-r₁) r₁ ×ˢ O_m))
    (hα_even : ∀ r ∈ Ioo (-r₁) r₁, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_m → mkVec3 (-u) 0 y ∈ O_m →
      α (r, mkVec3 (-u) 0 y) = α (r, mkVec3 u 0 y))
    (hα_one : ∀ y ∈ Icc (-1 : ℝ) 1,
      α (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 1) :
    ∃ (r_pos : ℝ) (O_pos : Set Vec3),
      0 < r_pos ∧ r_pos ≤ r₁ ∧
      IsOpen O_pos ∧ O_pos ⊆ O_m ∧ meridianArc2 ⊆ O_pos ∧
      (∀ u y : ℝ, mkVec3 u 0 y ∈ O_pos → mkVec3 (-u) 0 y ∈ O_pos) ∧
      (∀ r ∈ Ioo (-r_pos) r_pos, ∀ q ∈ O_pos, 3 / 4 < α (r, q) ∧ α (r, q) < 5 / 4) := by
  let flipX0 : Vec3 → Vec3 := fun q => mkVec3 (-q 0) (q 1) (q 2)
  have hflip_cont : Continuous flipX0 :=
    continuous_mkVec3_of_coords
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.neg)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hflip_inv : ∀ q : Vec3, flipX0 (flipX0 q) = q := fun q => by
    ext i; fin_cases i <;> simp [flipX0, mkVec3]
  let S₁ : Set (ℝ × Vec3) := Ioo (-r₁) r₁ ×ˢ O_m
  have hOpen_S₁ : IsOpen S₁ := isOpen_Ioo.prod hOpen_m
  let W_α : Set (ℝ × Vec3) := {p ∈ S₁ | 3 / 4 < α p ∧ α p < 5 / 4}
  have hOpen_W : IsOpen W_α := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hpS, hlo, hhi⟩
    have hcAt : ContinuousAt α p :=
      (hα_cont p hpS).continuousAt (hOpen_S₁.mem_nhds hpS)
    have hpre : α ⁻¹' Ioo (3 / 4 : ℝ) (5 / 4) ∈ nhds p :=
      hcAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)
    exact Filter.inter_mem (hOpen_S₁.mem_nhds hpS) hpre
  let arcPos : ℝ → Vec3 := fun y => mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
  have harc_cont : Continuous arcPos :=
    continuous_mkVec3_of_coords
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
      continuous_const continuous_id
  have hArc_eq : meridianArc2 = arcPos '' Icc (-1 : ℝ) 1 := by
    ext q; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  have hComp_arc : IsCompact meridianArc2 := by
    rw [hArc_eq]; exact isCompact_Icc.image harc_cont
  let K_circ : Set Vec3 := meridianArc2 ∪ (flipX0 '' meridianArc2)
  have hComp_K : IsCompact K_circ := hComp_arc.union (hComp_arc.image hflip_cont)
  have hK_flip : ∀ q ∈ K_circ, flipX0 q ∈ K_circ := by
    rintro q (hq | ⟨q', hq', rfl⟩)
    · exact Or.inr ⟨q, hq, rfl⟩
    · rw [hflip_inv]; exact Or.inl hq'
  have h0_mem : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁⟩
  have hK_in_W : ∀ q ∈ K_circ, ((0 : ℝ), q) ∈ W_α := by
    rintro q (⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · refine ⟨⟨h0_mem, hArc_m (mkVec3_sqrt_mem_meridianArc2 hy)⟩, ?_⟩
      rw [hα_one y hy]; constructor <;> norm_num
    · have hpos_m : mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y ∈ O_m :=
        hArc_m (mkVec3_sqrt_mem_meridianArc2 hy)
      have hneg_m : mkVec3 (-Real.sqrt (1 - y ^ 2)) 0 y ∈ O_m := hSymm_m _ y hpos_m
      have hfl_eq : flipX0 (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) =
          mkVec3 (-Real.sqrt (1 - y ^ 2)) 0 y := by
        ext i; fin_cases i <;> simp [flipX0, mkVec3]
      rw [hfl_eq]
      refine ⟨⟨h0_mem, hneg_m⟩, ?_⟩
      rw [hα_even 0 h0_mem _ y hpos_m hneg_m, hα_one y hy]
      constructor <;> norm_num
  have hball_ex : ∀ q : K_circ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₁ ∧
      Ioo (-δ) δ ×ˢ Metric.ball (q : Vec3) δ ⊆ W_α := by
    rintro ⟨q, hq⟩
    rcases Metric.isOpen_iff.mp hOpen_W (0, q) (hK_in_W q hq) with ⟨ε, hε, hsub⟩
    refine ⟨min (ε / 2) r₁, lt_min (by linarith) hr₁, min_le_right _ _, ?_⟩
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    apply hsub
    rw [Metric.mem_ball, Prod.dist_eq]
    have hr_lt : dist r 0 < ε / 2 := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le (abs_lt.mpr hr) (min_le_left _ _)
    have hz_lt : dist z q < ε / 2 :=
      lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
    exact lt_trans (max_lt hr_lt hz_lt) (by linarith)
  choose δ hδ_pos hδ_le hδ_sub using hball_ex
  have hcov : K_circ ⊆ ⋃ q : K_circ, Metric.ball (q : Vec3) (δ q) := fun q hq =>
    Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hδ_pos ⟨q, hq⟩)⟩
  rcases hComp_K.elim_finite_subcover (fun q : K_circ => Metric.ball (q : Vec3) (δ q))
      (fun _ => Metric.isOpen_ball) hcov with ⟨F_sub, hF_cov⟩
  have hK_ne : K_circ.Nonempty :=
    ⟨mkVec3 0 0 1, Or.inl (mkVec3_pole_mem_meridianArc2 1 (Or.inl rfl))⟩
  have hF_ne : F_sub.Nonempty := by
    by_contra hF_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hF_emp
    subst hF_emp
    rcases hK_ne with ⟨q₀, hq₀⟩
    have hm := hF_cov hq₀
    simp at hm
  let r_pos : ℝ := F_sub.inf' hF_ne δ
  have hr_pos : 0 < r_pos := (Finset.lt_inf'_iff hF_ne).mpr fun q _ => hδ_pos q
  have hr_pos_le : r_pos ≤ r₁ := by
    rcases hF_ne with ⟨q₁, hq₁⟩
    exact le_trans (Finset.inf'_le δ hq₁) (hδ_le q₁)
  let O_raw : Set Vec3 := ⋃ q ∈ F_sub, Metric.ball (q : Vec3) (δ q)
  have hOpen_raw : IsOpen O_raw := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hsub_W : Ioo (-r_pos) r_pos ×ˢ O_raw ⊆ W_α := by
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    rcases Set.mem_iUnion₂.mp hz with ⟨q, hqF, hzq⟩
    have hle : r_pos ≤ δ q := Finset.inf'_le δ hqF
    exact hδ_sub q ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hzq⟩
  let O_pos : Set Vec3 := O_raw ∩ (flipX0 ⁻¹' O_raw)
  have hOpen_pos : IsOpen O_pos := hOpen_raw.inter (hOpen_raw.preimage hflip_cont)
  have h0_pos_mem : (0 : ℝ) ∈ Ioo (-r_pos) r_pos := ⟨by linarith, hr_pos⟩
  have hO_pos_m : O_pos ⊆ O_m := fun z hz => (@hsub_W ((0 : ℝ), z) ⟨h0_pos_mem, hz.1⟩).1.2
  have hK_pos : K_circ ⊆ O_pos := fun z hz => ⟨hF_cov hz, hF_cov (hK_flip z hz)⟩
  have hArc_pos : meridianArc2 ⊆ O_pos := Subset.trans subset_union_left hK_pos
  have hSymm_pos : ∀ u y : ℝ, mkVec3 u 0 y ∈ O_pos → mkVec3 (-u) 0 y ∈ O_pos := by
    intro u y h
    have hfl : flipX0 (mkVec3 u 0 y) = mkVec3 (-u) 0 y := by
      ext i; fin_cases i <;> simp [flipX0, mkVec3]
    rw [← hfl]
    exact ⟨h.2, by change flipX0 (flipX0 _) ∈ O_raw; rw [hflip_inv]; exact h.1⟩
  refine ⟨r_pos, O_pos, hr_pos, hr_pos_le, hOpen_pos, hO_pos_m, hArc_pos, hSymm_pos, ?_⟩
  intro r hr z hz
  exact (hsub_W ⟨hr, hz.1⟩).2

/-- Linear `S¹`-averaging identity for left/right constant matrix conjugation of `avgRotZMat4`. -/
private lemma conj_avgRotZMat4_eq_integral
    {O_reg : Set Vec3} {r_reg r : ℝ} {q₀ : Vec3}
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {G_reg : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hG_cont : ∀ k l : Fin 4,
      ContinuousOn (fun p : ℝ × Vec3 => G_reg p.1 p.2 k l) (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hr : r ∈ Ioo (-r_reg) r_reg) (hq₀ : q₀ ∈ O_reg)
    (L R : Matrix (Fin 4) (Fin 4) ℝ) (A B : Fin 4) :
    (L * avgRotZMat4 G_reg r q₀ * R) A B =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        (L * (rotZMat4 (-α) * G_reg r (rotZ3 α q₀) * rotZMat4 α) * R) A B := by
  let e_u : Fin 4 → ℝ := fun a => L A a
  let e_v : Fin 4 → ℝ := fun b => R b B
  have hswap : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
      (L * M * R) A B = quadMat4 M e_u e_v := fun M => by
    unfold quadMat4
    simp only [Matrix.mul_apply, e_u, e_v, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hswap]
  simp_rw [hswap]
  exact quadMat4_avgRotZMat4_eq_integral hrot_O hG_cont hr hq₀ e_u e_v

lemma avgRotZMat4_apply (G : ℝ → Vec3 → Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ) (q : Vec3) (a b : Fin 4) :
    avgRotZMat4 G r q a b =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        (rotZMat4 (-α) * G r (rotZ3 α q) * rotZMat4 α) a b := rfl

attribute [irreducible] avgRotZMat4

/-- Pointwise contravariant meridian-adapter principal-symbol identities on `t ≤ b₀`,
`y ∈ Ioo (-1, 1)` for `Gbar = A_inv * G_avg r q₀ * A_invᵀ` (`0 sorry`). -/
private lemma gbar_principal_symbol_identities
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦZ : ℝ → Vec4 → Vec4}
    {r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 O_reg : Set Vec3} (hOpen_S2 : IsOpen O_S2) (hOpen_O : IsOpen O_reg)
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {b₀ σ_side Ω_rot a₀ r₀ r_reg : ℝ} {C₀ : VarCoeffSphereWaveCoeffs b₀}
    (hσ : σ_side ^ 2 = 1) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_reg : 0 < r_reg) (hr_lt : r_reg ≤ r₀)
    (hC_σ : C₀.σ_side = σ_side) (hC_Ω : C₀.Ω_rot = Ω_rot)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymmU : ∀ x ∈ U, (g x).IsSymm)
    (hdetU : ∀ x ∈ U, (g x).det ≠ 0)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hL₀_null : ∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (g (Ψ₀ r q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    {t y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1)
    (hr_r27 : σ_side * Real.exp t ∈ Ioo (-(r_reg / 27)) (r_reg / 27))
    (hα_lo : (1 / 2 : ℝ) ≤ alphaRR a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y))
    (hα_hi : alphaRR a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) ≤ 2)
    (hα0 : alphaRR a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 1)
    (hα_div : alphaRR a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) =
      phiRR a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
        (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) / (σ_side * Real.exp t) ^ 2)
    (hphiRA0 : phiRA (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 0)
    (heq0_MA : evenQ0SqQuot (phiMA (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀))
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) =
      phiMA (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
        (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) / (1 - y ^ 2))
    (heq0_RM : evenQ0SqQuot (hadamardQuotR (phiRM (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)))
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) =
      hadamardQuotR (phiRM (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀))
        (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) / (1 - y ^ 2))
    (heq0_RA : evenQ0SqQuot (hadamardQuotR (phiRA (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)))
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) =
      hadamardQuotR (phiRA (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀))
        (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) / (1 - y ^ 2))
    (hCk_val : C₀.k_var t y = kProf Ω_rot a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y))
    (hCayy_val : C₀.ayy t y = ayyProf a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y))
    (hCwp_val : C₀.wp t y = wpProf a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y))
    (hCayp_val : C₀.ayp t y = aypProf a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y))
    (hCcty_val : C₀.cty t y = ctyProf a₀ (avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀)
      (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)) :
    let G_avg := avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀
    let r := σ_side * Real.exp t
    let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
    let Γ₀ := a₀ ^ 2 * (1 + y ^ 2)
    let α_rr := alphaRR a₀ G_avg (r, q₀)
    let Ainv := meridianAdapterInvMat4 Γ₀ y
    let Gbar := Ainv * G_avg r q₀ * Ainv.transpose
    (1 / 2 : ℝ) ≤ α_rr ∧ α_rr ≤ 2 ∧
    Gbar.IsSymm ∧
    Gbar 0 0 = 0 ∧
    Gbar 0 1 = 1 / Γ₀ ∧
    Gbar 0 2 = 0 ∧
    Gbar 0 3 = 0 ∧
    (Γ₀ / α_rr) * Gbar 1 1 = r ^ 2 ∧
    (Γ₀ / α_rr) * (1 / r) * (-Ω_rot * Gbar 0 1 + Gbar 1 3) = varAxialDrift C₀ t y ∧
    (Γ₀ / α_rr) * (1 / r) * Gbar 1 2 = (1 - y ^ 2) * C₀.cty t y ∧
    (Γ₀ / α_rr) * Gbar 2 2 = (1 - y ^ 2) * C₀.ayy t y ∧
    (Γ₀ / α_rr) * Gbar 2 3 = (1 - y ^ 2) * C₀.ayp t y ∧
    (Γ₀ / α_rr) * Gbar 3 3 = C₀.wp t y / (1 - y ^ 2) := by
  intro G_avg r q₀ Γ₀ α_rr Ainv Gbar
  have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  have hr_ne : r ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos t).ne'
  have hr_r9 : r ∈ Ioo (-(r_reg / 9)) (r_reg / 9) :=
    ⟨by linarith [hr_r27.1, hr_reg], by linarith [hr_r27.2, hr_reg]⟩
  have hr_reg_mem : r ∈ Ioo (-r_reg) r_reg :=
    ⟨by linarith [hr_r27.1, hr_reg], by linarith [hr_r27.2, hr_reg]⟩
  have hr_r0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr_reg_mem.1], by linarith [hr_reg_mem.2]⟩
  have hq₀_S2 : q₀ ∈ unitSphere2 := meridianArc2_subset_unitSphere2 (mkVec3_sqrt_mem_meridianArc2 hy_cc)
  have hq₀_reg : q₀ ∈ O_reg := hS2_O hq₀_S2
  have hα_ne : α_rr ≠ 0 := by linarith
  have hΓ₀_pos : 0 < Γ₀ :=
    mul_pos (sq_pos_of_pos ha₀) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg y))
  have hΓ₀_ne : Γ₀ ≠ 0 := hΓ₀_pos.ne'
  have hy_ne : 1 - y ^ 2 ≠ 0 := by clear *- hy; nlinarith [hy.1, hy.2]
  have hGreg_sm := contDiffOn_regInvMetricMat4 hr_lt hO_sub hg_sm hdetU hΨ₀_sm hΨ₀_U hMinv_sm
  have hGavg_sm := contDiffOn_avgRotZMat4 hOpen_O hrot_O hGreg_sm
  have hGavg_symm : (G_avg r q₀).IsSymm :=
    avgRotZMat4_isSymm fun α =>
      regInvMetricMat4_isSymm (hSymmU _ (hΨ₀_U r hr_r0 _ (hO_sub (hrot_O α hq₀_reg))))
  have hGbar_symm : Gbar.IsSymm := by
    change Gbar.transpose = Gbar
    dsimp [Gbar]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGavg_symm.eq, Matrix.mul_assoc]
  have hrot_chart : ∀ θ : ℝ, sphereChart2 y θ = rotZ3 θ q₀ := fun θ => by
    ext i; fin_cases i <;> simp [sphereChart2, rotZ3, q₀, mkVec3] <;> ring
  have hΓ₀_eq : Γ_DL (Ψ₀ 0 q₀) = Γ₀ := by simpa [q₀, Γ₀] using hΓ_nhek q₀ hq₀_S2
  have hrow0_pt : ∀ θ : ℝ,
      let M_θ := rotZMat4 (-θ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 θ q₀) * rotZMat4 θ
      (Ainv * M_θ * Ainv.transpose) 0 0 = 0 ∧
      (Ainv * M_θ * Ainv.transpose) 0 1 = 1 / Γ₀ ∧
      (Ainv * M_θ * Ainv.transpose) 0 2 = 0 ∧
      (Ainv * M_θ * Ainv.transpose) 0 3 = 0 := by
    intro θ
    have hqθ_reg : sphereChart2 y θ ∈ O_reg := by rw [hrot_chart θ]; exact hrot_O θ hq₀_reg
    have hqθ_O : sphereChart2 y θ ∈ O_S2 := hO_sub hqθ_reg
    have hxU : Ψ₀ r (sphereChart2 y θ) ∈ U := hΨ₀_U r hr_r0 _ hqθ_O
    have h0_r0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
    have hΓ_rot : Γ_DL (Ψ₀ 0 (sphereChart2 y θ)) = Γ_DL (Ψ₀ 0 q₀) := by
      rw [hrot_chart θ, ← hΨ₀_eq θ 0 h0_r0 q₀ (hO_sub hq₀_reg),
          hΓ_ΦZ θ (Ψ₀ 0 q₀) (hΨ₀_U 0 h0_r0 q₀ (hO_sub hq₀_reg))]
    have hKK : quadForm4 (g (Ψ₀ r (sphereChart2 y θ)))
        (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ))) =
        r ^ 2 * (quadForm4 (g (Ψ₀ r (sphereChart2 y θ)))
          (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ))) / r ^ 2) := by
      field_simp [hr_ne]
    have hKy : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
        (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
        (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDy3 y θ)) =
        r * (bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
          (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
          (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDy3 y θ)) / r) := by
      field_simp [hr_ne]
    have hKp : bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
        (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
        (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDphi3 y θ)) =
        r * (bilinForm4 (g (Ψ₀ r (sphereChart2 y θ)))
          (collarHorizonGen4 T Z Ω_rot (Ψ₀ r (sphereChart2 y θ)))
          (fderiv ℝ (Ψ₀ r) (sphereChart2 y θ) (sphereChartDphi3 y θ)) / r) := by
      field_simp [hr_ne]
    rcases corotGncInvMat4_eq_adapterInv_regInvMetric (Ω_rot := Ω_rot) hy
        (hSymmU _ hxU) (hdetU _ hxU) (hdet_M r hr_reg_mem _ hqθ_reg)
        (by rwa [hΓ₀_eq]) hΓ_rot
        (hL₀_null _ hxU) (hKL₀ r hr_r0 _ hqθ_O) (hL₀_orth r hr_r0 _ hqθ_O) hKK hKy hKp with
      ⟨_, _, hconj⟩
    rw [hΓ₀_eq, hrot_chart θ] at hconj
    intro M_θ
    dsimp only [M_θ, Ainv]
    rw [hconj.symm]
    simp [boostedGncInvMat4]
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hGbar00 : Gbar 0 0 = 0 := by
    dsimp [Gbar, G_avg, avgRegInvMetricMat4]
    rw [conj_avgRotZMat4_eq_integral hrot_O (fun k l => (hGreg_sm k l).continuousOn)
        hr_reg_mem hq₀_reg Ainv Ainv.transpose 0 0]
    have hfn : (fun α => (Ainv * (rotZMat4 (-α) *
        regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q₀) * rotZMat4 α) *
        Ainv.transpose) 0 0) = fun _ => (0 : ℝ) := by
      ext α; exact (hrow0_pt α).1
    rw [hfn, intervalIntegral.integral_const]; simp
  have hGbar01 : Gbar 0 1 = 1 / Γ₀ := by
    dsimp [Gbar, G_avg, avgRegInvMetricMat4]
    rw [conj_avgRotZMat4_eq_integral hrot_O (fun k l => (hGreg_sm k l).continuousOn)
        hr_reg_mem hq₀_reg Ainv Ainv.transpose 0 1]
    have hfn : (fun α => (Ainv * (rotZMat4 (-α) *
        regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q₀) * rotZMat4 α) *
        Ainv.transpose) 0 1) = fun _ => 1 / Γ₀ := by
      ext α; exact (hrow0_pt α).2.1
    rw [hfn, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [h2pi_ne, hΓ₀_ne]
  have hGbar02 : Gbar 0 2 = 0 := by
    dsimp [Gbar, G_avg, avgRegInvMetricMat4]
    rw [conj_avgRotZMat4_eq_integral hrot_O (fun k l => (hGreg_sm k l).continuousOn)
        hr_reg_mem hq₀_reg Ainv Ainv.transpose 0 2]
    have hfn : (fun α => (Ainv * (rotZMat4 (-α) *
        regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q₀) * rotZMat4 α) *
        Ainv.transpose) 0 2) = fun _ => (0 : ℝ) := by
      ext α; exact (hrow0_pt α).2.2.1
    rw [hfn, intervalIntegral.integral_const]; simp
  have hGbar03 : Gbar 0 3 = 0 := by
    dsimp [Gbar, G_avg, avgRegInvMetricMat4]
    rw [conj_avgRotZMat4_eq_integral hrot_O (fun k l => (hGreg_sm k l).continuousOn)
        hr_reg_mem hq₀_reg Ainv Ainv.transpose 0 3]
    have hfn : (fun α => (Ainv * (rotZMat4 (-α) *
        regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q₀) * rotZMat4 α) *
        Ainv.transpose) 0 3) = fun _ => (0 : ℝ) := by
      ext α; exact (hrow0_pt α).2.2.2
    rw [hfn, intervalIntegral.integral_const]; simp
  have hphiRM0 : phiRM G_avg (0, q₀) = 0 := by
    have h0_reg : (0 : ℝ) ∈ Ioo (-r_reg) r_reg := ⟨by linarith, hr_reg⟩
    have h0_r0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
    have hGbar0_12 : (Ainv * G_avg 0 q₀ * Ainv.transpose) 1 2 = 0 := by
      dsimp [G_avg, avgRegInvMetricMat4]
      rw [conj_avgRotZMat4_eq_integral hrot_O (fun k l => (hGreg_sm k l).continuousOn)
          h0_reg hq₀_reg Ainv Ainv.transpose 1 2]
      have hfn : (fun α => (Ainv * (rotZMat4 (-α) *
          regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ 0 (rotZ3 α q₀) * rotZMat4 α) *
          Ainv.transpose) 1 2) = fun _ => (0 : ℝ) := by
        ext α
        have hqα_reg : sphereChart2 y α ∈ O_reg := by rw [hrot_chart α]; exact hrot_O α hq₀_reg
        have hqα_O : sphereChart2 y α ∈ O_S2 := hO_sub hqα_reg
        have hxU0 : Ψ₀ 0 (sphereChart2 y α) ∈ U := hΨ₀_U 0 h0_r0 _ hqα_O
        have hΓ_rot : Γ_DL (Ψ₀ 0 (sphereChart2 y α)) = Γ_DL (Ψ₀ 0 q₀) := by
          rw [hrot_chart α, ← hΨ₀_eq α 0 h0_r0 q₀ (hO_sub hq₀_reg),
              hΓ_ΦZ α (Ψ₀ 0 q₀) (hΨ₀_U 0 h0_r0 q₀ (hO_sub hq₀_reg))]
        have hKK0 : quadForm4 (g (Ψ₀ 0 (sphereChart2 y α)))
            (collarHorizonGen4 T Z Ω_rot (Ψ₀ 0 (sphereChart2 y α))) = (0 : ℝ) ^ 2 * 0 := by
          simp [collarHorizonGen4, hK_null _ (hΨ₀_H _ hqα_O)]
        have hKy0 : bilinForm4 (g (Ψ₀ 0 (sphereChart2 y α)))
            (collarHorizonGen4 T Z Ω_rot (Ψ₀ 0 (sphereChart2 y α)))
            (fderiv ℝ (Ψ₀ 0) (sphereChart2 y α) (sphereChartDy3 y α)) = (0 : ℝ) * 0 := by
          simp [horizon_gen_orth_psi0 hOpenU hOpen_S2 hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm hqα_O]
        have hKp0 : bilinForm4 (g (Ψ₀ 0 (sphereChart2 y α)))
            (collarHorizonGen4 T Z Ω_rot (Ψ₀ 0 (sphereChart2 y α)))
            (fderiv ℝ (Ψ₀ 0) (sphereChart2 y α) (sphereChartDphi3 y α)) = (0 : ℝ) * 0 := by
          simp [horizon_gen_orth_psi0 hOpenU hOpen_S2 hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm hqα_O]
        rcases corotGncInvMat4_eq_adapterInv_regInvMetric (Ω_rot := Ω_rot) hy
            (hSymmU _ hxU0) (hdetU _ hxU0) (hdet_M 0 h0_reg _ hqα_reg)
            (by rwa [hΓ₀_eq]) hΓ_rot
            (hL₀_null _ hxU0) (hKL₀ 0 h0_r0 _ hqα_O) (hL₀_orth 0 h0_r0 _ hqα_O)
            hKK0 hKy0 hKp0 with ⟨_, _, hc0⟩
        rw [hΓ₀_eq, hrot_chart α] at hc0
        rw [hc0.symm]
        simp [boostedGncInvMat4]
      rw [hfn, intervalIntegral.integral_const]; simp
    have hce0 : (Ainv * G_avg 0 q₀ * Ainv.transpose) 1 2 =
        (1 / Γ₀) * quadMat4 (G_avg 0 q₀) (wRad4 q₀) (wMerScaled4 q₀) :=
      (meridianAdapterInvMat4_conj_entries (G_avg 0 q₀) hΓ₀_ne hy).2.2.2.2.1
    rw [hGbar0_12] at hce0
    change quadMat4 (G_avg 0 q₀) (wRad4 q₀) (wMerScaled4 q₀) = 0
    have hm : Γ₀ * ((1 / Γ₀) * quadMat4 (G_avg 0 q₀) (wRad4 q₀) (wMerScaled4 q₀)) = 0 := by
      rw [← hce0, mul_zero]
    field_simp [hΓ₀_ne] at hm
    exact hm
  have hq2_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => a₀ ^ 2 * (1 + (p.2 2) ^ 2))
      (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    contDiffOn_const.mul (contDiffOn_const.add
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).contDiffOn).pow 2))
  have hq2_ne : ∀ p : ℝ × Vec3, a₀ ^ 2 * (1 + (p.2 2) ^ 2) ≠ 0 := fun p =>
    (mul_pos (sq_pos_of_pos ha₀) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne'
  have hphiRR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (phiRR a₀ G_avg) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    (contDiffOn_quadMat4_of_vecs hGavg_sm contDiff_testVecs4.1 contDiff_testVecs4.1).div
      hq2_sm fun p _ => hq2_ne p
  have hQ1_RR := hadamardQuotR_properties hr_reg hOpen_O hphiRR_sm
  have hr₃ : 0 < r_reg / 3 := by positivity
  have hr₉ : 0 < (r_reg / 3) / 3 := by positivity
  have hQ2_RR := hadamardQuotR_properties hr₃ hOpen_O hQ1_RR.1
  have hQ_am1 := hadamardQuotR_properties hr₉ hOpen_O
    (hQ2_RR.1.sub (contDiffOn_const (c := (1 : ℝ))))
  have hphiRM_sm : ContDiffOn ℝ (⊤ : ℕ∞) (phiRM G_avg) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    contDiffOn_quadMat4_of_vecs hGavg_sm contDiff_testVecs4.1 contDiff_testVecs4.2.2.2.1
  have hphiRA_sm : ContDiffOn ℝ (⊤ : ℕ∞) (phiRA G_avg) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    contDiffOn_quadMat4_of_vecs hGavg_sm contDiff_testVecs4.1 contDiff_testVecs4.2.2.2.2
  have hQ_RM := hadamardQuotR_properties hr_reg hOpen_O hphiRM_sm
  have hQ_RA := hadamardQuotR_properties hr_reg hOpen_O hphiRA_sm
  have hce := meridianAdapterInvMat4_conj_entries (G_avg r q₀) hΓ₀_ne hy
  have hq₀2 : q₀ 2 = y := rfl
  refine ⟨hα_lo, hα_hi, hGbar_symm, hGbar00, hGbar01, hGbar02, hGbar03,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h11 : Gbar 1 1 = (1 / Γ₀ ^ 2) * quadMat4 (G_avg r q₀) (wRad4 q₀) (wRad4 q₀) :=
      hce.2.2.2.1
    have hphi_def : phiRR a₀ G_avg (r, q₀) =
        quadMat4 (G_avg r q₀) (wRad4 q₀) (wRad4 q₀) / Γ₀ := by
      change quadMat4 (G_avg r q₀) (wRad4 q₀) (wRad4 q₀) / (a₀ ^ 2 * (1 + (q₀ 2) ^ 2)) =
        quadMat4 (G_avg r q₀) (wRad4 q₀) (wRad4 q₀) / Γ₀
      rw [hq₀2]
    have hα_div' : α_rr = phiRR a₀ G_avg (r, q₀) / r ^ 2 := hα_div
    have hnum_ne : quadMat4 (G_avg r q₀) (wRad4 q₀) (wRad4 q₀) ≠ 0 := by
      intro h0
      rw [hphi_def, h0, zero_div, zero_div] at hα_div'
      exact hα_ne hα_div'
    rw [h11, hα_div', hphi_def]
    field_simp [hΓ₀_ne, hr_ne, hnum_ne]
  · have h13 : Gbar 1 3 = (1 / (Γ₀ * (1 - y ^ 2))) * quadMat4 (G_avg r q₀) (wRad4 q₀) (wAziScaled4 q₀) :=
      hce.2.2.2.2.2.2.1
    have hr_r9' : r ∈ Ioo (-((r_reg / 3) / 3)) ((r_reg / 3) / 3) :=
      ⟨by linarith [hr_r9.1], by linarith [hr_r9.2]⟩
    have ham1_0 : (fun z => hadamardQuotR (hadamardQuotR (phiRR a₀ G_avg)) z - 1) (0, q₀) = 0 := by
      change alphaRR a₀ G_avg (0, q₀) - 1 = 0
      rw [hα0, sub_self]
    have ham1_div : hadamardQuotR (fun z => alphaRR a₀ G_avg z - 1) (r, q₀) = (α_rr - 1) / r :=
      hQ_am1.2.1 r hr_r9' q₀ hq₀_reg ham1_0 hr_ne
    have hQRA_div : hadamardQuotR (phiRA G_avg) (r, q₀) = phiRA G_avg (r, q₀) / r :=
      hQ_RA.2.1 r hr_reg_mem q₀ hq₀_reg hphiRA0 hr_ne
    have heq0_RA' : evenQ0SqQuot (hadamardQuotR (phiRA G_avg)) (r, q₀) =
        (quadMat4 (G_avg r q₀) (wRad4 q₀) (wAziScaled4 q₀) / r) / (1 - y ^ 2) := by
      change evenQ0SqQuot (hadamardQuotR (phiRA G_avg)) (r, q₀) = (phiRA G_avg (r, q₀) / r) / (1 - y ^ 2)
      rw [heq0_RA, hQRA_div]
    have hexp_inv : -C₀.σ_side * C₀.Ω_rot * Real.exp (-t) = -Ω_rot / r := by
      rw [hC_σ, hC_Ω]
      change -σ_side * Ω_rot * Real.exp (-t) = -Ω_rot / (σ_side * Real.exp t)
      rw [Real.exp_neg]
      have hne_e : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      field_simp [hσ_ne, hne_e]
      linear_combination -Ω_rot * hσ
    have hk_def : C₀.k_var t y =
        (-Ω_rot * hadamardQuotR (fun z => alphaRR a₀ G_avg z - 1) (r, q₀) -
          evenQ0SqQuot (hadamardQuotR (phiRA G_avg)) (r, q₀)) / α_rr := hCk_val
    unfold varAxialDrift
    rw [hexp_inv, hk_def, hGbar01, h13, ham1_div, heq0_RA']
    field_simp [hΓ₀_ne, hα_ne, hr_ne, hy_ne]
    ring
  · have h12 : Gbar 1 2 = (1 / Γ₀) * quadMat4 (G_avg r q₀) (wRad4 q₀) (wMerScaled4 q₀) :=
      hce.2.2.2.2.1
    have hQRM_div : hadamardQuotR (phiRM G_avg) (r, q₀) = phiRM G_avg (r, q₀) / r :=
      hQ_RM.2.1 r hr_reg_mem q₀ hq₀_reg hphiRM0 hr_ne
    have heq0_RM' : evenQ0SqQuot (hadamardQuotR (phiRM G_avg)) (r, q₀) =
        (quadMat4 (G_avg r q₀) (wRad4 q₀) (wMerScaled4 q₀) / r) / (1 - y ^ 2) := by
      change evenQ0SqQuot (hadamardQuotR (phiRM G_avg)) (r, q₀) = (phiRM G_avg (r, q₀) / r) / (1 - y ^ 2)
      rw [heq0_RM, hQRM_div]
    have hcty_def : C₀.cty t y = evenQ0SqQuot (hadamardQuotR (phiRM G_avg)) (r, q₀) / α_rr :=
      hCcty_val
    rw [h12, hcty_def, heq0_RM']
    field_simp [hΓ₀_ne, hα_ne, hr_ne, hy_ne]
  · have h22 : Gbar 2 2 = (1 - y ^ 2) * quadMat4 (G_avg r q₀) (vMer4 q₀) (vMer4 q₀) :=
      hce.2.2.2.2.2.2.2.2.1
    have hayy_def : C₀.ayy t y = Γ₀ * quadMat4 (G_avg r q₀) (vMer4 q₀) (vMer4 q₀) / α_rr := by
      rw [hCayy_val]
      change (a₀ ^ 2 * (1 + (q₀ 2) ^ 2)) * quadMat4 (G_avg r q₀) (vMer4 q₀) (vMer4 q₀) / α_rr = _
      rw [hq₀2]
    rw [h22, hayy_def]
    field_simp [hα_ne]
  · have h23 : Gbar 2 3 = quadMat4 (G_avg r q₀) (vMer4 q₀) vAzi4 :=
      hce.2.2.2.2.2.2.2.2.2.1
    have heq0_MA' : evenQ0SqQuot (phiMA G_avg) (r, q₀) =
        quadMat4 (G_avg r q₀) (vMer4 q₀) vAzi4 / (1 - y ^ 2) := heq0_MA
    have hayp_def : C₀.ayp t y = Γ₀ * evenQ0SqQuot (phiMA G_avg) (r, q₀) / α_rr := by
      rw [hCayp_val]
      change (a₀ ^ 2 * (1 + (q₀ 2) ^ 2)) * evenQ0SqQuot (phiMA G_avg) (r, q₀) / α_rr = _
      rw [hq₀2]
    rw [h23, hayp_def, heq0_MA']
    field_simp [hα_ne, hy_ne]
  · have h33 : Gbar 3 3 = (1 / (1 - y ^ 2)) * quadMat4 (G_avg r q₀) vAzi4 vAzi4 :=
      hce.2.2.2.2.2.2.2.2.2.2.2
    have hwp_def : C₀.wp t y = Γ₀ * quadMat4 (G_avg r q₀) vAzi4 vAzi4 / α_rr := by
      rw [hCwp_val]
      change (a₀ ^ 2 * (1 + (q₀ 2) ^ 2)) * quadMat4 (G_avg r q₀) vAzi4 vAzi4 / α_rr = _
      rw [hq₀2]
    rw [h33, hwp_def]
    field_simp [hα_ne, hy_ne]

/-- **Step 4D Main Theorem: Variable-Coefficient Sphere Wave Package Constructor (`0 sorry`)**:
Constructs a threshold `b₀ ≤ -1`, a complete `VarCoeffSphereWaveCoeffs b₀` package `C₀`, and a
globally continuous pole-isotropy quotient `q_diff : ℝ → ℝ → ℝ` from the `S¹`-averaged regular-frame
inverse metric `avgRegInvMetricMat4`, together with all exact contravariant meridian-adapter
principal-symbol identities on `t ≤ b₀`, `y ∈ Ioo (-1, 1)`. -/
theorem exists_varCoeffSphereWaveCoeffs_of_regFrame_shell
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 O_reg : Set Vec3} (hOpen_S2 : IsOpen O_S2) (hOpen_O : IsOpen O_reg)
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {σ_side Ω_rot a₀ r₀ r_reg C_collar : ℝ}
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_reg : 0 < r_reg) (hr_lt : r_reg ≤ r₀)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymmU : ∀ x ∈ U, (g x).IsSymm)
    (hdetU : ∀ x ∈ U, (g x).det ≠ 0)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (ΦT s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ θ x) = r_fn x)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hL₀_Γ : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0)
    (hboost_norm : ∀ x ∈ U, |Γ_DL x * gradNormSq4 g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3)
    (hL₀_null : ∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (g (Ψ₀ r q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    (hMerid_deriv : ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (g (Ψ₀ r q))
          (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u))
        0 0)
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg)) :
    let G_avg := avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀
    ∃ (b₀ : ℝ) (C₀ : VarCoeffSphereWaveCoeffs b₀) (q_diff : ℝ → ℝ → ℝ),
      b₀ ≤ -1 ∧
      Real.exp (b₀ + 1) ≤ r_reg / 27 ∧
      C₀.σ_side = σ_side ∧
      C₀.Ω_rot = Ω_rot ∧
      (∀ t y : ℝ, C₀.wp t y = C₀.ayy t y + (1 - y ^ 2) * q_diff t y) ∧
      Continuous (Function.uncurry q_diff) ∧
      (∀ t ≤ b₀, ∀ y ∈ Ioo (-1 : ℝ) 1,
        let r := σ_side * Real.exp t
        let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
        let Γ₀ := a₀ ^ 2 * (1 + y ^ 2)
        let α_rr := alphaRR a₀ G_avg (r, q₀)
        let Ainv := meridianAdapterInvMat4 Γ₀ y
        let Gbar := Ainv * G_avg r q₀ * Ainv.transpose
        (1 / 2 : ℝ) ≤ α_rr ∧ α_rr ≤ 2 ∧
        Gbar.IsSymm ∧
        Gbar 0 0 = 0 ∧
        Gbar 0 1 = 1 / Γ₀ ∧
        Gbar 0 2 = 0 ∧
        Gbar 0 3 = 0 ∧
        (Γ₀ / α_rr) * Gbar 1 1 = r ^ 2 ∧
        (Γ₀ / α_rr) * (1 / r) * (-Ω_rot * Gbar 0 1 + Gbar 1 3) = varAxialDrift C₀ t y ∧
        (Γ₀ / α_rr) * (1 / r) * Gbar 1 2 = (1 - y ^ 2) * C₀.cty t y ∧
        (Γ₀ / α_rr) * Gbar 2 2 = (1 - y ^ 2) * C₀.ayy t y ∧
        (Γ₀ / α_rr) * Gbar 2 3 = (1 - y ^ 2) * C₀.ayp t y ∧
        (Γ₀ / α_rr) * Gbar 3 3 = C₀.wp t y / (1 - y ^ 2)) := by
  intro G_avg
  have hrot_pi : ∀ u y : ℝ, rotZ3 Real.pi (mkVec3 u 0 y) = mkVec3 (-u) 0 y := fun u y => by
    ext i; fin_cases i <;> simp [rotZ3, mkVec3, Real.cos_pi, Real.sin_pi]
  have hSymm_O : ∀ u y : ℝ, mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg :=
    fun u y h => hrot_pi u y ▸ hrot_O Real.pi h
  have hArc_O : meridianArc2 ⊆ O_reg := Subset.trans meridianArc2_subset_unitSphere2 hS2_O
  have hGreg_sm := contDiffOn_regInvMetricMat4 hr_lt hO_sub hg_sm hdetU hΨ₀_sm hΨ₀_U hMinv_sm
  have hGavg_sm := contDiffOn_avgRotZMat4 hOpen_O hrot_O hGreg_sm
  have hGavg_symm : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg, (G_avg r q).IsSymm := by
    intro r hr q hq
    have hr0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact avgRotZMat4_isSymm fun α =>
      regInvMetricMat4_isSymm (hSymmU _ (hΨ₀_U r hr0 _ (hO_sub (hrot_O α hq))))
  have hGavg_pi : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ, mkVec3 u 0 y ∈ O_reg →
      G_avg r (mkVec3 (-u) 0 y) = rotZMat4 Real.pi * G_avg r (mkVec3 u 0 y) * rotZMat4 (-Real.pi) := by
    intro r hr u y hu
    rw [← hrot_pi u y]
    exact avgRotZMat4_rotZ3 hrot_O (fun k l => (hGreg_sm k l).continuousOn) hr hu Real.pi
  let r₃ := r_reg / 3
  let r₉ := r₃ / 3
  let r₁ := r₉ / 3
  have hr₃ : 0 < r₃ := by dsimp [r₃]; positivity
  have hr₉ : 0 < r₉ := by dsimp [r₉]; positivity
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have hI_19 : Ioo (-r₁) r₁ ⊆ Ioo (-r₉) r₉ := fun r hr =>
    ⟨by dsimp [r₁] at hr; linarith [hr.1, hr₉], by dsimp [r₁] at hr; linarith [hr.2, hr₉]⟩
  have hI_93 : Ioo (-r₉) r₉ ⊆ Ioo (-r₃) r₃ := fun r hr =>
    ⟨by dsimp [r₉] at hr; linarith [hr.1, hr₃], by dsimp [r₉] at hr; linarith [hr.2, hr₃]⟩
  have hI_30 : Ioo (-r₃) r₃ ⊆ Ioo (-r_reg) r_reg := fun r hr =>
    ⟨by dsimp [r₃] at hr; linarith [hr.1, hr_reg], by dsimp [r₃] at hr; linarith [hr.2, hr_reg]⟩
  have hI_10 : Ioo (-r₁) r₁ ⊆ Ioo (-r_reg) r_reg :=
    Subset.trans hI_19 (Subset.trans hI_93 hI_30)
  have hq2_sm : ∀ {S : Set (ℝ × Vec3)},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => a₀ ^ 2 * (1 + (p.2 2) ^ 2)) S :=
    fun {S} => contDiffOn_const.mul (contDiffOn_const.add
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).contDiffOn).pow 2))
  have hq2_ne : ∀ p : ℝ × Vec3, a₀ ^ 2 * (1 + (p.2 2) ^ 2) ≠ 0 := fun p =>
    (mul_pos (sq_pos_of_pos ha₀) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne'
  have hphiRR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (phiRR a₀ G_avg) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    (contDiffOn_quadMat4_of_vecs hGavg_sm contDiff_testVecs4.1 contDiff_testVecs4.1).div
      hq2_sm fun p _ => hq2_ne p
  have hphiRR_even : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      phiRR a₀ G_avg (r, mkVec3 (-u) 0 y) = phiRR a₀ G_avg (r, mkVec3 u 0 y) := by
    intro r hr u y hu _
    unfold phiRR; dsimp only [mkVec3_two]
    rw [(quadMat4_even_q0_of_rotZ3_pi (hGavg_pi r hr u y hu)).1]
  have hQ1_RR := hadamardQuotR_properties hr_reg hOpen_O hphiRR_sm
  have hQ2_RR := hadamardQuotR_properties hr₃ hOpen_O hQ1_RR.1
  have halpha_sm9 : ContDiffOn ℝ (⊤ : ℕ∞) (alphaRR a₀ G_avg) (Ioo (-r₉) r₉ ×ˢ O_reg) := hQ2_RR.1
  have halpha_even9 : ∀ r ∈ Ioo (-r₉) r₉, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      alphaRR a₀ G_avg (r, mkVec3 (-u) 0 y) = alphaRR a₀ G_avg (r, mkVec3 u 0 y) :=
    fun r hr => hQ2_RR.2.2.2 (fun s hs => hQ1_RR.2.2.2 hphiRR_even s (hI_30 hs)) r (hI_93 hr)
  have hQ_am1 := hadamardQuotR_properties hr₉ hOpen_O (halpha_sm9.sub (contDiffOn_const (c := (1 : ℝ))))
  have ham1_sm1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (hadamardQuotR (fun z => alphaRR a₀ G_avg z - 1)) (Ioo (-r₁) r₁ ×ˢ O_reg) := hQ_am1.1
  have ham1_even1 : ∀ r ∈ Ioo (-r₁) r₁, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      hadamardQuotR (fun z => alphaRR a₀ G_avg z - 1) (r, mkVec3 (-u) 0 y) =
        hadamardQuotR (fun z => alphaRR a₀ G_avg z - 1) (r, mkVec3 u 0 y) :=
    fun r hr => hQ_am1.2.2.2
      (fun s hs u y hu hnu => congrArg (fun v => v - 1) (halpha_even9 s hs u y hu hnu)) r (hI_19 hr)
  have hphiMA_sm : ContDiffOn ℝ (⊤ : ℕ∞) (phiMA G_avg) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    contDiffOn_quadMat4_of_vecs hGavg_sm contDiff_testVecs4.2.1 contDiff_testVecs4.2.2.1
  have hphiRM_sm : ContDiffOn ℝ (⊤ : ℕ∞) (phiRM G_avg) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    contDiffOn_quadMat4_of_vecs hGavg_sm contDiff_testVecs4.1 contDiff_testVecs4.2.2.2.1
  have hphiRA_sm : ContDiffOn ℝ (⊤ : ℕ∞) (phiRA G_avg) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    contDiffOn_quadMat4_of_vecs hGavg_sm contDiff_testVecs4.1 contDiff_testVecs4.2.2.2.2
  have hQ_RM := hadamardQuotR_properties hr_reg hOpen_O hphiRM_sm
  have hQ_RA := hadamardQuotR_properties hr_reg hOpen_O hphiRA_sm
  have hphiMA_even : ∀ r ∈ Ioo (-r₁) r₁, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      phiMA G_avg (r, mkVec3 (-u) 0 y) = phiMA G_avg (r, mkVec3 u 0 y) :=
    fun r hr u y hu _ => (quadMat4_even_q0_of_rotZ3_pi (hGavg_pi r (hI_10 hr) u y hu)).2.2.2.1
  have hQRM_even : ∀ r ∈ Ioo (-r₁) r₁, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      hadamardQuotR (phiRM G_avg) (r, mkVec3 (-u) 0 y) =
        hadamardQuotR (phiRM G_avg) (r, mkVec3 u 0 y) :=
    fun r hr => hQ_RM.2.2.2
      (fun s hs u y hu _ => (quadMat4_even_q0_of_rotZ3_pi (hGavg_pi s hs u y hu)).2.2.2.2.1)
      r (hI_10 hr)
  have hQRA_even : ∀ r ∈ Ioo (-r₁) r₁, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
      hadamardQuotR (phiRA G_avg) (r, mkVec3 (-u) 0 y) =
        hadamardQuotR (phiRA G_avg) (r, mkVec3 u 0 y) :=
    fun r hr => hQ_RA.2.2.2
      (fun s hs u y hu _ => (quadMat4_even_q0_of_rotZ3_pi (hGavg_pi s hs u y hu)).2.2.2.2.2)
      r (hI_10 hr)
  have hphiMA_axis : ∀ r ∈ Ioo (-r₁) r₁, ∀ z : ℝ, mkVec3 0 0 z ∈ O_reg →
      phiMA G_avg (r, mkVec3 0 0 z) = 0 := by
    intro r hr z hz
    have h01 := (avgRotZMat4_axis_entries hrot_O (fun k l => (hGreg_sm k l).continuousOn)
      (hI_10 hr) hz).2 (hGavg_symm r (hI_10 hr) _ hz)
    change quadMat4 (avgRotZMat4 (regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀) r (mkVec3 0 0 z))
      (vMer4 (mkVec3 0 0 z)) vAzi4 = 0
    unfold quadMat4 vMer4 vAzi4
    simp [Fin.sum_univ_four, mkVec3_zero, mkVec3_two, h01]
  have hQRM_axis : ∀ r ∈ Ioo (-r₁) r₁, ∀ z : ℝ, mkVec3 0 0 z ∈ O_reg →
      hadamardQuotR (phiRM G_avg) (r, mkVec3 0 0 z) = 0 := by
    intro r hr z hz
    have hzero_all : ∀ s : ℝ, phiRM G_avg (s, mkVec3 0 0 z) = 0 := fun s => by
      unfold phiRM quadMat4 wMerScaled4
      simp [Fin.sum_univ_four, mkVec3_zero, mkVec3_one]
    unfold hadamardQuotR
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderiv ℝ (phiRM G_avg) (s * r, mkVec3 0 0 z) (1, 0) = 0 := by
      rw [Set.uIcc_of_le zero_le_one]
      intro s hs
      have hsr : s * r ∈ Ioo (-r_reg) r_reg := by
        have hr0 := hI_10 hr
        constructor
        · rcases le_total 0 r with h0r | hr_neg
          · linarith [mul_nonneg hs.1 h0r, hr0.1]
          · nlinarith [hs.1, hs.2, hr0.1, hr_neg]
        · rcases le_total 0 r with h0r | hr_neg
          · nlinarith [hs.1, hs.2, hr0.2, h0r]
          · linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hr_neg, hr0.2]
      have hd : DifferentiableAt ℝ (phiRM G_avg) (s * r, mkVec3 0 0 z) :=
        (hphiRM_sm.contDiffAt ((isOpen_Ioo.prod hOpen_O).mem_nhds ⟨hsr, hz⟩)).differentiableAt (by simp)
      have hdf : HasFDerivAt (phiRM G_avg) (fderiv ℝ (phiRM G_avg) (s * r, mkVec3 0 0 z))
          (s * r, mkVec3 0 0 z) := hd.hasFDerivAt
      have hγ : HasDerivAt (fun w : ℝ => (w, mkVec3 0 0 z)) (1, 0) (s * r) :=
        (hasDerivAt_id' (s * r)).prodMk (hasDerivAt_const (s * r) _)
      have hc := HasFDerivAt.comp_hasDerivAt (s * r) hdf hγ
      have hconst : HasDerivAt (fun w : ℝ => phiRM G_avg (w, mkVec3 0 0 z)) 0 (s * r) := by
        have hfn : (fun w : ℝ => phiRM G_avg (w, mkVec3 0 0 z)) = fun _ => (0 : ℝ) := by
          ext w; exact hzero_all w
        rw [hfn]; exact hasDerivAt_const (s * r) (0 : ℝ)
      exact hc.unique hconst
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; simp
  have hQRA_axis : ∀ r ∈ Ioo (-r₁) r₁, ∀ z : ℝ, mkVec3 0 0 z ∈ O_reg →
      hadamardQuotR (phiRA G_avg) (r, mkVec3 0 0 z) = 0 := by
    intro r hr z hz
    have hzero_all : ∀ s : ℝ, phiRA G_avg (s, mkVec3 0 0 z) = 0 := fun s => by
      unfold phiRA quadMat4 wAziScaled4
      simp [Fin.sum_univ_four, mkVec3_zero, mkVec3_one]
    unfold hadamardQuotR
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderiv ℝ (phiRA G_avg) (s * r, mkVec3 0 0 z) (1, 0) = 0 := by
      rw [Set.uIcc_of_le zero_le_one]
      intro s hs
      have hsr : s * r ∈ Ioo (-r_reg) r_reg := by
        have hr0 := hI_10 hr
        constructor
        · rcases le_total 0 r with h0r | hr_neg
          · linarith [mul_nonneg hs.1 h0r, hr0.1]
          · nlinarith [hs.1, hs.2, hr0.1, hr_neg]
        · rcases le_total 0 r with h0r | hr_neg
          · nlinarith [hs.1, hs.2, hr0.2, h0r]
          · linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hr_neg, hr0.2]
      have hd : DifferentiableAt ℝ (phiRA G_avg) (s * r, mkVec3 0 0 z) :=
        (hphiRA_sm.contDiffAt ((isOpen_Ioo.prod hOpen_O).mem_nhds ⟨hsr, hz⟩)).differentiableAt (by simp)
      have hdf : HasFDerivAt (phiRA G_avg) (fderiv ℝ (phiRA G_avg) (s * r, mkVec3 0 0 z))
          (s * r, mkVec3 0 0 z) := hd.hasFDerivAt
      have hγ : HasDerivAt (fun w : ℝ => (w, mkVec3 0 0 z)) (1, 0) (s * r) :=
        (hasDerivAt_id' (s * r)).prodMk (hasDerivAt_const (s * r) _)
      have hc := HasFDerivAt.comp_hasDerivAt (s * r) hdf hγ
      have hconst : HasDerivAt (fun w : ℝ => phiRA G_avg (w, mkVec3 0 0 z)) 0 (s * r) := by
        have hfn : (fun w : ℝ => phiRA G_avg (w, mkVec3 0 0 z)) = fun _ => (0 : ℝ) := by
          ext w; exact hzero_all w
        rw [hfn]; exact hasDerivAt_const (s * r) (0 : ℝ)
      exact hc.unique hconst
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; simp
  -- Apply exists_open_meridian_evenQ0SqQuot on (r₁, O_reg)
  rcases exists_open_meridian_evenQ0SqQuot hr₁ hOpen_O hArc_O hSymm_O with
    ⟨O_m2, hOpen_m2, hOm2_sub, hArc_m2, hSymm_m2, hEq0⟩
  have hEq_MA := hEq0 (hphiMA_sm.mono (Set.prod_mono hI_10 Subset.rfl)) hphiMA_even hphiMA_axis
  have hEq_RM := hEq0 (hQ_RM.1.mono (Set.prod_mono (Subset.trans hI_19 hI_93) Subset.rfl))
    hQRM_even hQRM_axis
  have hEq_RA := hEq0 (hQ_RA.1.mono (Set.prod_mono (Subset.trans hI_19 hI_93) Subset.rfl))
    hQRA_even hQRA_axis
  -- Horizon NHEK evaluations on Ioo (-1, 1) extended to Icc (-1, 1)
  have hMerid : ∀ {y : ℝ}, y ∈ Ioo (-1 : ℝ) 1 →
      let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
      (∀ r ∈ Ioo (-r_reg) r_reg, |phiRR a₀ G_avg (r, q₀) - r ^ 2| ≤ C_collar * |r| ^ 3) ∧
      alphaRR a₀ G_avg (0, q₀) = 1 ∧
      (∀ r ∈ Ioo (-r₃) r₃, r ≠ 0 →
        alphaRR a₀ G_avg (r, q₀) = phiRR a₀ G_avg (r, q₀) / r ^ 2) ∧
      ayyProf a₀ G_avg (0, q₀) = 1 ∧
      wpProf a₀ G_avg (0, q₀) = (1 + y ^ 2) ^ 2 / 4 ∧
      phiMA G_avg (0, q₀) = 0 ∧
      phiRA G_avg (0, q₀) = 0 ∧
      hadamardQuotR (phiRM G_avg) (0, q₀) = 0 :=
    fun {_y} hy => phiRR_approx_and_nhek_horizon_on_meridian hOpenU hOpen_S2 hOpen_O hO_sub hS2_O
      hrot_O ha₀ hr₀ hr_reg hr_lt hg_sm hSymmU hdetU hT_sm hZ_sm hrf_sm hΓ_sm
      hΦT_zero hΦT_gen hΦZ_zero hΦZ_gen hrf_ΦT hrf_ΦZ hΓ_ΦZ hL₀_Γ hboost_norm
      hL₀_null hK_null hK_norm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hΨ₀_eq hKL₀ hL₀_orth
      hΓ_nhek hNHEK hMerid_deriv hdet_M hMinv_sm hy
  have h0_r1 : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁⟩
  have halpha0_icc : ∀ y ∈ Icc (-1 : ℝ) 1,
      alphaRR a₀ G_avg (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 1 :=
    eq_on_Icc_meridian_of_Ioo hArc_O
      (halpha_sm9.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun q hq => ⟨hI_19 h0_r1, hq⟩)
      continuous_const fun y hy => (hMerid hy).2.1
  have hphiMA0_icc : ∀ y ∈ Icc (-1 : ℝ) 1,
      phiMA G_avg (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 0 :=
    eq_on_Icc_meridian_of_Ioo hArc_O
      (hphiMA_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun q hq => ⟨hI_10 h0_r1, hq⟩)
      continuous_const fun y hy => (hMerid hy).2.2.2.2.2.1
  have hQRM0_icc : ∀ y ∈ Icc (-1 : ℝ) 1,
      hadamardQuotR (phiRM G_avg) (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 0 :=
    eq_on_Icc_meridian_of_Ioo hArc_O
      (hQ_RM.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun q hq => ⟨hI_93 (hI_19 h0_r1), hq⟩)
      continuous_const fun y hy => (hMerid hy).2.2.2.2.2.2.2
  -- Symmetrized tube (r_pos, O_pos) around meridianArc2 with 3/4 < alphaRR < 5/4
  have halpha_sm_m2 : ContDiffOn ℝ (⊤ : ℕ∞) (alphaRR a₀ G_avg) (Ioo (-r₁) r₁ ×ˢ O_m2) :=
    halpha_sm9.mono (Set.prod_mono hI_19 hOm2_sub)
  rcases exists_symm_meridian_tube_of_eq_one hr₁ hOpen_m2 hArc_m2 hSymm_m2
      halpha_sm_m2.continuousOn
      (fun r hr u y hu hnu => halpha_even9 r (hI_19 hr) u y (hOm2_sub hu) (hOm2_sub hnu))
      halpha0_icc with
    ⟨r_pos, O_pos, hr_pos, hr_pos_le, hOpen_pos, hOpos_m2, hArc_pos, hSymm_pos, halpha_tube⟩
  have hOpos_reg : O_pos ⊆ O_reg := Subset.trans hOpos_m2 hOm2_sub
  have hI_pos1 : Ioo (-r_pos) r_pos ⊆ Ioo (-r₁) r₁ := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hI_pos0 : Ioo (-r_pos) r_pos ⊆ Ioo (-r_reg) r_reg := Subset.trans hI_pos1 hI_10
  let S_pos : Set (ℝ × Vec3) := Ioo (-r_pos) r_pos ×ˢ O_pos
  have hsub_pos_m2 : S_pos ⊆ Ioo (-r₁) r₁ ×ˢ O_m2 := Set.prod_mono hI_pos1 hOpos_m2
  have hsub_pos_reg : S_pos ⊆ Ioo (-r_reg) r_reg ×ˢ O_reg := Set.prod_mono hI_pos0 hOpos_reg
  have halpha_pos_ne : ∀ p ∈ S_pos, alphaRR a₀ G_avg p ≠ 0 := fun p hp => by
    have hb := halpha_tube p.1 hp.1 p.2 hp.2
    linarith [hb.1]
  have halpha_pos_sm : ContDiffOn ℝ (⊤ : ℕ∞) (alphaRR a₀ G_avg) S_pos :=
    halpha_sm_m2.mono hsub_pos_m2
  -- Smoothness and q₀-evenness of all 5 profiles on S_pos
  have hayy_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ayyProf a₀ G_avg) S_pos := by
    unfold ayyProf
    exact (hq2_sm.mul ((contDiffOn_quadMat4_of_vecs hGavg_sm
      contDiff_testVecs4.2.1 contDiff_testVecs4.2.1).mono hsub_pos_reg)).div
      halpha_pos_sm halpha_pos_ne
  have hwp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (wpProf a₀ G_avg) S_pos := by
    unfold wpProf
    exact (hq2_sm.mul ((contDiffOn_quadMat4_of_vecs hGavg_sm
      contDiff_testVecs4.2.2.1 contDiff_testVecs4.2.2.1).mono hsub_pos_reg)).div
      halpha_pos_sm halpha_pos_ne
  have hayp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (aypProf a₀ G_avg) S_pos := by
    unfold aypProf
    exact (hq2_sm.mul (hEq_MA.1.mono hsub_pos_m2)).div halpha_pos_sm halpha_pos_ne
  have hcty_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ctyProf a₀ G_avg) S_pos := by
    unfold ctyProf
    exact (hEq_RM.1.mono hsub_pos_m2).div halpha_pos_sm halpha_pos_ne
  have hk_sm : ContDiffOn ℝ (⊤ : ℕ∞) (kProf Ω_rot a₀ G_avg) S_pos := by
    unfold kProf
    exact ((contDiffOn_const.mul (ham1_sm1.mono (Set.prod_mono hI_pos1 hOpos_reg))).sub
      (hEq_RA.1.mono hsub_pos_m2)).div halpha_pos_sm halpha_pos_ne
  have hayy_even : ∀ r ∈ Ioo (-r_pos) r_pos, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_pos → mkVec3 (-u) 0 y ∈ O_pos →
      ayyProf a₀ G_avg (r, mkVec3 (-u) 0 y) = ayyProf a₀ G_avg (r, mkVec3 u 0 y) := by
    intro r hr u y hu hnu
    unfold ayyProf; dsimp only [mkVec3_two]
    rw [(quadMat4_even_q0_of_rotZ3_pi (hGavg_pi r (hI_pos0 hr) u y (hOpos_reg hu))).2.1,
        halpha_even9 r (hI_19 (hI_pos1 hr)) u y (hOpos_reg hu) (hOpos_reg hnu)]
  have hwp_even : ∀ r ∈ Ioo (-r_pos) r_pos, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_pos → mkVec3 (-u) 0 y ∈ O_pos →
      wpProf a₀ G_avg (r, mkVec3 (-u) 0 y) = wpProf a₀ G_avg (r, mkVec3 u 0 y) := by
    intro r hr u y hu hnu
    unfold wpProf; dsimp only [mkVec3_two]
    rw [(quadMat4_even_q0_of_rotZ3_pi (hGavg_pi r (hI_pos0 hr) u y (hOpos_reg hu))).2.2.1,
        halpha_even9 r (hI_19 (hI_pos1 hr)) u y (hOpos_reg hu) (hOpos_reg hnu)]
  have hayp_even : ∀ r ∈ Ioo (-r_pos) r_pos, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_pos → mkVec3 (-u) 0 y ∈ O_pos →
      aypProf a₀ G_avg (r, mkVec3 (-u) 0 y) = aypProf a₀ G_avg (r, mkVec3 u 0 y) := by
    intro r hr u y hu hnu
    unfold aypProf; dsimp only [mkVec3_two]
    rw [hEq_MA.2.1 r (hI_pos1 hr) u y (hOpos_m2 hu) (hOpos_m2 hnu),
        halpha_even9 r (hI_19 (hI_pos1 hr)) u y (hOpos_reg hu) (hOpos_reg hnu)]
  have hcty_even : ∀ r ∈ Ioo (-r_pos) r_pos, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_pos → mkVec3 (-u) 0 y ∈ O_pos →
      ctyProf a₀ G_avg (r, mkVec3 (-u) 0 y) = ctyProf a₀ G_avg (r, mkVec3 u 0 y) := by
    intro r hr u y hu hnu
    unfold ctyProf
    rw [hEq_RM.2.1 r (hI_pos1 hr) u y (hOpos_m2 hu) (hOpos_m2 hnu),
        halpha_even9 r (hI_19 (hI_pos1 hr)) u y (hOpos_reg hu) (hOpos_reg hnu)]
  have hk_even : ∀ r ∈ Ioo (-r_pos) r_pos, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_pos → mkVec3 (-u) 0 y ∈ O_pos →
      kProf Ω_rot a₀ G_avg (r, mkVec3 (-u) 0 y) = kProf Ω_rot a₀ G_avg (r, mkVec3 u 0 y) := by
    intro r hr u y hu hnu
    unfold kProf
    rw [ham1_even1 r (hI_pos1 hr) u y (hOpos_reg hu) (hOpos_reg hnu),
        hEq_RA.2.1 r (hI_pos1 hr) u y (hOpos_m2 hu) (hOpos_m2 hnu),
        halpha_even9 r (hI_19 (hI_pos1 hr)) u y (hOpos_reg hu) (hOpos_reg hnu)]
  -- Horizon values on Icc (-1, 1) for ayyProf, wpProf, aypProf, ctyProf
  have h0_pos : (0 : ℝ) ∈ Ioo (-r_pos) r_pos := ⟨by linarith, hr_pos⟩
  have hayy0_icc : ∀ y ∈ Icc (-1 : ℝ) 1,
      ayyProf a₀ G_avg (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 1 :=
    eq_on_Icc_meridian_of_Ioo hArc_pos
      (hayy_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun q hq => ⟨h0_pos, hq⟩)
      continuous_const fun y hy => (hMerid hy).2.2.2.1
  have hwp0_icc : ∀ y ∈ Icc (-1 : ℝ) 1,
      wpProf a₀ G_avg (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = (1 + y ^ 2) ^ 2 / 4 :=
    eq_on_Icc_meridian_of_Ioo hArc_pos
      (hwp_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun q hq => ⟨h0_pos, hq⟩)
      (((continuous_const.add (continuous_id.pow 2)).pow 2).div_const 4)
      fun y hy => (hMerid hy).2.2.2.2.1
  have hayp0_icc : ∀ y ∈ Icc (-1 : ℝ) 1,
      aypProf a₀ G_avg (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 0 := by
    intro y hy
    unfold aypProf
    rw [hEq_MA.2.2.2 hphiMA0_icc y hy, mul_zero, zero_div]
  have hcty0_icc : ∀ y ∈ Icc (-1 : ℝ) 1,
      ctyProf a₀ G_avg (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 0 := by
    intro y hy
    unfold ctyProf
    rw [hEq_RM.2.2.2 hQRM0_icc y hy, zero_div]
  -- Lift all 5 profiles at b_init := min (-1) (log (r_pos / 4) - 1)
  let b_init : ℝ := min (-1) (Real.log (r_pos / 4) - 1)
  have hb_init_le : b_init ≤ -1 := min_le_left _ _
  have hb_init_exp : Real.exp (b_init + 1) ≤ r_pos / 2 := by
    have h1 : b_init + 1 ≤ Real.log (r_pos / 4) := by
      dsimp [b_init]; linarith [min_le_right (-1 : ℝ) (Real.log (r_pos / 4) - 1)]
    calc Real.exp (b_init + 1) ≤ Real.exp (Real.log (r_pos / 4)) := Real.exp_le_exp.mpr h1
      _ = r_pos / 4 := Real.exp_log (by positivity)
      _ ≤ r_pos / 2 := by linarith
  have hLift_k := even_sphere_profile_to_C1_on_R2 hr_pos hσ hb_init_exp hOpen_pos hArc_pos
    hk_sm hk_even
  have hLift_ayy := even_sphere_profile_to_C1_on_R2 hr_pos hσ hb_init_exp hOpen_pos hArc_pos
    hayy_sm hayy_even
  have hLift_wp := even_sphere_profile_to_C1_on_R2 hr_pos hσ hb_init_exp hOpen_pos hArc_pos
    hwp_sm hwp_even
  have hLift_ayp := even_sphere_profile_to_C1_on_R2 hr_pos hσ hb_init_exp hOpen_pos hArc_pos
    hayp_sm hayp_even
  have hLift_cty := even_sphere_profile_to_C1_on_R2 hr_pos hσ hb_init_exp hOpen_pos hArc_pos
    hcty_sm hcty_even
  let r_cl : ℝ → ℝ := fun t => σ_side * Real.exp (clampUpperC2 b_init t)
  let r_cl' : ℝ → ℝ := fun t => σ_side * Real.exp (clampUpperC2 b_init t) * clampUpperC2Deriv b_init t
  let f_k : ℝ → ℝ → ℝ := fun t y => evenSphereExtY (kProf Ω_rot a₀ G_avg) (r_cl t) y
  let ft_k : ℝ → ℝ → ℝ := fun t y => r_cl' t * evenSphereExtDr (kProf Ω_rot a₀ G_avg) (r_cl t) y
  let fy_k : ℝ → ℝ → ℝ := fun t y => evenSphereDerivYClamped (kProf Ω_rot a₀ G_avg) (r_cl t) y
  let f_ayy : ℝ → ℝ → ℝ := fun t y => evenSphereExtY (ayyProf a₀ G_avg) (r_cl t) y
  let ft_ayy : ℝ → ℝ → ℝ := fun t y => r_cl' t * evenSphereExtDr (ayyProf a₀ G_avg) (r_cl t) y
  let fy_ayy : ℝ → ℝ → ℝ := fun t y => evenSphereDerivYClamped (ayyProf a₀ G_avg) (r_cl t) y
  let f_wp : ℝ → ℝ → ℝ := fun t y => evenSphereExtY (wpProf a₀ G_avg) (r_cl t) y
  let ft_wp : ℝ → ℝ → ℝ := fun t y => r_cl' t * evenSphereExtDr (wpProf a₀ G_avg) (r_cl t) y
  let fy_wp : ℝ → ℝ → ℝ := fun t y => evenSphereDerivYClamped (wpProf a₀ G_avg) (r_cl t) y
  let f_ayp : ℝ → ℝ → ℝ := fun t y => evenSphereExtY (aypProf a₀ G_avg) (r_cl t) y
  let ft_ayp : ℝ → ℝ → ℝ := fun t y => r_cl' t * evenSphereExtDr (aypProf a₀ G_avg) (r_cl t) y
  let fy_ayp : ℝ → ℝ → ℝ := fun t y => evenSphereDerivYClamped (aypProf a₀ G_avg) (r_cl t) y
  let f_cty : ℝ → ℝ → ℝ := fun t y => evenSphereExtY (ctyProf a₀ G_avg) (r_cl t) y
  let ft_cty : ℝ → ℝ → ℝ := fun t y => r_cl' t * evenSphereExtDr (ctyProf a₀ G_avg) (r_cl t) y
  let fy_cty : ℝ → ℝ → ℝ := fun t y => evenSphereDerivYClamped (ctyProf a₀ G_avg) (r_cl t) y
  rcases hLift_k.2.2.2.2.2.2 with ⟨M_k, hMk_ge1, hMk_bds, _⟩
  rcases hLift_ayy.2.2.2.2.2.2 with ⟨M_ayy, hMayy_ge1, hMayy_bds, _⟩
  rcases hLift_wp.2.2.2.2.2.2 with ⟨M_wp, hMwp_ge1, hMwp_bds, _⟩
  rcases hLift_ayp.2.2.2.2.2.2 with ⟨M_ayp, hMayp_ge1, hMayp_bds, hMayp_zero⟩
  rcases hLift_cty.2.2.2.2.2.2 with ⟨M_cty, hMcty_ge1, hMcty_bds, hMcty_zero⟩
  have hayp_zero_bds := hMayp_zero hayp0_icc
  have hcty_zero_bds := hMcty_zero hcty0_icc
  -- Pole isotropy quotient q_diff for f_wp - f_ayy across all (t, y) ∈ ℝ × ℝ
  have hσ_abs : |σ_side| = 1 := by
    have h1 : |σ_side| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ]; norm_num
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h1
  have hr_cl_reg : ∀ t : ℝ, r_cl t ∈ Ioo (-r_reg) r_reg := by
    intro t
    have habs : |r_cl t| ≤ r_pos / 2 := by
      dsimp [r_cl]
      rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos _)]
      exact le_trans (Real.exp_le_exp.mpr (by linarith [(clampUpperC2_properties b_init).1 t]))
        hb_init_exp
    have ha := abs_le.mp habs
    exact hI_pos0 ⟨by linarith [ha.1, hr_pos], by linarith [ha.2, hr_pos]⟩
  have hpole_eq : ∀ (t : ℝ) (σp : ℝ), (σp = 1 ∨ σp = -1) → f_wp t σp - f_ayy t σp = 0 := by
    intro t σp hσp
    have hpole_O : mkVec3 0 0 σp ∈ O_reg :=
      hArc_O (mkVec3_pole_mem_meridianArc2 σp hσp)
    have h00_11 := (avgRotZMat4_axis_entries hrot_O (fun k l => (hGreg_sm k l).continuousOn)
      (hr_cl_reg t) hpole_O).1
    rcases hσp with rfl | rfl
    · have h1 : ¬ (1 : ℝ) < -1 := by norm_num
      have h2 : ¬ (1 : ℝ) < 1 := by norm_num
      have hpt : mkVec3 (Real.sqrt (1 - (1 : ℝ) ^ 2)) 0 1 = mkVec3 0 0 1 := by
        ext i; fin_cases i <;> simp [mkVec3]
      dsimp [f_wp, f_ayy]; unfold evenSphereExtY
      simp only [h1, h2, ↓reduceIte, hpt]
      unfold wpProf ayyProf quadMat4 vMer4 vAzi4
      change ((a₀ ^ 2 * (1 + (mkVec3 0 0 1 2) ^ 2)) *
          (∑ a : Fin 4, ∑ b : Fin 4,
            avgRotZMat4 (regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀) (r_cl t) (mkVec3 0 0 1) a b *
              (![0, 1, 0, 0] : Fin 4 → ℝ) a * (![0, 1, 0, 0] : Fin 4 → ℝ) b) /
          alphaRR a₀ G_avg (r_cl t, mkVec3 0 0 1)) -
        ((a₀ ^ 2 * (1 + (mkVec3 0 0 1 2) ^ 2)) *
          (∑ a : Fin 4, ∑ b : Fin 4,
            avgRotZMat4 (regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀) (r_cl t) (mkVec3 0 0 1) a b *
              (![-mkVec3 0 0 1 2, 0, mkVec3 0 0 1 0, 0] : Fin 4 → ℝ) a *
              (![-mkVec3 0 0 1 2, 0, mkVec3 0 0 1 0, 0] : Fin 4 → ℝ) b) /
          alphaRR a₀ G_avg (r_cl t, mkVec3 0 0 1)) = 0
      simp [Fin.sum_univ_four, mkVec3_zero, mkVec3_two, h00_11]
    · have h1 : ¬ (-1 : ℝ) < -1 := by norm_num
      have h2 : ¬ (1 : ℝ) < -1 := by norm_num
      have hpt : mkVec3 (Real.sqrt (1 - (-1 : ℝ) ^ 2)) 0 (-1) = mkVec3 0 0 (-1) := by
        ext i; fin_cases i <;> simp [mkVec3]
      dsimp [f_wp, f_ayy]; unfold evenSphereExtY
      simp only [h1, h2, ↓reduceIte, hpt]
      unfold wpProf ayyProf quadMat4 vMer4 vAzi4
      change ((a₀ ^ 2 * (1 + (mkVec3 0 0 (-1) 2) ^ 2)) *
          (∑ a : Fin 4, ∑ b : Fin 4,
            avgRotZMat4 (regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀) (r_cl t) (mkVec3 0 0 (-1)) a b *
              (![0, 1, 0, 0] : Fin 4 → ℝ) a * (![0, 1, 0, 0] : Fin 4 → ℝ) b) /
          alphaRR a₀ G_avg (r_cl t, mkVec3 0 0 (-1))) -
        ((a₀ ^ 2 * (1 + (mkVec3 0 0 (-1) 2) ^ 2)) *
          (∑ a : Fin 4, ∑ b : Fin 4,
            avgRotZMat4 (regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀) (r_cl t) (mkVec3 0 0 (-1)) a b *
              (![-mkVec3 0 0 (-1) 2, 0, mkVec3 0 0 (-1) 0, 0] : Fin 4 → ℝ) a *
              (![-mkVec3 0 0 (-1) 2, 0, mkVec3 0 0 (-1) 0, 0] : Fin 4 → ℝ) b) /
          alphaRR a₀ G_avg (r_cl t, mkVec3 0 0 (-1))) = 0
      simp [Fin.sum_univ_four, mkVec3_zero, mkVec3_two, h00_11]
  let g_diff : ℝ → ℝ → ℝ := fun t y => f_wp t y - f_ayy t y
  let gy_diff : ℝ → ℝ → ℝ := fun t y => fy_wp t y - fy_ayy t y
  let q_diff : ℝ → ℝ → ℝ := poleOneSubSqQuot g_diff gy_diff
  have hgdiff_c : Continuous (Function.uncurry g_diff) := hLift_wp.2.1.sub hLift_ayy.2.1
  have hgydiff_c : Continuous (Function.uncurry gy_diff) := hLift_wp.2.2.2.1.sub hLift_ayy.2.2.2.1
  have hqdiff_spec := poleOneSubSqQuot_spec hgdiff_c hgydiff_c
    (fun t y => (hLift_wp.2.2.2.2.2.1 t y).sub (hLift_ayy.2.2.2.2.2.1 t y))
    (fun t => hpole_eq t 1 (Or.inl rfl))
    (fun t => hpole_eq t (-1) (Or.inr rfl))
  -- Choose final threshold b₀ ≤ b_init and package C₀ : VarCoeffSphereWaveCoeffs b₀
  let K₀ : ℝ := M_k
  let K_var : ℝ := M_k + M_ayy + M_wp + M_ayp + M_cty
  have hKv_ge1 : 1 ≤ K_var := by dsimp [K_var]; linarith
  have hKv_pos : 0 < 8 * K_var := by positivity
  let b₀ : ℝ := min b_init (-Real.log (8 * K_var))
  have hb₀_init : b₀ ≤ b_init := min_le_left _ _
  have hb₀_le_m1 : b₀ ≤ -1 := le_trans hb₀_init hb_init_le
  have hb₀_exp1 : Real.exp (b₀ + 1) ≤ r_reg / 27 := by
    calc Real.exp (b₀ + 1) ≤ Real.exp (b_init + 1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ r_pos / 2 := hb_init_exp
      _ ≤ r₁ := by linarith
      _ = r_reg / 27 := by dsimp [r₁, r₉, r₃]; ring
  have hb₀_small : Real.exp b₀ ≤ 1 / (8 * K_var) := by
    have hle : b₀ ≤ -Real.log (8 * K_var) := min_le_right _ _
    calc Real.exp b₀ ≤ Real.exp (-Real.log (8 * K_var)) := Real.exp_le_exp.mpr hle
      _ = (Real.exp (Real.log (8 * K_var)))⁻¹ := Real.exp_neg _
      _ = 1 / (8 * K_var) := by rw [Real.exp_log hKv_pos, one_div]
  have hC₀_ex : ∃ C₀ : VarCoeffSphereWaveCoeffs b₀,
      C₀.σ_side = σ_side ∧ C₀.Ω_rot = Ω_rot ∧
      C₀.k_var = f_k ∧ C₀.ayy = f_ayy ∧ C₀.wp = f_wp ∧ C₀.ayp = f_ayp ∧ C₀.cty = f_cty :=
    ⟨
    { σ_side := σ_side
      Ω_rot := Ω_rot
      K₀ := K₀
      K_var := K_var
      k_var := f_k
      k_t := ft_k
      k_y := fy_k
      ayy := f_ayy
      ayy_t := ft_ayy
      ayy_y := fy_ayy
      ayp := f_ayp
      ayp_t := ft_ayp
      ayp_y := fy_ayp
      wp := f_wp
      wp_t := ft_wp
      wp_y := fy_wp
      cty := f_cty
      cty_t := ft_cty
      cty_y := fy_cty
      hσ := hσ
      hΩ := hΩ
      hK₀ := hMk_ge1
      hKv := hKv_ge1
      cont_k := hLift_k.2.1
      cont_kt := hLift_k.2.2.1
      cont_ky := hLift_k.2.2.2.1
      cont_ayy := hLift_ayy.2.1
      cont_ayyt := hLift_ayy.2.2.1
      cont_ayyy := hLift_ayy.2.2.2.1
      cont_ayp := hLift_ayp.2.1
      cont_aypt := hLift_ayp.2.2.1
      cont_aypy := hLift_ayp.2.2.2.1
      cont_wp := hLift_wp.2.1
      cont_wpt := hLift_wp.2.2.1
      cont_wpy := hLift_wp.2.2.2.1
      cont_cty := hLift_cty.2.1
      cont_ctyt := hLift_cty.2.2.1
      cont_ctyy := hLift_cty.2.2.2.1
      deriv_k_t := hLift_k.2.2.2.2.1
      deriv_k_y := hLift_k.2.2.2.2.2.1
      deriv_ayy_t := hLift_ayy.2.2.2.2.1
      deriv_ayy_y := hLift_ayy.2.2.2.2.2.1
      deriv_ayp_t := hLift_ayp.2.2.2.2.1
      deriv_ayp_y := hLift_ayp.2.2.2.2.2.1
      deriv_wp_t := hLift_wp.2.2.2.2.1
      deriv_wp_y := hLift_wp.2.2.2.2.2.1
      deriv_cty_t := hLift_cty.2.2.2.2.1
      deriv_cty_y := hLift_cty.2.2.2.2.2.1
      bds_k := fun t ht y hy => by
        have hti := le_trans ht hb₀_init
        have hb := hMk_bds t hti y hy
        have het_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hkt : |ft_k t y| ≤ K_var := by
          calc |ft_k t y| ≤ M_k * Real.exp t := hb.2.2.1
            _ ≤ M_k * 1 := mul_le_mul_of_nonneg_left het_le1 (by linarith)
            _ ≤ K_var := by dsimp [K_var]; linarith
        exact ⟨hb.2.1, hkt, le_trans hb.2.2.2 (by dsimp [K_var]; linarith)⟩
      bds_ayy := fun t ht y hy => by
        have hti := le_trans ht hb₀_init
        have hb := hMayy_bds t hti y hy
        have h0 := hb.1; rw [hayy0_icc y hy] at h0
        have hsmall : M_ayy * Real.exp t ≤ 1 / 8 := by
          calc M_ayy * Real.exp t ≤ K_var * Real.exp b₀ :=
                mul_le_mul (by dsimp [K_var]; linarith) (Real.exp_le_exp.mpr ht)
                  (Real.exp_pos t).le (by linarith)
            _ ≤ K_var * (1 / (8 * K_var)) :=
                mul_le_mul_of_nonneg_left hb₀_small (by linarith)
            _ = 1 / 8 := by field_simp [hKv_pos.ne']
        have ha := abs_le.mp (le_trans h0 hsmall)
        refine ⟨by linarith, by linarith, ?_, le_trans hb.2.2.2 (by dsimp [K_var]; linarith)⟩
        exact le_trans hb.2.2.1 (mul_le_mul_of_nonneg_right (by dsimp [K_var]; linarith)
          (Real.exp_pos t).le)
      bds_wp := fun t ht y hy => by
        have hti := le_trans ht hb₀_init
        have hb := hMwp_bds t hti y hy
        have h0 := hb.1; rw [hwp0_icc y hy] at h0
        have hsmall : M_wp * Real.exp t ≤ 1 / 8 := by
          calc M_wp * Real.exp t ≤ K_var * Real.exp b₀ :=
                mul_le_mul (by dsimp [K_var]; linarith) (Real.exp_le_exp.mpr ht)
                  (Real.exp_pos t).le (by linarith)
            _ ≤ K_var * (1 / (8 * K_var)) :=
                mul_le_mul_of_nonneg_left hb₀_small (by linarith)
            _ = 1 / 8 := by field_simp [hKv_pos.ne']
        have ha := abs_le.mp (le_trans h0 hsmall)
        have hwp0_bds : 1 / 4 ≤ (1 + y ^ 2) ^ 2 / 4 ∧ (1 + y ^ 2) ^ 2 / 4 ≤ 1 := by
          clear *- hy
          have hy2_lo : (0 : ℝ) ≤ y ^ 2 := sq_nonneg y
          have hy2_hi : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
          constructor <;> nlinarith
        refine ⟨by linarith, by linarith, ?_, le_trans hb.2.2.2 (by dsimp [K_var]; linarith)⟩
        exact le_trans hb.2.2.1 (mul_le_mul_of_nonneg_right (by dsimp [K_var]; linarith)
          (Real.exp_pos t).le)
      bds_ayp := fun t ht y hy => by
        have hti := le_trans ht hb₀_init
        have hb := hMayp_bds t hti y hy
        have hz := hayp_zero_bds t hti y hy
        have hle : M_ayp ≤ K_var := by dsimp [K_var]; linarith
        exact ⟨le_trans hz.1 (mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le),
          le_trans hb.2.2.1 (mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le),
          le_trans hz.2 (mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le)⟩
      bds_cty := fun t ht y hy => by
        have hti := le_trans ht hb₀_init
        have hb := hMcty_bds t hti y hy
        have hz := hcty_zero_bds t hti y hy
        have hle : M_cty ≤ K_var := by dsimp [K_var]; linarith
        exact ⟨le_trans hz.1 (mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le),
          le_trans hb.2.2.1 (mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le),
          le_trans hz.2 (mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le)⟩ },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hC₀_ex with ⟨C₀, hC_σ, hC_Ω, hC_k, hC_ayy, hC_wp, hC_ayp, hC_cty⟩
  have hVal_k : ∀ t ≤ b_init, ∀ y ∈ Icc (-1 : ℝ) 1,
      C₀.k_var t y = kProf Ω_rot a₀ G_avg (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
    rw [hC_k]; exact hLift_k.1
  have hVal_ayy : ∀ t ≤ b_init, ∀ y ∈ Icc (-1 : ℝ) 1,
      C₀.ayy t y = ayyProf a₀ G_avg (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
    rw [hC_ayy]; exact hLift_ayy.1
  have hVal_wp : ∀ t ≤ b_init, ∀ y ∈ Icc (-1 : ℝ) 1,
      C₀.wp t y = wpProf a₀ G_avg (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
    rw [hC_wp]; exact hLift_wp.1
  have hVal_ayp : ∀ t ≤ b_init, ∀ y ∈ Icc (-1 : ℝ) 1,
      C₀.ayp t y = aypProf a₀ G_avg (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
    rw [hC_ayp]; exact hLift_ayp.1
  have hVal_cty : ∀ t ≤ b_init, ∀ y ∈ Icc (-1 : ℝ) 1,
      C₀.cty t y = ctyProf a₀ G_avg (σ_side * Real.exp t, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) := by
    rw [hC_cty]; exact hLift_cty.1
  refine ⟨b₀, C₀, q_diff, hb₀_le_m1, hb₀_exp1, hC_σ, hC_Ω,
    fun t y => by
      have h1 := hqdiff_spec.1 t y
      rw [hC_wp, hC_ayy]
      dsimp [q_diff, g_diff] at h1 ⊢
      clear *- h1; linarith,
    hqdiff_spec.2, ?_⟩
  intro t ht y hy
  have hti : t ≤ b_init := le_trans ht hb₀_init
  have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  let r := σ_side * Real.exp t
  let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  have hr_ne : r ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos t).ne'
  have hr_pos_mem : r ∈ Ioo (-r_pos) r_pos := by
    have habs : |r| ≤ r_pos / 2 := by
      dsimp [r]
      rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t)]
      calc Real.exp t ≤ Real.exp (b_init + 1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ r_pos / 2 := hb_init_exp
    have ha := abs_le.mp habs
    exact ⟨by linarith [ha.1, hr_pos], by linarith [ha.2, hr_pos]⟩
  have hr_r1 : r ∈ Ioo (-r₁) r₁ := hI_pos1 hr_pos_mem
  have hr_r3 : r ∈ Ioo (-r₃) r₃ := hI_93 (hI_19 hr_r1)
  have hr_r27 : r ∈ Ioo (-(r_reg / 27)) (r_reg / 27) := by
    have h1 : r₁ = r_reg / 27 := by dsimp [r₁, r₉, r₃]; ring
    rwa [← h1]
  have hq₀_pos : q₀ ∈ O_pos := hArc_pos (mkVec3_sqrt_mem_meridianArc2 hy_cc)
  have hα_bds := halpha_tube r hr_pos_mem q₀ hq₀_pos
  have hM := hMerid hy
  exact gbar_principal_symbol_identities hOpenU hOpen_S2 hOpen_O hO_sub hS2_O hrot_O
    hσ ha₀ hr₀ hr_reg hr_lt hC_σ hC_Ω hg_sm hSymmU hdetU hrf_sm hΓ_ΦZ hL₀_null hK_null hK_norm
    hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_eq hKL₀ hL₀_orth hΓ_nhek hdet_M hMinv_sm hy hr_r27
    (by linarith [hα_bds.1]) (by linarith [hα_bds.2])
    hM.2.1 (hM.2.2.1 r hr_r3 hr_ne) hM.2.2.2.2.2.2.1
    (hEq_MA.2.2.1 r hr_r1 y hy) (hEq_RM.2.2.1 r hr_r1 y hy) (hEq_RA.2.2.1 r hr_r1 y hy)
    (hVal_k t hti y hy_cc) (hVal_ayy t hti y hy_cc) (hVal_wp t hti y hy_cc)
    (hVal_ayp t hti y hy_cc) (hVal_cty t hti y hy_cc)

end TruthMines.RotatingDegenerateHawkingRigidity
