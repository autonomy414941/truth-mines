module

public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarClosure

/-!
# Step 4E (Part 4C-3): Boosted Phase-Frame Radial Transport Hierarchy `L²` Bounds

Proves the `S¹ × S¹`-integrated `L²` radial derivative bound (`h_trans_int_le`) for all `480`
components `(B_E, (∇B)_E, r Ḃ_E, r (∇Ḃ)_E, P_E, (∇P)_E)` of `collarTransportProfile4` against
`uncutoffVarSystemJetDensity4D`, combining:
1. `ionescu_klainerman_transport_equations` and `ionescu_klainerman_first_deriv_transport_equations`,
2. exact `Fin 4` boosted phase-frame contraction algebra (`E * Ei = 1`),
3. `fderiv_et_eq_pderiv4_one_of_exp_curve`, `boostDilation_z0_zero_frame_eq`,
   `pderiv4_one_adapterPullback11/12/13_le`, and `pderiv4_one_w1_mul_eq`, and
4. `phaseFrame_weyl_circleAvg_eq_and_l2_bound` and `phaseFrame_covDeriv_weyl_l2_bound`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Section 1: Pure `Fin 4` Frame Contraction Algebra & Linearity (`0 sorry`) -/

lemma frame_insert_one_tr {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hEmul : E * Ei = 1) (f g : Fin 4 → ℝ) :
    (∑ μ : Fin 4, f μ * g μ) =
      ∑ M : Fin 4, (∑ μ : Fin 4, f μ * E μ M) * (∑ ν : Fin 4, Ei M ν * g ν) := by
  have h1 : ∀ μ ν : Fin 4, ∑ M : Fin 4, E μ M * Ei M ν = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν :=
    fun μ ν => by rw [← Matrix.mul_apply, hEmul]
  trans (∑ μ : Fin 4, ∑ ν : Fin 4, (∑ M : Fin 4, E μ M * Ei M ν) * (f μ * g ν))
  · refine Finset.sum_congr rfl fun μ _ => ?_
    simp_rw [h1, Matrix.one_apply]
    simp
  · simp only [Fin.sum_univ_four]
    ring

lemma vec_contract_frame_tr {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hEmul : E * Ei = 1) (V f : Fin 4 → ℝ) :
    (∑ μ : Fin 4, V μ * f μ) =
      ∑ M : Fin 4, (∑ τ : Fin 4, Ei M τ * V τ) * (∑ μ : Fin 4, E μ M * f μ) := by
  have h1 : ∀ μ τ : Fin 4, ∑ M : Fin 4, E μ M * Ei M τ = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ τ :=
    fun μ τ => by rw [← Matrix.mul_apply, hEmul]
  trans (∑ τ : Fin 4, ∑ μ : Fin 4, (∑ M : Fin 4, E μ M * Ei M τ) * (V τ * f μ))
  · refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [h1, Matrix.one_apply]
    simp
  · simp only [Fin.sum_univ_four]
    ring

lemma abs_padVec3_4_le_one_of_mem_unitSphere2 {q : Vec3} (hq : q ∈ unitSphere2) (M : Fin 4) :
    |padVec3_4 q M| ≤ 1 := by
  have hsq := unitSphere2_sq_sum hq
  fin_cases M <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three, abs_zero, zero_le_one]
  · rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
  · rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 2)]
  · rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

lemma tensorFrame11_add_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (M₁ M₂ : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) :
    tensorFrame11 E Ei (fun σ ν => M₁ σ ν + M₂ σ ν) A B =
      tensorFrame11 E Ei M₁ A B + tensorFrame11 E Ei M₂ A B := by
  unfold tensorFrame11
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

lemma tensorFrame11_sub_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (M₁ M₂ : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) :
    tensorFrame11 E Ei (fun σ ν => M₁ σ ν - M₂ σ ν) A B =
      tensorFrame11 E Ei M₁ A B - tensorFrame11 E Ei M₂ A B := by
  unfold tensorFrame11
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma tensorFrame11_smul_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (c : ℝ) (M : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) :
    tensorFrame11 E Ei (fun σ ν => c * M σ ν) A B = c * tensorFrame11 E Ei M A B := by
  unfold tensorFrame11
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

lemma tensorFrame12_add_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (S₁ S₂ : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) :
    tensorFrame12 E Ei (fun σ ρ ν => S₁ σ ρ ν + S₂ σ ρ ν) A B C =
      tensorFrame12 E Ei S₁ A B C + tensorFrame12 E Ei S₂ A B C := by
  unfold tensorFrame12
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

lemma tensorFrame12_sub_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (S₁ S₂ : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) :
    tensorFrame12 E Ei (fun σ ρ ν => S₁ σ ρ ν - S₂ σ ρ ν) A B C =
      tensorFrame12 E Ei S₁ A B C - tensorFrame12 E Ei S₂ A B C := by
  unfold tensorFrame12
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma tensorFrame12_smul_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (c : ℝ) (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) :
    tensorFrame12 E Ei (fun σ ρ ν => c * S σ ρ ν) A B C = c * tensorFrame12 E Ei S A B C := by
  unfold tensorFrame12
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

lemma tensorFrame13_add_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (R₁ R₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) :
    tensorFrame13 E Ei (fun σ ρ μ ν => R₁ σ ρ μ ν + R₂ σ ρ μ ν) A B C D =
      tensorFrame13 E Ei R₁ A B C D + tensorFrame13 E Ei R₂ A B C D := by
  unfold tensorFrame13
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

lemma tensorFrame13_sub_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (R₁ R₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) :
    tensorFrame13 E Ei (fun σ ρ μ ν => R₁ σ ρ μ ν - R₂ σ ρ μ ν) A B C D =
      tensorFrame13 E Ei R₁ A B C D - tensorFrame13 E Ei R₂ A B C D := by
  unfold tensorFrame13
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma tensorFrame13_smul_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (c : ℝ) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) :
    tensorFrame13 E Ei (fun σ ρ μ ν => c * R σ ρ μ ν) A B C D =
      c * tensorFrame13 E Ei R A B C D := by
  unfold tensorFrame13
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

/-! ### Section 2: Reusable `Fin 4` Frame Contraction Identities & Bounds (`0 sorry`) -/

/-- Bounds `|tensorFrame13 E Ei (endomorphAct13_4 M R x) A B C D| ≤ 4 * K_R * ∑ P, Q, |M_E P Q|`. -/
lemma abs_tensorFrame13_endomorphAct_le_tr
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {K_R : ℝ} (hKR : 0 ≤ K_R)
    (M : Fin 4 → Fin 4 → ℝ) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hR : ∀ P Q R' T' : Fin 4, |tensorFrame13 E Ei R P Q R' T'| ≤ K_R)
    (A B C D : Fin 4) :
    |tensorFrame13 E Ei (endomorphAct13_4 (fun _ => M) (fun _ => R) 0) A B C D| ≤
      4 * K_R * (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei M P Q|) := by
  have hdetE : E.det ≠ 0 := by
    intro h0
    have hm := congr_arg Matrix.det hEmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hm
    exact zero_ne_one hm
  have hEinv : E⁻¹ = Ei := Matrix.inv_eq_right_inv hEmul
  have hpb := endomorphAct13_4_pullback hdetE
    (M_pb := fun _ a b => tensorFrame11 E Ei M a b) (M := fun _ => M)
    (T_pb := fun _ a b c d => tensorFrame13 E Ei R a b c d) (T := fun _ => R)
    (z := 0) (x := 0)
    (fun a b => by unfold tensorFrame11; rw [hEinv])
    (fun a b c d => by unfold tensorFrame13; rw [hEinv])
    A B C D
  have htf : tensorFrame13 E Ei (endomorphAct13_4 (fun _ => M) (fun _ => R) 0) A B C D =
      endomorphAct13_4 (fun _ a b => tensorFrame11 E Ei M a b)
        (fun _ a b c d => tensorFrame13 E Ei R a b c d) 0 A B C D := by
    rw [hpb]; unfold tensorFrame13; rw [hEinv]
  rw [htf]
  unfold endomorphAct13_4
  rcases (⟨_, rfl⟩ : ∃ SM, SM = ∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei M P Q|) with
    ⟨SM, hSM⟩
  rw [← hSM]
  have hterm : ∀ (fM : Fin 4 → ℝ) (fR : Fin 4 → ℝ),
      (∑ L : Fin 4, |fM L|) ≤ SM → (∀ L : Fin 4, |fR L| ≤ K_R) →
      |∑ L : Fin 4, fM L * fR L| ≤ K_R * SM := by
    intro fM fR hfM hfR
    calc |∑ L : Fin 4, fM L * fR L|
        ≤ ∑ L : Fin 4, |fM L| * K_R := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfR L) (abs_nonneg _)
      _ = K_R * ∑ L : Fin 4, |fM L| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ K_R * SM := mul_le_mul_of_nonneg_left hfM hKR
  have hrow : ∀ P : Fin 4, (∑ L : Fin 4, |tensorFrame11 E Ei M P L|) ≤ SM := fun P => by
    rw [hSM]
    exact Finset.single_le_sum (f := fun P' => ∑ Q', |tensorFrame11 E Ei M P' Q'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P)
  have hcol : ∀ Q : Fin 4, (∑ L : Fin 4, |tensorFrame11 E Ei M L Q|) ≤ SM := fun Q => by
    rw [hSM, Finset.sum_comm]
    exact Finset.single_le_sum (f := fun Q' => ∑ P', |tensorFrame11 E Ei M P' Q'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ Q)
  have s1 := hterm (fun L => tensorFrame11 E Ei M A L) (fun L => tensorFrame13 E Ei R L B C D)
    (hrow A) (fun L => hR L B C D)
  have s2 := hterm (fun L => tensorFrame11 E Ei M L B) (fun L => tensorFrame13 E Ei R A L C D)
    (hcol B) (fun L => hR A L C D)
  have s3 := hterm (fun L => tensorFrame11 E Ei M L C) (fun L => tensorFrame13 E Ei R A B L D)
    (hcol C) (fun L => hR A B L D)
  have s4 := hterm (fun L => tensorFrame11 E Ei M L D) (fun L => tensorFrame13 E Ei R A B C L)
    (hcol D) (fun L => hR A B C L)
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
  linarith

/-- Generic vector-covariant contraction bound: if `|∑ τ, Ei M τ * W τ| ≤ K_W` and
`F : Fin 4 → ℝ`, then `|∑ μ, W μ * F μ| ≤ K_W * ∑ M, |∑ μ, E μ M * F μ|`. -/
lemma abs_vec_contract_le_tr
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {K_W : ℝ} {W : Fin 4 → ℝ}
    (hW : ∀ M : Fin 4, |∑ τ : Fin 4, Ei M τ * W τ| ≤ K_W)
    (F : Fin 4 → ℝ) :
    |∑ μ : Fin 4, W μ * F μ| ≤ K_W * ∑ M : Fin 4, |∑ μ : Fin 4, E μ M * F μ| := by
  rw [vec_contract_frame_tr hEmul W F]
  calc |∑ M : Fin 4, (∑ τ : Fin 4, Ei M τ * W τ) * (∑ μ : Fin 4, E μ M * F μ)|
      ≤ ∑ M : Fin 4, K_W * |∑ μ : Fin 4, E μ M * F μ| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M _ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hW M) (abs_nonneg _)
    _ = K_W * ∑ M : Fin 4, |∑ μ : Fin 4, E μ M * F μ| := by rw [← Finset.mul_sum]

lemma d1_vec_coframe_le_tr
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} {C_geom : ℝ} {D1 : Fin 4 → Fin 4 → ℝ}
    (hD1 : ∀ A M : Fin 4, |∑ α : Fin 4, ∑ σ : Fin 4, E α A * Ei M σ * D1 α σ| ≤ C_geom)
    (A M : Fin 4) :
    |∑ τ : Fin 4, Ei M τ * (∑ α : Fin 4, E α A * D1 α τ)| ≤ C_geom := by
  have heq : (∑ τ : Fin 4, Ei M τ * (∑ α : Fin 4, E α A * D1 α τ)) =
      ∑ α : Fin 4, ∑ σ : Fin 4, E α A * Ei M σ * D1 α σ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [heq]; exact hD1 A M

lemma d2_vec_coframe_le_tr
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} {C_geom : ℝ} {D2 : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hD2 : ∀ C_i A M : Fin 4,
      |∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, E β C_i * E α A * Ei M σ * D2 β α σ| ≤ C_geom)
    (C_i A M : Fin 4) :
    |∑ τ : Fin 4, Ei M τ * (∑ β : Fin 4, ∑ α : Fin 4, E β C_i * E α A * D2 β α τ)| ≤ C_geom := by
  have heq : (∑ τ : Fin 4, Ei M τ * (∑ β : Fin 4, ∑ α : Fin 4, E β C_i * E α A * D2 β α τ)) =
      ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, E β C_i * E α A * Ei M σ * D2 β α σ := by
    simp only [Fin.sum_univ_four]; ring
  rw [heq]; exact hD2 C_i A M

/-- Bounds `|tensorFrame11 E Ei (fun σ ν => ∑ μ, D1 ν μ * M σ μ) P Q| ≤ C_geom * ∑ P', Q', |M_E|`. -/
lemma tr_bound_D1_slot2_11
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {C_geom : ℝ} (hCg : 0 ≤ C_geom) {D1 M : Fin 4 → Fin 4 → ℝ}
    (hD1 : ∀ A M' : Fin 4, |∑ α : Fin 4, ∑ σ : Fin 4, E α A * Ei M' σ * D1 α σ| ≤ C_geom)
    (P Q : Fin 4) :
    |tensorFrame11 E Ei (fun σ ν => ∑ μ : Fin 4, D1 ν μ * M σ μ) P Q| ≤
      C_geom * ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M P' Q'| := by
  have hrew : tensorFrame11 E Ei (fun σ ν => ∑ μ : Fin 4, D1 ν μ * M σ μ) P Q =
      ∑ μ : Fin 4, (∑ ν : Fin 4, E ν Q * D1 ν μ) * (∑ σ : Fin 4, Ei P σ * M σ μ) := by
    unfold tensorFrame11; simp only [Fin.sum_univ_four]; ring
  rw [hrew]
  refine (abs_vec_contract_le_tr hEmul (d1_vec_coframe_le_tr hD1 Q) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hCg
  have hM : ∀ M' : Fin 4, (∑ μ : Fin 4, E μ M' * ∑ σ : Fin 4, Ei P σ * M σ μ) =
      tensorFrame11 E Ei M P M' := fun M' => by
    unfold tensorFrame11; simp only [Fin.sum_univ_four]; ring
  simp_rw [hM]
  exact Finset.single_le_sum (f := fun P' => ∑ Q', |tensorFrame11 E Ei M P' Q'|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P)

/-- Bounds `|tensorFrame12 E Ei (fun σ c b => ∑ μ, D1 c μ * S σ μ b) P Q R'|` and
`|tensorFrame12 E Ei (fun σ c ν => ∑ μ, D1 ν μ * S σ c μ) P Q R'|`. -/
lemma tr_bound_D1_slots_12
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {C_geom : ℝ} (hCg : 0 ≤ C_geom) {D1 : Fin 4 → Fin 4 → ℝ}
    {S : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hD1 : ∀ A M' : Fin 4, |∑ α : Fin 4, ∑ σ : Fin 4, E α A * Ei M' σ * D1 α σ| ≤ C_geom)
    (P Q R' : Fin 4) :
    |tensorFrame12 E Ei (fun σ c b => ∑ μ : Fin 4, D1 c μ * S σ μ b) P Q R'| ≤
      C_geom * (∑ P' : Fin 4, ∑ Q' : Fin 4, ∑ R'' : Fin 4, |tensorFrame12 E Ei S P' Q' R''|) ∧
    |tensorFrame12 E Ei (fun σ c ν => ∑ μ : Fin 4, D1 ν μ * S σ c μ) P Q R'| ≤
      C_geom * (∑ P' : Fin 4, ∑ Q' : Fin 4, ∑ R'' : Fin 4, |tensorFrame12 E Ei S P' Q' R''|) := by
  rcases (⟨_, rfl⟩ : ∃ SS, SS =
    ∑ P' : Fin 4, ∑ Q' : Fin 4, ∑ R'' : Fin 4, |tensorFrame12 E Ei S P' Q' R''|) with ⟨SS, hSS⟩
  rw [← hSS]
  constructor
  · have hrew : tensorFrame12 E Ei (fun σ c b => ∑ μ : Fin 4, D1 c μ * S σ μ b) P Q R' =
        ∑ μ : Fin 4, (∑ c : Fin 4, E c Q * D1 c μ) *
          (∑ σ : Fin 4, ∑ b : Fin 4, Ei P σ * S σ μ b * E b R') := by
      unfold tensorFrame12; simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    refine (abs_vec_contract_le_tr hEmul (d1_vec_coframe_le_tr hD1 Q) _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCg
    have hM : ∀ M' : Fin 4,
        (∑ μ : Fin 4, E μ M' * ∑ σ : Fin 4, ∑ b : Fin 4, Ei P σ * S σ μ b * E b R') =
        tensorFrame12 E Ei S P M' R' := fun M' => by
      unfold tensorFrame12; simp only [Fin.sum_univ_four]; ring
    simp_rw [hM]; rw [hSS]
    have h1 : (∑ M' : Fin 4, |tensorFrame12 E Ei S P M' R'|) ≤
        ∑ M' : Fin 4, ∑ R'' : Fin 4, |tensorFrame12 E Ei S P M' R''| :=
      Finset.sum_le_sum fun M' _ =>
        Finset.single_le_sum (f := fun R'' => |tensorFrame12 E Ei S P M' R''|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ R')
    exact h1.trans (Finset.single_le_sum
      (f := fun P' => ∑ Q', ∑ R'', |tensorFrame12 E Ei S P' Q' R''|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ P))
  · have hrew : tensorFrame12 E Ei (fun σ c ν => ∑ μ : Fin 4, D1 ν μ * S σ c μ) P Q R' =
        ∑ μ : Fin 4, (∑ ν : Fin 4, E ν R' * D1 ν μ) *
          (∑ σ : Fin 4, ∑ c : Fin 4, Ei P σ * S σ c μ * E c Q) := by
      unfold tensorFrame12; simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    refine (abs_vec_contract_le_tr hEmul (d1_vec_coframe_le_tr hD1 R') _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCg
    have hM : ∀ M' : Fin 4,
        (∑ μ : Fin 4, E μ M' * ∑ σ : Fin 4, ∑ c : Fin 4, Ei P σ * S σ c μ * E c Q) =
        tensorFrame12 E Ei S P Q M' := fun M' => by
      unfold tensorFrame12; simp only [Fin.sum_univ_four]; ring
    simp_rw [hM]; rw [hSS]
    have h1 : (∑ M' : Fin 4, |tensorFrame12 E Ei S P Q M'|) ≤
        ∑ Q' : Fin 4, ∑ R'' : Fin 4, |tensorFrame12 E Ei S P Q' R''| :=
      Finset.single_le_sum (f := fun Q' => ∑ R'', |tensorFrame12 E Ei S P Q' R''|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ Q)
    exact h1.trans (Finset.single_le_sum
      (f := fun P' => ∑ Q', ∑ R'', |tensorFrame12 E Ei S P' Q' R''|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ P))

/-- Bounds `D2` contractions into `(1, 2)` (Block 4) and `(1, 3)` (Block 6). -/
lemma tr_bound_D2_slots
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {C_geom : ℝ} (hCg : 0 ≤ C_geom) {D2 : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hD2 : ∀ C_i A M' : Fin 4,
      |∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, E β C_i * E α A * Ei M' σ * D2 β α σ| ≤ C_geom) :
    (∀ (M : Fin 4 → Fin 4 → ℝ) (P Q R' : Fin 4),
      |tensorFrame12 E Ei (fun σ c ν => ∑ μ : Fin 4, D2 c ν μ * M σ μ) P Q R'| ≤
        C_geom * ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M P' Q'|) ∧
    (∀ (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q R' T' : Fin 4),
      |tensorFrame13 E Ei (fun σ c b α => ∑ μ : Fin 4, D2 c α μ * S σ b μ) P Q R' T'| ≤
        C_geom * ∑ P' : Fin 4, ∑ Q' : Fin 4, ∑ R'' : Fin 4, |tensorFrame12 E Ei S P' Q' R''|) := by
  constructor
  · intro M P Q R'
    have hrew : tensorFrame12 E Ei (fun σ c ν => ∑ μ : Fin 4, D2 c ν μ * M σ μ) P Q R' =
        ∑ μ : Fin 4, (∑ c : Fin 4, ∑ ν : Fin 4, E c Q * E ν R' * D2 c ν μ) *
          (∑ σ : Fin 4, Ei P σ * M σ μ) := by
      unfold tensorFrame12; simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    refine (abs_vec_contract_le_tr hEmul (d2_vec_coframe_le_tr hD2 Q R') _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCg
    have hM : ∀ M' : Fin 4, (∑ μ : Fin 4, E μ M' * ∑ σ : Fin 4, Ei P σ * M σ μ) =
        tensorFrame11 E Ei M P M' := fun M' => by
      unfold tensorFrame11; simp only [Fin.sum_univ_four]; ring
    simp_rw [hM]
    exact Finset.single_le_sum (f := fun P' => ∑ Q', |tensorFrame11 E Ei M P' Q'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P)
  · intro S P Q R' T'
    have hrew : tensorFrame13 E Ei (fun σ c b α => ∑ μ : Fin 4, D2 c α μ * S σ b μ) P Q R' T' =
        ∑ μ : Fin 4, (∑ c : Fin 4, ∑ α : Fin 4, E c Q * E α T' * D2 c α μ) *
          (∑ σ : Fin 4, ∑ b : Fin 4, Ei P σ * S σ b μ * E b R') := by
      unfold tensorFrame13
      trans (∑ σ : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4,
          (E c Q * E α T' * D2 c α μ) * (Ei P σ * S σ b μ * E b R'))
      · refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun α _ => by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun μ _ => by ring
      · simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    refine (abs_vec_contract_le_tr hEmul (d2_vec_coframe_le_tr hD2 Q T') _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCg
    have hM : ∀ M' : Fin 4,
        (∑ μ : Fin 4, E μ M' * ∑ σ : Fin 4, ∑ b : Fin 4, Ei P σ * S σ b μ * E b R') =
        tensorFrame12 E Ei S P R' M' := fun M' => by
      unfold tensorFrame12; simp only [Fin.sum_univ_four]; ring
    simp_rw [hM]
    have h1 : (∑ M' : Fin 4, |tensorFrame12 E Ei S P R' M'|) ≤
        ∑ Q' : Fin 4, ∑ R'' : Fin 4, |tensorFrame12 E Ei S P Q' R''| :=
      Finset.single_le_sum (f := fun Q' => ∑ R'', |tensorFrame12 E Ei S P Q' R''|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ R')
    exact h1.trans (Finset.single_le_sum
      (f := fun P' => ∑ Q', ∑ R'', |tensorFrame12 E Ei S P' Q' R''|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ P))

/-- Bounds `D1` contractions into `(1, 3)` (Block 6). -/
lemma tr_bound_D1_slots_13
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {C_geom : ℝ} (hCg : 0 ≤ C_geom) {D1 : Fin 4 → Fin 4 → ℝ}
    {K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hD1 : ∀ A M' : Fin 4, |∑ α : Fin 4, ∑ σ : Fin 4, E α A * Ei M' σ * D1 α σ| ≤ C_geom)
    (P Q R' T' : Fin 4) :
    |tensorFrame13 E Ei (fun σ c b α => ∑ μ : Fin 4, D1 α μ * K σ c b μ) P Q R' T'| ≤
      C_geom *
        (∑ P' : Fin 4, ∑ Q' : Fin 4, ∑ R'' : Fin 4, ∑ T'' : Fin 4,
          |tensorFrame13 E Ei K P' Q' R'' T''|) ∧
    |tensorFrame13 E Ei (fun σ c b α => ∑ μ : Fin 4, D1 c μ * K σ μ b α) P Q R' T'| ≤
      C_geom *
        (∑ P' : Fin 4, ∑ Q' : Fin 4, ∑ R'' : Fin 4, ∑ T'' : Fin 4,
          |tensorFrame13 E Ei K P' Q' R'' T''|) := by
  rcases (⟨_, rfl⟩ : ∃ SK, SK =
    ∑ P' : Fin 4, ∑ Q' : Fin 4, ∑ R'' : Fin 4, ∑ T'' : Fin 4,
      |tensorFrame13 E Ei K P' Q' R'' T''|) with ⟨SK, hSK⟩
  rw [← hSK]
  constructor
  · have hrew : tensorFrame13 E Ei (fun σ c b α => ∑ μ : Fin 4, D1 α μ * K σ c b μ) P Q R' T' =
        ∑ μ : Fin 4, (∑ α : Fin 4, E α T' * D1 α μ) *
          (∑ σ : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, Ei P σ * K σ c b μ * E c Q * E b R') := by
      symm
      unfold tensorFrame13
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun μ _ => by ring
    rw [hrew]
    refine (abs_vec_contract_le_tr hEmul (d1_vec_coframe_le_tr hD1 T') _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCg
    have hM : ∀ M' : Fin 4,
        (∑ μ : Fin 4, E μ M' *
          ∑ σ : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, Ei P σ * K σ c b μ * E c Q * E b R') =
        tensorFrame13 E Ei K P Q R' M' := fun M' => by
      unfold tensorFrame13
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_congr rfl fun μ _ => by ring
    simp_rw [hM]; rw [hSK]
    have h1 : (∑ M' : Fin 4, |tensorFrame13 E Ei K P Q R' M'|) ≤
        ∑ R'' : Fin 4, ∑ T'' : Fin 4, |tensorFrame13 E Ei K P Q R'' T''| :=
      Finset.single_le_sum (f := fun R'' => ∑ T'', |tensorFrame13 E Ei K P Q R'' T''|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ R')
    have h2 : (∑ R'' : Fin 4, ∑ T'' : Fin 4, |tensorFrame13 E Ei K P Q R'' T''|) ≤
        ∑ Q' : Fin 4, ∑ R'' : Fin 4, ∑ T'' : Fin 4, |tensorFrame13 E Ei K P Q' R'' T''| :=
      Finset.single_le_sum (f := fun Q' => ∑ R'', ∑ T'', |tensorFrame13 E Ei K P Q' R'' T''|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ Q)
    exact (h1.trans h2).trans (Finset.single_le_sum
      (f := fun P' => ∑ Q', ∑ R'', ∑ T'', |tensorFrame13 E Ei K P' Q' R'' T''|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P))
  · have hrew : tensorFrame13 E Ei (fun σ c b α => ∑ μ : Fin 4, D1 c μ * K σ μ b α) P Q R' T' =
        ∑ μ : Fin 4, (∑ c : Fin 4, E c Q * D1 c μ) *
          (∑ σ : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4, Ei P σ * K σ μ b α * E b R' * E α T') := by
      symm
      unfold tensorFrame13
      rw [Finset.sum_congr rfl fun μ _ => Finset.sum_mul _ _ _]
      simp only [Finset.mul_sum, Finset.sum_mul]
      trans (∑ c : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4,
          Ei P σ * (D1 c μ * K σ μ b α) * E c Q * E b R' * E α T')
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun μ _ => by ring
      · rw [Finset.sum_comm]
    rw [hrew]
    refine (abs_vec_contract_le_tr hEmul (d1_vec_coframe_le_tr hD1 Q) _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCg
    have hM : ∀ M' : Fin 4,
        (∑ μ : Fin 4, E μ M' *
          ∑ σ : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4, Ei P σ * K σ μ b α * E b R' * E α T') =
        tensorFrame13 E Ei K P M' R' T' := fun M' => by
      unfold tensorFrame13
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hM]; rw [hSK]
    have h1 : (∑ M' : Fin 4, |tensorFrame13 E Ei K P M' R' T'|) ≤
        ∑ Q' : Fin 4, ∑ R'' : Fin 4, ∑ T'' : Fin 4, |tensorFrame13 E Ei K P Q' R'' T''| :=
      Finset.sum_le_sum fun M' _ =>
        le_trans
          (Finset.single_le_sum (f := fun T'' => |tensorFrame13 E Ei K P M' R' T''|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ T'))
          (Finset.single_le_sum (f := fun R'' => ∑ T'', |tensorFrame13 E Ei K P M' R'' T''|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ R'))
    exact h1.trans (Finset.single_le_sum
      (f := fun P' => ∑ Q', ∑ R'', ∑ T'', |tensorFrame13 E Ei K P' Q' R'' T''|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P))

lemma tensorFrame12_factor_slot1 (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q R' : Fin 4) :
    tensorFrame12 E Ei (fun σ c ν => F c σ ν) P Q R' =
      tensorFrame11 E Ei (fun σ ν => ∑ c : Fin 4, E c Q * F c σ ν) P R' := by
  unfold tensorFrame12 tensorFrame11
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma tensorFrame13_factor_slot1 (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q R' T' : Fin 4) :
    tensorFrame13 E Ei (fun σ c b α => F c σ b α) P Q R' T' =
      tensorFrame12 E Ei (fun σ b α => ∑ c : Fin 4, E c Q * F c σ b α) P R' T' := by
  unfold tensorFrame13 tensorFrame12
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma tensorFrame11_sum_slot (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (P' Q Q' : Fin 4) :
    tensorFrame11 E Ei (fun σ b => ∑ c : Fin 4, E c Q * S σ c b) P' Q' =
      tensorFrame12 E Ei S P' Q Q' := by
  unfold tensorFrame11 tensorFrame12
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma tensorFrame13_sum_slot (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (dR : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Q P' R'' M T'' : Fin 4) :
    tensorFrame13 E Ei (fun σ ρ μ ν => ∑ c : Fin 4, E c Q * dR c σ ρ μ ν) P' R'' M T'' =
      ∑ c : Fin 4, E c Q * tensorFrame13 E Ei (dR c) P' R'' M T'' := by
  symm
  unfold tensorFrame13
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun c _ => by ring

lemma tensorFrame11_sum_mul_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q : Fin 4) :
    tensorFrame11 E Ei (fun σ ν => ∑ μ : Fin 4, W μ * F μ σ ν) P Q =
      ∑ μ : Fin 4, W μ * tensorFrame11 E Ei (F μ) P Q := by
  symm
  unfold tensorFrame11
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by ring

lemma tensorFrame12_sum_mul_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q R' : Fin 4) :
    tensorFrame12 E Ei (fun σ c b => ∑ μ : Fin 4, W μ * F μ σ c b) P Q R' =
      ∑ μ : Fin 4, W μ * tensorFrame12 E Ei (F μ) P Q R' := by
  symm
  unfold tensorFrame12
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun μ _ => by ring

lemma tensorFrame13_sum_mul_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q R' T' : Fin 4) :
    tensorFrame13 E Ei (fun σ c b α => ∑ μ : Fin 4, W μ * F μ σ c b α) P Q R' T' =
      ∑ μ : Fin 4, W μ * tensorFrame13 E Ei (F μ) P Q R' T' := by
  symm
  unfold tensorFrame13
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => by ring

lemma tensorFrame12_sum_tr (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q R' : Fin 4) :
    tensorFrame12 E Ei (fun σ c b => ∑ lam : Fin 4, F lam σ c b) P Q R' =
      ∑ lam : Fin 4, tensorFrame12 E Ei (F lam) P Q R' := by
  simpa only [one_mul] using tensorFrame12_sum_mul_tr E Ei (fun _ => 1) F P Q R'

lemma tr_bound_ricci_slot2_11
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {C_geom : ℝ} (hCg : 0 ≤ C_geom)
    {V : Fin 4 → ℝ} (hV : ∀ M' : Fin 4, |∑ τ : Fin 4, Ei M' τ * V τ| ≤ 1)
    {R0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR0 : ∀ P' Q' R'' T'' : Fin 4, |tensorFrame13 E Ei R0 P' Q' R'' T''| ≤ C_geom)
    (M : Fin 4 → Fin 4 → ℝ) (P Q R' : Fin 4) :
    |tensorFrame12 E Ei
      (fun σ c b => ∑ μ : Fin 4, V μ * (∑ lam : Fin 4, R0 lam b μ c * M σ lam)) P Q R'| ≤
      4 * C_geom * ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M P' Q'| := by
  rcases (⟨_, rfl⟩ : ∃ SM, SM = ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M P' Q'|) with
    ⟨SM, hSM⟩
  rw [← hSM, tensorFrame12_sum_mul_tr]
  refine (abs_vec_contract_le_tr hEmul hV _).trans ?_
  rw [one_mul]
  refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_geom * SM) fun M₁ _ => ?_).trans
    (by simp; ring_nf; exact le_rfl)
  have h1 : (∑ μ : Fin 4, E μ M₁ *
      tensorFrame12 E Ei (fun σ c b => ∑ lam : Fin 4, R0 lam b μ c * M σ lam) P Q R') =
      ∑ lam : Fin 4,
        (∑ b : Fin 4, ∑ c : Fin 4, ∑ μ : Fin 4, R0 lam b μ c * E b R' * E μ M₁ * E c Q) *
        (∑ σ : Fin 4, Ei P σ * M σ lam) := by
    conv_lhs => simp only [tensorFrame12_sum_tr, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
    unfold tensorFrame12
    conv_rhs =>
      rw [Finset.sum_mul]
      arg 2; ext b; rw [Finset.sum_mul]
      arg 2; ext c; rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    trans (∑ μ : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ σ : Fin 4,
        (R0 lam b μ c * E b R' * E μ M₁ * E c Q) * (Ei P σ * M σ lam))
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun σ _ => by ring
    · rw [Finset.sum_comm]
      trans (∑ c : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
          (R0 lam b μ c * E b R' * E μ M₁ * E c Q) * (Ei P σ * M σ lam))
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      · rw [Finset.sum_comm]
  rw [h1, vec_contract_frame_tr hEmul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ A' : Fin 4,
        |(∑ τ : Fin 4, Ei A' τ *
            ∑ b : Fin 4, ∑ c : Fin 4, ∑ μ : Fin 4, R0 τ b μ c * E b R' * E μ M₁ * E c Q) *
         (∑ τ : Fin 4, E τ A' * ∑ σ : Fin 4, Ei P σ * M σ τ)|
      ≤ ∑ A' : Fin 4, C_geom * |tensorFrame11 E Ei M P A'| := by
        refine Finset.sum_le_sum fun A' _ => ?_
        rw [abs_mul]
        have hM_eq : (∑ τ : Fin 4, E τ A' * ∑ σ : Fin 4, Ei P σ * M σ τ) =
            tensorFrame11 E Ei M P A' := by
          unfold tensorFrame11; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
        have hR_eq : (∑ τ : Fin 4, Ei A' τ *
            ∑ b : Fin 4, ∑ c : Fin 4, ∑ μ : Fin 4, R0 τ b μ c * E b R' * E μ M₁ * E c Q) =
            tensorFrame13 E Ei R0 A' R' M₁ Q := by
          unfold tensorFrame13; simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun c _ => by ring
        rw [hM_eq, hR_eq]
        exact mul_le_mul_of_nonneg_right (hR0 A' R' M₁ Q) (abs_nonneg _)
    _ ≤ C_geom * SM := by
        rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hCg; rw [hSM]
        exact Finset.single_le_sum (f := fun P' => ∑ Q', |tensorFrame11 E Ei M P' Q'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P)

/-- Bounds the `(1, 1)` Ricci curvature commutator term in Blocks 2 and 4. -/
lemma tr_bound_ricci_comm_11
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {C_geom : ℝ} (hCg : 0 ≤ C_geom)
    {V : Fin 4 → ℝ} (hV : ∀ M' : Fin 4, |∑ τ : Fin 4, Ei M' τ * V τ| ≤ 1)
    {R0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR0 : ∀ P' Q' R'' T'' : Fin 4, |tensorFrame13 E Ei R0 P' Q' R'' T''| ≤ C_geom)
    (M : Fin 4 → Fin 4 → ℝ) (P Q R' : Fin 4) :
    |tensorFrame12 E Ei
      (fun σ c b => ∑ μ : Fin 4, V μ *
        ((∑ lam : Fin 4, R0 σ lam μ c * M lam b) -
         (∑ lam : Fin 4, R0 lam b μ c * M σ lam))) P Q R'| ≤
      8 * C_geom * ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M P' Q'| := by
  rcases (⟨_, rfl⟩ : ∃ SM, SM = ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M P' Q'|) with
    ⟨SM, hSM⟩
  rw [← hSM]
  have hsub : tensorFrame12 E Ei
      (fun σ c b => ∑ μ : Fin 4, V μ *
        ((∑ lam : Fin 4, R0 σ lam μ c * M lam b) -
         (∑ lam : Fin 4, R0 lam b μ c * M σ lam))) P Q R' =
      tensorFrame12 E Ei
        (fun σ c b => ∑ μ : Fin 4, V μ * (∑ lam : Fin 4, R0 σ lam μ c * M lam b)) P Q R' -
      tensorFrame12 E Ei
        (fun σ c b => ∑ μ : Fin 4, V μ * (∑ lam : Fin 4, R0 lam b μ c * M σ lam)) P Q R' := by
    rw [← tensorFrame12_sub_tr]
    unfold tensorFrame12
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsub]
  have ht1 : |tensorFrame12 E Ei
      (fun σ c b => ∑ μ : Fin 4, V μ * (∑ lam : Fin 4, R0 σ lam μ c * M lam b)) P Q R'| ≤
      4 * C_geom * SM := by
    rw [tensorFrame12_sum_mul_tr]
    refine (abs_vec_contract_le_tr hEmul hV _).trans ?_
    rw [one_mul]
    refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_geom * SM) fun M₁ _ => ?_).trans
      (by simp; ring_nf; exact le_rfl)
    have h1 : (∑ μ : Fin 4, E μ M₁ *
        tensorFrame12 E Ei (fun σ c b => ∑ lam : Fin 4, R0 σ lam μ c * M lam b) P Q R') =
        ∑ lam : Fin 4,
          (∑ b : Fin 4, M lam b * E b R') *
          (∑ σ : Fin 4, ∑ c : Fin 4, ∑ μ : Fin 4, Ei P σ * R0 σ lam μ c * E μ M₁ * E c Q) := by
      conv_lhs => simp only [tensorFrame12_sum_tr, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
      symm
      unfold tensorFrame12
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      trans (∑ σ : Fin 4, ∑ c : Fin 4, ∑ μ : Fin 4, ∑ b : Fin 4,
          E μ M₁ * (Ei P σ * (R0 σ lam μ c * M lam b) * E c Q * E b R'))
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun b _ => by ring
      · symm; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    rw [h1, vec_contract_frame_tr hEmul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ A' : Fin 4,
          |(∑ τ : Fin 4, Ei A' τ * ∑ b : Fin 4, M τ b * E b R') *
           (∑ τ : Fin 4, E τ A' *
              ∑ σ : Fin 4, ∑ c : Fin 4, ∑ μ : Fin 4, Ei P σ * R0 σ τ μ c * E μ M₁ * E c Q)|
        ≤ ∑ A' : Fin 4, |tensorFrame11 E Ei M A' R'| * C_geom := by
          refine Finset.sum_le_sum fun A' _ => ?_
          rw [abs_mul]
          have hR_eq : (∑ τ : Fin 4, E τ A' *
              ∑ σ : Fin 4, ∑ c : Fin 4, ∑ μ : Fin 4, Ei P σ * R0 σ τ μ c * E μ M₁ * E c Q) =
              tensorFrame13 E Ei R0 P A' M₁ Q := by
            unfold tensorFrame13; simp only [Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ =>
              Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ =>
              Finset.sum_congr rfl fun c _ => by ring
          have hM_eq : (∑ τ : Fin 4, Ei A' τ * ∑ b : Fin 4, M τ b * E b R') =
              tensorFrame11 E Ei M A' R' := by
            unfold tensorFrame11; simp only [Finset.mul_sum, mul_assoc]
          rw [hR_eq, hM_eq]
          exact mul_le_mul_of_nonneg_left (hR0 P A' M₁ Q) (abs_nonneg _)
      _ ≤ C_geom * SM := by
          simp_rw [mul_comm _ C_geom]
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hCg; rw [hSM]
          exact Finset.sum_le_sum fun A' _ =>
            Finset.single_le_sum (f := fun Q' => |tensorFrame11 E Ei M A' Q'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ R')
  have ht2 := tr_bound_ricci_slot2_11 hEmul hCg hV hR0 M P Q R'
  rw [← hSM] at ht2
  refine (abs_sub _ _).trans ?_
  linarith

/-- Bounds the `(1, 2)` Ricci curvature commutator term in Block 6. -/
lemma tr_bound_ricci_comm_12
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {C_geom : ℝ} (hCg : 0 ≤ C_geom)
    {V : Fin 4 → ℝ} (hV : ∀ M' : Fin 4, |∑ τ : Fin 4, Ei M' τ * V τ| ≤ 1)
    {R0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR0 : ∀ P' Q' R'' T'' : Fin 4, |tensorFrame13 E Ei R0 P' Q' R'' T''| ≤ C_geom)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q R' T' : Fin 4) :
    |tensorFrame13 E Ei
      (fun σ c b α => ∑ μ : Fin 4, V μ *
        ((∑ lam : Fin 4, R0 σ lam μ c * S lam b α) -
         (∑ lam : Fin 4, R0 lam b μ c * S σ lam α) -
         (∑ lam : Fin 4, R0 lam α μ c * S σ b lam))) P Q R' T'| ≤
      12 * C_geom *
        ∑ P' : Fin 4, ∑ Q' : Fin 4, ∑ R'' : Fin 4, |tensorFrame12 E Ei S P' Q' R''| := by
  rcases (⟨_, rfl⟩ : ∃ SS, SS =
    ∑ P' : Fin 4, ∑ Q' : Fin 4, ∑ R'' : Fin 4, |tensorFrame12 E Ei S P' Q' R''|) with ⟨SS, hSS⟩
  rw [← hSS]
  let M_T : Fin 4 → Fin 4 → ℝ := fun lam b => ∑ α : Fin 4, S lam b α * E α T'
  let M_R : Fin 4 → Fin 4 → ℝ := fun σ lam => ∑ b : Fin 4, S σ b lam * E b R'
  have hsub1 : tensorFrame13 E Ei
      (fun σ c b α => ∑ μ : Fin 4, V μ *
        ((∑ lam : Fin 4, R0 σ lam μ c * S lam b α) -
         (∑ lam : Fin 4, R0 lam b μ c * S σ lam α) -
         (∑ lam : Fin 4, R0 lam α μ c * S σ b lam))) P Q R' T' =
      tensorFrame13 E Ei
        (fun σ c b α => ∑ μ : Fin 4, V μ *
          ((∑ lam : Fin 4, R0 σ lam μ c * S lam b α) -
           (∑ lam : Fin 4, R0 lam b μ c * S σ lam α))) P Q R' T' -
      tensorFrame13 E Ei
        (fun σ c b α => ∑ μ : Fin 4, V μ *
          (∑ lam : Fin 4, R0 lam α μ c * S σ b lam)) P Q R' T' := by
    rw [← tensorFrame13_sub_tr]
    unfold tensorFrame13
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun α _ => ?_
    dsimp only
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have hred1 : tensorFrame13 E Ei
      (fun σ c b α => ∑ μ : Fin 4, V μ *
        ((∑ lam : Fin 4, R0 σ lam μ c * S lam b α) -
         (∑ lam : Fin 4, R0 lam b μ c * S σ lam α))) P Q R' T' =
      tensorFrame12 E Ei
        (fun σ c b => ∑ μ : Fin 4, V μ *
          ((∑ lam : Fin 4, R0 σ lam μ c * M_T lam b) -
           (∑ lam : Fin 4, R0 lam b μ c * M_T σ lam))) P Q R' := by
    unfold tensorFrame13 tensorFrame12
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => ?_
    dsimp only [M_T]
    simp only [Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> (
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => by ring)
  have hred2 : tensorFrame13 E Ei
      (fun σ c b α => ∑ μ : Fin 4, V μ *
        (∑ lam : Fin 4, R0 lam α μ c * S σ b lam)) P Q R' T' =
      tensorFrame12 E Ei
        (fun σ c α => ∑ μ : Fin 4, V μ *
          (∑ lam : Fin 4, R0 lam α μ c * M_R σ lam)) P Q T' := by
    unfold tensorFrame13 tensorFrame12
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [M_R]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun b _ => by ring
  have hMT : ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M_T P' Q'| ≤ SS := by
    have heq : ∀ P' Q' : Fin 4, tensorFrame11 E Ei M_T P' Q' = tensorFrame12 E Ei S P' Q' T' :=
      fun P' Q' => by
        unfold tensorFrame11 tensorFrame12; dsimp only [M_T]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
    simp_rw [heq]; rw [hSS]
    exact Finset.sum_le_sum fun P' _ => Finset.sum_le_sum fun Q' _ =>
      Finset.single_le_sum (f := fun R'' => |tensorFrame12 E Ei S P' Q' R''|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ T')
  have hMR : ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M_R P' Q'| ≤ SS := by
    have heq : ∀ P' Q' : Fin 4, tensorFrame11 E Ei M_R P' Q' = tensorFrame12 E Ei S P' R' Q' :=
      fun P' Q' => by
        unfold tensorFrame11 tensorFrame12; dsimp only [M_R]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun lam _ => by ring
    simp_rw [heq]; rw [hSS]
    exact Finset.sum_le_sum fun P' _ =>
      Finset.single_le_sum (f := fun Q' => ∑ R'', |tensorFrame12 E Ei S P' Q' R''|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ R')
  rw [hsub1, hred1, hred2]
  have hb1 := (tr_bound_ricci_comm_11 hEmul hCg hV hR0 M_T P Q R').trans
    (mul_le_mul_of_nonneg_left hMT (by positivity))
  have hb2 := (tr_bound_ricci_slot2_11 hEmul hCg hV hR0 M_R P Q T').trans
    (mul_le_mul_of_nonneg_left hMR (by positivity))
  refine (abs_sub _ _).trans ?_
  linarith

/-- Bounds bilinear `(W, W')` contractions against a `(1, 3)` tensor `R` (Blocks 3 and 4). -/
lemma tr_bound_W1W2_13
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {K_W K_W' : ℝ} (hKW : 0 ≤ K_W) {W W' : Fin 4 → ℝ}
    (hW : ∀ M' : Fin 4, |∑ τ : Fin 4, Ei M' τ * W τ| ≤ K_W)
    (hW' : ∀ M' : Fin 4, |∑ τ : Fin 4, Ei M' τ * W' τ| ≤ K_W')
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q : Fin 4) :
    |tensorFrame11 E Ei
      (fun σ ν => ∑ μ : Fin 4, ∑ ρ : Fin 4, W μ * W' ρ * R σ ρ μ ν) P Q| ≤
      K_W * K_W' *
        ∑ M₁ : Fin 4, ∑ R' : Fin 4, |tensorFrame13 E Ei R P R' M₁ Q| := by
  have hr0 : tensorFrame11 E Ei
      (fun σ ν => ∑ μ : Fin 4, ∑ ρ : Fin 4, W μ * W' ρ * R σ ρ μ ν) P Q =
      ∑ μ : Fin 4, W μ *
        tensorFrame11 E Ei (fun σ ν => ∑ ρ : Fin 4, W' ρ * R σ ρ μ ν) P Q := by
    rw [← tensorFrame11_sum_mul_tr]
    unfold tensorFrame11
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
    dsimp only
    congr 2; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hr0]
  refine (abs_vec_contract_le_tr hEmul hW _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hKW
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M₁ _ => ?_
  have hr1 : (∑ μ : Fin 4, E μ M₁ *
      tensorFrame11 E Ei (fun σ ν => ∑ ρ : Fin 4, W' ρ * R σ ρ μ ν) P Q) =
      ∑ ρ : Fin 4, W' ρ *
        (∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, Ei P σ * R σ ρ μ ν * E μ M₁ * E ν Q) := by
    simp_rw [tensorFrame11_sum_mul_tr]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
    unfold tensorFrame11; simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [hr1]
  refine (abs_vec_contract_le_tr hEmul hW' _).trans ?_
  have hR_eq : ∀ R' : Fin 4,
      (∑ ρ : Fin 4, E ρ R' *
        ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, Ei P σ * R σ ρ μ ν * E μ M₁ * E ν Q) =
      tensorFrame13 E Ei R P R' M₁ Q := fun R' => by
    unfold tensorFrame13; simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by ring
  simp_rw [hR_eq]; exact le_rfl

/-- Bounds `W μ * R σ b μ α` in `(1, 2)` frame (Blocks 5 and 6). -/
lemma tr_bound_curl_W_12
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {K_W : ℝ} {W : Fin 4 → ℝ}
    (hW : ∀ M' : Fin 4, |∑ τ : Fin 4, Ei M' τ * W τ| ≤ K_W)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (P Q R' : Fin 4) :
    |tensorFrame12 E Ei (fun σ b α => ∑ μ : Fin 4, W μ * R σ b μ α) P Q R'| ≤
      K_W * ∑ M₁ : Fin 4, |tensorFrame13 E Ei R P Q M₁ R'| := by
  rw [tensorFrame12_sum_mul_tr]
  refine (abs_vec_contract_le_tr hEmul hW _).trans ?_
  have hR_eq : ∀ M₁ : Fin 4,
      (∑ μ : Fin 4, E μ M₁ * tensorFrame12 E Ei (fun σ b α => R σ b μ α) P Q R') =
      tensorFrame13 E Ei R P Q M₁ R' := fun M₁ => by
    unfold tensorFrame12 tensorFrame13; simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by ring
  simp_rw [hR_eq]; exact le_rfl

/-- Bounds `W μ * (M lam μ * R σ b lam α + M lam α * R σ b μ lam)` in `(1, 2)` frame (Blocks 5 and 6). -/
lemma tr_bound_curl_BR_12
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {K_W K_R : ℝ} (hKW : 0 ≤ K_W) (hKR : 0 ≤ K_R) {W : Fin 4 → ℝ}
    (hW : ∀ M' : Fin 4, |∑ τ : Fin 4, Ei M' τ * W τ| ≤ K_W)
    {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ P' Q' R'' T'' : Fin 4, |tensorFrame13 E Ei R P' Q' R'' T''| ≤ K_R)
    (M : Fin 4 → Fin 4 → ℝ) (P Q R' : Fin 4) :
    |tensorFrame12 E Ei
      (fun σ b α => ∑ μ : Fin 4, ∑ lam : Fin 4,
        W μ * (M lam μ * R σ b lam α + M lam α * R σ b μ lam)) P Q R'| ≤
      8 * K_W * K_R * ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M P' Q'| := by
  rcases (⟨_, rfl⟩ : ∃ SM, SM = ∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M P' Q'|) with
    ⟨SM, hSM⟩
  rw [← hSM]
  have hadd : tensorFrame12 E Ei
      (fun σ b α => ∑ μ : Fin 4, ∑ lam : Fin 4,
        W μ * (M lam μ * R σ b lam α + M lam α * R σ b μ lam)) P Q R' =
      tensorFrame12 E Ei
        (fun σ b α => ∑ μ : Fin 4, W μ * ∑ lam : Fin 4, M lam μ * R σ b lam α) P Q R' +
      tensorFrame12 E Ei
        (fun σ b α => ∑ μ : Fin 4, W μ * ∑ lam : Fin 4, M lam α * R σ b μ lam) P Q R' := by
    rw [← tensorFrame12_add_tr]
    unfold tensorFrame12
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun α _ => ?_
    dsimp only
    congr 3; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun lam _ => by ring
  rw [hadd]
  have ht1 : |tensorFrame12 E Ei
      (fun σ b α => ∑ μ : Fin 4, W μ * ∑ lam : Fin 4, M lam μ * R σ b lam α) P Q R'| ≤
      4 * K_W * K_R * SM := by
    rw [tensorFrame12_sum_mul_tr]
    refine (abs_vec_contract_le_tr hEmul hW _).trans ?_
    have h4 : K_W * ∑ _M₁ : Fin 4, (K_R * SM) = 4 * K_W * K_R * SM := by simp; ring
    rw [← h4]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M₁ _ => ?_) hKW
    have h1 : (∑ μ : Fin 4, E μ M₁ *
        tensorFrame12 E Ei (fun σ b α => ∑ lam : Fin 4, M lam μ * R σ b lam α) P Q R') =
        ∑ lam : Fin 4,
          (∑ μ : Fin 4, M lam μ * E μ M₁) *
          (∑ σ : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4, Ei P σ * R σ b lam α * E b Q * E α R') := by
      conv_lhs => simp only [tensorFrame12_sum_tr, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
      unfold tensorFrame12
      conv_rhs => rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun α _ => by ring
    rw [h1, vec_contract_frame_tr hEmul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ A' : Fin 4,
          |(∑ τ : Fin 4, Ei A' τ * ∑ μ : Fin 4, M τ μ * E μ M₁) *
           (∑ τ : Fin 4, E τ A' *
              ∑ σ : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4, Ei P σ * R σ b τ α * E b Q * E α R')|
        ≤ ∑ A' : Fin 4, |tensorFrame11 E Ei M A' M₁| * K_R := by
          refine Finset.sum_le_sum fun A' _ => ?_
          rw [abs_mul]
          have hR_eq : (∑ τ : Fin 4, E τ A' *
              ∑ σ : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4, Ei P σ * R σ b τ α * E b Q * E α R') =
              tensorFrame13 E Ei R P Q A' R' := by
            unfold tensorFrame13; simp only [Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
            exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun α _ => by ring
          have hM_eq : (∑ τ : Fin 4, Ei A' τ * ∑ μ : Fin 4, M τ μ * E μ M₁) =
              tensorFrame11 E Ei M A' M₁ := by
            unfold tensorFrame11; simp only [Finset.mul_sum, mul_assoc]
          rw [hR_eq, hM_eq]
          exact mul_le_mul_of_nonneg_left (hR P Q A' R') (abs_nonneg _)
      _ ≤ K_R * SM := by
          simp_rw [mul_comm _ K_R]
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hKR; rw [hSM]
          exact Finset.sum_le_sum fun A' _ =>
            Finset.single_le_sum (f := fun Q' => |tensorFrame11 E Ei M A' Q'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ M₁)
  have ht2 : |tensorFrame12 E Ei
      (fun σ b α => ∑ μ : Fin 4, W μ * ∑ lam : Fin 4, M lam α * R σ b μ lam) P Q R'| ≤
      4 * K_W * K_R * SM := by
    rw [tensorFrame12_sum_mul_tr]
    refine (abs_vec_contract_le_tr hEmul hW _).trans ?_
    have h4 : K_W * ∑ _M₁ : Fin 4, (K_R * SM) = 4 * K_W * K_R * SM := by simp; ring
    rw [← h4]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M₁ _ => ?_) hKW
    have h1 : (∑ μ : Fin 4, E μ M₁ *
        tensorFrame12 E Ei (fun σ b α => ∑ lam : Fin 4, M lam α * R σ b μ lam) P Q R') =
        ∑ lam : Fin 4,
          (∑ α : Fin 4, M lam α * E α R') *
          (∑ σ : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, Ei P σ * R σ b μ lam * E b Q * E μ M₁) := by
      conv_lhs => simp only [tensorFrame12_sum_tr, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
      symm
      unfold tensorFrame12
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      trans (∑ σ : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4,
          E μ M₁ * (Ei P σ * (M lam α * R σ b μ lam) * E b Q * E α R'))
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun α _ => by ring
      · symm; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    rw [h1, vec_contract_frame_tr hEmul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ A' : Fin 4,
          |(∑ τ : Fin 4, Ei A' τ * ∑ α : Fin 4, M τ α * E α R') *
           (∑ τ : Fin 4, E τ A' *
              ∑ σ : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, Ei P σ * R σ b μ τ * E b Q * E μ M₁)|
        ≤ ∑ A' : Fin 4, |tensorFrame11 E Ei M A' R'| * K_R := by
          refine Finset.sum_le_sum fun A' _ => ?_
          rw [abs_mul]
          have hR_eq : (∑ τ : Fin 4, E τ A' *
              ∑ σ : Fin 4, ∑ b : Fin 4, ∑ μ : Fin 4, Ei P σ * R σ b μ τ * E b Q * E μ M₁) =
              tensorFrame13 E Ei R P Q M₁ A' := by
            unfold tensorFrame13; simp only [Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ =>
              Finset.sum_congr rfl fun τ _ => by ring
          have hM_eq : (∑ τ : Fin 4, Ei A' τ * ∑ α : Fin 4, M τ α * E α R') =
              tensorFrame11 E Ei M A' R' := by
            unfold tensorFrame11; simp only [Finset.mul_sum, mul_assoc]
          rw [hR_eq, hM_eq]
          exact mul_le_mul_of_nonneg_left (hR P Q M₁ A') (abs_nonneg _)
      _ ≤ K_R * SM := by
          simp_rw [mul_comm _ K_R]
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hKR; rw [hSM]
          exact Finset.sum_le_sum fun A' _ =>
            Finset.single_le_sum (f := fun Q' => |tensorFrame11 E Ei M A' Q'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ R')
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ### Section 3A: Pointwise Radial Transport ODE Closure Across All 6 Blocks (`0 sorry`) -/

lemma covDeriv11_const_mul_tr (g : Sym2Field4) (c : ℝ)
    {M : Vec4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hMd : ∀ s d : Fin 4, DifferentiableAt ℝ (fun z => M z s d) x)
    (α σ ν : Fin 4) :
    covDeriv11_4 g (fun z s d => c * M z s d) x α σ ν = c * covDeriv11_4 g M x α σ ν := by
  unfold covDeriv11_4
  have hp : pderiv4 α (fun z => c * M z σ ν) x = c * pderiv4 α (fun z => M z σ ν) x := by
    rw [pderiv4_mul_cl (differentiableAt_const c) (hMd σ ν) α]
    have hc0 : pderiv4 α (fun _ => c) x = 0 := by
      unfold pderiv4; rw [(hasFDerivAt_const c x).fderiv]; rfl
    rw [hc0, zero_mul, zero_add]
  rw [hp, mul_sub, mul_add]
  simp_rw [Finset.mul_sum, mul_left_comm _ c]

lemma covDeriv12_const_mul_tr (g : Sym2Field4) (c : ℝ)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hSd : ∀ s b a : Fin 4, DifferentiableAt ℝ (fun z => S z s b a) x)
    (α σ ν ρ : Fin 4) :
    covDeriv12_4 g (fun z s b a => c * S z s b a) x α σ ν ρ = c * covDeriv12_4 g S x α σ ν ρ := by
  unfold covDeriv12_4
  have hp : pderiv4 α (fun z => c * S z σ ν ρ) x = c * pderiv4 α (fun z => S z σ ν ρ) x := by
    rw [pderiv4_mul_cl (differentiableAt_const c) (hSd σ ν ρ) α]
    have hc0 : pderiv4 α (fun _ => c) x = 0 := by
      unfold pderiv4; rw [(hasFDerivAt_const c x).fderiv]; rfl
    rw [hc0, zero_mul, zero_add]
  rw [hp, mul_sub, mul_sub, mul_add]
  simp_rw [Finset.mul_sum, mul_left_comm _ c]

lemma endomorphAct13_sum_left_tr
    (E : Matrix (Fin 4) (Fin 4) ℝ) (Q : Fin 4)
    (M : Fin 4 → Vec4 → Fin 4 → Fin 4 → ℝ)
    (R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (σ ρ μ ν : Fin 4) :
    (∑ c : Fin 4, E c Q * endomorphAct13_4 (M c) R x σ ρ μ ν) =
      endomorphAct13_4 (fun z s l => ∑ c : Fin 4, E c Q * M c z s l) R x σ ρ μ ν := by
  unfold endomorphAct13_4
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  refine congr_arg₂ _ (congr_arg₂ _ (congr_arg₂ _ ?_ ?_) ?_) ?_
  all_goals
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma endomorphAct13_sum_right_tr
    (E : Matrix (Fin 4) (Fin 4) ℝ) (Q : Fin 4)
    (M : Vec4 → Fin 4 → Fin 4 → ℝ)
    (R : Fin 4 → Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (σ ρ μ ν : Fin 4) :
    (∑ c : Fin 4, E c Q * endomorphAct13_4 M (R c) x σ ρ μ ν) =
      endomorphAct13_4 M (fun z s r m n => ∑ c : Fin 4, E c Q * R c z s r m n) x σ ρ μ ν := by
  unfold endomorphAct13_4
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  refine congr_arg₂ _ (congr_arg₂ _ (congr_arg₂ _ ?_ ?_) ?_) ?_
  all_goals
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def collarTransportSumAbs4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) (ψ : ℝ) : ℝ :=
  (∑ P : Fin 4, ∑ Q : Fin 4,
    |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r q ψ|) +
  (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
    |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (Q, P, R'))) r q ψ|) +
  (∑ P : Fin 4, ∑ Q : Fin 4,
    |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inr (Sum.inl (P, Q)))) r q ψ|) +
  (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
    |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Q, P, R'))))) r q ψ|) +
  (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
    |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (P, Q, R')))))) r q ψ|) +
  (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
    |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Q, P, R', T')))))) r q ψ|)

def collarWeylSumAbs4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) (ψ : ℝ) : ℝ :=
  ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
    |collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (P, Q, R', T') r q ψ|

def collarCovWeylSumAbs4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) (ψ : ℝ) : ℝ :=
  ∑ F_i : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C_i : Fin 4, ∑ D_i : Fin 4,
    |covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r q ψ F_i A B C_i D_i|

lemma collarTransportSumAbs4_blocks_le
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) (ψ : ℝ) :
    let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ
    let Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ
    let x := Ψ₀ r (rotZ3 ψ q)
    let SU := collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r q ψ
    0 ≤ SU ∧
    (∀ tidx : TransportIdx4, |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r q ψ| ≤ SU) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (ikDeformB4 g Z A_aux x) P Q| ≤ SU) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g (ikDeformB4 g Z A_aux) x c σ b) P Q R'| ≤ SU) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4,
      |tensorFrame11 E Ei (fun σ ν => r * ikDeformBdot4 g Z L₀ A_aux x σ ν) P Q| ≤ SU) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei
        (fun σ c b => r * covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x c σ b) P Q R'| ≤ SU) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (ikCurlP4 g Z A_aux x) P Q R'| ≤ SU) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (fun σ f b c => covDeriv12_4 g (ikCurlP4 g Z A_aux) x f σ b c)
        P Q R' T'| ≤ SU) := by
  intro E Ei x SU
  have h1_nn : 0 ≤ ∑ P : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r q ψ| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2_nn : 0 ≤ ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (Q, P, R'))) r q ψ| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3_nn : 0 ≤ ∑ P : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inl (P, Q)))) r q ψ| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h4_nn : 0 ≤ ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Q, P, R'))))) r q ψ| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5_nn : 0 ≤ ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (P, Q, R')))))) r q ψ| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h6_nn : 0 ≤ ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Q, P, R', T')))))) r q ψ| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb1 : (∑ P : Fin 4, ∑ Q : Fin 4,
      |tensorFrame11 E Ei (ikDeformB4 g Z A_aux x) P Q|) ≤ SU := by
    change (∑ P : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r q ψ|) ≤ SU
    dsimp only [SU, collarTransportSumAbs4]; linarith
  have hb2 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g (ikDeformB4 g Z A_aux) x c σ b) P Q R'|) ≤
      SU := by
    change (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (Q, P, R'))) r q ψ|) ≤ SU
    dsimp only [SU, collarTransportSumAbs4]; linarith
  have hb3 : (∑ P : Fin 4, ∑ Q : Fin 4,
      |tensorFrame11 E Ei (fun σ ν => r * ikDeformBdot4 g Z L₀ A_aux x σ ν) P Q|) ≤ SU := by
    have heq : ∀ P Q : Fin 4,
        tensorFrame11 E Ei (fun σ ν => r * ikDeformBdot4 g Z L₀ A_aux x σ ν) P Q =
        collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
          (Sum.inr (Sum.inr (Sum.inl (P, Q)))) r q ψ :=
      fun P Q => tensorFrame11_smul_tr E Ei r (ikDeformBdot4 g Z L₀ A_aux x) P Q
    simp_rw [heq]; dsimp only [SU, collarTransportSumAbs4]; linarith
  have hb4 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei
        (fun σ c b => r * covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x c σ b) P Q R'|) ≤ SU := by
    have heq : ∀ P Q R' : Fin 4,
        tensorFrame12 E Ei
          (fun σ c b => r * covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x c σ b) P Q R' =
        collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Q, P, R'))))) r q ψ :=
      fun P Q R' => tensorFrame12_smul_tr E Ei r
        (fun σ c b => covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x c σ b) P Q R'
    simp_rw [heq]; dsimp only [SU, collarTransportSumAbs4]; linarith
  have hb5 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (ikCurlP4 g Z A_aux x) P Q R'|) ≤ SU := by
    change (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (P, Q, R')))))) r q ψ|) ≤ SU
    dsimp only [SU, collarTransportSumAbs4]; linarith
  have hb6 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (fun σ f b c => covDeriv12_4 g (ikCurlP4 g Z A_aux) x f σ b c)
        P Q R' T'|) ≤ SU := by
    change (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Q, P, R', T')))))) r q ψ|) ≤ SU
    dsimp only [SU, collarTransportSumAbs4]; linarith
  have hpt : ∀ tidx : TransportIdx4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r q ψ| ≤ SU := by
    intro tidx
    rcases tidx with ⟨A, B⟩ | ⟨C_i, A, B⟩ | ⟨A, B⟩ | ⟨C_i, A, B⟩ | ⟨A, B, C_i⟩ | ⟨F_i, A, B, C_i⟩
    · refine le_trans (le_trans (Finset.single_le_sum
        (f := fun Q => |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (A, Q)) r q ψ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ B))
        (Finset.single_le_sum
          (f := fun P => ∑ Q, |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r q ψ|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ A))) ?_
      dsimp only [SU, collarTransportSumAbs4]; linarith
    · refine le_trans (le_trans (Finset.single_le_sum
        (f := fun R' => |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
          (Sum.inr (Sum.inl (C_i, A, R'))) r q ψ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ B))
        (le_trans (Finset.single_le_sum
          (f := fun Q => ∑ R', |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
            (Sum.inr (Sum.inl (Q, A, R'))) r q ψ|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ C_i))
          (Finset.single_le_sum
            (f := fun P => ∑ Q, ∑ R', |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
              (Sum.inr (Sum.inl (Q, P, R'))) r q ψ|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ A)))) ?_
      dsimp only [SU, collarTransportSumAbs4]; linarith
    · refine le_trans (le_trans (Finset.single_le_sum
        (f := fun Q => |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
          (Sum.inr (Sum.inr (Sum.inl (A, Q)))) r q ψ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ B))
        (Finset.single_le_sum
          (f := fun P => ∑ Q, |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
            (Sum.inr (Sum.inr (Sum.inl (P, Q)))) r q ψ|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ A))) ?_
      dsimp only [SU, collarTransportSumAbs4]; linarith
    · refine le_trans (le_trans (Finset.single_le_sum
        (f := fun R' => |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (C_i, A, R'))))) r q ψ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ B))
        (le_trans (Finset.single_le_sum
          (f := fun Q => ∑ R', |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
            (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Q, A, R'))))) r q ψ|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ C_i))
          (Finset.single_le_sum
            (f := fun P => ∑ Q, ∑ R', |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Q, P, R'))))) r q ψ|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ A)))) ?_
      dsimp only [SU, collarTransportSumAbs4]; linarith
    · refine le_trans (le_trans (Finset.single_le_sum
        (f := fun R' => |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A, B, R')))))) r q ψ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ C_i))
        (le_trans (Finset.single_le_sum
          (f := fun Q => ∑ R', |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A, Q, R')))))) r q ψ|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ B))
          (Finset.single_le_sum
            (f := fun P => ∑ Q, ∑ R', |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (P, Q, R')))))) r q ψ|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ A)))) ?_
      dsimp only [SU, collarTransportSumAbs4]; linarith
    · refine le_trans (le_trans (Finset.single_le_sum
        (f := fun T' => |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (F_i, A, B, T')))))) r q ψ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ C_i))
        (le_trans (Finset.single_le_sum
          (f := fun R' => ∑ T', |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (F_i, A, R', T')))))) r q ψ|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ B))
          (le_trans (Finset.single_le_sum
            (f := fun Q => ∑ R', ∑ T', |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Q, A, R', T')))))) r q ψ|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ F_i))
            (Finset.single_le_sum
              (f := fun P => ∑ Q, ∑ R', ∑ T', |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
                (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Q, P, R', T')))))) r q ψ|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ A))))) ?_
      dsimp only [SU, collarTransportSumAbs4]; linarith
  exact ⟨by dsimp only [SU, collarTransportSumAbs4]; linarith, hpt, hb1, hb2, hb3, hb4, hb5, hb6⟩

/-- Pointwise radial covariant derivative closure for all 6 blocks of the Ionescu–Klainerman
transport hierarchy in the boosted phase frame `(E, Ei)` at `x = Ψ₀ r_star (rotZ3 ψ q)` (`0 sorry`). -/
lemma collarTransport_ode_S1_pointwise_bound
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {Ψ₀ : ℝ → Vec3 → Vec4}
    {Ω_rot r_star C_geom : ℝ} {q : Vec3} (ψ : ℝ)
    (hCg : 1 ≤ C_geom)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 4, ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    (hq_S2 : q ∈ unitSphere2)
    (hxU : Ψ₀ r_star (rotZ3 ψ q) ∈ U)
    (hEmul : collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ *
      collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ = 1)
    (hR0_bd : ∀ P' Q' R'' T'' : Fin 4,
      |tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
        (riemann4 g (Ψ₀ r_star (rotZ3 ψ q))) P' Q' R'' T''| ≤ C_geom)
    (hdR0_bd : ∀ F_i P' Q' R'' T'' : Fin 4,
      |∑ α : Fin 4, collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ α F_i *
        tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (fun σ ρ μ ν => covDeriv13_4 g (riemann4 g) (Ψ₀ r_star (rotZ3 ψ q)) α σ ρ μ ν)
          P' Q' R'' T''| ≤ C_geom)
    (hL0_frame : ∀ M' : Fin 4,
      ∑ σ : Fin 4, collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ M' σ *
        (r_star * L₀ (Ψ₀ r_star (rotZ3 ψ q)) σ) = padVec3_4 q M')
    (hD1_bd : ∀ A M' : Fin 4,
      |∑ α : Fin 4, ∑ σ : Fin 4,
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ α A *
          collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ M' σ *
          (r_star * covDerivVec10_4 g L₀ (Ψ₀ r_star (rotZ3 ψ q)) α σ)| ≤ C_geom)
    (hD2_bd : ∀ C_i A M' : Fin 4,
      |∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ β C_i *
          collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ α A *
          collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ M' σ *
          (r_star * covDeriv2Vec10_4 g L₀ (Ψ₀ r_star (rotZ3 ψ q)) β α σ)| ≤ C_geom) :
    let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
    let Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
    let x := Ψ₀ r_star (rotZ3 ψ q)
    let B_IK := ikDeformB4 g Z A_aux
    let Bdot_IK := ikDeformBdot4 g Z L₀ A_aux
    let P_IK := ikCurlP4 g Z A_aux
    let K_ode : ℝ := 32768 * C_geom ^ 2
    let S_all : ℝ :=
      collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ +
      collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ +
      collarCovWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
    (∑ P : Fin 4, ∑ Q : Fin 4,
      |tensorFrame11 E Ei
        (fun σ ν => r_star * ∑ α : Fin 4, L₀ x α * covDeriv11_4 g B_IK x α σ ν) P Q| ≤
        K_ode * S_all) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei
        (fun σ c b => r_star * ∑ α : Fin 4, L₀ x α *
          covDeriv12_4 g (fun z s a l => covDeriv11_4 g B_IK z a s l) x α σ c b) P Q R'| ≤
        K_ode * S_all) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4,
      |tensorFrame11 E Ei
        (fun σ ν => r_star * ∑ α : Fin 4, L₀ x α *
          covDeriv11_4 g (fun z s d => r_star * Bdot_IK z s d) x α σ ν) P Q| ≤
        K_ode * S_all) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei
        (fun σ c ν => r_star * ∑ α : Fin 4, L₀ x α *
          covDeriv12_4 g (fun z s a l => r_star * covDeriv11_4 g Bdot_IK z a s l) x α σ c ν)
        P Q R'| ≤ K_ode * S_all) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei
        (fun σ b α => r_star * ∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g P_IK x μ σ b α) P Q R'| ≤
        K_ode * S_all) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei
        (fun σ c b α => r_star * ∑ μ : Fin 4, L₀ x μ *
          covDeriv13_4 g (fun z s d l a => covDeriv12_4 g P_IK z d s l a) x μ σ c b α)
        P Q R' T'| ≤ K_ode * S_all) := by
  intro E Ei x B_IK Bdot_IK P_IK K_ode S_all
  have hCg_nn : 0 ≤ C_geom := by linarith
  have hCg_sq : C_geom ≤ C_geom ^ 2 := by
    rw [sq]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hCg hCg_nn
  have h1_Cg2 : 1 ≤ C_geom ^ 2 := le_trans hCg hCg_sq
  let W_IK := ikModifiedCurvature4 g Z A_aux
  rcases collarTransportSumAbs4_blocks_le g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ with
    ⟨hSU_nn, hpt_all, hb1_le, hb2_le, hb3_le, hb4_le, hb5_le, hb6_le⟩
  set SU := collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
  set SW := collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
  set SdW := collarCovWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
  have hb4_pt : ∀ P Q R' : Fin 4,
      |r_star * tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g Bdot_IK x c σ b) P Q R'| ≤ SU :=
    fun P Q R' => hpt_all (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Q, P, R')))))
  have hSW_def : SW = ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (W_IK x) P Q R' T'| := rfl
  have hSdW_def : SdW = ∑ F_i : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C_i : Fin 4, ∑ D_i : Fin 4,
      |∑ α : Fin 4, E α F_i *
        tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x α σ ρ μ ν) A B C_i D_i| := rfl
  have hSall_def : S_all = SU + SW + SdW := rfl
  have hKode_def : K_ode = 32768 * C_geom ^ 2 := rfl
  have hb1_le' : (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (B_IK x) P Q|) ≤ SU := hb1_le
  have hb2_le' : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g B_IK x c σ b) P Q R'|) ≤ SU := hb2_le
  have hb3_le' : (∑ P : Fin 4, ∑ Q : Fin 4,
      |tensorFrame11 E Ei (fun σ ν => r_star * Bdot_IK x σ ν) P Q|) ≤ SU := hb3_le
  have hb4_le' : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (fun σ c b => r_star * covDeriv11_4 g Bdot_IK x c σ b) P Q R'|) ≤ SU :=
    hb4_le
  have hb5_le' : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (P_IK x) P Q R'|) ≤ SU := hb5_le
  have hb6_le' : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (fun σ f b c => covDeriv12_4 g P_IK x f σ b c) P Q R' T'|) ≤ SU := hb6_le
  have hEmul' : E * Ei = 1 := hEmul
  have hR0_bd' : ∀ P' Q' R'' T'' : Fin 4,
      |tensorFrame13 E Ei (riemann4 g x) P' Q' R'' T''| ≤ C_geom := hR0_bd
  have hdR0_bd' : ∀ F_i P' Q' R'' T'' : Fin 4,
      |∑ α : Fin 4, E α F_i *
        tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g (riemann4 g) x α σ ρ μ ν)
          P' Q' R'' T''| ≤ C_geom := hdR0_bd
  have hL0_frame' : ∀ M' : Fin 4,
      ∑ σ : Fin 4, Ei M' σ * (r_star * L₀ x σ) = padVec3_4 q M' := hL0_frame
  have hD1_bd' : ∀ A M' : Fin 4,
      |∑ α : Fin 4, ∑ σ : Fin 4,
        E α A * Ei M' σ * (r_star * covDerivVec10_4 g L₀ x α σ)| ≤ C_geom := hD1_bd
  have hD2_bd' : ∀ C_i A M' : Fin 4,
      |∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
        E β C_i * E α A * Ei M' σ * (r_star * covDeriv2Vec10_4 g L₀ x β α σ)| ≤ C_geom := hD2_bd
  clear hpt_all hb1_le hb2_le hb3_le hb4_le hb5_le hb6_le
    hEmul hR0_bd hdR0_bd hL0_frame hD1_bd hD2_bd
  rename' hb1_le' => hb1_le, hb2_le' => hb2_le, hb3_le' => hb3_le,
    hb4_le' => hb4_le, hb5_le' => hb5_le, hb6_le' => hb6_le,
    hEmul' => hEmul, hR0_bd' => hR0_bd, hdR0_bd' => hdR0_bd,
    hL0_frame' => hL0_frame, hD1_bd' => hD1_bd, hD2_bd' => hD2_bd
  clear_value E Ei SU SW SdW S_all K_ode
  have hSW_nn : 0 ≤ SW := by
    rw [hSW_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSdW_nn : 0 ≤ SdW := by
    rw [hSdW_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let V : Fin 4 → ℝ := fun σ => r_star * L₀ x σ
  let D1 : Fin 4 → Fin 4 → ℝ := fun α σ => r_star * covDerivVec10_4 g L₀ x α σ
  let D2 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun β α σ => r_star * covDeriv2Vec10_4 g L₀ x β α σ
  let R0 := riemann4 g x
  have hV_bd : ∀ M' : Fin 4, |∑ τ : Fin 4, Ei M' τ * V τ| ≤ 1 := fun M' => by
    rw [hL0_frame M']; exact abs_padVec3_4_le_one_of_mem_unitSphere2 hq_S2 M'
  rcases ionescu_klainerman_transport_equations hOpenU hg hZ hL₀_sm hA hSymm hdet_g
    hL₀_geod hL₀_gauge hA_ode with ⟨_, _, hode_Bdot, hode_P⟩
  rcases ionescu_klainerman_first_deriv_transport_equations hOpenU hg hZ hL₀_sm hA hSymm hdet_g
    hL₀_geod hL₀_gauge hA_ode hxU with ⟨hode_dB, hode_dBdot, hode_dP⟩
  rcases contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA with
    ⟨_, _, hBdot_sm, hcovBdot_sm, _, _, _⟩
  have hBdot_d : ∀ s d : Fin 4, DifferentiableAt ℝ (fun z => Bdot_IK z s d) x :=
    fun s d => ((hBdot_sm s d).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hcovBdot_d : ∀ a s l : Fin 4,
      DifferentiableAt ℝ (fun z => covDeriv11_4 g Bdot_IK z a s l) x :=
    fun a s l => ((hcovBdot_sm a s l).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  -- Helper bounds on `(W_IK)_E`, `(dR_eff)_E`, and `(∇W_IK)_E`
  have hW_curl_le : ∀ P Q R' : Fin 4,
      (∑ M₁ : Fin 4, |tensorFrame13 E Ei (W_IK x) P Q M₁ R'|) ≤ SW := by
    intro P Q R'
    rw [hSW_def]
    have h1 : (∑ M₁ : Fin 4, |tensorFrame13 E Ei (W_IK x) P Q M₁ R'|) ≤
        ∑ M₁ : Fin 4, ∑ T'' : Fin 4, |tensorFrame13 E Ei (W_IK x) P Q M₁ T''| :=
      Finset.sum_le_sum fun M₁ _ =>
        Finset.single_le_sum (f := fun T'' => |tensorFrame13 E Ei (W_IK x) P Q M₁ T''|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ R')
    have h2 := h1.trans (Finset.single_le_sum
      (f := fun Q' => ∑ M₁, ∑ T'', |tensorFrame13 E Ei (W_IK x) P Q' M₁ T''|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ Q))
    exact h2.trans (Finset.single_le_sum
      (f := fun P' => ∑ Q', ∑ R'', ∑ T'', |tensorFrame13 E Ei (W_IK x) P' Q' R'' T''|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P))
  have hdReff_sum_le : ∀ P Q : Fin 4,
      (∑ M₁ : Fin 4, ∑ R' : Fin 4,
        |tensorFrame13 E Ei
          (fun s r m n => W_IK x s r m n - endomorphAct13_4 B_IK (riemann4 g) x s r m n)
          P R' M₁ Q|) ≤ SW + 64 * C_geom * SU := by
    intro P Q
    calc (∑ M₁ : Fin 4, ∑ R' : Fin 4,
            |tensorFrame13 E Ei
              (fun s r m n => W_IK x s r m n - endomorphAct13_4 B_IK (riemann4 g) x s r m n)
              P R' M₁ Q|)
        ≤ (∑ M₁ : Fin 4, ∑ R' : Fin 4, |tensorFrame13 E Ei (W_IK x) P R' M₁ Q|) +
          (∑ M₁ : Fin 4, ∑ R' : Fin 4,
            |tensorFrame13 E Ei (endomorphAct13_4 B_IK (riemann4 g) x) P R' M₁ Q|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun M₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun R' _ => ?_
          rw [tensorFrame13_sub_tr]
          exact abs_sub _ _
      _ ≤ SW + 64 * C_geom * SU := by
          refine add_le_add ?_ ?_
          · rw [Finset.sum_comm, hSW_def]
            have h1 : (∑ R' : Fin 4, ∑ M₁ : Fin 4, |tensorFrame13 E Ei (W_IK x) P R' M₁ Q|) ≤
                ∑ R' : Fin 4, ∑ M₁ : Fin 4, ∑ T' : Fin 4,
                  |tensorFrame13 E Ei (W_IK x) P R' M₁ T'| :=
              Finset.sum_le_sum fun R' _ => Finset.sum_le_sum fun M₁ _ =>
                Finset.single_le_sum (f := fun T' => |tensorFrame13 E Ei (W_IK x) P R' M₁ T'|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ Q)
            exact h1.trans (Finset.single_le_sum
              (f := fun P' => ∑ Q', ∑ R'', ∑ T'', |tensorFrame13 E Ei (W_IK x) P' Q' R'' T''|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P))
          · refine (Finset.sum_le_sum (g := fun _ : Fin 4 => ∑ _ : Fin 4, (4 * C_geom * SU))
              fun M₁ _ => Finset.sum_le_sum fun R' _ =>
                (abs_tensorFrame13_endomorphAct_le_tr hEmul hCg_nn (B_IK x) (riemann4 g x) hR0_bd
                  P R' M₁ Q).trans
                  (mul_le_mul_of_nonneg_left hb1_le (by positivity))).trans ?_
            simp; ring_nf; exact le_rfl
  have hcW_sum_le : ∀ Q P R' : Fin 4,
      (∑ M₁ : Fin 4, ∑ R'' : Fin 4,
        |∑ α : Fin 4, E α Q *
          tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x α σ ρ μ ν) P R'' M₁ R'|) ≤
        SdW := by
    intro Q P R'
    rw [Finset.sum_comm, hSdW_def]
    have h1 : (∑ R'' : Fin 4, ∑ M₁ : Fin 4,
        |∑ α : Fin 4, E α Q *
          tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x α σ ρ μ ν) P R'' M₁ R'|) ≤
        ∑ R'' : Fin 4, ∑ M₁ : Fin 4, ∑ D_i : Fin 4,
          |∑ α : Fin 4, E α Q *
            tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x α σ ρ μ ν) P R'' M₁ D_i| :=
      Finset.sum_le_sum fun R'' _ => Finset.sum_le_sum fun M₁ _ =>
        Finset.single_le_sum
          (f := fun D_i => |∑ α : Fin 4, E α Q *
            tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x α σ ρ μ ν) P R'' M₁ D_i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ R')
    have h2 : (∑ R'' : Fin 4, ∑ M₁ : Fin 4, ∑ D_i : Fin 4,
        |∑ α : Fin 4, E α Q *
          tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x α σ ρ μ ν) P R'' M₁ D_i|) ≤
        ∑ A : Fin 4, ∑ B : Fin 4, ∑ C_i : Fin 4, ∑ D_i : Fin 4,
          |∑ α : Fin 4, E α Q *
            tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x α σ ρ μ ν) A B C_i D_i| :=
      Finset.single_le_sum
        (f := fun A => ∑ B, ∑ C_i, ∑ D_i,
          |∑ α : Fin 4, E α Q *
            tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x α σ ρ μ ν) A B C_i D_i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P)
    exact (h1.trans h2).trans (Finset.single_le_sum
      (f := fun F_i => ∑ A, ∑ B, ∑ C_i, ∑ D_i,
        |∑ α : Fin 4, E α F_i *
          tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x α σ ρ μ ν) A B C_i D_i|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ Q))
  -- Generic linear-domination finisher: `a * SU + b * SW + c * SdW ≤ K_ode * S_all`
  have hdom : ∀ {X : ℝ} (a b c : ℝ),
      X ≤ a * SU + b * SW + c * SdW →
      a ≤ 32768 * C_geom ^ 2 →
      b ≤ 32768 * C_geom ^ 2 →
      c ≤ 32768 * C_geom ^ 2 →
      X ≤ K_ode * S_all := by
    intro X a b c hX ha hb hc
    refine hX.trans ?_
    rw [hKode_def, hSall_def]
    have hU := mul_le_mul_of_nonneg_right ha hSU_nn
    have hW := mul_le_mul_of_nonneg_right hb hSW_nn
    have hdW := mul_le_mul_of_nonneg_right hc hSdW_nn
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Block 1: r_star * Bdot_IK = Block 3
    have hb : (∑ P : Fin 4, ∑ Q : Fin 4,
        |tensorFrame11 E Ei
          (fun σ ν => r_star * ∑ α : Fin 4, L₀ x α * covDeriv11_4 g B_IK x α σ ν) P Q|) ≤ SU :=
      hb3_le
    exact hdom 1 0 0 (by linarith) (by linarith) (by positivity) (by positivity)
  · -- Block 2: r_star * ∇_{L₀} (∇B_IK)
    have hpt2 : ∀ P Q R' : Fin 4,
        |tensorFrame12 E Ei
          (fun σ c b => r_star * ∑ α : Fin 4, L₀ x α *
            covDeriv12_4 g (fun z s a l => covDeriv11_4 g B_IK z a s l) x α σ c b) P Q R'| ≤
          (1 + 9 * C_geom) * SU := by
      intro P Q R'
      have heq : (fun σ c b => r_star * ∑ α : Fin 4, L₀ x α *
          covDeriv12_4 g (fun z s a l => covDeriv11_4 g B_IK z a s l) x α σ c b) =
          fun σ c b =>
            ((r_star * covDeriv11_4 g Bdot_IK x c σ b) -
             (∑ μ : Fin 4, D1 c μ * covDeriv11_4 g B_IK x μ σ b)) +
            (∑ μ : Fin 4, V μ *
              ((∑ lam : Fin 4, R0 σ lam μ c * B_IK x lam b) -
               (∑ lam : Fin 4, R0 lam b μ c * B_IK x σ lam))) := by
        ext σ c b
        change r_star * (∑ α : Fin 4, L₀ x α * covDeriv2_11_4 g B_IK x α c σ b) = _
        rw [hode_dB c σ b]
        dsimp only [D1, V, R0, x, B_IK, Bdot_IK]
        have p2 : r_star * (∑ μ : Fin 4,
            covDerivVec10_4 g L₀ (Ψ₀ r_star (rotZ3 ψ q)) c μ *
              covDeriv11_4 g (ikDeformB4 g Z A_aux) (Ψ₀ r_star (rotZ3 ψ q)) μ σ b) =
            ∑ μ : Fin 4,
              r_star * covDerivVec10_4 g L₀ (Ψ₀ r_star (rotZ3 ψ q)) c μ *
                covDeriv11_4 g (ikDeformB4 g Z A_aux) (Ψ₀ r_star (rotZ3 ψ q)) μ σ b := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have p3 : r_star * (∑ μ : Fin 4,
            L₀ (Ψ₀ r_star (rotZ3 ψ q)) μ *
              ((∑ lam : Fin 4,
                  riemann4 g (Ψ₀ r_star (rotZ3 ψ q)) σ lam μ c *
                    ikDeformB4 g Z A_aux (Ψ₀ r_star (rotZ3 ψ q)) lam b) -
               (∑ lam : Fin 4,
                  riemann4 g (Ψ₀ r_star (rotZ3 ψ q)) lam b μ c *
                    ikDeformB4 g Z A_aux (Ψ₀ r_star (rotZ3 ψ q)) σ lam))) =
            ∑ μ : Fin 4,
              r_star * L₀ (Ψ₀ r_star (rotZ3 ψ q)) μ *
                ((∑ lam : Fin 4,
                    riemann4 g (Ψ₀ r_star (rotZ3 ψ q)) σ lam μ c *
                      ikDeformB4 g Z A_aux (Ψ₀ r_star (rotZ3 ψ q)) lam b) -
                 (∑ lam : Fin 4,
                    riemann4 g (Ψ₀ r_star (rotZ3 ψ q)) lam b μ c *
                      ikDeformB4 g Z A_aux (Ψ₀ r_star (rotZ3 ψ q)) σ lam)) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        linear_combination -p2 + p3
      rw [heq, tensorFrame12_add_tr, tensorFrame12_sub_tr]
      have t1 : |tensorFrame12 E Ei
          (fun σ c b => r_star * covDeriv11_4 g Bdot_IK x c σ b) P Q R'| ≤ SU := by
        rw [tensorFrame12_smul_tr]
        exact hb4_pt P Q R'
      have t2 : |tensorFrame12 E Ei
          (fun σ c b => ∑ μ : Fin 4, D1 c μ * covDeriv11_4 g B_IK x μ σ b) P Q R'| ≤
          C_geom * SU :=
        ((tr_bound_D1_slots_12 hEmul hCg_nn hD1_bd P Q R').1).trans
          (mul_le_mul_of_nonneg_left hb2_le hCg_nn)
      have t3 : |tensorFrame12 E Ei
          (fun σ c b => ∑ μ : Fin 4, V μ *
            ((∑ lam : Fin 4, R0 σ lam μ c * B_IK x lam b) -
             (∑ lam : Fin 4, R0 lam b μ c * B_IK x σ lam))) P Q R'| ≤ 8 * C_geom * SU :=
        (tr_bound_ricci_comm_11 hEmul hCg_nn hV_bd hR0_bd (B_IK x) P Q R').trans
          (mul_le_mul_of_nonneg_left hb1_le (by positivity))
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      linarith
    have hsum2 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
        |tensorFrame12 E Ei
          (fun σ c b => r_star * ∑ α : Fin 4, L₀ x α *
            covDeriv12_4 g (fun z s a l => covDeriv11_4 g B_IK z a s l) x α σ c b) P Q R'|) ≤
        64 * (1 + 9 * C_geom) * SU := by
      refine (Finset.sum_le_sum
        (g := fun _ : Fin 4 => ∑ _ : Fin 4, ∑ _ : Fin 4, ((1 + 9 * C_geom) * SU))
        fun P _ => Finset.sum_le_sum fun Q _ =>
          Finset.sum_le_sum fun R' _ => hpt2 P Q R').trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring_nf; exact le_rfl
    exact hdom (64 * (1 + 9 * C_geom)) 0 0 (by linarith [hsum2]) (by linarith)
      (by positivity) (by positivity)
  · -- Block 3: r_star^2 * ∇_{L₀} Bdot_IK
    have hpt3 : ∀ P Q : Fin 4,
        |tensorFrame11 E Ei
          (fun σ ν => r_star * ∑ α : Fin 4, L₀ x α *
            covDeriv11_4 g (fun z s d => r_star * Bdot_IK z s d) x α σ ν) P Q| ≤
          66 * C_geom * SU + SW := by
      intro P Q
      have heq : (fun σ ν => r_star * ∑ α : Fin 4, L₀ x α *
          covDeriv11_4 g (fun z s d => r_star * Bdot_IK z s d) x α σ ν) =
          fun σ ν =>
            (∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * V ρ *
              (W_IK x σ ρ μ ν - endomorphAct13_4 B_IK (riemann4 g) x σ ρ μ ν)) -
            2 * (∑ μ : Fin 4, D1 ν μ * (r_star * Bdot_IK x σ μ)) := by
        ext σ ν
        simp_rw [covDeriv11_const_mul_tr g r_star hBdot_d _ σ ν]
        have h3 := hode_Bdot x hxU σ ν
        have hmul : r_star * (∑ α : Fin 4, L₀ x α * (r_star * covDeriv11_4 g Bdot_IK x α σ ν)) =
            r_star ^ 2 * (∑ α : Fin 4, L₀ x α * covDeriv11_4 g Bdot_IK x α σ ν) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring
        rw [hmul]
        have h3' : r_star ^ 2 * (∑ α : Fin 4, L₀ x α * covDeriv11_4 g Bdot_IK x α σ ν) =
            r_star ^ 2 * (∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
              (W_IK x σ ρ μ ν - endomorphAct13_4 B_IK (riemann4 g) x σ ρ μ ν)) -
            r_star ^ 2 * (2 * ∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * Bdot_IK x σ μ) := by
          dsimp only [Bdot_IK, W_IK, B_IK] at h3 ⊢; linear_combination r_star ^ 2 * h3
        rw [h3']; dsimp only [V, D1]
        simp only [Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by ring
        · exact Finset.sum_congr rfl fun μ _ => by ring
      rw [heq, tensorFrame11_sub_tr, tensorFrame11_smul_tr]
      have t1 : |tensorFrame11 E Ei
          (fun σ ν => ∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * V ρ *
            (W_IK x σ ρ μ ν - endomorphAct13_4 B_IK (riemann4 g) x σ ρ μ ν)) P Q| ≤
          SW + 64 * C_geom * SU := by
        refine (tr_bound_W1W2_13 hEmul zero_le_one hV_bd hV_bd _ P Q).trans ?_
        simpa only [one_mul] using hdReff_sum_le P Q
      have t2 : |2 * tensorFrame11 E Ei
          (fun σ ν => ∑ μ : Fin 4, D1 ν μ * (r_star * Bdot_IK x σ μ)) P Q| ≤
          2 * C_geom * SU := by
        rw [abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((tr_bound_D1_slot2_11 hEmul hCg_nn hD1_bd P Q).trans
            (mul_le_mul_of_nonneg_left hb3_le hCg_nn)) two_pos.le
      refine (abs_sub _ _).trans ?_
      linarith
    have hsum3 : (∑ P : Fin 4, ∑ Q : Fin 4,
        |tensorFrame11 E Ei
          (fun σ ν => r_star * ∑ α : Fin 4, L₀ x α *
            covDeriv11_4 g (fun z s d => r_star * Bdot_IK z s d) x α σ ν) P Q|) ≤
        1056 * C_geom * SU + 16 * SW := by
      refine (Finset.sum_le_sum
        (g := fun _ : Fin 4 => ∑ _ : Fin 4, (66 * C_geom * SU + SW))
        fun P _ => Finset.sum_le_sum fun Q _ => hpt3 P Q).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring_nf; exact le_rfl
    exact hdom (1056 * C_geom) 16 0 (by linarith [hsum3]) (by linarith) (by linarith)
      (by positivity)
  · -- Block 4: r_star^2 * ∇_{L₀} (∇ Bdot_IK)
    have hpt4 : ∀ P Q R' : Fin 4,
        |tensorFrame12 E Ei
          (fun σ c ν => r_star * ∑ α : Fin 4, L₀ x α *
            covDeriv12_4 g (fun z s a l => r_star * covDeriv11_4 g Bdot_IK z a s l) x α σ c ν)
          P Q R'| ≤
          (128 * C_geom ^ 2 + 141 * C_geom) * SU + (2 * C_geom) * SW + SdW := by
      intro P Q R'
      let dR_eff : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
        fun s r m n => W_IK x s r m n - endomorphAct13_4 B_IK (riemann4 g) x s r m n
      let F_A : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c σ ν =>
        ∑ μ : Fin 4, ∑ ρ : Fin 4,
          (D1 c μ * V ρ * dR_eff σ ρ μ ν + V μ * D1 c ρ * dR_eff σ ρ μ ν +
           V μ * V ρ *
             (covDeriv13_4 g W_IK x c σ ρ μ ν -
              endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z c s l) (riemann4 g) x σ ρ μ ν -
              endomorphAct13_4 B_IK (fun z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n)
                x σ ρ μ ν))
      have heq : (fun σ c ν => r_star * ∑ α : Fin 4, L₀ x α *
          covDeriv12_4 g (fun z s a l => r_star * covDeriv11_4 g Bdot_IK z a s l) x α σ c ν) =
          fun σ c ν =>
            (((F_A c σ ν -
               2 * (∑ μ : Fin 4, D2 c ν μ * (r_star * Bdot_IK x σ μ))) -
              2 * (∑ μ : Fin 4, D1 ν μ * (r_star * covDeriv11_4 g Bdot_IK x c σ μ))) -
             (∑ μ : Fin 4, D1 c μ * (r_star * covDeriv11_4 g Bdot_IK x μ σ ν))) +
            (∑ μ : Fin 4, V μ *
              ((∑ lam : Fin 4, R0 σ lam μ c * (r_star * Bdot_IK x lam ν)) -
               (∑ lam : Fin 4, R0 lam ν μ c * (r_star * Bdot_IK x σ lam)))) := by
        ext σ c ν
        have hcm : ∀ α : Fin 4,
            covDeriv12_4 g (fun z s a l => r_star * covDeriv11_4 g Bdot_IK z a s l) x α σ c ν =
            r_star * covDeriv2_11_4 g Bdot_IK x α c σ ν :=
          fun α => covDeriv12_const_mul_tr g r_star (fun s b a => hcovBdot_d b s a) α σ c ν
        simp_rw [hcm]
        have hmul : r_star * (∑ α : Fin 4, L₀ x α * (r_star * covDeriv2_11_4 g Bdot_IK x α c σ ν)) =
            r_star ^ 2 * (∑ α : Fin 4, L₀ x α * covDeriv2_11_4 g Bdot_IK x α c σ ν) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring
        rw [hmul, hode_dBdot c σ ν]
        have p1 : r_star ^ 2 * (∑ μ : Fin 4, ∑ ρ : Fin 4,
            (covDerivVec10_4 g L₀ x c μ * L₀ x ρ * dR_eff σ ρ μ ν +
             L₀ x μ * covDerivVec10_4 g L₀ x c ρ * dR_eff σ ρ μ ν +
             L₀ x μ * L₀ x ρ *
               (covDeriv13_4 g W_IK x c σ ρ μ ν -
                endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z c s l) (riemann4 g)
                  x σ ρ μ ν -
                endomorphAct13_4 B_IK
                  (fun z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n) x σ ρ μ ν))) =
            F_A c σ ν := by
          dsimp only [F_A, V, D1]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by ring
        have p2 : r_star ^ 2 * (2 * ∑ μ : Fin 4,
            (covDeriv2Vec10_4 g L₀ x c ν μ * Bdot_IK x σ μ +
             covDerivVec10_4 g L₀ x ν μ * covDeriv11_4 g Bdot_IK x c σ μ)) =
            2 * (∑ μ : Fin 4, D2 c ν μ * (r_star * Bdot_IK x σ μ)) +
            2 * (∑ μ : Fin 4, D1 ν μ * (r_star * covDeriv11_4 g Bdot_IK x c σ μ)) := by
          dsimp only [D2, D1]
          rw [← mul_add, ← Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by ring
        have p3 : r_star ^ 2 *
            (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g Bdot_IK x μ σ ν) =
            ∑ μ : Fin 4, D1 c μ * (r_star * covDeriv11_4 g Bdot_IK x μ σ ν) := by
          dsimp only [D1]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by ring
        have p4 : r_star ^ 2 * (∑ μ : Fin 4, L₀ x μ *
            ((∑ lam : Fin 4, riemann4 g x σ lam μ c * Bdot_IK x lam ν) -
             (∑ lam : Fin 4, riemann4 g x lam ν μ c * Bdot_IK x σ lam))) =
            ∑ μ : Fin 4, V μ *
              ((∑ lam : Fin 4, R0 σ lam μ c * (r_star * Bdot_IK x lam ν)) -
               (∑ lam : Fin 4, R0 lam ν μ c * (r_star * Bdot_IK x σ lam))) := by
          dsimp only [V, R0]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          simp only [mul_sub, Finset.mul_sum]
          exact congr_arg₂ _
            (Finset.sum_congr rfl fun lam _ => by ring)
            (Finset.sum_congr rfl fun lam _ => by ring)
        dsimp only [dR_eff] at p1
        linear_combination p1 - p2 - p3 + p4
      rw [heq, tensorFrame12_add_tr, tensorFrame12_sub_tr, tensorFrame12_sub_tr,
        tensorFrame12_sub_tr, tensorFrame12_smul_tr, tensorFrame12_smul_tr]
      -- Bound F_A via tensorFrame12_factor_slot1 into 5 pieces
      have hFA : |tensorFrame12 E Ei (fun σ c ν => F_A c σ ν) P Q R'| ≤
          (128 * C_geom ^ 2 + 128 * C_geom) * SU + (2 * C_geom) * SW + SdW := by
        rw [tensorFrame12_factor_slot1]
        let W_Q : Fin 4 → ℝ := fun μ => ∑ c : Fin 4, E c Q * D1 c μ
        have hWQ := d1_vec_coframe_le_tr hD1_bd Q
        let M_Q : Vec4 → Fin 4 → Fin 4 → ℝ :=
          fun z s l => ∑ c : Fin 4, E c Q * covDeriv11_4 g B_IK z c s l
        let dR_Q : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
          fun z s r m n => ∑ c : Fin 4, E c Q * covDeriv13_4 g (riemann4 g) z c s r m n
        have hFA_split : (fun σ ν => ∑ c : Fin 4, E c Q * F_A c σ ν) =
            fun σ ν =>
              (((∑ μ : Fin 4, ∑ ρ : Fin 4, W_Q μ * V ρ * dR_eff σ ρ μ ν) +
                (∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * W_Q ρ * dR_eff σ ρ μ ν)) +
               (∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * V ρ *
                 (∑ c : Fin 4, E c Q * covDeriv13_4 g W_IK x c σ ρ μ ν))) -
              (∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * V ρ *
                endomorphAct13_4 M_Q (riemann4 g) x σ ρ μ ν) -
              (∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * V ρ *
                endomorphAct13_4 B_IK dR_Q x σ ρ μ ν) := by
          ext σ ν
          dsimp only [F_A, W_Q, M_Q, dR_Q]
          simp_rw [← endomorphAct13_sum_left_tr E Q (fun c z s l => covDeriv11_4 g B_IK z c s l)
            (riemann4 g) x,
            ← endomorphAct13_sum_right_tr E Q B_IK
              (fun c z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n) x]
          trans (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ c : Fin 4, E c Q *
            (D1 c μ * V ρ * dR_eff σ ρ μ ν + V μ * D1 c ρ * dR_eff σ ρ μ ν +
             V μ * V ρ *
               (covDeriv13_4 g W_IK x c σ ρ μ ν -
                endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z c s l) (riemann4 g) x σ ρ μ ν -
                endomorphAct13_4 B_IK (fun z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n)
                  x σ ρ μ ν)))
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
          · simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => ?_
            simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun c _ => by ring
        rw [hFA_split, tensorFrame11_sub_tr, tensorFrame11_sub_tr,
          tensorFrame11_add_tr, tensorFrame11_add_tr]
        have a1 : |tensorFrame11 E Ei
            (fun σ ν => ∑ μ : Fin 4, ∑ ρ : Fin 4, W_Q μ * V ρ * dR_eff σ ρ μ ν) P R'| ≤
            C_geom * (SW + 64 * C_geom * SU) := by
          refine (tr_bound_W1W2_13 hEmul hCg_nn hWQ hV_bd dR_eff P R').trans ?_
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (hdReff_sum_le P R') hCg_nn
        have a2 : |tensorFrame11 E Ei
            (fun σ ν => ∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * W_Q ρ * dR_eff σ ρ μ ν) P R'| ≤
            C_geom * (SW + 64 * C_geom * SU) := by
          refine (tr_bound_W1W2_13 hEmul zero_le_one hV_bd hWQ dR_eff P R').trans ?_
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (hdReff_sum_le P R') hCg_nn
        have a3 : |tensorFrame11 E Ei
            (fun σ ν => ∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * V ρ *
              (∑ c : Fin 4, E c Q * covDeriv13_4 g W_IK x c σ ρ μ ν)) P R'| ≤ SdW := by
          refine (tr_bound_W1W2_13 hEmul zero_le_one hV_bd hV_bd _ P R').trans ?_
          rw [one_mul, one_mul]
          have hcW_eq : ∀ M₁ R'' : Fin 4,
              tensorFrame13 E Ei
                (fun σ ρ μ ν => ∑ c : Fin 4, E c Q * covDeriv13_4 g W_IK x c σ ρ μ ν)
                P R'' M₁ R' =
              ∑ c : Fin 4, E c Q *
                tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x c σ ρ μ ν) P R'' M₁ R' :=
            fun M₁ R'' => tensorFrame13_sum_slot E Ei
              (fun c σ ρ μ ν => covDeriv13_4 g W_IK x c σ ρ μ ν) Q P R'' M₁ R'
          simp_rw [hcW_eq]; exact hcW_sum_le Q P R'
        have a4 : |tensorFrame11 E Ei
            (fun σ ν => ∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * V ρ *
              endomorphAct13_4 M_Q (riemann4 g) x σ ρ μ ν) P R'| ≤ 64 * C_geom * SU := by
          refine (tr_bound_W1W2_13 hEmul zero_le_one hV_bd hV_bd _ P R').trans ?_
          rw [one_mul, one_mul]
          have hMQ_le : (∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei (M_Q x) P' Q'|) ≤ SU := by
            have heq_M : ∀ P' Q' : Fin 4,
                tensorFrame11 E Ei (M_Q x) P' Q' =
                tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g B_IK x c σ b) P' Q Q' :=
              fun P' Q' => tensorFrame11_sum_slot E Ei
                (fun σ c b => covDeriv11_4 g B_IK x c σ b) P' Q Q'
            simp_rw [heq_M]
            refine le_trans (Finset.sum_le_sum fun P' _ =>
              Finset.single_le_sum
                (f := fun Q'' => ∑ R'',
                  |tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g B_IK x c σ b) P' Q'' R''|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ Q))
              hb2_le
          refine (Finset.sum_le_sum (g := fun _ : Fin 4 => ∑ _ : Fin 4, (4 * C_geom * SU))
            fun M₁ _ => Finset.sum_le_sum fun R'' _ =>
              (abs_tensorFrame13_endomorphAct_le_tr hEmul hCg_nn (M_Q x) (riemann4 g x) hR0_bd
                P R'' M₁ R').trans
                (mul_le_mul_of_nonneg_left hMQ_le (by positivity))).trans ?_
          simp; ring_nf; exact le_rfl
        have a5 : |tensorFrame11 E Ei
            (fun σ ν => ∑ μ : Fin 4, ∑ ρ : Fin 4, V μ * V ρ *
              endomorphAct13_4 B_IK dR_Q x σ ρ μ ν) P R'| ≤ 64 * C_geom * SU := by
          refine (tr_bound_W1W2_13 hEmul zero_le_one hV_bd hV_bd _ P R').trans ?_
          rw [one_mul, one_mul]
          have hdRQ_bd : ∀ P' Q' R'' T'' : Fin 4,
              |tensorFrame13 E Ei (dR_Q x) P' Q' R'' T''| ≤ C_geom := fun P' Q' R'' T'' => by
            rw [tensorFrame13_sum_slot E Ei
              (fun c σ ρ μ ν => covDeriv13_4 g (riemann4 g) x c σ ρ μ ν)]
            exact hdR0_bd Q P' Q' R'' T''
          refine (Finset.sum_le_sum (g := fun _ : Fin 4 => ∑ _ : Fin 4, (4 * C_geom * SU))
            fun M₁ _ => Finset.sum_le_sum fun R'' _ =>
              (abs_tensorFrame13_endomorphAct_le_tr hEmul hCg_nn (B_IK x) (dR_Q x) hdRQ_bd
                P R'' M₁ R').trans
                (mul_le_mul_of_nonneg_left hb1_le (by positivity))).trans ?_
          simp; ring_nf; exact le_rfl
        refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
        refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
        refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
        linarith
      have b1 : |2 * tensorFrame12 E Ei
          (fun σ c ν => ∑ μ : Fin 4, D2 c ν μ * (r_star * Bdot_IK x σ μ)) P Q R'| ≤
          2 * C_geom * SU := by
        rw [abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (((tr_bound_D2_slots hEmul hCg_nn hD2_bd).1 _ P Q R').trans
            (mul_le_mul_of_nonneg_left hb3_le hCg_nn)) two_pos.le
      have b2 : |2 * tensorFrame12 E Ei
          (fun σ c ν => ∑ μ : Fin 4, D1 ν μ * (r_star * covDeriv11_4 g Bdot_IK x c σ μ)) P Q R'| ≤
          2 * C_geom * SU := by
        rw [abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (((tr_bound_D1_slots_12 hEmul hCg_nn hD1_bd P Q R').2).trans
            (mul_le_mul_of_nonneg_left hb4_le hCg_nn)) two_pos.le
      have b3 : |tensorFrame12 E Ei
          (fun σ c ν => ∑ μ : Fin 4, D1 c μ * (r_star * covDeriv11_4 g Bdot_IK x μ σ ν)) P Q R'| ≤
          C_geom * SU :=
        ((tr_bound_D1_slots_12 hEmul hCg_nn hD1_bd P Q R').1).trans
          (mul_le_mul_of_nonneg_left hb4_le hCg_nn)
      have b4 : |tensorFrame12 E Ei
          (fun σ c ν => ∑ μ : Fin 4, V μ *
            ((∑ lam : Fin 4, R0 σ lam μ c * (r_star * Bdot_IK x lam ν)) -
             (∑ lam : Fin 4, R0 lam ν μ c * (r_star * Bdot_IK x σ lam)))) P Q R'| ≤
          8 * C_geom * SU :=
        (tr_bound_ricci_comm_11 hEmul hCg_nn hV_bd hR0_bd
          (fun s d => r_star * Bdot_IK x s d) P Q R').trans
          (mul_le_mul_of_nonneg_left hb3_le (by positivity))
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
      refine (add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl).trans ?_
      linarith
    have hsum4 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
        |tensorFrame12 E Ei
          (fun σ c ν => r_star * ∑ α : Fin 4, L₀ x α *
            covDeriv12_4 g (fun z s a l => r_star * covDeriv11_4 g Bdot_IK z a s l) x α σ c ν)
          P Q R'|) ≤
        (8192 * C_geom ^ 2 + 9024 * C_geom) * SU + (128 * C_geom) * SW + 64 * SdW := by
      refine (Finset.sum_le_sum
        (g := fun _ : Fin 4 => ∑ _ : Fin 4, ∑ _ : Fin 4,
          ((128 * C_geom ^ 2 + 141 * C_geom) * SU + (2 * C_geom) * SW + SdW))
        fun P _ => Finset.sum_le_sum fun Q _ =>
          Finset.sum_le_sum fun R' _ => hpt4 P Q R').trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring_nf; exact le_rfl
    exact hdom (8192 * C_geom ^ 2 + 9024 * C_geom) (128 * C_geom) 64
      hsum4 (by linarith) (by linarith) (by linarith)
  · -- Block 5: r_star * ∇_{L₀} P_IK
    have hpt5 : ∀ P Q R' : Fin 4,
        |tensorFrame12 E Ei
          (fun σ b α => r_star * ∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g P_IK x μ σ b α) P Q R'| ≤
          17 * C_geom * SU + 2 * SW := by
      intro P Q R'
      have heq : (fun σ b α => r_star * ∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g P_IK x μ σ b α) =
          fun σ b α =>
            (2 * (∑ μ : Fin 4, V μ * W_IK x σ b μ α) +
             2 * (∑ μ : Fin 4, ∑ lam : Fin 4, V μ *
               (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam))) -
            (∑ μ : Fin 4, D1 α μ * P_IK x σ b μ) := by
        ext σ b α
        have h5 := hode_P x hxU σ b α
        have h5' : r_star * (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g P_IK x μ σ b α) =
            2 * r_star * (∑ μ : Fin 4, L₀ x μ * W_IK x σ b μ α) +
            2 * r_star * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ x μ *
              (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam)) -
            r_star * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * P_IK x σ b μ) := by
          dsimp only [P_IK, W_IK, B_IK, R0] at h5 ⊢; linear_combination 2 * r_star * h5
        rw [h5']
        have p1 : 2 * r_star * (∑ μ : Fin 4, L₀ x μ * W_IK x σ b μ α) =
            2 * ∑ μ : Fin 4, V μ * W_IK x σ b μ α := by
          dsimp only [V]; rw [mul_assoc, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun μ _ => by ring
        have p2 : 2 * r_star * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ x μ *
            (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam)) =
            2 * ∑ μ : Fin 4, ∑ lam : Fin 4, V μ *
              (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam) := by
          dsimp only [V]; rw [mul_assoc, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun μ _ => ?_
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun lam _ => by ring
        have p3 : r_star * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * P_IK x σ b μ) =
            ∑ μ : Fin 4, D1 α μ * P_IK x σ b μ := by
          dsimp only [D1]; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by ring
        linear_combination p1 + p2 - p3
      rw [heq, tensorFrame12_sub_tr, tensorFrame12_add_tr,
        tensorFrame12_smul_tr, tensorFrame12_smul_tr]
      have t1 : |2 * tensorFrame12 E Ei (fun σ b α => ∑ μ : Fin 4, V μ * W_IK x σ b μ α) P Q R'| ≤
          2 * SW := by
        rw [abs_mul, abs_of_pos two_pos]
        refine mul_le_mul_of_nonneg_left
          ((tr_bound_curl_W_12 hEmul hV_bd (W_IK x) P Q R').trans ?_) two_pos.le
        rw [one_mul]
        exact hW_curl_le P Q R'
      have t2 : |2 * tensorFrame12 E Ei
          (fun σ b α => ∑ μ : Fin 4, ∑ lam : Fin 4, V μ *
            (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam)) P Q R'| ≤
          16 * C_geom * SU := by
        rw [abs_mul, abs_of_pos two_pos]
        have hb := (tr_bound_curl_BR_12 hEmul zero_le_one hCg_nn hV_bd hR0_bd (B_IK x) P Q R').trans
          (mul_le_mul_of_nonneg_left hb1_le (by positivity))
        linarith
      have t3 : |tensorFrame12 E Ei (fun σ b α => ∑ μ : Fin 4, D1 α μ * P_IK x σ b μ) P Q R'| ≤
          C_geom * SU :=
        ((tr_bound_D1_slots_12 hEmul hCg_nn hD1_bd P Q R').2).trans
          (mul_le_mul_of_nonneg_left hb5_le hCg_nn)
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith
    have hsum5 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
        |tensorFrame12 E Ei
          (fun σ b α => r_star * ∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g P_IK x μ σ b α) P Q R'|) ≤
        1088 * C_geom * SU + 128 * SW := by
      refine (Finset.sum_le_sum
        (g := fun _ : Fin 4 => ∑ _ : Fin 4, ∑ _ : Fin 4, (17 * C_geom * SU + 2 * SW))
        fun P _ => Finset.sum_le_sum fun Q _ =>
          Finset.sum_le_sum fun R' _ => hpt5 P Q R').trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring_nf; exact le_rfl
    exact hdom (1088 * C_geom) 128 0 (by linarith [hsum5]) (by linarith) (by linarith)
      (by positivity)
  · -- Block 6: r_star * ∇_{L₀} (∇ P_IK)
    have hpt6 : ∀ P Q R' T' : Fin 4,
        |tensorFrame13 E Ei
          (fun σ c b α => r_star * ∑ μ : Fin 4, L₀ x μ *
            covDeriv13_4 g (fun z s d l a => covDeriv12_4 g P_IK z d s l a) x μ σ c b α)
          P Q R' T'| ≤
          (16 * C_geom ^ 2 + 47 * C_geom) * SU + (2 * C_geom) * SW + 2 * SdW := by
      intro P Q R' T'
      let F_P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun c σ b α =>
        2 * (∑ μ : Fin 4, (D1 c μ * W_IK x σ b μ α + V μ * covDeriv13_4 g W_IK x c σ b μ α)) +
        2 * (∑ μ : Fin 4, ∑ lam : Fin 4,
          (D1 c μ * (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam) +
           V μ * (covDeriv11_4 g B_IK x c lam μ * R0 σ b lam α +
                  covDeriv11_4 g B_IK x c lam α * R0 σ b μ lam) +
           V μ * (B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
                  B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam)))
      have heq : (fun σ c b α => r_star * ∑ μ : Fin 4, L₀ x μ *
          covDeriv13_4 g (fun z s d l a => covDeriv12_4 g P_IK z d s l a) x μ σ c b α) =
          fun σ c b α =>
            (((F_P c σ b α -
               (∑ μ : Fin 4, D2 c α μ * P_IK x σ b μ)) -
              (∑ μ : Fin 4, D1 α μ * covDeriv12_4 g P_IK x c σ b μ)) -
             (∑ μ : Fin 4, D1 c μ * covDeriv12_4 g P_IK x μ σ b α)) +
            (∑ μ : Fin 4, V μ *
              ((∑ lam : Fin 4, R0 σ lam μ c * P_IK x lam b α) -
               (∑ lam : Fin 4, R0 lam b μ c * P_IK x σ lam α) -
               (∑ lam : Fin 4, R0 lam α μ c * P_IK x σ b lam))) := by
        ext σ c b α
        have h6 := hode_dP c σ b α
        have h6' : r_star * (∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P_IK x μ c σ b α) =
            2 * r_star * (∑ μ : Fin 4,
              (covDerivVec10_4 g L₀ x c μ * W_IK x σ b μ α +
               L₀ x μ * covDeriv13_4 g W_IK x c σ b μ α)) +
            2 * r_star * (∑ μ : Fin 4, ∑ lam : Fin 4,
              (covDerivVec10_4 g L₀ x c μ *
                (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam) +
               L₀ x μ *
                (covDeriv11_4 g B_IK x c lam μ * R0 σ b lam α +
                 B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
                 covDeriv11_4 g B_IK x c lam α * R0 σ b μ lam +
                 B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) -
            r_star * (∑ μ : Fin 4,
              (covDeriv2Vec10_4 g L₀ x c α μ * P_IK x σ b μ +
               covDerivVec10_4 g L₀ x α μ * covDeriv12_4 g P_IK x c σ b μ)) -
            r_star * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv12_4 g P_IK x μ σ b α) +
            r_star * (∑ μ : Fin 4, L₀ x μ *
              ((∑ lam : Fin 4, R0 σ lam μ c * P_IK x lam b α) -
               (∑ lam : Fin 4, R0 lam b μ c * P_IK x σ lam α) -
               (∑ lam : Fin 4, R0 lam α μ c * P_IK x σ b lam))) := by
          dsimp only [R0] at h6 ⊢; linear_combination 2 * r_star * h6
        change r_star * (∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P_IK x μ c σ b α) = _
        rw [h6']
        have p1 : 2 * r_star * (∑ μ : Fin 4,
              (covDerivVec10_4 g L₀ x c μ * W_IK x σ b μ α +
               L₀ x μ * covDeriv13_4 g W_IK x c σ b μ α)) =
            2 * ∑ μ : Fin 4,
              (D1 c μ * W_IK x σ b μ α + V μ * covDeriv13_4 g W_IK x c σ b μ α) := by
          dsimp only [D1, V]; rw [mul_assoc, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring
        have p2 : 2 * r_star * (∑ μ : Fin 4, ∑ lam : Fin 4,
              (covDerivVec10_4 g L₀ x c μ *
                (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam) +
               L₀ x μ *
                (covDeriv11_4 g B_IK x c lam μ * R0 σ b lam α +
                 B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
                 covDeriv11_4 g B_IK x c lam α * R0 σ b μ lam +
                 B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) =
            2 * ∑ μ : Fin 4, ∑ lam : Fin 4,
              (D1 c μ * (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam) +
               V μ * (covDeriv11_4 g B_IK x c lam μ * R0 σ b lam α +
                      covDeriv11_4 g B_IK x c lam α * R0 σ b μ lam) +
               V μ * (B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
                      B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam)) := by
          dsimp only [D1, V]; rw [mul_assoc, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun μ _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun lam _ => by ring
        have p3 : r_star * (∑ μ : Fin 4,
              (covDeriv2Vec10_4 g L₀ x c α μ * P_IK x σ b μ +
               covDerivVec10_4 g L₀ x α μ * covDeriv12_4 g P_IK x c σ b μ)) =
            (∑ μ : Fin 4, D2 c α μ * P_IK x σ b μ) +
            (∑ μ : Fin 4, D1 α μ * covDeriv12_4 g P_IK x c σ b μ) := by
          dsimp only [D2, D1]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have p4 : r_star * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv12_4 g P_IK x μ σ b α) =
            ∑ μ : Fin 4, D1 c μ * covDeriv12_4 g P_IK x μ σ b α := by
          dsimp only [D1]; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have p5 : r_star * (∑ μ : Fin 4, L₀ x μ *
              ((∑ lam : Fin 4, R0 σ lam μ c * P_IK x lam b α) -
               (∑ lam : Fin 4, R0 lam b μ c * P_IK x σ lam α) -
               (∑ lam : Fin 4, R0 lam α μ c * P_IK x σ b lam))) =
            ∑ μ : Fin 4, V μ *
              ((∑ lam : Fin 4, R0 σ lam μ c * P_IK x lam b α) -
               (∑ lam : Fin 4, R0 lam b μ c * P_IK x σ lam α) -
               (∑ lam : Fin 4, R0 lam α μ c * P_IK x σ b lam)) := by
          dsimp only [V]; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        dsimp only [F_P]
        linear_combination p1 + p2 - p3 - p4 + p5
      rw [heq, tensorFrame13_add_tr, tensorFrame13_sub_tr, tensorFrame13_sub_tr,
        tensorFrame13_sub_tr]
      -- Bound F_P via tensorFrame13_factor_slot1 into 5 pieces
      have hFP : |tensorFrame13 E Ei (fun σ c b α => F_P c σ b α) P Q R' T'| ≤
          (16 * C_geom ^ 2 + 32 * C_geom) * SU + (2 * C_geom) * SW + 2 * SdW := by
        rw [tensorFrame13_factor_slot1]
        let W_Q : Fin 4 → ℝ := fun μ => ∑ c : Fin 4, E c Q * D1 c μ
        have hWQ := d1_vec_coframe_le_tr hD1_bd Q
        let M_Q : Fin 4 → Fin 4 → ℝ := fun s l => ∑ c : Fin 4, E c Q * covDeriv11_4 g B_IK x c s l
        let dR_Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
          fun s r m n => ∑ c : Fin 4, E c Q * covDeriv13_4 g (riemann4 g) x c s r m n
        let cW_Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
          fun s r m n => ∑ c : Fin 4, E c Q * covDeriv13_4 g W_IK x c s r m n
        have hFP_split : (fun σ b α => ∑ c : Fin 4, E c Q * F_P c σ b α) =
            fun σ b α =>
              2 * (((∑ μ : Fin 4, W_Q μ * W_IK x σ b μ α) +
                    (∑ μ : Fin 4, V μ * cW_Q σ b μ α)) +
                   (((∑ μ : Fin 4, ∑ lam : Fin 4, W_Q μ *
                       (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam)) +
                     (∑ μ : Fin 4, ∑ lam : Fin 4, V μ *
                       (M_Q lam μ * R0 σ b lam α + M_Q lam α * R0 σ b μ lam))) +
                    (∑ μ : Fin 4, ∑ lam : Fin 4, V μ *
                      (B_IK x lam μ * dR_Q σ b lam α + B_IK x lam α * dR_Q σ b μ lam)))) := by
          ext σ b α
          dsimp only [F_P, W_Q, M_Q, dR_Q, cW_Q]
          have hs1 : (∑ c : Fin 4, E c Q *
              (2 * ∑ μ : Fin 4, (D1 c μ * W_IK x σ b μ α + V μ * covDeriv13_4 g W_IK x c σ b μ α))) =
              2 * ((∑ μ : Fin 4, (∑ c : Fin 4, E c Q * D1 c μ) * W_IK x σ b μ α) +
                ∑ μ : Fin 4, V μ * ∑ c : Fin 4, E c Q * covDeriv13_4 g W_IK x c σ b μ α) := by
            simp_rw [← mul_assoc (E _ Q) 2, mul_comm _ (2 : ℝ), mul_assoc (2 : ℝ)]
            rw [← Finset.mul_sum]; congr 1
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ => by ring
          have hs2 : (∑ c : Fin 4, E c Q *
              (2 * ∑ μ : Fin 4, ∑ lam : Fin 4,
                (D1 c μ * (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam) +
                 V μ * (covDeriv11_4 g B_IK x c lam μ * R0 σ b lam α +
                        covDeriv11_4 g B_IK x c lam α * R0 σ b μ lam) +
                 V μ * (B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
                        B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam)))) =
              2 * (((∑ μ : Fin 4, ∑ lam : Fin 4, (∑ c : Fin 4, E c Q * D1 c μ) *
                      (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam)) +
                    (∑ μ : Fin 4, ∑ lam : Fin 4, V μ *
                      ((∑ c : Fin 4, E c Q * covDeriv11_4 g B_IK x c lam μ) * R0 σ b lam α +
                       (∑ c : Fin 4, E c Q * covDeriv11_4 g B_IK x c lam α) * R0 σ b μ lam))) +
                   (∑ μ : Fin 4, ∑ lam : Fin 4, V μ *
                     (B_IK x lam μ * (∑ c : Fin 4, E c Q * covDeriv13_4 g (riemann4 g) x c σ b lam α) +
                      B_IK x lam α * (∑ c : Fin 4, E c Q * covDeriv13_4 g (riemann4 g) x c σ b μ lam)))) := by
            simp_rw [← mul_assoc (E _ Q) 2, mul_comm _ (2 : ℝ), mul_assoc (2 : ℝ)]
            rw [← Finset.mul_sum]; congr 1
            trans (∑ μ : Fin 4, ∑ lam : Fin 4, ∑ c : Fin 4, E c Q *
              (D1 c μ * (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam) +
               V μ * (covDeriv11_4 g B_IK x c lam μ * R0 σ b lam α +
                      covDeriv11_4 g B_IK x c lam α * R0 σ b μ lam) +
               V μ * (B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
                      B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam)))
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
            · simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun lam _ => ?_
              simp only [mul_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun c _ => by ring
          simp_rw [mul_add (E _ Q)]
          rw [Finset.sum_add_distrib, hs1, hs2, ← mul_add]
        rw [hFP_split, tensorFrame12_smul_tr, abs_mul, abs_of_pos two_pos,
          tensorFrame12_add_tr, tensorFrame12_add_tr, tensorFrame12_add_tr, tensorFrame12_add_tr]
        have p1 : |tensorFrame12 E Ei (fun σ b α => ∑ μ : Fin 4, W_Q μ * W_IK x σ b μ α) P R' T'| ≤
            C_geom * SW := by
          refine (tr_bound_curl_W_12 hEmul hWQ (W_IK x) P R' T').trans ?_
          exact mul_le_mul_of_nonneg_left (hW_curl_le P R' T') hCg_nn
        have p2 : |tensorFrame12 E Ei (fun σ b α => ∑ μ : Fin 4, V μ * cW_Q σ b μ α) P R' T'| ≤
            SdW := by
          refine (tr_bound_curl_W_12 hEmul hV_bd cW_Q P R' T').trans ?_
          rw [one_mul]
          have hcW_eq : ∀ M₁ : Fin 4,
              tensorFrame13 E Ei cW_Q P R' M₁ T' =
              ∑ c : Fin 4, E c Q *
                tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x c σ ρ μ ν) P R' M₁ T' :=
            fun M₁ => tensorFrame13_sum_slot E Ei
              (fun c σ ρ μ ν => covDeriv13_4 g W_IK x c σ ρ μ ν) Q P R' M₁ T'
          simp_rw [hcW_eq]
          refine le_trans (Finset.sum_le_sum fun M₁ _ =>
            Finset.single_le_sum
              (f := fun R'' => |∑ c : Fin 4, E c Q *
                tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g W_IK x c σ ρ μ ν) P R'' M₁ T'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ R')) (hcW_sum_le Q P T')
        have p3 : |tensorFrame12 E Ei
            (fun σ b α => ∑ μ : Fin 4, ∑ lam : Fin 4, W_Q μ *
              (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam)) P R' T'| ≤
            8 * C_geom ^ 2 * SU := by
          have hb := (tr_bound_curl_BR_12 hEmul hCg_nn hCg_nn hWQ hR0_bd (B_IK x) P R' T').trans
            (mul_le_mul_of_nonneg_left hb1_le (by positivity))
          have hrr : 8 * C_geom * C_geom * SU = 8 * C_geom ^ 2 * SU := by ring
          rwa [hrr] at hb
        have p4 : |tensorFrame12 E Ei
            (fun σ b α => ∑ μ : Fin 4, ∑ lam : Fin 4, V μ *
              (M_Q lam μ * R0 σ b lam α + M_Q lam α * R0 σ b μ lam)) P R' T'| ≤
            8 * C_geom * SU := by
          have hMQ_le : (∑ P' : Fin 4, ∑ Q' : Fin 4, |tensorFrame11 E Ei M_Q P' Q'|) ≤ SU := by
            have heq_M : ∀ P' Q' : Fin 4,
                tensorFrame11 E Ei M_Q P' Q' =
                tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g B_IK x c σ b) P' Q Q' :=
              fun P' Q' => tensorFrame11_sum_slot E Ei
                (fun σ c b => covDeriv11_4 g B_IK x c σ b) P' Q Q'
            simp_rw [heq_M]
            exact le_trans (Finset.sum_le_sum fun P' _ =>
              Finset.single_le_sum
                (f := fun Q'' => ∑ R'',
                  |tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g B_IK x c σ b) P' Q'' R''|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ Q)) hb2_le
          have hb := (tr_bound_curl_BR_12 hEmul zero_le_one hCg_nn hV_bd hR0_bd M_Q P R' T').trans
            (mul_le_mul_of_nonneg_left hMQ_le (by positivity))
          linarith
        have p5 : |tensorFrame12 E Ei
            (fun σ b α => ∑ μ : Fin 4, ∑ lam : Fin 4, V μ *
              (B_IK x lam μ * dR_Q σ b lam α + B_IK x lam α * dR_Q σ b μ lam)) P R' T'| ≤
            8 * C_geom * SU := by
          have hdRQ_bd : ∀ P' Q' R'' T'' : Fin 4,
              |tensorFrame13 E Ei dR_Q P' Q' R'' T''| ≤ C_geom := fun P' Q' R'' T'' => by
            rw [tensorFrame13_sum_slot E Ei
              (fun c σ ρ μ ν => covDeriv13_4 g (riemann4 g) x c σ ρ μ ν)]
            exact hdR0_bd Q P' Q' R'' T''
          have hb := (tr_bound_curl_BR_12 hEmul zero_le_one hCg_nn hV_bd hdRQ_bd (B_IK x) P R' T').trans
            (mul_le_mul_of_nonneg_left hb1_le (by positivity))
          linarith
        have habs_tot :
            |((tensorFrame12 E Ei (fun σ b α => ∑ μ, W_Q μ * W_IK x σ b μ α) P R' T' +
               tensorFrame12 E Ei (fun σ b α => ∑ μ, V μ * cW_Q σ b μ α) P R' T') +
              ((tensorFrame12 E Ei (fun σ b α => ∑ μ, ∑ lam, W_Q μ *
                  (B_IK x lam μ * R0 σ b lam α + B_IK x lam α * R0 σ b μ lam)) P R' T' +
                tensorFrame12 E Ei (fun σ b α => ∑ μ, ∑ lam, V μ *
                  (M_Q lam μ * R0 σ b lam α + M_Q lam α * R0 σ b μ lam)) P R' T') +
               tensorFrame12 E Ei (fun σ b α => ∑ μ, ∑ lam, V μ *
                  (B_IK x lam μ * dR_Q σ b lam α + B_IK x lam α * dR_Q σ b μ lam)) P R' T'))| ≤
            (8 * C_geom ^ 2 + 16 * C_geom) * SU + C_geom * SW + SdW := by
          refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
          refine (add_le_add le_rfl (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
          linarith
        linarith
      have q1 : |tensorFrame13 E Ei (fun σ c b α => ∑ μ : Fin 4, D2 c α μ * P_IK x σ b μ)
          P Q R' T'| ≤ C_geom * SU :=
        ((tr_bound_D2_slots hEmul hCg_nn hD2_bd).2 (P_IK x) P Q R' T').trans
          (mul_le_mul_of_nonneg_left hb5_le hCg_nn)
      have q2 : |tensorFrame13 E Ei
          (fun σ c b α => ∑ μ : Fin 4, D1 α μ * covDeriv12_4 g P_IK x c σ b μ) P Q R' T'| ≤
          C_geom * SU :=
        ((tr_bound_D1_slots_13 hEmul hCg_nn hD1_bd P Q R' T').1).trans
          (mul_le_mul_of_nonneg_left hb6_le hCg_nn)
      have q3 : |tensorFrame13 E Ei
          (fun σ c b α => ∑ μ : Fin 4, D1 c μ * covDeriv12_4 g P_IK x μ σ b α) P Q R' T'| ≤
          C_geom * SU :=
        ((tr_bound_D1_slots_13 hEmul hCg_nn hD1_bd P Q R' T').2).trans
          (mul_le_mul_of_nonneg_left hb6_le hCg_nn)
      have q4 : |tensorFrame13 E Ei
          (fun σ c b α => ∑ μ : Fin 4, V μ *
            ((∑ lam : Fin 4, R0 σ lam μ c * P_IK x lam b α) -
             (∑ lam : Fin 4, R0 lam b μ c * P_IK x σ lam α) -
             (∑ lam : Fin 4, R0 lam α μ c * P_IK x σ b lam))) P Q R' T'| ≤
          12 * C_geom * SU :=
        (tr_bound_ricci_comm_12 hEmul hCg_nn hV_bd hR0_bd (P_IK x) P Q R' T').trans
          (mul_le_mul_of_nonneg_left hb5_le (by positivity))
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
      refine (add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl).trans ?_
      linarith
    have hsum6 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
        |tensorFrame13 E Ei
          (fun σ c b α => r_star * ∑ μ : Fin 4, L₀ x μ *
            covDeriv13_4 g (fun z s d l a => covDeriv12_4 g P_IK z d s l a) x μ σ c b α)
          P Q R' T'|) ≤
        (4096 * C_geom ^ 2 + 12032 * C_geom) * SU + (512 * C_geom) * SW + 512 * SdW := by
      refine (Finset.sum_le_sum
        (g := fun _ : Fin 4 => ∑ _ : Fin 4, ∑ _ : Fin 4, ∑ _ : Fin 4,
          ((16 * C_geom ^ 2 + 47 * C_geom) * SU + (2 * C_geom) * SW + 2 * SdW))
        fun P _ => Finset.sum_le_sum fun Q _ =>
          Finset.sum_le_sum fun R' _ => Finset.sum_le_sum fun T' _ => hpt6 P Q R' T').trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring_nf; exact le_rfl
    exact hdom (4096 * C_geom ^ 2 + 12032 * C_geom) (512 * C_geom) 512
      hsum6 (by linarith) (by linarith) (by linarith)

/-! ## Section 3B: Integrated `(φ, ψ)`-`L²` Radial Derivative Bound on All `480` Transport Profiles -/

lemma collarTransportSumAbs4_eq_sum_idx
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) (ψ : ℝ) :
    collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r q ψ =
      ∑ tidx : TransportIdx4, |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r q ψ| := by
  unfold collarTransportSumAbs4
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have s2 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (Q, P, R'))) r q ψ|) =
      ∑ Q : Fin 4, ∑ P : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (Q, P, R'))) r q ψ| :=
    Finset.sum_comm
  have s4 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Q, P, R'))))) r q ψ|) =
      ∑ Q : Fin 4, ∑ P : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Q, P, R'))))) r q ψ| :=
    Finset.sum_comm
  have s6 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Q, P, R', T')))))) r q ψ|) =
      ∑ Q : Fin 4, ∑ P : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Q, P, R', T')))))) r q ψ| :=
    Finset.sum_comm
  rw [s2, s4, s6]
  ring

lemma collarWeylSumAbs4_eq_sum_idx
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) (ψ : ℝ) :
    collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r q ψ =
      ∑ idx' : WaveIdx4, |collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r q ψ| := by
  unfold collarWeylSumAbs4 collarWeylRaw4
  simp only [WaveIdx4, Fintype.sum_prod_type]

lemma collarCovWeylSumAbs4_eq_sum_idx
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (r : ℝ) (q : Vec3) (ψ : ℝ) :
    collarCovWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r q ψ =
      ∑ fidx : Fin 4 × WaveIdx4,
        |covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r q ψ
          fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2| := by
  unfold collarCovWeylSumAbs4 covWeylPhase4
  simp only [WaveIdx4, Fintype.sum_prod_type]

/-- Pointwise radial derivative bound on `|(U_tr j).ut t y φ ψ|` across all `480` transport
profiles (`0 sorry`). -/
lemma collarTransportProfile_ut_pointwise_le
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {σ_side Ω_rot a₀ r₀ r_reg r_geom C_chart C_geom b b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1)
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_lt : r_reg ≤ r₀)
    (hrg_le : r_geom ≤ r_reg / 27)
    (hCc : 1 ≤ C_chart) (hCg : 1 ≤ C_geom)
    (hb_rg : Real.exp b ≤ r_geom / 2)
    (hb_ext : b + 1 / 2 < b_ext)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 4, ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β = 0)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hChart : ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
      ∀ (ψ : ℝ) (k : Fin 3) (σ_s : Bool) {z_base : Vec4}, z_base ∈ dilationBaseSlice4 →
        let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
        let g_pb := pullbackSym2_4 Ξ g
        let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
        ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4 ∧
        MapsTo Ξ dilationBox4 U ∧
        (∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0) ∧
        Ξ z_base = Ψ₀ r_star (rotZ3 ψ q) ∧
        jacobianMat4 Ξ z_base =
          collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ *
            sphereGraphAdapterMat4 a₀ k σ_s z_base ∧
        (∀ c_pb a b : Fin 4,
          |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
          |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
          |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
          |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart) ∧
        (∀ s a b : Fin 4, |christoffel4 g_pb z_base s a b| ≤ C_chart) ∧
        (∀ s r m n : Fin 4, |riemann4 g_pb z_base s r m n| ≤ C_chart) ∧
        (∀ c_pb s r m n : Fin 4,
          |covDeriv13_4 g_pb (riemann4 g_pb) z_base c_pb s r m n| ≤ C_chart))
    (hBg : ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
      ∀ {q : Vec3}, q ∈ unitSphere2 → ∀ (ψ : ℝ),
        let x := ΦZ ψ (Ψ₀ r_star q)
        let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
        let Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
        (E * Ei = 1 ∧ Ei * E = 1) ∧
        (∀ E_i A' B' C' : Fin 4,
          |tensorFrame13 E Ei (riemann4 g x) E_i A' B' C'| ≤ C_geom) ∧
        (∀ F_i E_i A' B' C' : Fin 4,
          |∑ α : Fin 4, E α F_i *
            tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g (riemann4 g) x α σ ρ μ ν)
              E_i A' B' C'| ≤ C_geom) ∧
        (∀ A' : Fin 4, ∑ σ : Fin 4, Ei A' σ * (r_star * L₀ x σ) = padVec3_4 q A') ∧
        (∀ A' B' : Fin 4,
          |∑ α : Fin 4, ∑ σ : Fin 4,
            E α A' * Ei B' σ * (r_star * covDerivVec10_4 g L₀ x α σ)| ≤ C_geom) ∧
        (∀ C_i A' B' : Fin 4,
          |∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            E β C_i * E α A' * Ei B' σ * (r_star * covDeriv2Vec10_4 g L₀ x β α σ)| ≤ C_geom))
    (hFU_C1 : ∀ j : Fin 480,
      ContDiffOn ℝ 1
        (fun p : DomVec3Phase =>
          collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j p.1 p.2.1 p.2.2)
        (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (U_tr : Fin 480 → UncutoffTransportProfile4D)
    (hU_def : ∀ j : Fin 480,
      U_tr j = mkUncutoffTransportProfile4D_of_C1Vec3Phase
        (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j)
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3 (hFU_C1 j))
    (j : Fin 480) {t : ℝ} (ht : t ≤ b) {y : ℝ} (hy_c : y ∈ Icc (-1 : ℝ) 1) (φ ψ : ℝ) :
    |(U_tr j).ut t y φ ψ| ≤
      (1 + (5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)) * (1 + 32768 * C_geom ^ 2)) *
        (collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀
          (σ_side * Real.exp t) (sphereChart2 y φ) ψ +
         collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀
          (σ_side * Real.exp t) (sphereChart2 y φ) ψ +
         collarCovWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀
          (σ_side * Real.exp t) (sphereChart2 y φ) ψ) := by
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  let K_pb : ℝ := 5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)
  let K_ode : ℝ := 32768 * C_geom ^ 2
  let K_pt : ℝ := 1 + K_pb * (1 + K_ode)
  have hKpb_nn : 0 ≤ K_pb := by dsimp only [K_pb]; positivity
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  let r_star : ℝ := σ_side * Real.exp t
  have hr_ne : r_star ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos t).ne'
  have hr_abs : |r_star| = Real.exp t := by
    dsimp only [r_star]; rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t)]
  have hexp_le_b : Real.exp t ≤ Real.exp b := Real.exp_le_exp.mpr ht
  have hr_le_rg2 : |r_star| ≤ r_geom / 2 := by rw [hr_abs]; exact le_trans hexp_le_b hb_rg
  have hrg_pos : 0 < r_geom := by linarith [Real.exp_pos t, hr_abs, hr_le_rg2]
  have hr_reg_pos : 0 < r_reg := by linarith
  have hr_mem_rg : r_star ∈ Icc (-r_geom) r_geom :=
    abs_le.mp (le_trans hr_le_rg2 (by linarith))
  have hr_le3 : |r_star| ≤ r_reg / 3 := le_trans hr_le_rg2 (by linarith)
  have hr_le_r0 : |r_star| ≤ r₀ / 2 := le_trans hr_le3 (by linarith)
  have hr_reg_mem : r_star ∈ Ioo (-r_reg) r_reg :=
    abs_lt.mp (lt_of_le_of_lt hr_le3 (by linarith))
  have hr_r0_mem : r_star ∈ Ioo (-r₀) r₀ :=
    ⟨by linarith [hr_reg_mem.1], by linarith [hr_reg_mem.2]⟩
  rcases contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA with
    ⟨hB_sm, hcovB_sm, hBdot_sm, hcovBdot_sm, hP_sm, hcovP_sm, _⟩
  let q : Vec3 := sphereChart2 y φ
  have hq_S2 : q ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_c φ
  have hq_shell : q ∈ openSphereShell3 := unitSphere2_subset_openSphereShell3 hq_S2
  rcases exists_sphereGraphChart_of_mem_unitSphere2 hq_S2 with ⟨k, σ_s, ξ₁, ξ₂, hξ, hq_eq⟩
  let z_base : Vec4 := mkVec4 0 1 ξ₁ ξ₂
  have hzb : z_base ∈ dilationBaseSlice4 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [z_base, mkVec4, hξ]
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hzb_q : sphereGraphChart k σ_s (z_base 2) (z_base 3) = q := by
    simpa [z_base, mkVec4] using hq_eq
  have hξ78 : ξ₁ ^ 2 + ξ₂ ^ 2 < 7 / 8 := lt_of_le_of_lt hξ (by norm_num)
  have hws_box : ∀ {s : ℝ}, s ∈ Ioo (-1 / 4 : ℝ) (1 / 4) →
      mkVec4 0 (Real.exp s) ξ₁ ξ₂ ∈ dilationBox4 := by
    intro s hs
    have he1 : 1 / 2 < Real.exp s := by linarith [Real.add_one_le_exp s, hs.1]
    have he2 : Real.exp s < 3 / 2 := by
      have hm : 3 / 4 < Real.exp (-s) := by linarith [Real.add_one_le_exp (-s), hs.2]
      have hprod : Real.exp s * Real.exp (-s) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos s]
    exact ⟨by simp [mkVec4], ⟨by simpa [mkVec4] using he1, by simpa [mkVec4] using he2⟩,
      by simpa [mkVec4] using hξ78⟩
  change |(U_tr j).ut t y φ ψ| ≤ K_pt *
    (collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ +
     collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ +
     collarCovWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ)
  have hut_eq : (U_tr j).ut t y φ ψ =
      fderiv ℝ
        (fun p : DomVec3Phase =>
          collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j p.1 p.2.1 p.2.2)
        (t, q, ψ) ((1 : ℝ), (0 : Vec3), (0 : ℝ)) := by
    have hm := (mkUncutoffTransportProfile4D_of_C1Vec3Phase_on_collar
      (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j)
      hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
      (hFU_C1 j) ht hy_c φ ψ).2
    rw [hU_def j]; exact hm
  rw [hut_eq]
  rcases hChart hr_mem_rg hr_ne ψ k σ_s hzb with
    ⟨hΞ_sm, hΞ_maps, hJ_det, hΞ_zb0, hJ_zb0, hD_bd, hΓ_bd, _, _⟩
  set Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
  have hΞ_zb : Ξ z_base = Ψ₀ r_star (rotZ3 ψ q) := by
    simpa only [Ξ, hzb_q] using hΞ_zb0
  have hLpb_zb : pullbackVec4 Ξ (fun z => r_star • L₀ z) z_base =
      mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z_base 2) (z_base 3) 2) ^ 2))⁻¹)
        0 0 := by
    have hdet_zb : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ (r_star * z_base 1)
        (sphereGraphChart k σ_s (z_base 2) (z_base 3))).det ≠ 0 := by
      rw [hzb.2.1, mul_one, hzb_q]; exact hdet_M r_star hr_reg_mem q (hS2_O hq_S2)
    exact (jacobianMat4_and_pullbackVec4_collarBoostDilation4_eq (Ω_rot := Ω_rot)
      hOpenU hOpen_S2 hS2_S2 ha₀ hr₀ hL₀_sm hL₀_T hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
      hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 k σ_s ψ hr_ne hr_le_r0).2.2 z_base hzb_box hdet_zb
  have hcurve_fact : ∀ {s : ℝ}, s ∈ Ioo (-1 / 4 : ℝ) (1 / 4) →
      let w := mkVec4 0 (Real.exp s) ξ₁ ξ₂
      let r_s := σ_side * Real.exp (t + s)
      Ξ w = Ψ₀ r_s (rotZ3 ψ q) ∧
      jacobianMat4 Ξ w = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_s q ψ *
        sphereGraphAdapterMat4 a₀ k σ_s w ∧
      (jacobianMat4 Ξ w)⁻¹ = (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ *
        collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_s q ψ := by
    intro s hs
    have hbd := boostDilation_z0_zero_frame_eq (Ω_rot := Ω_rot)
      hOpenU hOpen_S2 hO_sub hS2_O hrot_S2 hrot_O ha₀ hr₀ hr_lt hL₀_sm hL₀_T
      hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen
      hFlows hΓ_bds hΓ_ΦZ hΓ_nhek hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M
      k σ_s ψ hr_ne hr_le3 (hws_box hs) (by simp [mkVec4])
    have hrs_eq : r_star * (mkVec4 0 (Real.exp s) ξ₁ ξ₂) 1 = σ_side * Real.exp (t + s) := by
      dsimp only [r_star]; simp only [mkVec4_one, Real.exp_add]; ring
    have hqw_eq : sphereGraphChart k σ_s
        ((mkVec4 0 (Real.exp s) ξ₁ ξ₂) 2) ((mkVec4 0 (Real.exp s) ξ₁ ξ₂) 3) = q := by
      simpa [mkVec4] using hq_eq
    simpa only [Ξ, hrs_eq, hqw_eq] using hbd
  have hx_eq : ΦZ ψ (Ψ₀ r_star q) = Ψ₀ r_star (rotZ3 ψ q) :=
    hΨ₀_eq ψ r_star hr_r0_mem q (hS2_S2 hq_S2)
  have hx_U : Ψ₀ r_star (rotZ3 ψ q) ∈ U :=
    hΨ₀_U r_star hr_r0_mem (rotZ3 ψ q) (hrot_S2 ψ (hS2_S2 hq_S2))
  rcases hBg hr_mem_rg hr_ne hq_S2 ψ with
    ⟨hE_mul0, hR0_bd0, hdR0_bd0, hL0_frame0, hD1_bd0, hD2_bd0⟩
  dsimp only at hE_mul0 hR0_bd0 hdR0_bd0 hL0_frame0 hD1_bd0 hD2_bd0
  rw [hx_eq] at hR0_bd0 hdR0_bd0 hL0_frame0 hD1_bd0 hD2_bd0
  rcases collarTransport_ode_S1_pointwise_bound hOpenU ψ hCg hg hSymm hdet_g hZ hL₀_sm hA
    hL₀_geod hL₀_gauge hA_ode hq_S2 hx_U hE_mul0.1 hR0_bd0 hdR0_bd0 hL0_frame0
    hD1_bd0 hD2_bd0 with ⟨hode1, hode2, hode3, hode4, hode5, hode6⟩
  rcases collarTransportSumAbs4_blocks_le g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ with
    ⟨hSU_nn, hpt_all, hb1_le, hb2_le, hb3_le, hb4_le, hb5_le, hb6_le⟩
  have hSW_nn : 0 ≤ collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ := by
    rw [collarWeylSumAbs4_eq_sum_idx]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSdW_nn : 0 ≤ collarCovWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ := by
    rw [collarCovWeylSumAbs4_eq_sum_idx]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  set SU_ψ : ℝ := collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
  set SW_ψ : ℝ := collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
  set SdW_ψ : ℝ := collarCovWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
  have hSall_nn : 0 ≤ SU_ψ + SW_ψ + SdW_ψ := by linarith
  set E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
  set Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
  have hode1' : (∑ P : Fin 4, ∑ Q : Fin 4,
      |tensorFrame11 E Ei (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
        covDeriv11_4 g (ikDeformB4 g Z A_aux) (Ψ₀ r_star (rotZ3 ψ q)) α σ ν) P Q|) ≤
      K_ode * (SU_ψ + SW_ψ + SdW_ψ) := hode1
  have hode2' : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (fun σ c b => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
        covDeriv12_4 g (fun z s a l => covDeriv11_4 g (ikDeformB4 g Z A_aux) z a s l)
          (Ψ₀ r_star (rotZ3 ψ q)) α σ c b) P Q R'|) ≤
      K_ode * (SU_ψ + SW_ψ + SdW_ψ) := hode2
  have hode3' : (∑ P : Fin 4, ∑ Q : Fin 4,
      |tensorFrame11 E Ei (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
        covDeriv11_4 g (fun z s d => r_star * ikDeformBdot4 g Z L₀ A_aux z s d)
          (Ψ₀ r_star (rotZ3 ψ q)) α σ ν) P Q|) ≤
      K_ode * (SU_ψ + SW_ψ + SdW_ψ) := hode3
  have hode4' : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (fun σ c ν => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
        covDeriv12_4 g (fun z s a l => r_star * covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) z a s l)
          (Ψ₀ r_star (rotZ3 ψ q)) α σ c ν) P Q R'|) ≤
      K_ode * (SU_ψ + SW_ψ + SdW_ψ) := hode4
  have hode5' : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (fun σ b α => r_star * ∑ μ : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) μ *
        covDeriv12_4 g (ikCurlP4 g Z A_aux) (Ψ₀ r_star (rotZ3 ψ q)) μ σ b α) P Q R'|) ≤
      K_ode * (SU_ψ + SW_ψ + SdW_ψ) := hode5
  have hode6' : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (fun σ c b α => r_star * ∑ μ : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) μ *
        covDeriv13_4 g (fun z s d l a => covDeriv12_4 g (ikCurlP4 g Z A_aux) z d s l a)
          (Ψ₀ r_star (rotZ3 ψ q)) μ σ c b α) P Q R' T'|) ≤
      K_ode * (SU_ψ + SW_ψ + SdW_ψ) := hode6
  have hb3_pt : ∀ A' B' : Fin 4,
      |r_star * tensorFrame11 E Ei
        (ikDeformBdot4 g Z L₀ A_aux (Ψ₀ r_star (rotZ3 ψ q))) A' B'| ≤ SU_ψ :=
    fun A' B' => hpt_all (Sum.inr (Sum.inr (Sum.inl (A', B'))))
  have hb4_pt : ∀ C' A' B' : Fin 4,
      |r_star * tensorFrame12 E Ei
        (fun σ c b => covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux)
          (Ψ₀ r_star (rotZ3 ψ q)) c σ b) A' C' B'| ≤ SU_ψ :=
    fun C' A' B' => hpt_all (Sum.inr (Sum.inr (Sum.inr (Sum.inl (C', A', B')))))
  have hJ_zb : jacobianMat4 Ξ z_base = E * sphereGraphAdapterMat4 a₀ k σ_s z_base := by
    simpa only [Ξ, E, hzb_q] using hJ_zb0
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei := by
    have h0 := (hcurve_fact (s := 0) ⟨by norm_num, by norm_num⟩).2.2
    have hzb0 : mkVec4 0 (Real.exp 0) ξ₁ ξ₂ = z_base := by
      dsimp only [z_base]; rw [Real.exp_zero]
    have hr0 : σ_side * Real.exp (t + 0) = r_star := by
      dsimp only [r_star]; rw [add_zero]
    simpa only [hzb0, hr0, Ei] using h0
  have hC59 : 160 * C_chart ^ 5 * (1 + 2 * a₀ ^ 2) ≤ K_pb := by
    dsimp only [K_pb]
    have hp : C_chart ^ 5 ≤ C_chart ^ 9 := pow_le_pow_right₀ hCc (by omega)
    have ha_nn : 0 ≤ 1 + 2 * a₀ ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hp ha_nn
    linarith
  have hC79 : 1024 * C_chart ^ 7 * (1 + 2 * a₀ ^ 2) ≤ K_pb := by
    dsimp only [K_pb]
    have hp : C_chart ^ 7 ≤ C_chart ^ 9 := pow_le_pow_right₀ hCc (by omega)
    have ha_nn : 0 ≤ 1 + 2 * a₀ ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hp ha_nn
    linarith
  have hKpb_eq : 5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2) = K_pb := rfl
  have hKpt_eq : K_pt = 1 + K_pb * (1 + K_ode) := rfl
  have hD_bd1 : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart :=
    fun a b => hD_bd 1 a b
  have hzb_mk : mkVec4 0 1 ξ₁ ξ₂ = z_base := rfl
  clear hR0_bd0 hdR0_bd0 hL0_frame0 hD1_bd0 hD2_bd0 hpt_all hJ_zb0 hΞ_zb0
    hode1 hode2 hode3 hode4 hode5 hode6
  clear_value E Ei SU_ψ SW_ψ SdW_ψ Ξ K_pb K_ode K_pt
  have ht_lt : t < b_ext := lt_of_le_of_lt ht (by linarith)
  rcases hidx : transportIdxEquiv.symm j with
    ⟨A, B⟩ | ⟨⟨C_k, A, B⟩ | ⟨⟨A, B⟩ | ⟨⟨C_k, A, B⟩ | ⟨⟨A, B, C_k⟩ | ⟨F_k, A, B, C_k⟩⟩⟩⟩⟩
  · have hH_sm : ContDiffOn ℝ 1 (adapterPullback11 a₀ k σ_s Ξ (ikDeformB4 g Z A_aux) A B)
        dilationBox4 :=
      (contDiffOn_adapterPullback11 ha₀ k σ_s hΞ_sm hΞ_maps hJ_det hB_sm A B).of_le
        (by norm_cast)
    have hf_eq := fderiv_et_eq_pderiv4_one_of_exp_curve (hFU_C1 j) hH_sm ht_lt hq_shell ψ hξ78
      fun s hs _ => by
        rcases hcurve_fact hs with ⟨hΞw, hJw, hJiw⟩
        dsimp only [collarTransportProfile4]
        rw [hidx, unitSphereProj3_eq_self hq_S2]
        dsimp only [collarTransportRaw4]
        rw [← hΞw]
        exact ((adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s (hws_box hs) hJw hJiw).1
          (ikDeformB4 g Z A_aux) A B).symm
    rw [hf_eq, hzb_mk]
    have hpb := pderiv4_one_adapterPullback11_le (r_star := r_star) hOpenU hg hSymm hdet_g
      ha₀ hCc k σ_s hzb hΞ_sm hΞ_maps hJ_det hJ_zb hE_mul0 hLpb_zb hD_bd1 hΓ_bd hB_sm A B
    rw [hΞ_zb] at hpb
    have hsum_le :
        (∑ P : Fin 4, ∑ Q : Fin 4,
          |tensorFrame11 E Ei (ikDeformB4 g Z A_aux (Ψ₀ r_star (rotZ3 ψ q))) P Q|) +
        (∑ P : Fin 4, ∑ Q : Fin 4,
          |tensorFrame11 E Ei
            (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
              covDeriv11_4 g (ikDeformB4 g Z A_aux) (Ψ₀ r_star (rotZ3 ψ q)) α σ ν) P Q|) ≤
        (1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ) := by
      linarith [hb1_le, hode1']
    calc |pderiv4 1 (adapterPullback11 a₀ k σ_s Ξ (ikDeformB4 g Z A_aux) A B) z_base|
        ≤ K_pb * ((1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ)) :=
          hpb.trans (mul_le_mul hC59 hsum_le
            (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
            hKpb_nn)
      _ ≤ K_pt * (SU_ψ + SW_ψ + SdW_ψ) := by rw [hKpt_eq]; linarith [hSall_nn]
  · let S₂ : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun z σ c b => covDeriv11_4 g (ikDeformB4 g Z A_aux) z c σ b
    have hS₂_sm : ∀ σ c b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S₂ z σ c b) U :=
      fun σ c b => hcovB_sm c σ b
    have hH_sm : ContDiffOn ℝ 1 (adapterPullback12 a₀ k σ_s Ξ S₂ A C_k B) dilationBox4 :=
      (contDiffOn_adapterPullback12 ha₀ k σ_s hΞ_sm hΞ_maps hJ_det hS₂_sm A C_k B).of_le
        (by norm_cast)
    have hf_eq := fderiv_et_eq_pderiv4_one_of_exp_curve (hFU_C1 j) hH_sm ht_lt hq_shell ψ hξ78
      fun s hs _ => by
        rcases hcurve_fact hs with ⟨hΞw, hJw, hJiw⟩
        dsimp only [collarTransportProfile4]
        rw [hidx, unitSphereProj3_eq_self hq_S2]
        dsimp only [collarTransportRaw4]
        rw [← hΞw]
        exact ((adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s (hws_box hs) hJw hJiw).2.1
          S₂ A C_k B).symm
    rw [hf_eq, hzb_mk]
    have hpb := pderiv4_one_adapterPullback12_le (r_star := r_star) hOpenU hg hSymm hdet_g
      ha₀ hCc k σ_s hzb hΞ_sm hΞ_maps hJ_det hJ_zb hE_mul0 hLpb_zb hD_bd1 hΓ_bd hS₂_sm A C_k B
    rw [hΞ_zb] at hpb
    have hsum_le :
        (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
          |tensorFrame12 E Ei (S₂ (Ψ₀ r_star (rotZ3 ψ q))) P Q R'|) +
        (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
          |tensorFrame12 E Ei
            (fun σ ρ ν => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
              covDeriv12_4 g S₂ (Ψ₀ r_star (rotZ3 ψ q)) α σ ρ ν) P Q R'|) ≤
        (1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ) := by
      dsimp only [S₂]; linarith [hb2_le, hode2']
    calc |pderiv4 1 (adapterPullback12 a₀ k σ_s Ξ S₂ A C_k B) z_base|
        ≤ K_pb * ((1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ)) :=
          hpb.trans (mul_le_mul hC79 hsum_le
            (add_nonneg
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _))
            hKpb_nn)
      _ ≤ K_pt * (SU_ψ + SW_ψ + SdW_ψ) := by rw [hKpt_eq]; linarith [hSall_nn]
  · let M₃ : Vec4 → Fin 4 → Fin 4 → ℝ :=
      fun z s d => r_star * ikDeformBdot4 g Z L₀ A_aux z s d
    have hM₃_sm : ∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M₃ z s d) U :=
      fun s d => contDiffOn_const.mul (hBdot_sm s d)
    let H₀ : Vec4 → ℝ := adapterPullback11 a₀ k σ_s Ξ M₃ A B
    have hH₀_top : ContDiffOn ℝ (⊤ : ℕ∞) H₀ dilationBox4 :=
      contDiffOn_adapterPullback11 ha₀ k σ_s hΞ_sm hΞ_maps hJ_det hM₃_sm A B
    have hH_sm : ContDiffOn ℝ 1 (fun w : Vec4 => w 1 * H₀ w) dilationBox4 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn).mul hH₀_top).of_le
        (by norm_cast)
    have hf_eq := fderiv_et_eq_pderiv4_one_of_exp_curve (hFU_C1 j) hH_sm ht_lt hq_shell ψ hξ78
      fun s hs _ => by
        rcases hcurve_fact hs with ⟨hΞw, hJw, hJiw⟩
        dsimp only [collarTransportProfile4]
        rw [hidx, unitSphereProj3_eq_self hq_S2]
        dsimp only [collarTransportRaw4, H₀]
        rw [(adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s (hws_box hs) hJw hJiw).1 M₃ A B,
          hΞw]
        dsimp only [M₃]
        rw [tensorFrame11_smul_tr]
        simp only [mkVec4_one, r_star, Real.exp_add]
        ring
    rw [hf_eq, hzb_mk, pderiv4_one_w1_mul_eq hzb
      ((hH₀_top.contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt
        (by simp))]
    have hH₀_zb : |H₀ z_base| ≤ SU_ψ := by
      dsimp only [H₀]
      rw [(adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s hzb_box hJ_zb hJi_zb).1 M₃ A B,
        hΞ_zb]
      dsimp only [M₃]; rw [tensorFrame11_smul_tr]
      exact hb3_pt A B
    have hpb := pderiv4_one_adapterPullback11_le (r_star := r_star) hOpenU hg hSymm hdet_g
      ha₀ hCc k σ_s hzb hΞ_sm hΞ_maps hJ_det hJ_zb hE_mul0 hLpb_zb hD_bd1 hΓ_bd hM₃_sm A B
    rw [hΞ_zb] at hpb
    have hsum_le :
        (∑ P : Fin 4, ∑ Q : Fin 4,
          |tensorFrame11 E Ei (M₃ (Ψ₀ r_star (rotZ3 ψ q))) P Q|) +
        (∑ P : Fin 4, ∑ Q : Fin 4,
          |tensorFrame11 E Ei
            (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
              covDeriv11_4 g M₃ (Ψ₀ r_star (rotZ3 ψ q)) α σ ν) P Q|) ≤
        (1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ) := by
      dsimp only [M₃]; linarith [hb3_le, hode3']
    have hp1 : |pderiv4 1 H₀ z_base| ≤ K_pb * ((1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ)) :=
      hpb.trans (mul_le_mul hC59 hsum_le
        (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
        hKpb_nn)
    refine (abs_add_le _ _).trans ?_
    rw [hKpt_eq]; linarith
  · let S₄ : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun z s a l => r_star * covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) z a s l
    have hS₄_sm : ∀ s a l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S₄ z s a l) U :=
      fun s a l => contDiffOn_const.mul (hcovBdot_sm a s l)
    let H₀ : Vec4 → ℝ := adapterPullback12 a₀ k σ_s Ξ S₄ A C_k B
    have hH₀_top : ContDiffOn ℝ (⊤ : ℕ∞) H₀ dilationBox4 :=
      contDiffOn_adapterPullback12 ha₀ k σ_s hΞ_sm hΞ_maps hJ_det hS₄_sm A C_k B
    have hH_sm : ContDiffOn ℝ 1 (fun w : Vec4 => w 1 * H₀ w) dilationBox4 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn).mul hH₀_top).of_le
        (by norm_cast)
    have hf_eq := fderiv_et_eq_pderiv4_one_of_exp_curve (hFU_C1 j) hH_sm ht_lt hq_shell ψ hξ78
      fun s hs _ => by
        rcases hcurve_fact hs with ⟨hΞw, hJw, hJiw⟩
        dsimp only [collarTransportProfile4]
        rw [hidx, unitSphereProj3_eq_self hq_S2]
        dsimp only [collarTransportRaw4, H₀]
        rw [(adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s (hws_box hs) hJw hJiw).2.1
          S₄ A C_k B, hΞw]
        dsimp only [S₄]
        rw [tensorFrame12_smul_tr]
        simp only [mkVec4_one, r_star, Real.exp_add]
        ring
    rw [hf_eq, hzb_mk, pderiv4_one_w1_mul_eq hzb
      ((hH₀_top.contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt
        (by simp))]
    have hH₀_zb : |H₀ z_base| ≤ SU_ψ := by
      dsimp only [H₀]
      rw [(adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s hzb_box hJ_zb hJi_zb).2.1
        S₄ A C_k B, hΞ_zb]
      dsimp only [S₄]; rw [tensorFrame12_smul_tr]
      exact hb4_pt C_k A B
    have hpb := pderiv4_one_adapterPullback12_le (r_star := r_star) hOpenU hg hSymm hdet_g
      ha₀ hCc k σ_s hzb hΞ_sm hΞ_maps hJ_det hJ_zb hE_mul0 hLpb_zb hD_bd1 hΓ_bd hS₄_sm A C_k B
    rw [hΞ_zb] at hpb
    have hsum_le :
        (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
          |tensorFrame12 E Ei (S₄ (Ψ₀ r_star (rotZ3 ψ q))) P Q R'|) +
        (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
          |tensorFrame12 E Ei
            (fun σ ρ ν => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
              covDeriv12_4 g S₄ (Ψ₀ r_star (rotZ3 ψ q)) α σ ρ ν) P Q R'|) ≤
        (1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ) := by
      dsimp only [S₄]; linarith [hb4_le, hode4']
    have hp1 : |pderiv4 1 H₀ z_base| ≤ K_pb * ((1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ)) :=
      hpb.trans (mul_le_mul hC79 hsum_le
        (add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _))
        hKpb_nn)
    refine (abs_add_le _ _).trans ?_
    rw [hKpt_eq]; linarith
  · have hH_sm : ContDiffOn ℝ 1 (adapterPullback12 a₀ k σ_s Ξ (ikCurlP4 g Z A_aux) A B C_k)
        dilationBox4 :=
      (contDiffOn_adapterPullback12 ha₀ k σ_s hΞ_sm hΞ_maps hJ_det hP_sm A B C_k).of_le
        (by norm_cast)
    have hf_eq := fderiv_et_eq_pderiv4_one_of_exp_curve (hFU_C1 j) hH_sm ht_lt hq_shell ψ hξ78
      fun s hs _ => by
        rcases hcurve_fact hs with ⟨hΞw, hJw, hJiw⟩
        dsimp only [collarTransportProfile4]
        rw [hidx, unitSphereProj3_eq_self hq_S2]
        dsimp only [collarTransportRaw4]
        rw [← hΞw]
        exact ((adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s (hws_box hs) hJw hJiw).2.1
          (ikCurlP4 g Z A_aux) A B C_k).symm
    rw [hf_eq, hzb_mk]
    have hpb := pderiv4_one_adapterPullback12_le (r_star := r_star) hOpenU hg hSymm hdet_g
      ha₀ hCc k σ_s hzb hΞ_sm hΞ_maps hJ_det hJ_zb hE_mul0 hLpb_zb hD_bd1 hΓ_bd hP_sm A B C_k
    rw [hΞ_zb] at hpb
    have hsum_le :
        (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
          |tensorFrame12 E Ei (ikCurlP4 g Z A_aux (Ψ₀ r_star (rotZ3 ψ q))) P Q R'|) +
        (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
          |tensorFrame12 E Ei
            (fun σ ρ ν => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
              covDeriv12_4 g (ikCurlP4 g Z A_aux) (Ψ₀ r_star (rotZ3 ψ q)) α σ ρ ν) P Q R'|) ≤
        (1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ) := by
      linarith [hb5_le, hode5']
    calc |pderiv4 1 (adapterPullback12 a₀ k σ_s Ξ (ikCurlP4 g Z A_aux) A B C_k) z_base|
        ≤ K_pb * ((1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ)) :=
          hpb.trans (mul_le_mul hC79 hsum_le
            (add_nonneg
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _))
            hKpb_nn)
      _ ≤ K_pt * (SU_ψ + SW_ψ + SdW_ψ) := by rw [hKpt_eq]; linarith [hSall_nn]
  · let R₆ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun z s d l a => covDeriv12_4 g (ikCurlP4 g Z A_aux) z d s l a
    have hR₆_sm : ∀ s d l a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R₆ z s d l a) U :=
      fun s d l a => hcovP_sm d s l a
    have hH_sm : ContDiffOn ℝ 1 (adapterPullback13 a₀ k σ_s Ξ R₆ A F_k B C_k) dilationBox4 :=
      (contDiffOn_adapterPullback13 ha₀ k σ_s hΞ_sm hΞ_maps hJ_det hR₆_sm A F_k B C_k).of_le
        (by norm_cast)
    have hf_eq := fderiv_et_eq_pderiv4_one_of_exp_curve (hFU_C1 j) hH_sm ht_lt hq_shell ψ hξ78
      fun s hs _ => by
        rcases hcurve_fact hs with ⟨hΞw, hJw, hJiw⟩
        dsimp only [collarTransportProfile4]
        rw [hidx, unitSphereProj3_eq_self hq_S2]
        dsimp only [collarTransportRaw4]
        rw [← hΞw]
        exact ((adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s (hws_box hs) hJw hJiw).2.2
          R₆ A F_k B C_k).symm
    rw [hf_eq, hzb_mk]
    have hpb := pderiv4_one_adapterPullback13_le (r_star := r_star) hOpenU hg hSymm hdet_g
      ha₀ hCc k σ_s hzb hΞ_sm hΞ_maps hJ_det hJ_zb hE_mul0 hLpb_zb hD_bd1 hΓ_bd
      hR₆_sm A F_k B C_k
    rw [hΞ_zb, hKpb_eq] at hpb
    have hsum_le :
        (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
          |tensorFrame13 E Ei (R₆ (Ψ₀ r_star (rotZ3 ψ q))) P Q R' T'|) +
        (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
          |tensorFrame13 E Ei
            (fun σ ρ μ ν => r_star * ∑ α : Fin 4, L₀ (Ψ₀ r_star (rotZ3 ψ q)) α *
              covDeriv13_4 g R₆ (Ψ₀ r_star (rotZ3 ψ q)) α σ ρ μ ν) P Q R' T'|) ≤
        (1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ) := by
      dsimp only [R₆]; linarith [hb6_le, hode6']
    calc |pderiv4 1 (adapterPullback13 a₀ k σ_s Ξ R₆ A F_k B C_k) z_base|
        ≤ K_pb * ((1 + K_ode) * (SU_ψ + SW_ψ + SdW_ψ)) :=
          hpb.trans (mul_le_mul le_rfl hsum_le
            (add_nonneg
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
            hKpb_nn)
      _ ≤ K_pt * (SU_ψ + SW_ψ + SdW_ψ) := by rw [hKpt_eq]; linarith [hSall_nn]

/-- **Part 4C-3 Main Theorem (`0 sorry`)**:
Uniform integrated `(φ, ψ)`-`L²` radial derivative bound across all `480` pole-free boosted
phase-frame transport profiles `U_tr j` (`j : Fin 480`):
`intPhiPsi4D ((U_tr j).ut ^ 2) t y ≤ C_UW * intPhiPsi4D (uncutoffVarSystemJetDensity4D W U_tr) t y`
for all `t ≤ b` and `y ∈ (-1, 1)`, supplying `h_trans_int_le` in
`coupled_varcoeff_vec3_phase_unique_continuation_4d`. -/
theorem collarTransportProfiles_l2_radial_deriv_bound
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {σ_side Ω_rot a₀ r₀ r_reg r_geom C_chart C_geom b b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_lt : r_reg ≤ r₀)
    (hrg_le : r_geom ≤ r_reg / 27)
    (hCc : 1 ≤ C_chart) (hCg : 1 ≤ C_geom)
    (hb0 : b ≤ 0) (hb_rg : Real.exp b ≤ r_geom / 2)
    (hb_ext : b + 1 / 2 < b_ext) (hb_reg : Real.exp b_ext ≤ r_reg)
    (C : VarCoeffSphereWaveCoeffs b)
    (hC_σ : C.σ_side = σ_side) (hC_Ω : C.Ω_rot = Ω_rot)
    {q_diff : ℝ → ℝ → ℝ}
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 4, ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β = 0)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    (hA_ΦT : ∀ s : ℝ, ∀ x ∈ U, ∀ μ ν : Fin 4, pullbackSym2_4 (ΦT s) A_aux x μ ν = A_aux x μ ν)
    (hKillT : IsKillingField4 T g U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hΦZ_per : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hChart : ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
      ∀ (ψ : ℝ) (k : Fin 3) (σ_s : Bool) {z_base : Vec4}, z_base ∈ dilationBaseSlice4 →
        let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
        let g_pb := pullbackSym2_4 Ξ g
        let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
        ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4 ∧
        MapsTo Ξ dilationBox4 U ∧
        (∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0) ∧
        Ξ z_base = Ψ₀ r_star (rotZ3 ψ q) ∧
        jacobianMat4 Ξ z_base =
          collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ *
            sphereGraphAdapterMat4 a₀ k σ_s z_base ∧
        (∀ c_pb a b : Fin 4,
          |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
          |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
          |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
          |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart) ∧
        (∀ s a b : Fin 4, |christoffel4 g_pb z_base s a b| ≤ C_chart) ∧
        (∀ s r m n : Fin 4, |riemann4 g_pb z_base s r m n| ≤ C_chart) ∧
        (∀ c_pb s r m n : Fin 4,
          |covDeriv13_4 g_pb (riemann4 g_pb) z_base c_pb s r m n| ≤ C_chart))
    (hBg : ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
      ∀ {q : Vec3}, q ∈ unitSphere2 → ∀ (ψ : ℝ),
        let x := ΦZ ψ (Ψ₀ r_star q)
        let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
        let Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
        (E * Ei = 1 ∧ Ei * E = 1) ∧
        (∀ E_i A' B' C' : Fin 4,
          |tensorFrame13 E Ei (riemann4 g x) E_i A' B' C'| ≤ C_geom) ∧
        (∀ F_i E_i A' B' C' : Fin 4,
          |∑ α : Fin 4, E α F_i *
            tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g (riemann4 g) x α σ ρ μ ν)
              E_i A' B' C'| ≤ C_geom) ∧
        (∀ A' : Fin 4, ∑ σ : Fin 4, Ei A' σ * (r_star * L₀ x σ) = padVec3_4 q A') ∧
        (∀ A' B' : Fin 4,
          |∑ α : Fin 4, ∑ σ : Fin 4,
            E α A' * Ei B' σ * (r_star * covDerivVec10_4 g L₀ x α σ)| ≤ C_geom) ∧
        (∀ C_i A' B' : Fin 4,
          |∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            E β C_i * E α A' * Ei B' σ * (r_star * covDeriv2Vec10_4 g L₀ x β α σ)| ≤ C_geom))
    (hFW_C2 : ∀ i : Fin 256,
      ContDiffOn ℝ 2
        (fun p : DomVec3Phase =>
          collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i p.1 p.2.1 p.2.2)
        (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (hFW_per : ∀ i : Fin 256, ∀ t < b_ext, ∀ q ∈ openSphereShell3, ∀ ψ : ℝ,
      collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q (ψ + 2 * Real.pi) =
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ)
    (hFW_mean : ∀ i : Fin 256, ∀ t ≤ b, ∀ q ∈ unitSphere2,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ) = 0)
    (hFU_C1 : ∀ j : Fin 480,
      ContDiffOn ℝ 1
        (fun p : DomVec3Phase =>
          collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j p.1 p.2.1 p.2.2)
        (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (W : Fin 256 → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U_tr : Fin 480 → UncutoffTransportProfile4D)
    (hW_def : ∀ i : Fin 256,
      W i = mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C
        (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i)
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
        hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
    (hU_def : ∀ j : Fin 480,
      U_tr j = mkUncutoffTransportProfile4D_of_C1Vec3Phase
        (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j)
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3 (hFU_C1 j)) :
    ∃ C_UW : ℝ, 0 ≤ C_UW ∧
      ∀ (j : Fin 480), ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
        intPhiPsi4D (fun t y φ ψ => ((U_tr j).ut t y φ ψ) ^ 2) t y ≤
          C_UW * intPhiPsi4D (uncutoffVarSystemJetDensity4D W U_tr) t y := by
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hCg_nn : 0 ≤ C_geom := by linarith
  rcases phaseFrame_covDeriv_weyl_l2_bound hOpenU hOpen_S2 hO_sub hS2_O hrot_S2 hrot_O
    hσ hΩ ha₀ hr₀ hr_lt hrg_le hCc hCg hb0 hb_rg hb_ext hb_reg C hC_σ hC_Ω
    hwp_decomp hqdiff_cont hg hSymm hdet_g hZ hL₀_sm hL₀_T hA hA_ΦT hKillT
    hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hΦZ_per
    hFlows hΓ_bds hΓ_ΦZ hΓ_nhek hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M hM_sm hMinv_sm
    hChart (fun {_} hr hr_ne {_} hq ψ => (hBg hr hr_ne hq ψ).2.1)
    hFW_C2 hFW_per hFW_mean hFU_C1 W U_tr hW_def hU_def with ⟨C_dW, hCdW_nn, hdW_all⟩
  let K_pb : ℝ := 5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)
  let K_ode : ℝ := 32768 * C_geom ^ 2
  let K_pt : ℝ := 1 + K_pb * (1 + K_ode)
  let C_UW : ℝ := 3 * K_pt ^ 2 * (480 + 65536 * (2 + 8192 * C_geom ^ 2) + 1048576 * C_dW)
  have hKpb_nn : 0 ≤ K_pb := by dsimp only [K_pb]; positivity
  have hKode_nn : 0 ≤ K_ode := by dsimp only [K_ode]; positivity
  have hKpt_nn : 0 ≤ K_pt := by dsimp only [K_pt]; positivity
  have hCUW_nn : 0 ≤ C_UW := by dsimp only [C_UW]; positivity
  refine ⟨C_UW, hCUW_nn, ?_⟩
  intro j t ht y hy
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  let r_star : ℝ := σ_side * Real.exp t
  have hr_ne : r_star ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos t).ne'
  have hr_abs : |r_star| = Real.exp t := by
    dsimp only [r_star]; rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t)]
  have hexp_le_b : Real.exp t ≤ Real.exp b := Real.exp_le_exp.mpr ht
  have hr_le_rg2 : |r_star| ≤ r_geom / 2 := by rw [hr_abs]; exact le_trans hexp_le_b hb_rg
  have hrg_pos : 0 < r_geom := by linarith [Real.exp_pos t, hr_abs, hr_le_rg2]
  have hr_reg_pos : 0 < r_reg := by linarith
  have hr_mem_rg : r_star ∈ Icc (-r_geom) r_geom :=
    abs_le.mp (le_trans hr_le_rg2 (by linarith))
  have hr_le3 : |r_star| ≤ r_reg / 3 := le_trans hr_le_rg2 (by linarith)
  have hr_le_r0 : |r_star| ≤ r₀ / 2 := le_trans hr_le3 (by linarith)
  have hr_reg_mem : r_star ∈ Ioo (-r_reg) r_reg :=
    abs_lt.mp (lt_of_le_of_lt hr_le3 (by linarith))
  have hr_r0_mem : r_star ∈ Ioo (-r₀) r₀ :=
    ⟨by linarith [hr_reg_mem.1], by linarith [hr_reg_mem.2]⟩
  have hW_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).2.2.2.2.2.2
  rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
    hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with ⟨_, hxMap_sm, hxMap_maps, hE_sm, hEi_sm⟩
  -- Key slice-level `L²(S¹_ψ)` bound at each fixed `φ : ℝ`
  have hslice_φ : ∀ φ : ℝ,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), ((U_tr j).ut t y φ ψ) ^ 2) ≤
        C_UW * (∫ ψ in (0 : ℝ)..(2 * Real.pi), uncutoffVarSystemJetDensity4D W U_tr t y φ ψ) := by
    intro φ
    let q : Vec3 := sphereChart2 y φ
    have hq_S2 : q ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_c φ
    have hq_shell : q ∈ openSphereShell3 := unitSphere2_subset_openSphereShell3 hq_S2
    have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
      rw [unitSphere2_sq_sum hq_S2]; exact one_ne_zero
    -- 1. Pointwise radial derivative bound `|(U_tr j).ut t y φ ψ| ≤ K_pt * (SU ψ + SW ψ + SdW ψ)`
    let SU : ℝ → ℝ := collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q
    let SW : ℝ → ℝ := collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q
    let SdW : ℝ → ℝ := collarCovWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q
    have hut_pt : ∀ ψ : ℝ, |(U_tr j).ut t y φ ψ| ≤ K_pt * (SU ψ + SW ψ + SdW ψ) := fun ψ =>
      collarTransportProfile_ut_pointwise_le hOpenU hOpen_S2 hO_sub hS2_O hrot_S2 hrot_O
        hσ ha₀ hr₀ hr_lt hrg_le hCc hCg hb_rg hb_ext hg hSymm hdet_g hZ hL₀_sm
        hL₀_geod hL₀_gauge hL₀_T hA hA_ode hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
        hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
        hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M hChart hBg hFU_C1 U_tr hU_def j ht hy_c φ ψ
    -- 2. Square and integrate over `ψ ∈ [0, 2π]`
    let J_int : ℝ := ∫ ψ in (0 : ℝ)..(2 * Real.pi), uncutoffVarSystemJetDensity4D W U_tr t y φ ψ
    have hmap_ψ : Continuous (fun ψ : ℝ => (t, y, φ, ψ)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hD_cont_ψ : Continuous (fun ψ : ℝ => uncutoffVarSystemJetDensity4D W U_tr t y φ ψ) :=
      (continuous_uncutoffVarSystemJetDensity4D W U_tr).comp
        (f := fun ψ : ℝ => (t, y, φ, ψ)) hmap_ψ
    have hut_cont_ψ : Continuous (fun ψ : ℝ => ((U_tr j).ut t y φ ψ) ^ 2) :=
      (((U_tr j).cont_ut.comp (f := fun ψ : ℝ => (t, y, φ, ψ)) hmap_ψ).pow 2)
    have hu_eq_raw : ∀ (tidx : TransportIdx4) (ψ : ℝ),
        (U_tr (transportIdxEquiv tidx)).u t y φ ψ =
          collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q ψ := by
      intro tidx ψ
      have hm := (mkUncutoffTransportProfile4D_of_C1Vec3Phase_on_collar
        (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (transportIdxEquiv tidx))
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
        (hFU_C1 (transportIdxEquiv tidx)) ht hy_c φ ψ).1
      rw [hU_def (transportIdxEquiv tidx), hm]
      dsimp only [collarTransportProfile4, r_star, q]
      rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
    have hSU_eq_u : ∀ ψ : ℝ, SU ψ = ∑ l : Fin 480, |(U_tr l).u t y φ ψ| := by
      intro ψ
      dsimp only [SU]
      rw [collarTransportSumAbs4_eq_sum_idx, ← transportIdxEquiv.sum_comp]
      exact Finset.sum_congr rfl fun tidx _ => by rw [hu_eq_raw tidx ψ]
    have hSU_cont : Continuous SU := by
      have hc : Continuous (fun ψ : ℝ => ∑ l : Fin 480, |(U_tr l).u t y φ ψ|) :=
        continuous_finsetSum Finset.univ fun l _ =>
          continuous_abs.comp ((U_tr l).cont_u.comp (f := fun ψ : ℝ => (t, y, φ, ψ)) hmap_ψ)
      exact hc.congr fun ψ => (hSU_eq_u ψ).symm
    have hSU_sq_le : ∀ ψ : ℝ, (SU ψ) ^ 2 ≤ 480 * uncutoffVarSystemJetDensity4D W U_tr t y φ ψ := by
      intro ψ
      rw [hSU_eq_u ψ]
      have hcs := sq_sum_univ_le_card_mul_sum_sq (fun l : Fin 480 => |(U_tr l).u t y φ ψ|)
      simp only [Fintype.card_fin, Nat.cast_ofNat, sq_abs] at hcs
      have hle : (∑ l : Fin 480, ((U_tr l).u t y φ ψ) ^ 2) ≤
          uncutoffVarSystemJetDensity4D W U_tr t y φ ψ := by
        unfold uncutoffVarSystemJetDensity4D
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          uncutoffVarWaveModeJet4D_nonneg (W i) t y φ ψ]
      linarith
    have hSU_int : (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SU ψ) ^ 2) ≤ 480 * J_int := by
      dsimp only [J_int]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hSU_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))
        ((continuous_const.mul hD_cont_ψ).intervalIntegrable 0 (2 * Real.pi))
        fun ψ _ => hSU_sq_le ψ
    -- Continuity and L²(S¹_ψ) bound for `SW`
    let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
    have hmap_dom : Continuous (fun ψ : ℝ => (t, q, ψ)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hpt_dom : ∀ ψ : ℝ, (t, q, ψ) ∈ Dom := fun _ =>
      ⟨lt_of_le_of_lt ht (by linarith), hq_shell, trivial⟩
    have hE0_c : ∀ a b : Fin 4,
        Continuous (fun ψ : ℝ => collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := by
      intro a b
      refine ((hE_sm a b).continuousOn.comp_continuous hmap_dom hpt_dom).congr fun ψ => ?_
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
    have hEi0_c : ∀ a b : Fin 4,
        Continuous (fun ψ : ℝ => collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := by
      intro a b
      refine ((hEi_sm a b).continuousOn.comp_continuous hmap_dom hpt_dom).congr fun ψ => ?_
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
    have hWraw_cont : ∀ idx' : WaveIdx4,
        Continuous (fun ψ : ℝ => collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) := by
      intro idx'
      have hWc : ∀ σ ρ μ ν : Fin 4,
          Continuous (fun ψ : ℝ =>
            ikModifiedCurvature4 g Z A_aux (Ψ₀ r_star (rotZ3 ψ q)) σ ρ μ ν) := by
        intro σ ρ μ ν
        refine (((hW_sm σ ρ μ ν).comp hxMap_sm hxMap_maps).continuousOn.comp_continuous
          hmap_dom hpt_dom).congr fun ψ => ?_
        dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
      unfold collarWeylRaw4 tensorFrame13
      exact continuous_finsetSum Finset.univ fun σ _ =>
        continuous_finsetSum Finset.univ fun ρ _ =>
          continuous_finsetSum Finset.univ fun μ _ =>
            continuous_finsetSum Finset.univ fun ν _ =>
              ((((hEi0_c idx'.1 σ).mul (hWc σ ρ μ ν)).mul (hE0_c ρ idx'.2.1)).mul
                (hE0_c μ idx'.2.2.1)).mul (hE0_c ν idx'.2.2.2)
    have hSW_cont : Continuous SW := by
      have hc : Continuous (fun ψ : ℝ =>
          ∑ idx' : WaveIdx4, |collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ|) :=
        continuous_finsetSum Finset.univ fun idx' _ => continuous_abs.comp (hWraw_cont idx')
      exact hc.congr fun ψ => (collarWeylSumAbs4_eq_sum_idx _ _ _ _ _ _ _ _ _ _).symm
    have hW_idx_int_le : ∀ idx' : WaveIdx4,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) ≤
        (2 + 8192 * C_geom ^ 2) * J_int := by
      intro idx'
      have hpyth := (phaseFrame_weyl_circleAvg_eq_and_l2_bound hOpenU hOpen_S2
        ha₀ hr₀ hCg_nn hg hdet_g hZ hA
        hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
        hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 hΦZ_per hr_r0_mem hr_ne (hS2_S2 hq_S2) hq_nsq
        (fun α => hdet_M r_star hr_reg_mem _ (hrot_O α (hS2_O hq_S2)))
        hE0_c hEi0_c (fun ψ E_i A' B' C' => (hBg hr_mem_rg hr_ne hq_S2 ψ).2.1 E_i A' B' C')
        idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2).2.2
      have hW_fn0 : (fun ψ : ℝ =>
          tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (ikModifiedCurvature4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q)))
            idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2) =
          collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q := by
        ext ψ; unfold collarWeylRaw4
        rw [hΨ₀_eq ψ r_star hr_r0_mem q (hS2_S2 hq_S2)]
      rw [hW_fn0] at hpyth
      have hfl_int_le : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (circleFluct (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q) ψ) ^ 2) ≤
          J_int := by
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (((hWraw_cont idx').sub continuous_const).pow 2 |>.intervalIntegrable 0 (2 * Real.pi))
          (hD_cont_ψ.intervalIntegrable 0 (2 * Real.pi)) fun ψ _ => ?_
        have hw_eq : (W (waveIdxEquiv idx')).w t y φ ψ =
            circleFluct (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q) ψ := by
          have h1 := ((mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C
            (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx'))
            hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
            hwp_decomp hqdiff_cont (hFW_C2 (waveIdxEquiv idx'))
            (hFW_per (waveIdxEquiv idx')) (hFW_mean (waveIdxEquiv idx')) ht).1 hy_c φ ψ).1
          rw [hW_def (waveIdxEquiv idx'), h1]; dsimp only [collarWaveProfile4, r_star, q]
          rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
        rw [← hw_eq]
        have h1 : ((W (waveIdxEquiv idx')).w t y φ ψ) ^ 2 ≤
            uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ := by
          unfold uncutoffVarWaveModeJet4D
          have hws_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) *
              ((W (waveIdxEquiv idx')).ws t y φ ψ) ^ 2 := by positivity
          linarith [sq_nonneg (uncutoffVarWaveDt4D (W (waveIdxEquiv idx')) t y φ ψ),
            sq_nonneg ((W (waveIdxEquiv idx')).wy_norm t y φ ψ),
            sq_nonneg ((W (waveIdxEquiv idx')).wp_norm t y φ ψ)]
        have h2 : uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ ≤
            ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ :=
          Finset.single_le_sum (f := fun i : Fin 256 => uncutoffVarWaveModeJet4D (W i) t y φ ψ)
            (fun i _ => uncutoffVarWaveModeJet4D_nonneg (W i) t y φ ψ) (Finset.mem_univ _)
        have h3 : (∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ) ≤
            uncutoffVarSystemJetDensity4D W U_tr t y φ ψ := by
          unfold uncutoffVarSystemJetDensity4D
          linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => sq_nonneg ((U_tr l).u t y φ ψ)]
        exact h1.trans (h2.trans h3)
      have hB_int_le : ∀ P Q : Fin 4,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            (tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
              (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
              (ikDeformB4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q))) P Q) ^ 2) ≤ J_int := by
        intro P Q
        have hB_fn : ∀ ψ : ℝ,
            tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
              (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
              (ikDeformB4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q))) P Q =
            (U_tr (transportIdxEquiv (Sum.inl (P, Q)))).u t y φ ψ := by
          intro ψ
          rw [hu_eq_raw (Sum.inl (P, Q)) ψ]
          unfold collarTransportRaw4
          rw [hΨ₀_eq ψ r_star hr_r0_mem q (hS2_S2 hq_S2)]
        simp_rw [hB_fn]
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          ((((U_tr (transportIdxEquiv (Sum.inl (P, Q)))).cont_u.comp
            (f := fun ψ : ℝ => (t, y, φ, ψ)) hmap_ψ).pow 2).intervalIntegrable 0 (2 * Real.pi))
          (hD_cont_ψ.intervalIntegrable 0 (2 * Real.pi)) fun ψ _ => ?_
        have h1 : ((U_tr (transportIdxEquiv (Sum.inl (P, Q)))).u t y φ ψ) ^ 2 ≤
            ∑ l : Fin 480, ((U_tr l).u t y φ ψ) ^ 2 :=
          Finset.single_le_sum (f := fun l : Fin 480 => ((U_tr l).u t y φ ψ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
        refine h1.trans ?_
        unfold uncutoffVarSystemJetDensity4D
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          uncutoffVarWaveModeJet4D_nonneg (W i) t y φ ψ]
      have hsum_B : (∑ P : Fin 4, ∑ Q : Fin 4,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            (tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
              (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
              (ikDeformB4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q))) P Q) ^ 2)) ≤ 16 * J_int := by
        refine (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q _ => hB_int_le P Q).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; linarith
      calc (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2)
          ≤ 2 * J_int + 512 * C_geom ^ 2 * (16 * J_int) := by
            have hm := mul_le_mul_of_nonneg_left hsum_B (by positivity : (0 : ℝ) ≤ 512 * C_geom ^ 2)
            linarith
        _ = (2 + 8192 * C_geom ^ 2) * J_int := by ring
    have hSW_int : (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SW ψ) ^ 2) ≤
        65536 * (2 + 8192 * C_geom ^ 2) * J_int := by
      have hpt_SW : ∀ ψ : ℝ, (SW ψ) ^ 2 ≤
          256 * ∑ idx' : WaveIdx4,
            (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2 := by
        intro ψ
        dsimp only [SW]; rw [collarWeylSumAbs4_eq_sum_idx]
        have hcs := sq_sum_univ_le_card_mul_sum_sq (fun idx' : WaveIdx4 =>
          |collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ|)
        have hc : (Fintype.card WaveIdx4 : ℝ) = 256 := by
          simp only [WaveIdx4, Fintype.card_prod, Fintype.card_fin]; norm_num
        rw [hc] at hcs; simpa only [sq_abs] using hcs
      have hint1 : (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SW ψ) ^ 2) ≤
          256 * (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            ∑ idx' : WaveIdx4,
              (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
          ((hSW_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))
          ((continuous_const.mul (continuous_finsetSum Finset.univ fun idx' _ =>
            (hWraw_cont idx').pow 2)).intervalIntegrable 0 (2 * Real.pi))
          fun ψ _ => hpt_SW ψ
      have hint2 : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ∑ idx' : WaveIdx4,
            (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) ≤
          256 * ((2 + 8192 * C_geom ^ 2) * J_int) := by
        rw [intervalIntegral.integral_finsetSum
          (f := fun idx' ψ => (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2)
          fun idx' _ => ((hWraw_cont idx').pow 2).intervalIntegrable 0 (2 * Real.pi)]
        refine (Finset.sum_le_sum fun idx' _ => hW_idx_int_le idx').trans ?_
        have hc : (Fintype.card WaveIdx4 : ℝ) = 256 := by
          simp only [WaveIdx4, Fintype.card_prod, Fintype.card_fin]; norm_num
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]; linarith
      linarith
    -- Continuity and L²(S¹_ψ) bound for `SdW`
    have hdW_c5 : ∀ fidx : Fin 4 × WaveIdx4,
        Continuous (fun ψ : ℝ =>
          covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
            fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2) ∧
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
            fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2) ^ 2) ≤
          C_dW * J_int :=
      fun fidx => hdW_all ht hy φ fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2
    have hSdW_eq : ∀ ψ : ℝ, SdW ψ =
        ∑ fidx : Fin 4 × WaveIdx4,
          |covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
            fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2| := by
      intro ψ
      dsimp only [SdW]
      unfold collarCovWeylSumAbs4 covWeylPhase4
      simp only [WaveIdx4, Fintype.sum_prod_type]
    have hSdW_cont : Continuous SdW := by
      have hc : Continuous (fun ψ : ℝ =>
          ∑ fidx : Fin 4 × WaveIdx4,
            |covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
              fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2|) :=
        continuous_finsetSum Finset.univ fun fidx _ => continuous_abs.comp (hdW_c5 fidx).1
      exact hc.congr fun ψ => (hSdW_eq ψ).symm
    have hSdW_int : (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SdW ψ) ^ 2) ≤ 1048576 * C_dW * J_int := by
      have hcard5 : (Fintype.card (Fin 4 × WaveIdx4) : ℝ) = 1024 := by
        simp only [WaveIdx4, Fintype.card_prod, Fintype.card_fin]; norm_num
      have hpt_SdW : ∀ ψ : ℝ, (SdW ψ) ^ 2 ≤
          1024 * ∑ fidx : Fin 4 × WaveIdx4,
            (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
              fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2) ^ 2 := by
        intro ψ
        rw [hSdW_eq ψ]
        have hcs := sq_sum_univ_le_card_mul_sum_sq (fun fidx : Fin 4 × WaveIdx4 =>
          |covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
            fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2|)
        rw [hcard5] at hcs; simpa only [sq_abs] using hcs
      have hint1 : (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SdW ψ) ^ 2) ≤
          1024 * (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            ∑ fidx : Fin 4 × WaveIdx4,
              (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
                fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
          ((hSdW_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))
          ((continuous_const.mul (continuous_finsetSum Finset.univ fun fidx _ =>
            (hdW_c5 fidx).1.pow 2)).intervalIntegrable 0 (2 * Real.pi))
          fun ψ _ => hpt_SdW ψ
      have hint2 : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ∑ fidx : Fin 4 × WaveIdx4,
            (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
              fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2) ^ 2) ≤
          1024 * (C_dW * J_int) := by
        rw [intervalIntegral.integral_finsetSum
          (f := fun (fidx : Fin 4 × WaveIdx4) ψ =>
            (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
              fidx.1 fidx.2.1 fidx.2.2.1 fidx.2.2.2.1 fidx.2.2.2.2) ^ 2)
          fun fidx _ => ((hdW_c5 fidx).1.pow 2).intervalIntegrable 0 (2 * Real.pi)]
        refine (Finset.sum_le_sum fun fidx _ => (hdW_c5 fidx).2).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard5]; linarith
      linarith
    -- Assemble slice integral bound at `φ`
    have hut_sq_le : ∀ ψ : ℝ, ((U_tr j).ut t y φ ψ) ^ 2 ≤
        (3 * K_pt ^ 2) * ((SU ψ) ^ 2 + (SW ψ) ^ 2 + (SdW ψ) ^ 2) := by
      intro ψ
      have hS_nn : 0 ≤ SU ψ + SW ψ + SdW ψ := by
        have h1 : 0 ≤ SU ψ := by
          rw [hSU_eq_u ψ]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h2 : 0 ≤ SW ψ := by
          dsimp only [SW]; rw [collarWeylSumAbs4_eq_sum_idx]
          exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h3 : 0 ≤ SdW ψ := by
          rw [hSdW_eq ψ]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hsq1 : ((U_tr j).ut t y φ ψ) ^ 2 ≤ (K_pt * (SU ψ + SW ψ + SdW ψ)) ^ 2 := by
        rw [← sq_abs ((U_tr j).ut t y φ ψ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hut_pt ψ) 2
      have hsq2 : (K_pt * (SU ψ + SW ψ + SdW ψ)) ^ 2 ≤
          (3 * K_pt ^ 2) * ((SU ψ) ^ 2 + (SW ψ) ^ 2 + (SdW ψ) ^ 2) := by
        have h3 := sq_add3_le_cl (SU ψ) (SW ψ) (SdW ψ)
        have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg K_pt)
        linarith [show (K_pt * (SU ψ + SW ψ + SdW ψ)) ^ 2 =
          K_pt ^ 2 * (SU ψ + SW ψ + SdW ψ) ^ 2 by ring]
      exact hsq1.trans hsq2
    have hsum_int :
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), ((SU ψ) ^ 2 + (SW ψ) ^ 2 + (SdW ψ) ^ 2)) =
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SU ψ) ^ 2) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SW ψ) ^ 2) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SdW ψ) ^ 2) := by
      have i1 : IntervalIntegrable (fun ψ => (SU ψ) ^ 2) volume 0 (2 * Real.pi) :=
        (hSU_cont.pow 2).intervalIntegrable 0 (2 * Real.pi)
      have i2 : IntervalIntegrable (fun ψ => (SW ψ) ^ 2) volume 0 (2 * Real.pi) :=
        (hSW_cont.pow 2).intervalIntegrable 0 (2 * Real.pi)
      have i3 : IntervalIntegrable (fun ψ => (SdW ψ) ^ 2) volume 0 (2 * Real.pi) :=
        (hSdW_cont.pow 2).intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    have hmono : (∫ ψ in (0 : ℝ)..(2 * Real.pi), ((U_tr j).ut t y φ ψ) ^ 2) ≤
        (3 * K_pt ^ 2) *
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), ((SU ψ) ^ 2 + (SW ψ) ^ 2 + (SdW ψ) ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hut_cont_ψ.intervalIntegrable 0 (2 * Real.pi))
        ((continuous_const.mul (((hSU_cont.pow 2).add (hSW_cont.pow 2)).add
          (hSdW_cont.pow 2))).intervalIntegrable 0 (2 * Real.pi))
        fun ψ _ => hut_sq_le ψ
    rw [hsum_int] at hmono
    have htot : (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SU ψ) ^ 2) +
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SW ψ) ^ 2) +
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), (SdW ψ) ^ 2) ≤
        (480 + 65536 * (2 + 8192 * C_geom ^ 2) + 1048576 * C_dW) * J_int := by
      linarith
    calc (∫ ψ in (0 : ℝ)..(2 * Real.pi), ((U_tr j).ut t y φ ψ) ^ 2)
        ≤ (3 * K_pt ^ 2) *
            ((480 + 65536 * (2 + 8192 * C_geom ^ 2) + 1048576 * C_dW) * J_int) :=
          hmono.trans (mul_le_mul_of_nonneg_left htot (by positivity))
      _ = C_UW * J_int := by dsimp only [C_UW]; ring
  -- 3. Integrate `hslice_φ` over `φ ∈ [0, 2π]`
  unfold intPhiPsi4D
  rw [← intervalIntegral.integral_const_mul]
  have hmap_φψ : Continuous (fun p : ℝ × ℝ => (t, y, p.1, p.2)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have hLHS_cont : Continuous (fun φ : ℝ =>
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ((U_tr j).ut t y φ ψ) ^ 2) := by
    have h1 : Continuous (Function.uncurry fun φ ψ : ℝ => ((U_tr j).ut t y φ ψ) ^ 2) :=
      (((U_tr j).cont_ut.comp (f := fun p : ℝ × ℝ => (t, y, p.1, p.2)) hmap_φψ).pow 2)
    exact continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  have hRHS_cont : Continuous (fun φ : ℝ =>
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), uncutoffVarSystemJetDensity4D W U_tr t y φ ψ) := by
    have h1 : Continuous (Function.uncurry fun φ ψ : ℝ =>
        uncutoffVarSystemJetDensity4D W U_tr t y φ ψ) :=
      (continuous_uncutoffVarSystemJetDensity4D W U_tr).comp
        (f := fun p : ℝ × ℝ => (t, y, p.1, p.2)) hmap_φψ
    exact continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hLHS_cont.intervalIntegrable 0 (2 * Real.pi))
    ((continuous_const.mul hRHS_cont).intervalIntegrable 0 (2 * Real.pi))
    fun φ _ => hslice_φ φ

end TruthMines.RotatingDegenerateHawkingRigidity

