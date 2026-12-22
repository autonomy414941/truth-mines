module

public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarTransport

/-!
# Step 4E (Parts 4D & 4E): Boosted Phase-Frame Modified Curvature Wave `L²` Closure and Subcollar Killing Unique Continuation

Completes Step 4 of smooth (`C^∞`) local Hawking rigidity at a rotating mean-degenerate 4D
pure-vacuum horizon (`0 sorry`):
1. **Part 4D (`collarWaveProfiles_l2_wave_op_bound`)**: establishes the derivative-loss-free
   `S¹ × S¹`-integrated `L²` wave-operator inequality `h_wave_int_le` for all `256` zero-mean
   boosted phase-frame modified Weyl curvature profiles `collarWaveProfile4` against `(U_tr, W)`.
2. **Part 4E (`collar_killing_extension_of_stationary_gnc_collar`)**: assembles unique continuation
   on both sides `σ_side = ±1` of `H` to conclude `ℒ_Z g = 0` on an open `(ΦT, ΦZ)`-invariant
   subcollar around `H` and deduce `IsEffectivePeriodicKillingFlow4` and
   `IsDegenerateKillingHorizon4`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Section 1: Boosted Phase-Frame Contraction Bound for `(□_g W_IK)_E` (`0 sorry`) -/

/-- Exact reconstruction of a `(2, 0)` contravariant matrix `Ginv` from its coframe representation
`Ei * Ginv * Eiᵀ` when `E * Ei = 1`. -/
lemma invMetric_eq_frame_contract {E Ei Ginv : Matrix (Fin 4) (Fin 4) ℝ}
    (hEmul : E * Ei = 1) (β α : Fin 4) :
    Ginv β α =
      ∑ G' : Fin 4, ∑ F' : Fin 4, (Ei * Ginv * Ei.transpose) G' F' * E β G' * E α F' := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Ei * Ginv * Ei.transpose
  have hEt : Ei.transpose * E.transpose = 1 := by
    rw [← Matrix.transpose_mul, hEmul, Matrix.transpose_one]
  have hmat : E * M * E.transpose = Ginv := by
    dsimp only [M]
    calc E * (Ei * Ginv * Ei.transpose) * E.transpose
        = (E * Ei) * Ginv * (Ei.transpose * E.transpose) := by simp only [Matrix.mul_assoc]
      _ = Ginv := by rw [hEmul, hEt, Matrix.one_mul, Matrix.mul_one]
  change Ginv β α = ∑ G' : Fin 4, ∑ F' : Fin 4, M G' F' * E β G' * E α F'
  rw [← hmat]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun G' _ => Finset.sum_congr rfl fun F' _ => by ring

/-- Exact reconstruction of a `(1, 1)` tensor `M` from `tensorFrame11 E Ei M` when `E * Ei = 1`. -/
lemma tensor11_eq_frame_contract {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hEmul : E * Ei = 1) (M : Fin 4 → Fin 4 → ℝ) (σ b : Fin 4) :
    M σ b = ∑ P : Fin 4, ∑ Q : Fin 4, E σ P * tensorFrame11 E Ei M P Q * Ei Q b := by
  let Mmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of M
  have htf : ∀ P Q : Fin 4, tensorFrame11 E Ei M P Q = (Ei * Mmat * E) P Q := fun P Q => by
    unfold tensorFrame11
    simp only [Mmat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [htf]
  have hmat : E * (Ei * Mmat * E) * Ei = Mmat := by
    calc E * (Ei * Mmat * E) * Ei
        = (E * Ei) * Mmat * (E * Ei) := by simp only [Matrix.mul_assoc]
      _ = Mmat := by rw [hEmul, Matrix.one_mul, Matrix.mul_one]
  change Mmat σ b = _
  conv_lhs => rw [← hmat]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma tensorFrame13_sum_wc (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) :
    tensorFrame13 E Ei (fun σ ρ μ ν => ∑ l : Fin 4, F l σ ρ μ ν) A B C D =
      ∑ l : Fin 4, tensorFrame13 E Ei (F l) A B C D := by
  unfold tensorFrame13
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  let e41 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) × Fin 4 ≃
      Fin 4 × (Fin 4 × Fin 4 × Fin 4 × Fin 4) := Equiv.prodComm _ _
  have h := e41.sum_comp (fun p : Fin 4 × (Fin 4 × Fin 4 × Fin 4 × Fin 4) =>
    Ei A p.2.1 * F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
      E p.2.2.1 B * E p.2.2.2.1 C * E p.2.2.2.2 D)
  simpa only [Fintype.sum_prod_type, e41, Equiv.prodComm_apply, Prod.swap_prod_mk] using h

/-- Symbolic `2 × 4` product factorization inside `∑ β, ∑ α, E β G' * E α F' * tensorFrame13 E Ei`:
pushes `∑ lam` outside and factors any product of two functions depending on disjoint subsets of
`(β, α, σ, ρ, μ, ν)` without unfolding `Fin 4` sums! -/
private lemma sum2_tf13_sum_lam (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (G' F' A B C D : Fin 4) :
    (∑ β : Fin 4, ∑ α : Fin 4,
      E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, F lam β α σ ρ μ ν) A B C D) =
    ∑ lam : Fin 4,
      (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        E β G' * E α F' * Ei A σ * F lam β α σ ρ μ ν * E ρ B * E μ C * E ν D) := by
  simp_rw [tensorFrame13_sum_wc, Finset.mul_sum]
  trans (∑ β : Fin 4, ∑ lam : Fin 4, ∑ α : Fin 4,
    E β G' * E α F' * tensorFrame13 E Ei (F lam β α) A B C D)
  · exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun α _ => ?_
    unfold tensorFrame13
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

private lemma factor_sum3_3 (a : Fin 4 → Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i1 : Fin 4, ∑ i2 : Fin 4, ∑ i3 : Fin 4, a i1 i2 i3) *
      (∑ j1 : Fin 4, ∑ j2 : Fin 4, ∑ j3 : Fin 4, b j1 j2 j3) =
    ∑ i1 : Fin 4, ∑ i2 : Fin 4, ∑ i3 : Fin 4,
      ∑ j1 : Fin 4, ∑ j2 : Fin 4, ∑ j3 : Fin 4, a i1 i2 i3 * b j1 j2 j3 := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma factor_sum2_4 (a : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i1 : Fin 4, ∑ i2 : Fin 4, a i1 i2) *
      (∑ j1 : Fin 4, ∑ j2 : Fin 4, ∑ j3 : Fin 4, ∑ j4 : Fin 4, b j1 j2 j3 j4) =
    ∑ i1 : Fin 4, ∑ i2 : Fin 4,
      ∑ j1 : Fin 4, ∑ j2 : Fin 4, ∑ j3 : Fin 4, ∑ j4 : Fin 4, a i1 i2 * b j1 j2 j3 j4 := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- Reorders a `6`-fold `Fin 4` sum `(β, α, σ, ρ, μ, ν)` to any permutation by commuting `Finset.sum`
pairs symbolically (zero `Fin.sum_univ_four` expansion). -/
private lemma sum6_swap23 {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} :
    (∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, ∑ x5 : Fin 4, ∑ x6 : Fin 4,
      f x1 x2 x3 x4 x5 x6) =
    ∑ x1 : Fin 4, ∑ x3 : Fin 4, ∑ x2 : Fin 4, ∑ x4 : Fin 4, ∑ x5 : Fin 4, ∑ x6 : Fin 4,
      f x1 x2 x3 x4 x5 x6 :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Frame contraction bound for the bilinear Penrose `(1, 5)` curvature form `penroseQuadForm4`:
`|∑ β, ∑ α, E β G' * E α F' * tensorFrame13 E Ei (penroseQuadForm4 R₁ R₂ 0 β α) A B C D| ≤
  32 * K₁ * K₂` (`0 sorry`). -/
lemma abs_tensorFrame13_penroseQuadForm_le
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (_hK₂ : 0 ≤ K₂)
    (R₁ R₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hR₁ : ∀ P Q R' T' : Fin 4, |tensorFrame13 E Ei R₁ P Q R' T'| ≤ K₁)
    (hR₂ : ∀ P Q R' T' : Fin 4, |tensorFrame13 E Ei R₂ P Q R' T'| ≤ K₂)
    (G' F' A B C D : Fin 4) :
    |∑ β : Fin 4, ∑ α : Fin 4,
      E β G' * E α F' *
        tensorFrame13 E Ei
          (fun σ ρ μ ν => penroseQuadForm4 (fun _ => R₁) (fun _ => R₂) 0 β α σ ρ μ ν)
          A B C D| ≤ 32 * K₁ * K₂ := by
  let R1E := tensorFrame13 E Ei R₁
  let R2E := tensorFrame13 E Ei R₂
  -- Helper that reorders 6 sums `(β, α, σ, ρ, μ, ν)` via Fintype.sum_equiv on `(Fin 4)^6`!
  have hslot_equiv : ∀ (perm : Equiv.Perm (Fin 6))
      (g6 : (Fin 6 → Fin 4) → ℝ),
      (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        g6 ![β, α, σ, ρ, μ, ν]) =
      ∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, ∑ x5 : Fin 4,
        g6 (fun k => ![x0, x1, x2, x3, x4, x5] (perm k)) := by
    intro perm g6
    let eTuple : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 6 → Fin 4) :=
      { toFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2]
        invFun := fun f => (f 0, f 1, f 2, f 3, f 4, f 5)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun f => by ext k; fin_cases k <;> rfl }
    have hL : (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        g6 ![β, α, σ, ρ, μ, ν]) = ∑ f : Fin 6 → Fin 4, g6 f := by
      rw [← eTuple.sum_comp g6]
      simp only [Fintype.sum_prod_type, eTuple, Equiv.coe_fn_mk]
    have hR : (∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, ∑ x5 : Fin 4,
        g6 (fun k => ![x0, x1, x2, x3, x4, x5] (perm k))) =
        ∑ f : Fin 6 → Fin 4, g6 (f ∘ perm) := by
      rw [← eTuple.sum_comp (fun f => g6 (f ∘ perm))]
      simp only [Fintype.sum_prod_type, eTuple, Equiv.coe_fn_mk, Function.comp_def]
    let ePerm : (Fin 6 → Fin 4) ≃ (Fin 6 → Fin 4) :=
      { toFun := fun f => f ∘ perm
        invFun := fun f => f ∘ perm.symm
        left_inv := fun f => by ext k; simp
        right_inv := fun f => by ext k; simp }
    rw [hL, hR]
    exact (ePerm.sum_comp g6).symm
  -- Helper proving `|∑ L : Fin 4, a L * b L| ≤ 4 * K₁ * K₂`
  have h4 : ∀ (a1 a2 : Fin 4 → ℝ),
      (∀ L : Fin 4, |a1 L| ≤ K₁) → (∀ L : Fin 4, |a2 L| ≤ K₂) →
      |∑ L : Fin 4, a1 L * a2 L| ≤ 4 * K₁ * K₂ := by
    intro a1 a2 ha1 ha2
    calc |∑ L : Fin 4, a1 L * a2 L|
        ≤ ∑ L : Fin 4, K₁ * K₂ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L _ => ?_)
          rw [abs_mul]; exact mul_le_mul (ha1 L) (ha2 L) (abs_nonneg _) hK₁
      _ = 4 * K₁ * K₂ := by simp; ring
  -- General 3+3 contraction helper: given 3 indices on R₁ and 3 indices on R₂
  -- Instead of 8 separate permutations, prove each of the 8 slots cleanly by nested Finset.sum_comm!
  have hslot1 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, R₁ σ lam β μ * R₂ lam ρ ν α) A B C D) =
      ∑ L : Fin 4, R1E A L G' C * R2E L B D F' := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, Ei A σ * R₁ σ lam β μ * E β G' * E μ C) *
      (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, R₂ lam ρ ν α * E ρ B * E ν D * E α F'))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [factor_sum3_3]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![1, 5, 0, 3, 2, 4]
          invFun := ![2, 0, 4, 3, 5, 1]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (R₁ (f 2) lam (f 0) (f 4) * R₂ lam (f 3) (f 5) (f 1)) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]
      ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, Ei A σ * R₁ σ lam β μ * E β G' * E μ C) *
            E lam L) = R1E A L G' C := by
        unfold R1E tensorFrame13; simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun μ _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, R₂ lam ρ ν α * E ρ B * E ν D * E α F')) =
          R2E L B D F' := by
        unfold R2E tensorFrame13; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => by ring
      rw [ha, hb]
  have hslot2 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, R₁ lam ρ β μ * R₂ σ lam ν α) A B C D) =
      ∑ L : Fin 4, R1E L B G' C * R2E A L D F' := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, Ei A σ * R₂ σ lam ν α * E ν D * E α F') *
      (∑ ρ : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, R₁ lam ρ β μ * E ρ B * E β G' * E μ C))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [factor_sum3_3]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![4, 2, 0, 3, 5, 1]
          invFun := ![2, 5, 1, 3, 0, 4]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (R₁ lam (f 3) (f 0) (f 4) * R₂ (f 2) lam (f 5) (f 1)) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, Ei A σ * R₂ σ lam ν α * E ν D * E α F') *
            E lam L) = R2E A L D F' := by
        unfold R2E tensorFrame13; simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun α _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ ρ : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, R₁ lam ρ β μ * E ρ B * E β G' * E μ C)) =
          R1E L B G' C := by
        unfold R1E tensorFrame13; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => by ring
      rw [ha, hb, mul_comm]
  have hslot3 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, R₁ lam ν β μ * R₂ σ ρ lam α) A B C D) =
      ∑ L : Fin 4, R1E L D G' C * R2E A B L F' := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4, Ei A σ * R₂ σ ρ lam α * E ρ B * E α F') *
      (∑ ν : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, R₁ lam ν β μ * E ν D * E β G' * E μ C))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [factor_sum3_3]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![4, 2, 0, 1, 5, 3]
          invFun := ![2, 3, 1, 5, 0, 4]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (R₁ lam (f 5) (f 0) (f 4) * R₂ (f 2) (f 3) lam (f 1)) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4, Ei A σ * R₂ σ ρ lam α * E ρ B * E α F') *
            E lam L) = R2E A B L F' := by
        unfold R2E tensorFrame13; simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ ν : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, R₁ lam ν β μ * E ν D * E β G' * E μ C)) =
          R1E L D G' C := by
        unfold R1E tensorFrame13; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => by ring
      rw [ha, hb, mul_comm]
  have hslot4 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, R₁ lam α β μ * R₂ σ ρ ν lam) A B C D) =
      ∑ L : Fin 4, R1E L F' G' C * R2E A B D L := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, Ei A σ * R₂ σ ρ ν lam * E ρ B * E ν D) *
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, R₁ lam α β μ * E α F' * E β G' * E μ C))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [factor_sum3_3]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![4, 3, 0, 1, 5, 2]
          invFun := ![2, 3, 5, 1, 0, 4]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (R₁ lam (f 1) (f 0) (f 4) * R₂ (f 2) (f 3) (f 5) lam) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, Ei A σ * R₂ σ ρ ν lam * E ρ B * E ν D) *
            E lam L) = R2E A B D L := by
        unfold R2E tensorFrame13; simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
        exact Finset.sum_comm
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, R₁ lam α β μ * E α F' * E β G' * E μ C)) =
          R1E L F' G' C := by
        unfold R1E tensorFrame13; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => by ring
      rw [ha, hb, mul_comm]
  have hslot5 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, R₁ σ lam β ν * R₂ lam ρ α μ) A B C D) =
      ∑ L : Fin 4, R1E A L G' D * R2E L B F' C := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, Ei A σ * R₁ σ lam β ν * E β G' * E ν D) *
      (∑ ρ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, R₂ lam ρ α μ * E ρ B * E α F' * E μ C))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [factor_sum3_3]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![1, 4, 0, 3, 5, 2]
          invFun := ![2, 0, 5, 3, 1, 4]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (R₁ (f 2) lam (f 0) (f 5) * R₂ lam (f 3) (f 1) (f 4)) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, Ei A σ * R₁ σ lam β ν * E β G' * E ν D) *
            E lam L) = R1E A L G' D := by
        unfold R1E tensorFrame13; simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun ν _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ ρ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, R₂ lam ρ α μ * E ρ B * E α F' * E μ C)) =
          R2E L B F' C := by
        unfold R2E tensorFrame13; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => by ring
      rw [ha, hb]
  have hslot6 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, R₁ lam ρ β ν * R₂ σ lam α μ) A B C D) =
      ∑ L : Fin 4, R1E L B G' D * R2E A L F' C := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, Ei A σ * R₂ σ lam α μ * E α F' * E μ C) *
      (∑ ρ : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, R₁ lam ρ β ν * E ρ B * E β G' * E ν D))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [factor_sum3_3]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![4, 1, 0, 3, 2, 5]
          invFun := ![2, 1, 4, 3, 0, 5]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (R₁ lam (f 3) (f 0) (f 5) * R₂ (f 2) lam (f 1) (f 4)) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, Ei A σ * R₂ σ lam α μ * E α F' * E μ C) *
            E lam L) = R2E A L F' C := by
        unfold R2E tensorFrame13; simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun μ _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ ρ : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, R₁ lam ρ β ν * E ρ B * E β G' * E ν D)) =
          R1E L B G' D := by
        unfold R1E tensorFrame13; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [ha, hb, mul_comm]
  have hslot7 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, R₁ lam α β ν * R₂ σ ρ lam μ) A B C D) =
      ∑ L : Fin 4, R1E L F' G' D * R2E A B L C := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, Ei A σ * R₂ σ ρ lam μ * E ρ B * E μ C) *
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, R₁ lam α β ν * E α F' * E β G' * E ν D))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [factor_sum3_3]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![4, 3, 0, 1, 2, 5]
          invFun := ![2, 3, 4, 1, 0, 5]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (R₁ lam (f 1) (f 0) (f 5) * R₂ (f 2) (f 3) lam (f 4)) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, Ei A σ * R₂ σ ρ lam μ * E ρ B * E μ C) *
            E lam L) = R2E A B L C := by
        unfold R2E tensorFrame13; simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, R₁ lam α β ν * E α F' * E β G' * E ν D)) =
          R1E L F' G' D := by
        unfold R1E tensorFrame13; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [ha, hb, mul_comm]
  have hslot8 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, R₁ lam μ β ν * R₂ σ ρ α lam) A B C D) =
      ∑ L : Fin 4, R1E L C G' D * R2E A B F' L := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4, Ei A σ * R₂ σ ρ α lam * E ρ B * E α F') *
      (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, R₁ lam μ β ν * E μ C * E β G' * E ν D))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [factor_sum3_3]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![4, 2, 0, 1, 3, 5]
          invFun := ![2, 3, 1, 4, 0, 5]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (R₁ lam (f 4) (f 0) (f 5) * R₂ (f 2) (f 3) (f 1) lam) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4, Ei A σ * R₂ σ ρ α lam * E ρ B * E α F') *
            E lam L) = R2E A B F' L := by
        unfold R2E tensorFrame13; simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
        exact Finset.sum_comm
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, R₁ lam μ β ν * E μ C * E β G' * E ν D)) =
          R1E L C G' D := by
        unfold R1E tensorFrame13; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [ha, hb, mul_comm]
  unfold penroseQuadForm4
  simp_rw [tensorFrame13_add_tr, tensorFrame13_sub_tr, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hslot1, hslot2, hslot3, hslot4, hslot5, hslot6, hslot7, hslot8]
  have b1 := h4 (fun L => R1E A L G' C) (fun L => R2E L B D F') (fun L => hR₁ A L G' C) (fun L => hR₂ L B D F')
  have b2 := h4 (fun L => R1E L B G' C) (fun L => R2E A L D F') (fun L => hR₁ L B G' C) (fun L => hR₂ A L D F')
  have b3 := h4 (fun L => R1E L D G' C) (fun L => R2E A B L F') (fun L => hR₁ L D G' C) (fun L => hR₂ A B L F')
  have b4 := h4 (fun L => R1E L F' G' C) (fun L => R2E A B D L) (fun L => hR₁ L F' G' C) (fun L => hR₂ A B D L)
  have b5 := h4 (fun L => R1E A L G' D) (fun L => R2E L B F' C) (fun L => hR₁ A L G' D) (fun L => hR₂ L B F' C)
  have b6 := h4 (fun L => R1E L B G' D) (fun L => R2E A L F' C) (fun L => hR₁ L B G' D) (fun L => hR₂ A L F' C)
  have b7 := h4 (fun L => R1E L F' G' D) (fun L => R2E A B L C) (fun L => hR₁ L F' G' D) (fun L => hR₂ A B L C)
  have b8 := h4 (fun L => R1E L C G' D) (fun L => R2E A B F' L) (fun L => hR₁ L C G' D) (fun L => hR₂ A B F' L)
  refine (abs_add_le _ _).trans ?_
  have p1 : |(((∑ L, R1E A L G' C * R2E L B D F') - ∑ L, R1E L B G' C * R2E A L D F') -
      ∑ L, R1E L D G' C * R2E A B L F') - ∑ L, R1E L F' G' C * R2E A B D L| ≤ 16 * K₁ * K₂ := by
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
    linarith
  have p2 : |(((∑ L, R1E A L G' D * R2E L B F' C) - ∑ L, R1E L B G' D * R2E A L F' C) -
      ∑ L, R1E L F' G' D * R2E A B L C) - ∑ L, R1E L C G' D * R2E A B F' L| ≤ 16 * K₁ * K₂ := by
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
    linarith
  linarith

/-- Frame contraction bound for `christoffelAct14_4 Γ0 S0`:
`|∑ β, ∑ α, E β G' * E α F' * tensorFrame13 E Ei (christoffelAct14_4 Γ0 S0 0 β α) A B C D| ≤
  20 * K_Γ * K_S` (`0 sorry`). -/
lemma abs_tensorFrame13_christoffelAct14_le
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hEmul : E * Ei = 1)
    {K_Γ K_S : ℝ} (hKΓ : 0 ≤ K_Γ) (_hKS : 0 ≤ K_S)
    (Γ0 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (S0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hΓ : ∀ P Q R' : Fin 4, |tensorFrame12 E Ei Γ0 P Q R'| ≤ K_Γ)
    (hS : ∀ F₀ P Q R' T' : Fin 4,
      |∑ α : Fin 4, E α F₀ * tensorFrame13 E Ei (S0 α) P Q R' T'| ≤ K_S)
    (G' F' A B C D : Fin 4) :
    |∑ β : Fin 4, ∑ α : Fin 4,
      E β G' * E α F' *
        tensorFrame13 E Ei
          (fun σ ρ μ ν => christoffelAct14_4 (fun _ => Γ0) (fun _ => S0) 0 β α σ ρ μ ν)
          A B C D| ≤ 20 * K_Γ * K_S := by
  let ΓE := tensorFrame12 E Ei Γ0
  let SE : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun F₀ P Q R' T' =>
    ∑ α : Fin 4, E α F₀ * tensorFrame13 E Ei (S0 α) P Q R' T'
  have hslot_equiv : ∀ (perm : Equiv.Perm (Fin 6))
      (g6 : (Fin 6 → Fin 4) → ℝ),
      (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        g6 ![β, α, σ, ρ, μ, ν]) =
      ∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, ∑ x5 : Fin 4,
        g6 (fun k => ![x0, x1, x2, x3, x4, x5] (perm k)) := by
    intro perm g6
    let eTuple : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 6 → Fin 4) :=
      { toFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2]
        invFun := fun f => (f 0, f 1, f 2, f 3, f 4, f 5)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun f => by ext k; fin_cases k <;> rfl }
    have hL : (∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        g6 ![β, α, σ, ρ, μ, ν]) = ∑ f : Fin 6 → Fin 4, g6 f := by
      rw [← eTuple.sum_comp g6]; simp only [Fintype.sum_prod_type, eTuple, Equiv.coe_fn_mk]
    have hR : (∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, ∑ x5 : Fin 4,
        g6 (fun k => ![x0, x1, x2, x3, x4, x5] (perm k))) = ∑ f : Fin 6 → Fin 4, g6 (f ∘ perm) := by
      rw [← eTuple.sum_comp (fun f => g6 (f ∘ perm))]
      simp only [Fintype.sum_prod_type, eTuple, Equiv.coe_fn_mk, Function.comp_def]
    let ePerm : (Fin 6 → Fin 4) ≃ (Fin 6 → Fin 4) :=
      { toFun := fun f => f ∘ perm
        invFun := fun f => f ∘ perm.symm
        left_inv := fun f => by ext k; simp
        right_inv := fun f => by ext k; simp }
    rw [hL, hR]; exact (ePerm.sum_comp g6).symm
  have hslot1 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, Γ0 σ β lam * S0 α lam ρ μ ν) A B C D) =
      ∑ L : Fin 4, ΓE A G' L * SE F' L B C D := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ β : Fin 4, Ei A σ * Γ0 σ β lam * E β G') *
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        E α F' * S0 α lam ρ μ ν * E ρ B * E μ C * E ν D))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [factor_sum2_4]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![1, 2, 0, 3, 4, 5]
          invFun := ![2, 0, 1, 3, 4, 5]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (Γ0 (f 2) (f 0) lam * S0 (f 1) lam (f 3) (f 4) (f 5)) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ β : Fin 4, Ei A σ * Γ0 σ β lam * E β G') * E lam L) = ΓE A G' L := by
        unfold ΓE tensorFrame12; simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            E α F' * S0 α lam ρ μ ν * E ρ B * E μ C * E ν D)) = SE F' L B C D := by
        unfold SE tensorFrame13; simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [ha, hb]
  have hslot2 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, Γ0 lam β α * S0 lam σ ρ μ ν) A B C D) =
      ∑ L : Fin 4, ΓE L G' F' * SE L A B C D := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Ei A σ * S0 lam σ ρ μ ν * E ρ B * E μ C * E ν D) *
      (∑ β : Fin 4, ∑ α : Fin 4, Γ0 lam β α * E β G' * E α F'))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [mul_comm, factor_sum2_4]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            Ei A σ * S0 lam σ ρ μ ν * E ρ B * E μ C * E ν D) * E lam L) = SE L A B C D := by
        unfold SE tensorFrame13; simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun ν _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ β : Fin 4, ∑ α : Fin 4, Γ0 lam β α * E β G' * E α F')) = ΓE L G' F' := by
        unfold ΓE tensorFrame12; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun α _ => by ring
      rw [ha, hb, mul_comm]
  have hslot3 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, Γ0 lam β ρ * S0 α σ lam μ ν) A B C D) =
      ∑ L : Fin 4, ΓE L G' B * SE F' A L C D := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ α : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        E α F' * Ei A σ * S0 α σ lam μ ν * E μ C * E ν D) *
      (∑ β : Fin 4, ∑ ρ : Fin 4, Γ0 lam β ρ * E β G' * E ρ B))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [mul_comm, factor_sum2_4]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![0, 2, 3, 1, 4, 5]
          invFun := ![0, 3, 1, 2, 4, 5]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (Γ0 lam (f 0) (f 3) * S0 (f 1) (f 2) lam (f 4) (f 5)) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            E α F' * Ei A σ * S0 α σ lam μ ν * E μ C * E ν D) * E lam L) = SE F' A L C D := by
        unfold SE tensorFrame13; simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun ν _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ β : Fin 4, ∑ ρ : Fin 4, Γ0 lam β ρ * E β G' * E ρ B)) = ΓE L G' B := by
        unfold ΓE tensorFrame12; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun ρ _ => by ring
      rw [ha, hb, mul_comm]
  have hslot4 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, Γ0 lam β μ * S0 α σ ρ lam ν) A B C D) =
      ∑ L : Fin 4, ΓE L G' C * SE F' A B L D := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
        E α F' * Ei A σ * S0 α σ ρ lam ν * E ρ B * E ν D) *
      (∑ β : Fin 4, ∑ μ : Fin 4, Γ0 lam β μ * E β G' * E μ C))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [mul_comm, factor_sum2_4]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![0, 2, 3, 4, 1, 5]
          invFun := ![0, 4, 1, 2, 3, 5]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (Γ0 lam (f 0) (f 4) * S0 (f 1) (f 2) (f 3) lam (f 5)) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
            E α F' * Ei A σ * S0 α σ ρ lam ν * E ρ B * E ν D) * E lam L) = SE F' A B L D := by
        unfold SE tensorFrame13; simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ν _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ β : Fin 4, ∑ μ : Fin 4, Γ0 lam β μ * E β G' * E μ C)) = ΓE L G' C := by
        unfold ΓE tensorFrame12; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun μ _ => by ring
      rw [ha, hb, mul_comm]
  have hslot5 :
      (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (fun σ ρ μ ν => ∑ lam : Fin 4, Γ0 lam β ν * S0 α σ ρ μ lam) A B C D) =
      ∑ L : Fin 4, ΓE L G' D * SE F' A B C L := by
    rw [sum2_tf13_sum_lam]
    trans (∑ lam : Fin 4,
      (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
        E α F' * Ei A σ * S0 α σ ρ μ lam * E ρ B * E μ C) *
      (∑ β : Fin 4, ∑ ν : Fin 4, Γ0 lam β ν * E β G' * E ν D))
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [mul_comm, factor_sum2_4]
      let perm : Equiv.Perm (Fin 6) :=
        { toFun := ![0, 2, 3, 4, 5, 1]
          invFun := ![0, 5, 1, 2, 3, 4]
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun k => by fin_cases k <;> rfl }
      refine (hslot_equiv perm (fun f =>
        E (f 0) G' * E (f 1) F' * Ei A (f 2) *
          (Γ0 lam (f 0) (f 5) * S0 (f 1) (f 2) (f 3) (f 4) lam) *
          E (f 3) B * E (f 4) C * E (f 5) D)).trans ?_
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [perm, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]; ring
    · rw [frame_insert_one_tr hEmul]
      refine Finset.sum_congr rfl fun L _ => ?_
      have ha : (∑ lam : Fin 4,
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
            E α F' * Ei A σ * S0 α σ ρ μ lam * E ρ B * E μ C) * E lam L) = SE F' A B C L := by
        unfold SE tensorFrame13; simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
        exact Finset.sum_congr rfl fun lam _ => by ring
      have hb : (∑ lam : Fin 4, Ei L lam *
          (∑ β : Fin 4, ∑ ν : Fin 4, Γ0 lam β ν * E β G' * E ν D)) = ΓE L G' D := by
        unfold ΓE tensorFrame12; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun ν _ => by ring
      rw [ha, hb, mul_comm]
  unfold christoffelAct14_4
  simp_rw [tensorFrame13_sub_tr, mul_sub, Finset.sum_sub_distrib]
  rw [hslot1, hslot2, hslot3, hslot4, hslot5]
  have h4 : ∀ (a1 a2 : Fin 4 → ℝ),
      (∀ L : Fin 4, |a1 L| ≤ K_Γ) → (∀ L : Fin 4, |a2 L| ≤ K_S) →
      |∑ L : Fin 4, a1 L * a2 L| ≤ 4 * K_Γ * K_S := by
    intro a1 a2 ha1 ha2
    calc |∑ L : Fin 4, a1 L * a2 L|
        ≤ ∑ L : Fin 4, K_Γ * K_S := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L _ => ?_)
          rw [abs_mul]; exact mul_le_mul (ha1 L) (ha2 L) (abs_nonneg _) hKΓ
      _ = 4 * K_Γ * K_S := by simp; ring
  have b1 := h4 (fun L => ΓE A G' L) (fun L => SE F' L B C D) (fun L => hΓ A G' L) (fun L => hS F' L B C D)
  have b2 := h4 (fun L => ΓE L G' F') (fun L => SE L A B C D) (fun L => hΓ L G' F') (fun L => hS L A B C D)
  have b3 := h4 (fun L => ΓE L G' B) (fun L => SE F' A L C D) (fun L => hΓ L G' B) (fun L => hS F' A L C D)
  have b4 := h4 (fun L => ΓE L G' C) (fun L => SE F' A B L D) (fun L => hΓ L G' C) (fun L => hS F' A B L D)
  have b5 := h4 (fun L => ΓE L G' D) (fun L => SE F' A B C L) (fun L => hΓ L G' D) (fun L => hS F' A B C L)
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (abs_sub _ _) le_rfl)) le_rfl)) le_rfl).trans ?_
  linarith

private lemma collarTransportSumAbs4_bounds_wc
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
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (ikCurlP4 g Z A_aux x) P Q R'| ≤ SU) ∧
    (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (fun σ f b c => covDeriv12_4 g (ikCurlP4 g Z A_aux) x f σ b c)
        P Q R' T'| ≤ SU) := by
  intro E Ei x SU
  have hsum_eq := collarTransportSumAbs4_eq_sum_idx g T Z L₀ A_aux Ω_rot Ψ₀ r q ψ
  have hnn : 0 ≤ SU := by
    dsimp only [SU]; rw [hsum_eq]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpt : ∀ tidx : TransportIdx4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r q ψ| ≤ SU := fun tidx => by
    dsimp only [SU]; rw [hsum_eq]
    exact Finset.single_le_sum
      (f := fun idx' => |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r q ψ|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ tidx)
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
  refine ⟨hnn, hpt, ?_, ?_, ?_, ?_⟩
  · change (∑ P : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r q ψ|) ≤ SU
    dsimp only [SU, collarTransportSumAbs4]; linarith
  · change (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (Q, P, R'))) r q ψ|) ≤ SU
    dsimp only [SU, collarTransportSumAbs4]; linarith
  · change (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (P, Q, R')))))) r q ψ|) ≤ SU
    dsimp only [SU, collarTransportSumAbs4]; linarith
  · change (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Q, P, R', T')))))) r q ψ|) ≤ SU
    dsimp only [SU, collarTransportSumAbs4]; linarith

private lemma tensorFrame13_endomorphAct_sum2
    (E Ei : Matrix (Fin 4) (Fin 4) ℝ)
    (M_fn : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (R_fn : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (cM cR : Fin 4 → ℝ) (A₀ B₀ C₁ D₁ : Fin 4) :
    (∑ β : Fin 4, ∑ α : Fin 4, cM β * cR α *
      tensorFrame13 E Ei
        (fun σ ρ μ ν => endomorphAct13_4 (fun _ => M_fn β) (fun _ => R_fn α) 0 σ ρ μ ν)
        A₀ B₀ C₁ D₁) =
    tensorFrame13 E Ei
      (endomorphAct13_4
        (fun _ s l => ∑ β : Fin 4, cM β * M_fn β s l)
        (fun _ s r m n => ∑ α : Fin 4, cR α * R_fn α s r m n) 0)
      A₀ B₀ C₁ D₁ := by
  have hpull_α : ∀ β : Fin 4,
      (∑ α : Fin 4, cM β * cR α *
        tensorFrame13 E Ei
          (fun σ ρ μ ν => endomorphAct13_4 (fun _ => M_fn β) (fun _ => R_fn α) 0 σ ρ μ ν)
          A₀ B₀ C₁ D₁) =
      cM β * tensorFrame13 E Ei
        (endomorphAct13_4 (fun _ => M_fn β)
          (fun _ s r m n => ∑ α : Fin 4, cR α * R_fn α s r m n) 0) A₀ B₀ C₁ D₁ := by
    intro β
    have h1 : (∑ α : Fin 4, cM β * cR α *
        tensorFrame13 E Ei
          (fun σ ρ μ ν => endomorphAct13_4 (fun _ => M_fn β) (fun _ => R_fn α) 0 σ ρ μ ν)
          A₀ B₀ C₁ D₁) =
        cM β * tensorFrame13 E Ei
          (fun σ ρ μ ν => ∑ α : Fin 4, cR α *
            endomorphAct13_4 (fun _ => M_fn β) (fun _ => R_fn α) 0 σ ρ μ ν)
          A₀ B₀ C₁ D₁ := by
      rw [tensorFrame13_sum_wc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [tensorFrame13_smul_tr]; ring
    rw [h1]; congr 2; ext σ ρ μ ν
    unfold endomorphAct13_4
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      · congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => by ring
  simp_rw [hpull_α, ← tensorFrame13_smul_tr, ← tensorFrame13_sum_wc]
  congr 1; ext σ ρ μ ν
  unfold endomorphAct13_4
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun α _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun α _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun α _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun α _ => by ring

private lemma ikWaveRHS_S2_bound
    {E Ei Ginv : Matrix (Fin 4) (Fin 4) ℝ}
    {C_geom SU SW : ℝ}
    (hCg0 : 0 ≤ C_geom) (hCg1_le2 : C_geom ≤ C_geom ^ 2)
    (hSU_nn : 0 ≤ SU) (hSW_nn : 0 ≤ SW)
    (hEmul : E * Ei = 1)
    (B0 : Fin 4 → Fin 4 → ℝ)
    (dB0 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (P0 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dP0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ0 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (W0 R0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dR0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddR0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hginv_bd : ∀ A' B' : Fin 4, |(Ei * Ginv * Ei.transpose) A' B'| ≤ C_geom)
    (hR0_bd : ∀ P' Q' R'' T'' : Fin 4, |tensorFrame13 E Ei R0 P' Q' R'' T''| ≤ C_geom)
    (hdR0_bd : ∀ F_i P' Q' R'' T'' : Fin 4,
      |∑ α : Fin 4, E α F_i * tensorFrame13 E Ei (dR0 α) P' Q' R'' T''| ≤ C_geom)
    (hddR0_bd : ∀ G_i F_i P' Q' R'' T'' : Fin 4,
      |∑ β : Fin 4, ∑ α : Fin 4, E β G_i * E α F_i *
        tensorFrame13 E Ei (ddR0 β α) P' Q' R'' T''| ≤ C_geom)
    (hB_le_SU : (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei B0 P Q|) ≤ SU)
    (hdB_le_SU : (∑ P : Fin 4, ∑ Q' : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (fun σ c b => dB0 c σ b) P Q' R'|) ≤ SU)
    (hP_le_SU : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei P0 P Q R'|) ≤ SU)
    (hdP_le_SU : (∑ P : Fin 4, ∑ Q' : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (fun σ f b c => dP0 f σ b c) P Q' R' T'|) ≤ SU)
    (hW_pt : ∀ P Q R' T' : Fin 4, |tensorFrame13 E Ei W0 P Q R' T'| ≤ SW)
    (hΓ_bd : ∀ P Q R' : Fin 4, |tensorFrame12 E Ei Γ0 P Q R'| ≤ 2 * SU)
    (A₀ B₀ C₁ D₁ : Fin 4) :
    let dR_eff : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun _ s r m n => W0 s r m n - endomorphAct13_4 (fun _ => B0) (fun _ => R0) 0 s r m n
    |∑ α : Fin 4, ∑ β : Fin 4, Ginv β α *
      tensorFrame13 E Ei
        (fun σ ρ μ ν =>
          endomorphAct13_4 (fun _ s l => dB0 β s l)
            (fun _ s r m n => dR0 α s r m n) 0 σ ρ μ ν +
          endomorphAct13_4 (fun _ => B0)
            (fun _ s r m n => ddR0 β α s r m n)
              0 σ ρ μ ν -
          christoffelAct14_4 (fun _ => Γ0) (fun _ => dR0) 0 β α σ ρ μ ν -
          endomorphAct13_4 (fun _ s l => (1 / 2 : ℝ) * dP0 β s l α)
            (fun _ => R0) 0 σ ρ μ ν -
          endomorphAct13_4 (fun _ s l => (1 / 2 : ℝ) * P0 s l α)
            (fun _ s r m n => dR0 β s r m n) 0 σ ρ μ ν -
          penroseQuadForm4 dR_eff (fun _ => R0) 0 β α σ ρ μ ν -
          penroseQuadForm4 (fun _ => R0) dR_eff 0 β α σ ρ μ ν)
        A₀ B₀ C₁ D₁| ≤
    7928 * C_geom ^ 3 * (SU + SW) := by
  intro dR_eff
  let ginvE := Ei * Ginv * Ei.transpose
  have hginv_rec : ∀ β α : Fin 4,
      Ginv β α = ∑ G' : Fin 4, ∑ F' : Fin 4, ginvE G' F' * E β G' * E α F' :=
    invMetric_eq_frame_contract hEmul
  have hdouble_swap : ∀ (C : Fin 4 → Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ),
      (∑ α : Fin 4, ∑ β : Fin 4,
        (∑ G' : Fin 4, ∑ F' : Fin 4, C G' F' * E β G' * E α F') * T β α) =
      ∑ G' : Fin 4, ∑ F' : Fin 4, C G' F' * (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' * T β α) := by
    intro C T
    trans (∑ α : Fin 4, ∑ G' : Fin 4, ∑ F' : Fin 4, ∑ β : Fin 4,
      C G' F' * (E β G' * E α F' * T β α))
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun G' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun F' _ => ?_
      exact Finset.sum_congr rfl fun β _ => by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun G' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun F' _ => ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  let Term7 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun β α σ ρ μ ν =>
    endomorphAct13_4 (fun z s l => dB0 β s l)
      (fun z s r m n => dR0 α s r m n) 0 σ ρ μ ν +
    endomorphAct13_4 (fun _ => B0)
      (fun z s r m n => ddR0 β α s r m n)
        0 σ ρ μ ν -
    christoffelAct14_4 (fun _ => Γ0) (fun _ => dR0) 0 β α σ ρ μ ν -
    endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * dP0 β s l α)
      (fun _ => R0) 0 σ ρ μ ν -
    endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P0 s l α)
      (fun z s r m n => dR0 β s r m n) 0 σ ρ μ ν -
    penroseQuadForm4 dR_eff (fun _ => R0) 0 β α σ ρ μ ν -
    penroseQuadForm4 (fun _ => R0) dR_eff 0 β α σ ρ μ ν
  have hrew2 :
      (∑ α : Fin 4, ∑ β : Fin 4, Ginv β α * tensorFrame13 E Ei (Term7 β α) A₀ B₀ C₁ D₁) =
      ∑ G' : Fin 4, ∑ F' : Fin 4, ginvE G' F' *
        (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei (Term7 β α) A₀ B₀ C₁ D₁) := by
    simp_rw [hginv_rec]; exact hdouble_swap ginvE _
  change |∑ α : Fin 4, ∑ β : Fin 4, Ginv β α * tensorFrame13 E Ei (Term7 β α) A₀ B₀ C₁ D₁| ≤ _
  rw [hrew2]
  have hGF_bd : ∀ G' F' : Fin 4,
      |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
        tensorFrame13 E Ei (Term7 β α) A₀ B₀ C₁ D₁| ≤
      320 * C_geom ^ 2 * (SU + SW) := by
    intro G' F'
    dsimp only [Term7]
    simp_rw [tensorFrame13_sub_tr, tensorFrame13_add_tr, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    -- Term 1
    have ht1 :
        |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei
            (fun σ ρ μ ν => endomorphAct13_4 (fun z s l => dB0 β s l)
              (fun z s r m n => dR0 α s r m n) 0 σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤ 4 * C_geom * SU := by
      let M1 : Fin 4 → Fin 4 → ℝ := fun s l => ∑ β : Fin 4, E β G' * dB0 β s l
      let R1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun s r m n =>
        ∑ α : Fin 4, E α F' * dR0 α s r m n
      have heq1 :
          (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
            tensorFrame13 E Ei
              (fun σ ρ μ ν => endomorphAct13_4 (fun z s l => dB0 β s l)
                (fun z s r m n => dR0 α s r m n) 0 σ ρ μ ν)
              A₀ B₀ C₁ D₁) =
          tensorFrame13 E Ei (endomorphAct13_4 (fun _ => M1) (fun _ => R1) 0) A₀ B₀ C₁ D₁ :=
        tensorFrame13_endomorphAct_sum2 E Ei (fun β s l => dB0 β s l)
          (fun α s r m n => dR0 α s r m n)
          (fun β => E β G') (fun α => E α F') A₀ B₀ C₁ D₁
      rw [heq1]
      have hR1_bd : ∀ P Q R' T' : Fin 4, |tensorFrame13 E Ei R1 P Q R' T'| ≤ C_geom :=
        fun P Q R' T' => by
          have hr : tensorFrame13 E Ei R1 P Q R' T' =
              ∑ α : Fin 4, E α F' *
                tensorFrame13 E Ei
                  (fun σ ρ μ ν => dR0 α σ ρ μ ν) P Q R' T' := by
            dsimp only [R1]; rw [tensorFrame13_sum_wc]
            exact Finset.sum_congr rfl fun α _ =>
              tensorFrame13_smul_tr E Ei (E α F') _ P Q R' T'
          rw [hr]; exact hdR0_bd F' P Q R' T'
      have hM1_le : (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei M1 P Q|) ≤ SU := by
        have hm : ∀ P Q : Fin 4, tensorFrame11 E Ei M1 P Q =
            tensorFrame12 E Ei (fun σ c b => dB0 c σ b) P G' Q := fun P Q => by
          unfold tensorFrame11 tensorFrame12 M1
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hm]
        calc (∑ P : Fin 4, ∑ Q : Fin 4,
                |tensorFrame12 E Ei (fun σ c b => dB0 c σ b) P G' Q|)
            ≤ ∑ P : Fin 4, ∑ Q' : Fin 4, ∑ R' : Fin 4,
                |tensorFrame12 E Ei (fun σ c b => dB0 c σ b) P Q' R'| := by
              refine Finset.sum_le_sum fun P _ => ?_
              exact Finset.single_le_sum
                (f := fun Q' => ∑ R',
                  |tensorFrame12 E Ei (fun σ c b => dB0 c σ b) P Q' R'|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ G')
          _ ≤ SU := hdB_le_SU
      exact (abs_tensorFrame13_endomorphAct_le_tr hEmul hCg0 M1 R1 hR1_bd A₀ B₀ C₁ D₁).trans
        (mul_le_mul_of_nonneg_left hM1_le (by positivity))
    -- Term 2
    have ht2 :
        |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei
            (fun σ ρ μ ν => endomorphAct13_4 (fun _ => B0)
              (fun z s r m n => ddR0 β α s r m n)
              0 σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤ 4 * C_geom * SU := by
      let R2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun s r m n =>
        ∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          ddR0 β α s r m n
      have heq2 :
          (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
            tensorFrame13 E Ei
              (fun σ ρ μ ν => endomorphAct13_4 (fun _ => B0)
                (fun z s r m n => ddR0 β α s r m n)
                0 σ ρ μ ν)
              A₀ B₀ C₁ D₁) =
          tensorFrame13 E Ei (endomorphAct13_4 (fun _ => B0) (fun _ => R2) 0) A₀ B₀ C₁ D₁ := by
        simp_rw [← tensorFrame13_smul_tr, ← tensorFrame13_sum_wc]
        congr 1; ext σ ρ μ ν
        unfold endomorphAct13_4 R2
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        have hswap3 : ∀ (f : Fin 4 → Fin 4 → Fin 4 → ℝ),
            (∑ β : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4, f β α lam) =
            ∑ lam : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, f β α lam := fun f => by
          trans (∑ β : Fin 4, ∑ lam : Fin 4, ∑ α : Fin 4, f β α lam)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
        congr 1
        · congr 1
          · congr 1
            · rw [hswap3]; exact Finset.sum_congr rfl fun lam _ =>
                Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
            · rw [hswap3]; exact Finset.sum_congr rfl fun lam _ =>
                Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
          · rw [hswap3]; exact Finset.sum_congr rfl fun lam _ =>
              Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
        · rw [hswap3]; exact Finset.sum_congr rfl fun lam _ =>
            Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
      rw [heq2]
      have hR2_bd : ∀ P Q R' T' : Fin 4, |tensorFrame13 E Ei R2 P Q R' T'| ≤ C_geom :=
        fun P Q R' T' => by
          have hr : tensorFrame13 E Ei R2 P Q R' T' =
              ∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
                tensorFrame13 E Ei
                  (fun σ ρ μ ν => ddR0 β α σ ρ μ ν)
                  P Q R' T' := by
            dsimp only [R2]; simp_rw [tensorFrame13_sum_wc]
            exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
              tensorFrame13_smul_tr E Ei (E β G' * E α F') _ P Q R' T'
          rw [hr]; exact hddR0_bd G' F' P Q R' T'
      exact (abs_tensorFrame13_endomorphAct_le_tr hEmul hCg0 (B0) R2 hR2_bd A₀ B₀ C₁ D₁).trans
        (mul_le_mul_of_nonneg_left hB_le_SU (by positivity))
    -- Term 3
    have ht3 :
        |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei
            (fun σ ρ μ ν => christoffelAct14_4 (fun _ => Γ0) (fun _ => dR0) 0 β α σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤ 40 * C_geom * SU := by
      have hc : |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei
            (fun σ ρ μ ν => christoffelAct14_4 (fun _ => Γ0) (fun _ => dR0) 0 β α σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤ 20 * (2 * SU) * C_geom :=
        abs_tensorFrame13_christoffelAct14_le hEmul (by linarith : 0 ≤ 2 * SU) hCg0
          (Γ0) (dR0) hΓ_bd hdR0_bd G' F' A₀ B₀ C₁ D₁
      exact hc.trans (by linarith [show 20 * (2 * SU) * C_geom = 40 * C_geom * SU by ring])
    -- Term 4
    have ht4 :
        |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei
            (fun σ ρ μ ν => endomorphAct13_4
              (fun z s l => (1 / 2 : ℝ) * dP0 β s l α)
              (fun _ => R0) 0 σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤ 4 * C_geom * SU := by
      let M4 : Fin 4 → Fin 4 → ℝ := fun s l =>
        (1 / 2 : ℝ) * ∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' * dP0 β s l α
      have heq4 :
          (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
            tensorFrame13 E Ei
              (fun σ ρ μ ν => endomorphAct13_4
                (fun z s l => (1 / 2 : ℝ) * dP0 β s l α)
                (fun _ => R0) 0 σ ρ μ ν)
              A₀ B₀ C₁ D₁) =
          tensorFrame13 E Ei (endomorphAct13_4 (fun _ => M4) (fun _ => R0) 0)
            A₀ B₀ C₁ D₁ := by
        simp_rw [← tensorFrame13_smul_tr, ← tensorFrame13_sum_wc]
        congr 1; ext σ ρ μ ν
        unfold endomorphAct13_4 M4
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        have hswap3 : ∀ (f : Fin 4 → Fin 4 → Fin 4 → ℝ),
            (∑ β : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4, f β α lam) =
            ∑ lam : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, f β α lam := fun f => by
          trans (∑ β : Fin 4, ∑ lam : Fin 4, ∑ α : Fin 4, f β α lam)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
        congr 1
        · congr 1
          · congr 1
            · rw [hswap3]; exact Finset.sum_congr rfl fun lam _ =>
                Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
            · rw [hswap3]; exact Finset.sum_congr rfl fun lam _ =>
                Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
          · rw [hswap3]; exact Finset.sum_congr rfl fun lam _ =>
              Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
        · rw [hswap3]; exact Finset.sum_congr rfl fun lam _ =>
            Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
      rw [heq4]
      have hM4_le : (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei M4 P Q|) ≤ SU := by
        have hm : ∀ P Q : Fin 4, tensorFrame11 E Ei M4 P Q =
            (1 / 2 : ℝ) * tensorFrame13 E Ei
              (fun σ f b c => dP0 f σ b c) P G' Q F' := fun P Q => by
          unfold tensorFrame11 tensorFrame13 M4
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun α _ => by ring
        simp_rw [hm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hfac12 : ∀ (fn : Fin 4 → Fin 4 → ℝ),
            (∑ P : Fin 4, ∑ Q : Fin 4, (1 / 2 : ℝ) * fn P Q) =
            (1 / 2 : ℝ) * (∑ P : Fin 4, ∑ Q : Fin 4, fn P Q) := fun _ => by
          simp_rw [Finset.mul_sum]
        rw [hfac12]
        have hsum6 :
            (∑ P : Fin 4, ∑ Q : Fin 4,
              |tensorFrame13 E Ei (fun σ f b c => dP0 f σ b c) P G' Q F'|) ≤
            ∑ P : Fin 4, ∑ Q' : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
              |tensorFrame13 E Ei (fun σ f b c => dP0 f σ b c) P Q' R' T'| := by
          refine Finset.sum_le_sum fun P _ => ?_
          refine le_trans (Finset.sum_le_sum fun Q _ => Finset.single_le_sum
            (f := fun T' => |tensorFrame13 E Ei
              (fun σ f b c => dP0 f σ b c) P G' Q T'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ F')) ?_
          exact Finset.single_le_sum
            (f := fun Q' => ∑ R', ∑ T',
              |tensorFrame13 E Ei (fun σ f b c => dP0 f σ b c) P Q' R' T'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ G')
        have hb6 : (∑ P : Fin 4, ∑ Q' : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
            |tensorFrame13 E Ei (fun σ f b c => dP0 f σ b c) P Q' R' T'|) ≤ SU :=
          hdP_le_SU
        linarith
      exact (abs_tensorFrame13_endomorphAct_le_tr hEmul hCg0 M4 (R0)
        hR0_bd A₀ B₀ C₁ D₁).trans (mul_le_mul_of_nonneg_left hM4_le (by positivity))
    -- Term 5
    have ht5 :
        |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei
            (fun σ ρ μ ν => endomorphAct13_4
              (fun z s l => (1 / 2 : ℝ) * P0 s l α)
              (fun z s r m n => dR0 β s r m n) 0 σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤ 4 * C_geom * SU := by
      let M5 : Fin 4 → Fin 4 → ℝ := fun s l => (1 / 2 : ℝ) * ∑ α : Fin 4, E α F' * P0 s l α
      let R5 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun s r m n =>
        ∑ β : Fin 4, E β G' * dR0 β s r m n
      have heq5 :
          (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
            tensorFrame13 E Ei
              (fun σ ρ μ ν => endomorphAct13_4
                (fun z s l => (1 / 2 : ℝ) * P0 s l α)
                (fun z s r m n => dR0 β s r m n) 0 σ ρ μ ν)
              A₀ B₀ C₁ D₁) =
          tensorFrame13 E Ei (endomorphAct13_4 (fun _ => M5) (fun _ => R5) 0) A₀ B₀ C₁ D₁ := by
        simp_rw [← tensorFrame13_smul_tr, ← tensorFrame13_sum_wc]
        congr 1; ext σ ρ μ ν
        unfold endomorphAct13_4 M5 R5
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        have hswap35 : ∀ (f : Fin 4 → Fin 4 → Fin 4 → ℝ),
            (∑ β : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4, f β α lam) =
            ∑ lam : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, f β α lam := fun f => by
          trans (∑ β : Fin 4, ∑ lam : Fin 4, ∑ α : Fin 4, f β α lam)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
        congr 1
        · congr 1
          · congr 1
            · rw [hswap35]; exact Finset.sum_congr rfl fun lam _ =>
                Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
            · rw [hswap35]; exact Finset.sum_congr rfl fun lam _ =>
                Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
          · rw [hswap35]; exact Finset.sum_congr rfl fun lam _ =>
              Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
        · rw [hswap35]; exact Finset.sum_congr rfl fun lam _ =>
            Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
      rw [heq5]
      have hR5_bd : ∀ P Q R' T' : Fin 4, |tensorFrame13 E Ei R5 P Q R' T'| ≤ C_geom :=
        fun P Q R' T' => by
          have hr : tensorFrame13 E Ei R5 P Q R' T' =
              ∑ β : Fin 4, E β G' *
                tensorFrame13 E Ei
                  (fun σ ρ μ ν => dR0 β σ ρ μ ν) P Q R' T' := by
            dsimp only [R5]; rw [tensorFrame13_sum_wc]
            exact Finset.sum_congr rfl fun β _ =>
              tensorFrame13_smul_tr E Ei (E β G') _ P Q R' T'
          rw [hr]; exact hdR0_bd G' P Q R' T'
      have hM5_le : (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei M5 P Q|) ≤ SU := by
        have hm : ∀ P Q : Fin 4, tensorFrame11 E Ei M5 P Q =
            (1 / 2 : ℝ) * tensorFrame12 E Ei (P0) P Q F' := fun P Q => by
          unfold tensorFrame11 tensorFrame12 M5
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun α _ => by ring
        simp_rw [hm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hfac12 : ∀ (fn : Fin 4 → Fin 4 → ℝ),
            (∑ P : Fin 4, ∑ Q : Fin 4, (1 / 2 : ℝ) * fn P Q) =
            (1 / 2 : ℝ) * (∑ P : Fin 4, ∑ Q : Fin 4, fn P Q) := fun _ => by
          simp_rw [Finset.mul_sum]
        rw [hfac12]
        have hsum5 :
            (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame12 E Ei (P0) P Q F'|) ≤
            ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, |tensorFrame12 E Ei (P0) P Q R'| := by
          refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q _ =>
            Finset.single_le_sum (f := fun R' => |tensorFrame12 E Ei (P0) P Q R'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ F')
        have hb5 : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, |tensorFrame12 E Ei (P0) P Q R'|) ≤
            SU := hP_le_SU
        linarith
      exact (abs_tensorFrame13_endomorphAct_le_tr hEmul hCg0 M5 R5 hR5_bd A₀ B₀ C₁ D₁).trans
        (mul_le_mul_of_nonneg_left hM5_le (by positivity))
    -- Terms 6 & 7
    have hdR_bd : ∀ P Q R' T' : Fin 4,
        |tensorFrame13 E Ei (dR_eff 0) P Q R' T'| ≤ SW + 4 * C_geom * SU := by
      intro P Q R' T'
      dsimp only [dR_eff]
      rw [tensorFrame13_sub_tr]
      have he := (abs_tensorFrame13_endomorphAct_le_tr hEmul hCg0 (B0) (R0)
        hR0_bd P Q R' T').trans (mul_le_mul_of_nonneg_left hB_le_SU (by positivity))
      exact (abs_sub _ _).trans (add_le_add (hW_pt P Q R' T') he)
    have ht6 :
        |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei
            (fun σ ρ μ ν => penroseQuadForm4 dR_eff (fun _ => R0) 0 β α σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤ 32 * (SW + 4 * C_geom * SU) * C_geom :=
      abs_tensorFrame13_penroseQuadForm_le hEmul (by positivity) hCg0
        (dR_eff 0) (R0) hdR_bd hR0_bd G' F' A₀ B₀ C₁ D₁
    have ht7 :
        |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei
            (fun σ ρ μ ν => penroseQuadForm4 (fun _ => R0) dR_eff 0 β α σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤ 32 * C_geom * (SW + 4 * C_geom * SU) :=
      abs_tensorFrame13_penroseQuadForm_le hEmul hCg0 (by positivity)
        (R0) (dR_eff 0) hR0_bd hdR_bd G' F' A₀ B₀ C₁ D₁
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add ((abs_sub _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4))
          ht5)) ht6)) ht7).trans ?_)
    have hCS1 : C_geom * SU ≤ C_geom ^ 2 * SU :=
      mul_le_mul_of_nonneg_right hCg1_le2 hSU_nn
    have hCSW : C_geom * SW ≤ C_geom ^ 2 * SW :=
      mul_le_mul_of_nonneg_right hCg1_le2 hSW_nn
    have hC2S : 0 ≤ C_geom ^ 2 * SU := by positivity
    have hC2W : 0 ≤ C_geom ^ 2 * SW := by positivity
    have hexp :
        4 * C_geom * SU + 4 * C_geom * SU + 40 * C_geom * SU + 4 * C_geom * SU +
          4 * C_geom * SU + 32 * (SW + 4 * C_geom * SU) * C_geom +
          32 * C_geom * (SW + 4 * C_geom * SU) =
        56 * (C_geom * SU) + 256 * (C_geom ^ 2 * SU) + 64 * (C_geom * SW) := by ring
    rw [hexp]
    linarith only [hCS1, hCSW, hC2S, hC2W]
  calc |∑ G' : Fin 4, ∑ F' : Fin 4, ginvE G' F' *
          (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
            tensorFrame13 E Ei (Term7 β α) A₀ B₀ C₁ D₁)|
      ≤ ∑ G' : Fin 4, ∑ F' : Fin 4, C_geom * (320 * C_geom ^ 2 * (SU + SW)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun G' _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun F' _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hginv_bd G' F') (hGF_bd G' F') (abs_nonneg _) hCg0
    _ = 5120 * C_geom ^ 3 * (SU + SW) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat]
        ring
    _ ≤ 7928 * C_geom ^ 3 * (SU + SW) := by
        have hC3_nn : 0 ≤ C_geom ^ 3 * (SU + SW) := by positivity
        linarith only [hC3_nn]

/-- Pointwise phase-frame bound for `(□_g W_IK)_E`: every component of
`tensorFrame13 E Ei (fun σ ρ μ ν => ∑ α, ∑ β, (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g W_IK) x β α σ ρ μ ν)`
is bounded in absolute value by `8192 * C_geom ^ 3 * (collarTransportSumAbs4 + collarWeylSumAbs4)`
(`0 sorry`). -/
lemma ikWaveRHS_phaseFrame_pointwise_le
    {Ω U : Set Vec4} {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {Ψ₀ : ℝ → Vec3 → Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    {Ω_rot r_star C_geom : ℝ} {q : Vec3} (ψ : ℝ)
    (hCg : 1 ≤ C_geom)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_skew : ∀ z ∈ U, ∀ p q : Fin 4, A_aux z p q + A_aux z q p = 0)
    (hxU : Ψ₀ r_star (rotZ3 ψ q) ∈ U)
    (hEmul : collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ *
      collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ = 1)
    (hginv_bd : ∀ A' B' : Fin 4,
      |(collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ *
        (g (Ψ₀ r_star (rotZ3 ψ q)))⁻¹ *
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ).transpose) A' B'| ≤ C_geom)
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
    (hddR0_bd : ∀ G_i F_i P' Q' R'' T'' : Fin 4,
      |∑ β : Fin 4, ∑ α : Fin 4,
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ β G_i *
          collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ α F_i *
          tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (fun σ ρ μ ν =>
              covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) (Ψ₀ r_star (rotZ3 ψ q)) β α σ ρ μ ν)
            P' Q' R'' T''| ≤ C_geom)
    (A₀ B₀ C₁ D₁ : Fin 4) :
    let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
    let Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ
    let x := Ψ₀ r_star (rotZ3 ψ q)
    let W_IK := ikModifiedCurvature4 g Z A_aux
    |tensorFrame13 E Ei
      (fun σ ρ μ ν =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g W_IK) x β α σ ρ μ ν)
      A₀ B₀ C₁ D₁| ≤
      8192 * C_geom ^ 3 *
        (collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ +
         collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ) := by
  intro E Ei x W_IK
  have hCg0 : 0 ≤ C_geom := by linarith
  have hCg1_le2 : C_geom ≤ C_geom ^ 2 := by nlinarith
  rcases (⟨_, rfl⟩ : ∃ SU, SU = collarTransportSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ) with
    ⟨SU, hSU_def⟩
  rcases (⟨_, rfl⟩ : ∃ SW, SW = collarWeylSumAbs4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ) with
    ⟨SW, hSW_def⟩
  rw [← hSU_def, ← hSW_def]
  have hSU_bds := collarTransportSumAbs4_bounds_wc g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ
  have hSU_nn : 0 ≤ SU := by rw [hSU_def]; exact hSU_bds.1
  have hSW_nn : 0 ≤ SW := by
    rw [hSW_def, collarWeylSumAbs4_eq_sum_idx]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hW_pt : ∀ P Q R' T' : Fin 4, |tensorFrame13 E Ei (W_IK x) P Q R' T'| ≤ SW := fun P Q R' T' => by
    have hraw : tensorFrame13 E Ei (W_IK x) P Q R' T' =
        collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (P, Q, R', T') r_star q ψ := by
      unfold collarWeylRaw4; rfl
    rw [hraw, hSW_def, collarWeylSumAbs4_eq_sum_idx]
    exact Finset.single_le_sum
      (f := fun idx' : WaveIdx4 => |collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (P, Q, R', T'))
  let B_IK := ikDeformB4 g Z A_aux
  let P_IK := ikCurlP4 g Z A_aux
  let Γ_eff : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun z s a c => covDeriv11_4 g B_IK z a s c + (1 / 2 : ℝ) * P_IK z s c a
  let dR_eff : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun z s r m n => W_IK z s r m n - endomorphAct13_4 B_IK (riemann4 g) z s r m n
  have hB_le_SU : (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (B_IK x) P Q|) ≤ SU := by
    rw [hSU_def]; exact hSU_bds.2.2.1
  have hdB_le_SU : (∑ P : Fin 4, ∑ Q' : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g B_IK x c σ b) P Q' R'|) ≤ SU := by
    rw [hSU_def]; exact hSU_bds.2.2.2.1
  have hP_le_SU : (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei (P_IK x) P Q R'|) ≤ SU := by
    rw [hSU_def]; exact hSU_bds.2.2.2.2.1
  have hdP_le_SU : (∑ P : Fin 4, ∑ Q' : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (fun σ f b c => covDeriv12_4 g P_IK x f σ b c) P Q' R' T'|) ≤ SU := by
    rw [hSU_def]; exact hSU_bds.2.2.2.2.2
  have htr_dB_pt : ∀ Q P R' : Fin 4,
      |tensorFrame12 E Ei (fun σ a c => covDeriv11_4 g B_IK x a σ c) P R' Q| ≤ SU := by
    intro Q P R'
    have hraw : tensorFrame12 E Ei (fun σ a c => covDeriv11_4 g B_IK x a σ c) P R' Q =
        collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (R', P, Q))) r_star q ψ := by
      unfold collarTransportRaw4; rfl
    rw [hraw, hSU_def]; exact hSU_bds.2.1 _
  have htr_P_pt : ∀ P R' Q : Fin 4,
      |tensorFrame12 E Ei (P_IK x) P R' Q| ≤ SU := by
    intro P R' Q
    have hraw : tensorFrame12 E Ei (P_IK x) P R' Q =
        collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (P, R', Q)))))) r_star q ψ := by
      unfold collarTransportRaw4; rfl
    rw [hraw, hSU_def]; exact hSU_bds.2.1 _
  have hxU' : x ∈ U := hxU
  change E * Ei = 1 at hEmul
  change ∀ A' B' : Fin 4, |(Ei * (g x)⁻¹ * Ei.transpose) A' B'| ≤ C_geom at hginv_bd
  change ∀ P' Q' R'' T'' : Fin 4,
    |tensorFrame13 E Ei (riemann4 g x) P' Q' R'' T''| ≤ C_geom at hR0_bd
  change ∀ F_i P' Q' R'' T'' : Fin 4,
    |∑ α : Fin 4, E α F_i *
      tensorFrame13 E Ei (fun σ ρ μ ν => covDeriv13_4 g (riemann4 g) x α σ ρ μ ν) P' Q' R'' T''| ≤
      C_geom at hdR0_bd
  change ∀ G_i F_i P' Q' R'' T'' : Fin 4,
    |∑ β : Fin 4, ∑ α : Fin 4, E β G_i * E α F_i *
      tensorFrame13 E Ei
        (fun σ ρ μ ν => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν)
        P' Q' R'' T''| ≤ C_geom at hddR0_bd
  clear hSU_bds hxU
  clear_value E Ei x
  have hΓ_bd : ∀ P Q R' : Fin 4, |tensorFrame12 E Ei (Γ_eff x) P Q R'| ≤ 2 * SU := by
    intro P Q R'
    have hsplit : tensorFrame12 E Ei (Γ_eff x) P Q R' =
        tensorFrame12 E Ei (fun σ a c => covDeriv11_4 g B_IK x a σ c) P Q R' +
        (1 / 2 : ℝ) * tensorFrame12 E Ei (P_IK x) P R' Q := by
      dsimp only [Γ_eff]
      rw [tensorFrame12_add_tr, tensorFrame12_smul_tr]
      congr 2; unfold tensorFrame12
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit]
    have b1 := htr_dB_pt R' P Q
    have b2 := htr_P_pt P R' Q
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hwave : (fun σ ρ μ ν =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g W_IK) x β α σ ρ μ ν) =
      (fun σ ρ μ ν =>
        (∑ α : Fin 4, ∑ β : Fin 4,
          ((∑ q' : Fin 4, B_IK x β q' * (g x)⁻¹ q' α) +
           (∑ p' : Fin 4, (g x)⁻¹ β p' * B_IK x α p')) *
            (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
             penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)) +
        (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
          (endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
           endomorphAct13_4 B_IK
             (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν -
           christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
           endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
             (riemann4 g) x σ ρ μ ν -
           endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
           penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
           penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν))) := by
    ext σ ρ μ ν
    exact ionescu_klainerman_modified_curvature_wave_equation hVac hOpenU hU_Ω hZ hA hA_skew
      hxU' σ ρ μ ν
  have htf_sum2 : ∀ (c : Fin 4 → Fin 4 → ℝ)
      (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      tensorFrame13 E Ei (fun σ ρ μ ν => ∑ α : Fin 4, ∑ β : Fin 4, c β α * S β α σ ρ μ ν)
        A₀ B₀ C₁ D₁ =
      ∑ α : Fin 4, ∑ β : Fin 4, c β α * tensorFrame13 E Ei (S β α) A₀ B₀ C₁ D₁ := by
    intro c S
    simp_rw [tensorFrame13_sum_wc]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      tensorFrame13_smul_tr E Ei (c β α) (S β α) A₀ B₀ C₁ D₁
  have hsplit_main :
      tensorFrame13 E Ei
        (fun σ ρ μ ν =>
          (∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ q' : Fin 4, B_IK x β q' * (g x)⁻¹ q' α) +
             (∑ p' : Fin 4, (g x)⁻¹ β p' * B_IK x α p')) *
              (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
               penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)) +
          (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
            (endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
               (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
             endomorphAct13_4 B_IK
               (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν -
             christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
             endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
               (riemann4 g) x σ ρ μ ν -
             endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
               (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
             penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
             penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν)))
        A₀ B₀ C₁ D₁ =
      (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ q' : Fin 4, B_IK x β q' * (g x)⁻¹ q' α) +
         (∑ p' : Fin 4, (g x)⁻¹ β p' * B_IK x α p')) *
          tensorFrame13 E Ei
            (fun σ ρ μ ν =>
              covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
               penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)
            A₀ B₀ C₁ D₁) +
      (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        tensorFrame13 E Ei
          (fun σ ρ μ ν =>
            endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
               (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
             endomorphAct13_4 B_IK
               (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν -
             christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
             endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
               (riemann4 g) x σ ρ μ ν -
             endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
               (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
             penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
             penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν)
          A₀ B₀ C₁ D₁) := by
    rw [tensorFrame13_add_tr]
    exact congrArg₂ (· + ·) (htf_sum2 _ _) (htf_sum2 (fun β α => (g x)⁻¹ β α) _)
  rw [hwave, hsplit_main]
  let ginvE := Ei * (g x)⁻¹ * Ei.transpose
  have hginv_rec : ∀ β α : Fin 4,
      (g x)⁻¹ β α = ∑ G' : Fin 4, ∑ F' : Fin 4, ginvE G' F' * E β G' * E α F' :=
    invMetric_eq_frame_contract hEmul
  have hB_rec : ∀ σ b : Fin 4,
      B_IK x σ b = ∑ P : Fin 4, ∑ Q : Fin 4, E σ P * tensorFrame11 E Ei (B_IK x) P Q * Ei Q b :=
    tensor11_eq_frame_contract hEmul (B_IK x)
  have hEiE : ∀ Q P' : Fin 4, ∑ q' : Fin 4, Ei Q q' * E q' P' = if Q = P' then 1 else 0 :=
    fun Q P' => by
      have hEinv : Ei * E = 1 := mul_eq_one_comm.mp hEmul
      rw [← Matrix.mul_apply, hEinv, Matrix.one_apply]
  have hdouble_swap : ∀ (C : Fin 4 → Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ),
      (∑ α : Fin 4, ∑ β : Fin 4,
        (∑ G' : Fin 4, ∑ F' : Fin 4, C G' F' * E β G' * E α F') * T β α) =
      ∑ G' : Fin 4, ∑ F' : Fin 4, C G' F' * (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' * T β α) := by
    intro C T
    trans (∑ α : Fin 4, ∑ G' : Fin 4, ∑ F' : Fin 4, ∑ β : Fin 4,
      C G' F' * (E β G' * E α F' * T β α))
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun G' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun F' _ => ?_
      exact Finset.sum_congr rfl fun β _ => by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun G' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun F' _ => ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum5_contract : ∀ (a b : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ q' : Fin 4, (∑ i1 : Fin 4, ∑ i2 : Fin 4, a q' i1 i2) *
        (∑ j1 : Fin 4, ∑ j2 : Fin 4, b q' j1 j2)) =
      ∑ i1 : Fin 4, ∑ j2 : Fin 4, ∑ j1 : Fin 4, ∑ i2 : Fin 4,
        ∑ q' : Fin 4, a q' i1 i2 * b q' j1 j2 := by
    intro a b
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    let e5 : Fin 4 × (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
        (Fin 4 × Fin 4 × Fin 4 × Fin 4) × Fin 4 :=
      { toFun := fun p => ((p.2.1, p.2.2.2.2, p.2.2.2.1, p.2.2.1), p.1)
        invFun := fun p => (p.2, (p.1.1, p.1.2.2.2, p.1.2.2.1, p.1.2.1))
        left_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl }
    have h := e5.sum_comp (fun p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) × Fin 4 =>
      a p.2 p.1.1 p.1.2.2.2 * b p.2 p.1.2.2.1 p.1.2.1)
    dsimp only [e5, Equiv.coe_fn_mk] at h
    simpa only [Fintype.sum_prod_type] using h
  have hH_frame : ∀ β α : Fin 4,
      (∑ q' : Fin 4, B_IK x β q' * (g x)⁻¹ q' α) +
        (∑ p' : Fin 4, (g x)⁻¹ β p' * B_IK x α p') =
      ∑ G' : Fin 4, ∑ F' : Fin 4,
        ((∑ P' : Fin 4, tensorFrame11 E Ei (B_IK x) G' P' * ginvE P' F') +
         (∑ P' : Fin 4, ginvE G' P' * tensorFrame11 E Ei (B_IK x) F' P')) *
          E β G' * E α F' := by
    intro β α
    have h1 : (∑ q' : Fin 4, B_IK x β q' * (g x)⁻¹ q' α) =
        ∑ G' : Fin 4, ∑ F' : Fin 4,
          (∑ P' : Fin 4, tensorFrame11 E Ei (B_IK x) G' P' * ginvE P' F') * E β G' * E α F' := by
      have hB_mat : ∀ q' : Fin 4, B_IK x β q' =
          ∑ G' : Fin 4, ∑ Q : Fin 4, E β G' * tensorFrame11 E Ei (B_IK x) G' Q * Ei Q q' :=
        fun q' => hB_rec β q'
      simp_rw [hB_mat, hginv_rec]
      rw [hsum5_contract]
      trans (∑ G' : Fin 4, ∑ F' : Fin 4, ∑ P' : Fin 4, ∑ Q : Fin 4,
        (∑ q' : Fin 4, Ei Q q' * E q' P') *
          (tensorFrame11 E Ei (B_IK x) G' Q * ginvE P' F' * E β G' * E α F'))
      · refine Finset.sum_congr rfl fun G' _ => Finset.sum_congr rfl fun F' _ =>
          Finset.sum_congr rfl fun P' _ => Finset.sum_congr rfl fun Q _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q' _ => by ring
      · simp_rw [hEiE]
        refine Finset.sum_congr rfl fun G' _ => Finset.sum_congr rfl fun F' _ => ?_
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
    have h2 : (∑ p' : Fin 4, (g x)⁻¹ β p' * B_IK x α p') =
        ∑ G' : Fin 4, ∑ F' : Fin 4,
          (∑ P' : Fin 4, ginvE G' P' * tensorFrame11 E Ei (B_IK x) F' P') * E β G' * E α F' := by
      have hB_mat : ∀ p' : Fin 4, B_IK x α p' =
          ∑ Q : Fin 4, ∑ F' : Fin 4, E α F' * tensorFrame11 E Ei (B_IK x) F' Q * Ei Q p' :=
        fun p' => by rw [hB_rec α p', Finset.sum_comm]
      have hginv_mat : ∀ p' : Fin 4, (g x)⁻¹ β p' =
          ∑ G' : Fin 4, ∑ P' : Fin 4, ginvE G' P' * E β G' * E p' P' :=
        fun p' => hginv_rec β p'
      simp_rw [hB_mat, hginv_mat]
      rw [hsum5_contract]
      trans (∑ G' : Fin 4, ∑ F' : Fin 4, ∑ Q : Fin 4, ∑ P' : Fin 4,
        (∑ p' : Fin 4, Ei Q p' * E p' P') *
          (ginvE G' P' * tensorFrame11 E Ei (B_IK x) F' Q * E β G' * E α F'))
      · refine Finset.sum_congr rfl fun G' _ => Finset.sum_congr rfl fun F' _ =>
          Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun P' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p' _ => by ring
      · simp_rw [hEiE]
        refine Finset.sum_congr rfl fun G' _ => Finset.sum_congr rfl fun F' _ => ?_
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun G' _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun F' _ => by ring
  have hS1_le :
      |∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ q' : Fin 4, B_IK x β q' * (g x)⁻¹ q' α) +
         (∑ p' : Fin 4, (g x)⁻¹ β p' * B_IK x α p')) *
          tensorFrame13 E Ei
            (fun σ ρ μ ν =>
              covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
              penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤
      264 * C_geom ^ 3 * SU := by
    let H_E : Fin 4 → Fin 4 → ℝ := fun G' F' =>
      (∑ P' : Fin 4, tensorFrame11 E Ei (B_IK x) G' P' * ginvE P' F') +
      (∑ P' : Fin 4, ginvE G' P' * tensorFrame11 E Ei (B_IK x) F' P')
    have hrew1 :
        (∑ α : Fin 4, ∑ β : Fin 4,
          ((∑ q' : Fin 4, B_IK x β q' * (g x)⁻¹ q' α) +
           (∑ p' : Fin 4, (g x)⁻¹ β p' * B_IK x α p')) *
            tensorFrame13 E Ei
              (fun σ ρ μ ν =>
                covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
                penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)
              A₀ B₀ C₁ D₁) =
        ∑ G' : Fin 4, ∑ F' : Fin 4, H_E G' F' *
          ((∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
              tensorFrame13 E Ei
                (fun σ ρ μ ν => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν)
                A₀ B₀ C₁ D₁) +
           (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
              tensorFrame13 E Ei
                (fun σ ρ μ ν => penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)
                A₀ B₀ C₁ D₁)) := by
      simp_rw [hH_frame]
      rw [hdouble_swap H_E]
      refine Finset.sum_congr rfl fun G' _ => Finset.sum_congr rfl fun F' _ => ?_
      congr 1
      simp_rw [tensorFrame13_add_tr, mul_add, Finset.sum_add_distrib]
    rw [hrew1]
    have hHE_sum : (∑ G' : Fin 4, ∑ F' : Fin 4, |H_E G' F'|) ≤ 8 * C_geom * SU := by
      have hB_le : (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (B_IK x) P Q|) ≤ SU := hB_le_SU
      have hpt_H : ∀ G' F' : Fin 4, |H_E G' F'| ≤
          C_geom * (∑ P' : Fin 4, |tensorFrame11 E Ei (B_IK x) G' P'|) +
          C_geom * (∑ P' : Fin 4, |tensorFrame11 E Ei (B_IK x) F' P'|) := by
        intro G' F'
        dsimp only [H_E]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · calc |∑ P' : Fin 4, tensorFrame11 E Ei (B_IK x) G' P' * ginvE P' F'|
              ≤ ∑ P' : Fin 4, |tensorFrame11 E Ei (B_IK x) G' P'| * C_geom := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P' _ => ?_)
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hginv_bd P' F') (abs_nonneg _)
            _ = C_geom * ∑ P' : Fin 4, |tensorFrame11 E Ei (B_IK x) G' P'| := by
                rw [← Finset.sum_mul, mul_comm]
        · calc |∑ P' : Fin 4, ginvE G' P' * tensorFrame11 E Ei (B_IK x) F' P'|
              ≤ ∑ P' : Fin 4, C_geom * |tensorFrame11 E Ei (B_IK x) F' P'| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P' _ => ?_)
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hginv_bd G' P') (abs_nonneg _)
            _ = C_geom * ∑ P' : Fin 4, |tensorFrame11 E Ei (B_IK x) F' P'| := by
                rw [← Finset.mul_sum]
      calc (∑ G' : Fin 4, ∑ F' : Fin 4, |H_E G' F'|)
          ≤ ∑ G' : Fin 4, ∑ F' : Fin 4,
              (C_geom * (∑ P' : Fin 4, |tensorFrame11 E Ei (B_IK x) G' P'|) +
               C_geom * (∑ P' : Fin 4, |tensorFrame11 E Ei (B_IK x) F' P'|)) :=
            Finset.sum_le_sum fun G' _ => Finset.sum_le_sum fun F' _ => hpt_H G' F'
        _ = 8 * C_geom * (∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (B_IK x) P Q|) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
            ring
        _ ≤ 8 * C_geom * SU := mul_le_mul_of_nonneg_left hB_le (by positivity)
    have hRR_bd : ∀ G' F' : Fin 4,
        |(∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
            tensorFrame13 E Ei
              (fun σ ρ μ ν => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν)
              A₀ B₀ C₁ D₁) +
         (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
            tensorFrame13 E Ei
              (fun σ ρ μ ν => penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)
              A₀ B₀ C₁ D₁)| ≤ 33 * C_geom ^ 2 := by
      intro G' F'
      have h1 := hddR0_bd G' F' A₀ B₀ C₁ D₁
      have h2 : |∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
          tensorFrame13 E Ei
            (fun σ ρ μ ν => penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)
            A₀ B₀ C₁ D₁| ≤ 32 * C_geom * C_geom :=
        abs_tensorFrame13_penroseQuadForm_le hEmul hCg0 hCg0
          (riemann4 g x) (riemann4 g x) hR0_bd hR0_bd G' F' A₀ B₀ C₁ D₁
      refine (abs_add_le _ _).trans ?_
      have hCg2 : C_geom * C_geom = C_geom ^ 2 := by ring
      linarith only [h1, h2, hCg1_le2, hCg2]
    calc |∑ G' : Fin 4, ∑ F' : Fin 4, H_E G' F' *
            ((∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
                tensorFrame13 E Ei
                  (fun σ ρ μ ν => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν)
                  A₀ B₀ C₁ D₁) +
             (∑ β : Fin 4, ∑ α : Fin 4, E β G' * E α F' *
                tensorFrame13 E Ei
                  (fun σ ρ μ ν => penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)
                  A₀ B₀ C₁ D₁))|
        ≤ ∑ G' : Fin 4, ∑ F' : Fin 4, |H_E G' F'| * (33 * C_geom ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun G' _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun F' _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hRR_bd G' F') (abs_nonneg _)
      _ = (33 * C_geom ^ 2) * (∑ G' : Fin 4, ∑ F' : Fin 4, |H_E G' F'|) := by
          symm; rw [mul_comm]; simp_rw [Finset.sum_mul]
      _ ≤ (33 * C_geom ^ 2) * (8 * C_geom * SU) :=
          mul_le_mul_of_nonneg_left hHE_sum (by positivity)
      _ = 264 * C_geom ^ 3 * SU := by ring
  have hS2_le :
      |∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        tensorFrame13 E Ei
          (fun σ ρ μ ν =>
            endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
              (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
            endomorphAct13_4 B_IK
              (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n)
                x σ ρ μ ν -
            christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
            endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
              (riemann4 g) x σ ρ μ ν -
            endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
              (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
            penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
            penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν)
          A₀ B₀ C₁ D₁| ≤
      7928 * C_geom ^ 3 * (SU + SW) :=
    ikWaveRHS_S2_bound hCg0 hCg1_le2 hSU_nn hSW_nn hEmul
      (B_IK x) (covDeriv11_4 g B_IK x) (P_IK x) (covDeriv12_4 g P_IK x) (Γ_eff x)
      (W_IK x) (riemann4 g x) (covDeriv13_4 g (riemann4 g) x)
      (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x)
      hginv_bd hR0_bd hdR0_bd hddR0_bd hB_le_SU hdB_le_SU hP_le_SU hdP_le_SU hW_pt hΓ_bd
      A₀ B₀ C₁ D₁
  refine (abs_add_le _ _).trans ((add_le_add hS1_le hS2_le).trans ?_)
  have hSW_c3 : 0 ≤ C_geom ^ 3 * SW := by positivity
  linarith only [hSW_c3]

/-! ### Section 2: Pullback Wave Identity & Lower-Order Decomposition on `dilationBaseSlice4` (`0 sorry`) -/

/-- Exact pullback-to-phase-frame invariance of the `(1, 3)` covariant wave operator `□_g R` at
`z_base ∈ dilationBaseSlice4` when `jacobianMat4 Ξ z_base = E * D_zb` (`0 sorry`). -/
lemma box13_pullback_phaseFrame_eq
    {U : Set Vec4} (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hMaps : MapsTo Ξ dilationBox4 U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => R x σ ρ μ ν) U)
    {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {E Ei D_zb : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ_zb : jacobianMat4 Ξ z_base = E * D_zb)
    (hEmul : E * Ei = 1) (hD_det : D_zb.det ≠ 0)
    (A₀ B₀ C₁ D₁ : Fin 4) :
    let g_pb := pullbackSym2_4 Ξ g
    let R_pb := pullbackTensor13 Ξ R
    tensorFrame13 D_zb⁻¹ D_zb
      (fun e a b d =>
        ∑ f : Fin 4, ∑ c : Fin 4,
          (g_pb z_base)⁻¹ f c *
            covDeriv14_4 g_pb (covDeriv13_4 g_pb R_pb) z_base f c e a b d)
      A₀ B₀ C₁ D₁ =
    tensorFrame13 E Ei
      (fun σ ρ μ ν =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          (g (Ξ z_base))⁻¹ β α *
            covDeriv14_4 g (covDeriv13_4 g R) (Ξ z_base) β α σ ρ μ ν)
      A₀ B₀ C₁ D₁ := by
  intro g_pb R_pb
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hΓ_sm : ∀ s a c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g x s a c) U :=
    fun s a c => contDiffOn_christoffel4 hOpenU hg hdet_g s a c
  have hpR_sm : ∀ α σ ρ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 α (fun x => R x σ ρ μ ν)) U := fun α σ ρ μ ν =>
    (ContinuousLinearMap.apply ℝ ℝ (basisVec4 α)).contDiff.comp_contDiffOn
      ((hR σ ρ μ ν).fderiv_of_isOpen hOpenU (by simp))
  have hcovR_sm : ∀ α σ ρ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDeriv13_4 g R x α σ ρ μ ν) U := by
    intro α σ ρ μ ν; unfold covDeriv13_4
    exact ((((hpR_sm α σ ρ μ ν).add
      (ContDiffOn.sum fun l _ => (hΓ_sm σ α l).mul (hR l ρ μ ν))).sub
      (ContDiffOn.sum fun l _ => (hΓ_sm l α ρ).mul (hR σ l μ ν))).sub
      (ContDiffOn.sum fun l _ => (hΓ_sm l α μ).mul (hR σ ρ l ν))).sub
      (ContDiffOn.sum fun l _ => (hΓ_sm l α ν).mul (hR σ ρ μ l))
  let S_pb : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w c' e' a' b' d' =>
    ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      jacobianMat4 Ξ w α c' * (jacobianMat4 Ξ w)⁻¹ e' σ *
        covDeriv13_4 g R (Ξ w) α σ ρ μ ν *
        jacobianMat4 Ξ w ρ a' * jacobianMat4 Ξ w μ b' * jacobianMat4 Ξ w ν d'
  have hcov13_on : ∀ w ∈ dilationBox4, ∀ c' e' a' b' d' : Fin 4,
      covDeriv13_4 g_pb R_pb w c' e' a' b' d' = S_pb w c' e' a' b' d' := by
    intro w hw c' e' a' b' d'
    exact covDeriv13_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ hMaps
      hg hSymm hdet_g hR hw (hJ_det w hw) c' e' a' b' d'
  let J := jacobianMat4 Ξ z_base
  have hcov14_tf : ∀ f c e a b d : Fin 4,
      covDeriv14_4 g_pb (covDeriv13_4 g_pb R_pb) z_base f c e a b d =
      ∑ β : Fin 4, ∑ α : Fin 4,
        J β f * J α c *
          tensorFrame13 J J⁻¹
            (fun σ ρ μ ν => covDeriv14_4 g (covDeriv13_4 g R) (Ξ z_base) β α σ ρ μ ν)
            e a b d := by
    intro f c e a b d
    have hev : (fun w => covDeriv13_4 g_pb R_pb w c e a b d) =ᶠ[nhds z_base]
        (fun w => S_pb w c e a b d) := by
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      exact hcov13_on w hw c e a b d
    have hcongr : covDeriv14_4 g_pb (covDeriv13_4 g_pb R_pb) z_base f c e a b d =
        covDeriv14_4 g_pb S_pb z_base f c e a b d := by
      unfold covDeriv14_4
      have hp : pderiv4 f (fun w => covDeriv13_4 g_pb R_pb w c e a b d) z_base =
          pderiv4 f (fun w => S_pb w c e a b d) z_base := by
        unfold pderiv4; rw [hev.fderiv_eq]
      rw [hp]; simp_rw [hcov13_on z_base hzb_box]
    rw [hcongr]
    have h1 := covDeriv14_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ hMaps
      hg hSymm hdet_g hcovR_sm hzb_box (hJ_det z_base hzb_box) f c e a b d
    dsimp only at h1
    rw [h1]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    unfold tensorFrame13; dsimp only [J]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hgpbinv := pullbackSym2_4_inv_eq (Ξ := Ξ) (g := g) (z := z_base)
    (hJ_det z_base hzb_box) (hdet_g _ (hMaps hzb_box))
  have hJiJ : ∀ β' β : Fin 4, ∑ f : Fin 4, J⁻¹ f β' * J β f = if β = β' then 1 else 0 :=
    fun β' β => by
      have hmul : J * J⁻¹ = 1 :=
        Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr (hJ_det z_base hzb_box))
      calc ∑ f : Fin 4, J⁻¹ f β' * J β f
          = ∑ f : Fin 4, J β f * J⁻¹ f β' := Finset.sum_congr rfl fun f _ => mul_comm _ _
        _ = (J * J⁻¹) β β' := Matrix.mul_apply.symm
        _ = if β = β' then 1 else 0 := by rw [hmul, Matrix.one_apply]
  have hbox_pb : ∀ e a b d : Fin 4,
      (∑ f : Fin 4, ∑ c : Fin 4,
        (g_pb z_base)⁻¹ f c * covDeriv14_4 g_pb (covDeriv13_4 g_pb R_pb) z_base f c e a b d) =
      tensorFrame13 J J⁻¹
        (fun σ ρ μ ν =>
          ∑ α : Fin 4, ∑ β : Fin 4,
            (g (Ξ z_base))⁻¹ β α *
              covDeriv14_4 g (covDeriv13_4 g R) (Ξ z_base) β α σ ρ μ ν)
        e a b d := by
    intro e a b d
    simp_rw [hcov14_tf]
    have hinv_entry : ∀ f c : Fin 4,
        (g_pb z_base)⁻¹ f c =
          ∑ β' : Fin 4, ∑ α' : Fin 4, J⁻¹ f β' * (g (Ξ z_base))⁻¹ β' α' * J⁻¹ c α' := by
      intro f c
      change (pullbackSym2_4 Ξ g z_base)⁻¹ f c = _
      rw [hgpbinv]
      change (J⁻¹ * (g (Ξ z_base))⁻¹ * (J⁻¹).transpose) f c = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hinv_entry]
    let TF : Fin 4 → Fin 4 → ℝ := fun β α =>
      tensorFrame13 J J⁻¹
        (fun σ ρ μ ν => covDeriv14_4 g (covDeriv13_4 g R) (Ξ z_base) β α σ ρ μ ν)
        e a b d
    change (∑ f : Fin 4, ∑ c : Fin 4,
      (∑ β' : Fin 4, ∑ α' : Fin 4, J⁻¹ f β' * (g (Ξ z_base))⁻¹ β' α' * J⁻¹ c α') *
        (∑ β : Fin 4, ∑ α : Fin 4, J β f * J α c * TF β α)) = _
    have hLHS :
        (∑ f : Fin 4, ∑ c : Fin 4,
          (∑ β' : Fin 4, ∑ α' : Fin 4, J⁻¹ f β' * (g (Ξ z_base))⁻¹ β' α' * J⁻¹ c α') *
            (∑ β : Fin 4, ∑ α : Fin 4, J β f * J α c * TF β α)) =
        ∑ α : Fin 4, ∑ β : Fin 4, (g (Ξ z_base))⁻¹ β α * TF β α := by
      trans (∑ β : Fin 4, ∑ α : Fin 4, ∑ β' : Fin 4, ∑ α' : Fin 4,
        (∑ f : Fin 4, J⁻¹ f β' * J β f) * (∑ c : Fin 4, J⁻¹ c α' * J α c) *
          ((g (Ξ z_base))⁻¹ β' α' * TF β α))
      · trans (∑ f : Fin 4, ∑ c : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, ∑ β' : Fin 4, ∑ α' : Fin 4,
          (J⁻¹ f β' * J β f) * (J⁻¹ c α' * J α c) * ((g (Ξ z_base))⁻¹ β' α' * TF β α))
        · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
          rw [mul_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun α' _ => by ring
        · trans (∑ β : Fin 4, ∑ α : Fin 4, ∑ β' : Fin 4, ∑ α' : Fin 4, ∑ f : Fin 4, ∑ c : Fin 4,
            (J⁻¹ f β' * J β f) * (J⁻¹ c α' * J α c) * ((g (Ξ z_base))⁻¹ β' α' * TF β α))
          · let e24 : (Fin 4 × Fin 4) × (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
                (Fin 4 × Fin 4 × Fin 4 × Fin 4) × (Fin 4 × Fin 4) := Equiv.prodComm _ _
            have hswap24 :=
              e24.sum_comp (fun p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
                (J⁻¹ p.2.1 p.1.2.2.1 * J p.1.1 p.2.1) *
                  (J⁻¹ p.2.2 p.1.2.2.2 * J p.1.2.1 p.2.2) *
                  ((g (Ξ z_base))⁻¹ p.1.2.2.1 p.1.2.2.2 * TF p.1.1 p.1.2.1))
            dsimp only [e24, Equiv.prodComm_apply, Prod.swap] at hswap24
            simp only [Fintype.sum_prod_type] at hswap24
            exact hswap24
          · refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun α' _ => ?_
            symm
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      · simp_rw [hJiJ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hLHS]
    simp_rw [tensorFrame13_sum_wc]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      (tensorFrame13_smul_tr J J⁻¹ ((g (Ξ z_base))⁻¹ β α) _ e a b d).symm
  have hfn : (fun e a b d =>
        ∑ f : Fin 4, ∑ c : Fin 4,
          (g_pb z_base)⁻¹ f c * covDeriv14_4 g_pb (covDeriv13_4 g_pb R_pb) z_base f c e a b d) =
      tensorFrame13 J J⁻¹
        (fun σ ρ μ ν =>
          ∑ α : Fin 4, ∑ β : Fin 4,
            (g (Ξ z_base))⁻¹ β α *
              covDeriv14_4 g (covDeriv13_4 g R) (Ξ z_base) β α σ ρ μ ν) := by
    ext e a b d; exact hbox_pb e a b d
  rw [hfn]
  have hDDi : D_zb * D_zb⁻¹ = 1 := Matrix.mul_nonsing_inv D_zb (isUnit_iff_ne_zero.mpr hD_det)
  have hJ_inv : J⁻¹ = D_zb⁻¹ * Ei := by
    have hr : (E * D_zb) * (D_zb⁻¹ * Ei) = 1 := by
      calc (E * D_zb) * (D_zb⁻¹ * Ei)
          = E * (D_zb * D_zb⁻¹) * Ei := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDDi, Matrix.mul_one, hEmul]
    dsimp only [J]; rw [hJ_zb]; exact Matrix.inv_eq_right_inv hr
  rw [← tensorFrame13_mul_eq]
  have h1 : J * D_zb⁻¹ = E := by dsimp only [J]; rw [hJ_zb, Matrix.mul_assoc, hDDi, Matrix.mul_one]
  have h2 : D_zb * J⁻¹ = Ei := by rw [hJ_inv, ← Matrix.mul_assoc, hDDi, Matrix.one_mul]
  rw [h1, h2]

private lemma pderiv4_congr_ev {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (h : f₁ =ᶠ[nhds z] f₂) (c : Fin 4) :
    pderiv4 c f₁ z = pderiv4 c f₂ z := by
  unfold pderiv4; rw [h.fderiv_eq]

private lemma pderiv4_add_cl {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z) (c : Fin 4) :
    pderiv4 c (fun w => f₁ w + f₂ w) z = pderiv4 c f₁ z + pderiv4 c f₂ z := by
  unfold pderiv4
  change fderiv ℝ (f₁ + f₂) z (basisVec4 c) = _
  rw [fderiv_add hf₁ hf₂, _root_.add_apply]

/-- Lower-order Christoffel remainder bound for `covDeriv14_4 g_pb (covDeriv13_4 g_pb T_pb)` minus
the second partial derivative `pderiv4 f (pderiv4 c T_pb)` on `dilationBaseSlice4` (`0 sorry`). -/
lemma covDeriv14_covDeriv13_sub_pderiv2_le
    {g_pb : Sym2Field4} {T_pb : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {C_chart : ℝ} (hCc : 1 ≤ C_chart)
    {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 g_pb w s a b) dilationBox4)
    (hT_sm : ∀ e a b d : Fin 4, ContDiffOn ℝ 2 (fun w => T_pb w e a b d) dilationBox4)
    (hΓ0_bd : ∀ s a b : Fin 4, |christoffel4 g_pb z_base s a b| ≤ C_chart)
    (hΓ1_bd : ∀ f s a b : Fin 4, |pderiv4 f (fun w => christoffel4 g_pb w s a b) z_base| ≤ C_chart)
    (f c e a b d : Fin 4) :
    let S0 := ∑ e' : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ d' : Fin 4, |T_pb z_base e' a' b' d'|
    let S1 := ∑ c' : Fin 4, ∑ e' : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ d' : Fin 4,
      |pderiv4 c' (fun w => T_pb w e' a' b' d') z_base|
    |covDeriv14_4 g_pb (covDeriv13_4 g_pb T_pb) z_base f c e a b d -
      pderiv4 f (pderiv4 c (fun w => T_pb w e a b d)) z_base| ≤
      350 * C_chart ^ 2 * (S0 + S1) := by
  intro S0 S1
  have hCc0 : 0 ≤ C_chart := by linarith
  have hCc12 : C_chart ≤ C_chart ^ 2 := by nlinarith
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hS0_nn : 0 ≤ S0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS1_nn : 0 ≤ S1 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT_pt : ∀ e' a' b' d' : Fin 4, |T_pb z_base e' a' b' d'| ≤ S0 := fun e' a' b' d' => by
    refine le_trans (Finset.single_le_sum (f := fun d0 => |T_pb z_base e' a' b' d0|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ d')) ?_
    refine le_trans (Finset.single_le_sum (f := fun b0 => ∑ d0, |T_pb z_base e' a' b0 d0|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b')) ?_
    refine le_trans (Finset.single_le_sum (f := fun a0 => ∑ b0, ∑ d0, |T_pb z_base e' a0 b0 d0|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ a')) ?_
    exact Finset.single_le_sum (f := fun e0 => ∑ a0, ∑ b0, ∑ d0, |T_pb z_base e0 a0 b0 d0|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ e')
  have hdT_pt : ∀ c' e' a' b' d' : Fin 4,
      |pderiv4 c' (fun w => T_pb w e' a' b' d') z_base| ≤ S1 := fun c' e' a' b' d' => by
    refine le_trans (Finset.single_le_sum (f := fun d0 => |pderiv4 c' (fun w => T_pb w e' a' b' d0) z_base|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ d')) ?_
    refine le_trans (Finset.single_le_sum (f := fun b0 => ∑ d0, |pderiv4 c' (fun w => T_pb w e' a' b0 d0) z_base|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b')) ?_
    refine le_trans (Finset.single_le_sum (f := fun a0 => ∑ b0, ∑ d0, |pderiv4 c' (fun w => T_pb w e' a0 b0 d0) z_base|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ a')) ?_
    refine le_trans (Finset.single_le_sum (f := fun e0 => ∑ a0, ∑ b0, ∑ d0, |pderiv4 c' (fun w => T_pb w e0 a0 b0 d0) z_base|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ e')) ?_
    exact Finset.single_le_sum
      (f := fun c0 => ∑ e0, ∑ a0, ∑ b0, ∑ d0, |pderiv4 c0 (fun w => T_pb w e0 a0 b0 d0) z_base|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ c')
  have hcov13_bd : ∀ c' e' a' b' d' : Fin 4,
      |covDeriv13_4 g_pb T_pb z_base c' e' a' b' d'| ≤ S1 + 16 * C_chart * S0 := by
    intro c' e' a' b' d'
    unfold covDeriv13_4
    have hsum4 : ∀ (g1 : Fin 4 → ℝ) (t1 : Fin 4 → ℝ),
        (∀ l, |g1 l| ≤ C_chart) → (∀ l, |t1 l| ≤ S0) →
        |∑ l : Fin 4, g1 l * t1 l| ≤ 4 * C_chart * S0 := by
      intro g1 t1 hg1 ht1
      calc |∑ l : Fin 4, g1 l * t1 l|
          ≤ ∑ l : Fin 4, C_chart * S0 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            rw [abs_mul]; exact mul_le_mul (hg1 l) (ht1 l) (abs_nonneg _) hCc0
        _ = 4 * C_chart * S0 := by simp; ring
    have q1 := hsum4 (fun l => christoffel4 g_pb z_base e' c' l) (fun l => T_pb z_base l a' b' d')
      (fun l => hΓ0_bd e' c' l) (fun l => hT_pt l a' b' d')
    have q2 := hsum4 (fun l => christoffel4 g_pb z_base l c' a') (fun l => T_pb z_base e' l b' d')
      (fun l => hΓ0_bd l c' a') (fun l => hT_pt e' l b' d')
    have q3 := hsum4 (fun l => christoffel4 g_pb z_base l c' b') (fun l => T_pb z_base e' a' l d')
      (fun l => hΓ0_bd l c' b') (fun l => hT_pt e' a' l d')
    have q4 := hsum4 (fun l => christoffel4 g_pb z_base l c' d') (fun l => T_pb z_base e' a' b' l)
      (fun l => hΓ0_bd l c' d') (fun l => hT_pt e' a' b' l)
    have q0 := hdT_pt c' e' a' b' d'
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
    linarith
  have hdΓ : ∀ s p q : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 g_pb w s p q) z_base :=
    fun s p q => ((hΓ_sm s p q).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt
      (by norm_num)
  have hdT : ∀ e' a' b' d' : Fin 4, DifferentiableAt ℝ (fun w => T_pb w e' a' b' d') z_base :=
    fun e' a' b' d' =>
      ((hT_sm e' a' b' d').contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt
        (by norm_num)
  have hdpT : ∀ c' e' a' b' d' : Fin 4,
      DifferentiableAt ℝ (pderiv4 c' (fun w => T_pb w e' a' b' d')) z_base := by
    intro c' e' a' b' d'
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ (fun w => T_pb w e' a' b' d')) dilationBox4 :=
      (hT_sm e' a' b' d').fderiv_of_isOpen isOpen_dilationBox4 (m := (1 : ℕ∞)) (by norm_num)
    have h2 : ContDiffOn ℝ 1 (pderiv4 c' (fun w => T_pb w e' a' b' d')) dilationBox4 :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec4 c')).contDiff.comp_contDiffOn h1
    exact (h2.contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
  have hpd_chr_sum : ∀ (Γ_fn : Fin 4 → Vec4 → ℝ) (T_fn : Fin 4 → Vec4 → ℝ),
      (∀ l, DifferentiableAt ℝ (Γ_fn l) z_base) →
      (∀ l, DifferentiableAt ℝ (T_fn l) z_base) →
      (∀ l, |Γ_fn l z_base| ≤ C_chart) →
      (∀ l, |pderiv4 f (Γ_fn l) z_base| ≤ C_chart) →
      (∀ l, |T_fn l z_base| ≤ S0) →
      (∀ l, |pderiv4 f (T_fn l) z_base| ≤ S1) →
      |pderiv4 f (fun w => ∑ l : Fin 4, Γ_fn l w * T_fn l w) z_base| ≤
        4 * C_chart * (S0 + S1) := by
    intro Γ_fn T_fn hd1 hd2 hbΓ0 hbΓ1 hbT0 hbT1
    rw [pderiv4_sum_cl Finset.univ (fun l _ => (hd1 l).fun_mul (hd2 l)) f]
    calc |∑ l : Fin 4, pderiv4 f (fun w => Γ_fn l w * T_fn l w) z_base|
        ≤ ∑ l : Fin 4, C_chart * (S0 + S1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [pderiv4_mul_cl (hd1 l) (hd2 l) f]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have m1 : |pderiv4 f (Γ_fn l) z_base| * |T_fn l z_base| ≤ C_chart * S0 :=
            mul_le_mul (hbΓ1 l) (hbT0 l) (abs_nonneg _) hCc0
          have m2 : |Γ_fn l z_base| * |pderiv4 f (T_fn l) z_base| ≤ C_chart * S1 :=
            mul_le_mul (hbΓ0 l) (hbT1 l) (abs_nonneg _) hCc0
          linarith
      _ = 4 * C_chart * (S0 + S1) := by simp; ring
  have hd_sum : ∀ (Γ_fn T_fn : Fin 4 → Vec4 → ℝ),
      (∀ l, DifferentiableAt ℝ (Γ_fn l) z_base) →
      (∀ l, DifferentiableAt ℝ (T_fn l) z_base) →
      DifferentiableAt ℝ (fun w => ∑ l : Fin 4, Γ_fn l w * T_fn l w) z_base :=
    fun Γ_fn T_fn hd1 hd2 => DifferentiableAt.fun_sum fun l _ => (hd1 l).fun_mul (hd2 l)
  let cs1 : Vec4 → ℝ := fun w => ∑ l : Fin 4, christoffel4 g_pb w e c l * T_pb w l a b d
  let cs2 : Vec4 → ℝ := fun w => ∑ l : Fin 4, christoffel4 g_pb w l c a * T_pb w e l b d
  let cs3 : Vec4 → ℝ := fun w => ∑ l : Fin 4, christoffel4 g_pb w l c b * T_pb w e a l d
  let cs4 : Vec4 → ℝ := fun w => ∑ l : Fin 4, christoffel4 g_pb w l c d * T_pb w e a b l
  have hd_cs1 : DifferentiableAt ℝ cs1 z_base := hd_sum _ _ (fun l => hdΓ e c l) (fun l => hdT l a b d)
  have hd_cs2 : DifferentiableAt ℝ cs2 z_base := hd_sum _ _ (fun l => hdΓ l c a) (fun l => hdT e l b d)
  have hd_cs3 : DifferentiableAt ℝ cs3 z_base := hd_sum _ _ (fun l => hdΓ l c b) (fun l => hdT e a l d)
  have hd_cs4 : DifferentiableAt ℝ cs4 z_base := hd_sum _ _ (fun l => hdΓ l c d) (fun l => hdT e a b l)
  have hpd_cov13 :
      pderiv4 f (fun w => covDeriv13_4 g_pb T_pb w c e a b d) z_base -
        pderiv4 f (pderiv4 c (fun w => T_pb w e a b d)) z_base =
      pderiv4 f cs1 z_base - pderiv4 f cs2 z_base - pderiv4 f cs3 z_base - pderiv4 f cs4 z_base := by
    have hfn : (fun w => covDeriv13_4 g_pb T_pb w c e a b d) =
        fun w => (((pderiv4 c (fun u => T_pb u e a b d) w + cs1 w) - cs2 w) - cs3 w) - cs4 w :=
      rfl
    rw [hfn,
      pderiv4_sub_cl ((((hdpT c e a b d).fun_add hd_cs1).fun_sub hd_cs2).fun_sub hd_cs3) hd_cs4,
      pderiv4_sub_cl (((hdpT c e a b d).fun_add hd_cs1).fun_sub hd_cs2) hd_cs3,
      pderiv4_sub_cl ((hdpT c e a b d).fun_add hd_cs1) hd_cs2]
    have hp_add : pderiv4 f (fun w => pderiv4 c (fun u => T_pb u e a b d) w + cs1 w) z_base =
        pderiv4 f (pderiv4 c (fun u => T_pb u e a b d)) z_base + pderiv4 f cs1 z_base :=
      pderiv4_add_cl (hdpT c e a b d) hd_cs1 f
    rw [hp_add]; ring
  have hpd_cs_le :
      |pderiv4 f (fun w => covDeriv13_4 g_pb T_pb w c e a b d) z_base -
        pderiv4 f (pderiv4 c (fun w => T_pb w e a b d)) z_base| ≤
      16 * C_chart * (S0 + S1) := by
    rw [hpd_cov13]
    have b1 := hpd_chr_sum (fun l w => christoffel4 g_pb w e c l) (fun l w => T_pb w l a b d)
      (fun l => hdΓ e c l) (fun l => hdT l a b d) (fun l => hΓ0_bd e c l) (fun l => hΓ1_bd f e c l)
      (fun l => hT_pt l a b d) (fun l => hdT_pt f l a b d)
    have b2 := hpd_chr_sum (fun l w => christoffel4 g_pb w l c a) (fun l w => T_pb w e l b d)
      (fun l => hdΓ l c a) (fun l => hdT e l b d) (fun l => hΓ0_bd l c a) (fun l => hΓ1_bd f l c a)
      (fun l => hT_pt e l b d) (fun l => hdT_pt f e l b d)
    have b3 := hpd_chr_sum (fun l w => christoffel4 g_pb w l c b) (fun l w => T_pb w e a l d)
      (fun l => hdΓ l c b) (fun l => hdT e a l d) (fun l => hΓ0_bd l c b) (fun l => hΓ1_bd f l c b)
      (fun l => hT_pt e a l d) (fun l => hdT_pt f e a l d)
    have b4 := hpd_chr_sum (fun l w => christoffel4 g_pb w l c d) (fun l w => T_pb w e a b l)
      (fun l => hdΓ l c d) (fun l => hdT e a b l) (fun l => hΓ0_bd l c d) (fun l => hΓ1_bd f l c d)
      (fun l => hT_pt e a b l) (fun l => hdT_pt f e a b l)
    change |pderiv4 f cs1 z_base - pderiv4 f cs2 z_base - pderiv4 f cs3 z_base - pderiv4 f cs4 z_base| ≤ _
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
    dsimp only [cs1, cs2, cs3, cs4] at *; linarith
  have hout_sum : ∀ (g1 : Fin 4 → ℝ) (s1 : Fin 4 → ℝ),
      (∀ l, |g1 l| ≤ C_chart) → (∀ l, |s1 l| ≤ S1 + 16 * C_chart * S0) →
      |∑ l : Fin 4, g1 l * s1 l| ≤ 4 * C_chart * S1 + 64 * C_chart ^ 2 * S0 := by
    intro g1 s1 hg1 hs1
    calc |∑ l : Fin 4, g1 l * s1 l|
        ≤ ∑ l : Fin 4, C_chart * (S1 + 16 * C_chart * S0) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul]; exact mul_le_mul (hg1 l) (hs1 l) (abs_nonneg _) hCc0
      _ = 4 * C_chart * S1 + 64 * C_chart ^ 2 * S0 := by simp; ring
  have o1 := hout_sum (fun l => christoffel4 g_pb z_base e f l)
    (fun l => covDeriv13_4 g_pb T_pb z_base c l a b d)
    (fun l => hΓ0_bd e f l) (fun l => hcov13_bd c l a b d)
  have o2 := hout_sum (fun l => christoffel4 g_pb z_base l f c)
    (fun l => covDeriv13_4 g_pb T_pb z_base l e a b d)
    (fun l => hΓ0_bd l f c) (fun l => hcov13_bd l e a b d)
  have o3 := hout_sum (fun l => christoffel4 g_pb z_base l f a)
    (fun l => covDeriv13_4 g_pb T_pb z_base c e l b d)
    (fun l => hΓ0_bd l f a) (fun l => hcov13_bd c e l b d)
  have o4 := hout_sum (fun l => christoffel4 g_pb z_base l f b)
    (fun l => covDeriv13_4 g_pb T_pb z_base c e a l d)
    (fun l => hΓ0_bd l f b) (fun l => hcov13_bd c e a l d)
  have o5 := hout_sum (fun l => christoffel4 g_pb z_base l f d)
    (fun l => covDeriv13_4 g_pb T_pb z_base c e a b l)
    (fun l => hΓ0_bd l f d) (fun l => hcov13_bd c e a b l)
  unfold covDeriv14_4
  have hsplit_out :
      ((((pderiv4 f (fun w => covDeriv13_4 g_pb T_pb w c e a b d) z_base +
        ∑ l, christoffel4 g_pb z_base e f l * covDeriv13_4 g_pb T_pb z_base c l a b d) -
        ∑ l, christoffel4 g_pb z_base l f c * covDeriv13_4 g_pb T_pb z_base l e a b d) -
        ∑ l, christoffel4 g_pb z_base l f a * covDeriv13_4 g_pb T_pb z_base c e l b d) -
        ∑ l, christoffel4 g_pb z_base l f b * covDeriv13_4 g_pb T_pb z_base c e a l d) -
        ∑ l, christoffel4 g_pb z_base l f d * covDeriv13_4 g_pb T_pb z_base c e a b l -
        pderiv4 f (pderiv4 c (fun w => T_pb w e a b d)) z_base =
      ((((pderiv4 f (fun w => covDeriv13_4 g_pb T_pb w c e a b d) z_base -
          pderiv4 f (pderiv4 c (fun w => T_pb w e a b d)) z_base +
        ∑ l, christoffel4 g_pb z_base e f l * covDeriv13_4 g_pb T_pb z_base c l a b d) -
        ∑ l, christoffel4 g_pb z_base l f c * covDeriv13_4 g_pb T_pb z_base l e a b d) -
        ∑ l, christoffel4 g_pb z_base l f a * covDeriv13_4 g_pb T_pb z_base c e l b d) -
        ∑ l, christoffel4 g_pb z_base l f b * covDeriv13_4 g_pb T_pb z_base c e a l d) -
        ∑ l, christoffel4 g_pb z_base l f d * covDeriv13_4 g_pb T_pb z_base c e a b l := by
    ring
  rw [hsplit_out]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl))
      le_rfl).trans ?_)
  have h1 : C_chart * S0 ≤ C_chart ^ 2 * S0 := mul_le_mul_of_nonneg_right hCc12 hS0_nn
  have h2 : C_chart * S1 ≤ C_chart ^ 2 * S1 := mul_le_mul_of_nonneg_right hCc12 hS1_nn
  have h3 : 0 ≤ C_chart ^ 2 * S0 := by positivity
  have h4 : 0 ≤ C_chart ^ 2 * S1 := by positivity
  linarith

/-- Second-derivative Leibniz bound for a `4`-factor product `m₁ * m₂ * m₃ * m₄` of `C²` functions
on `dilationBox4` whose `0, 1, 2`-order partial derivatives at `z_base` are bounded by `C_chart ≥ 1`. -/
private lemma pderiv2_mul4_chart_bounds
    {m₁ m₂ m₃ m₄ : Vec4 → ℝ} {C_chart : ℝ} (hCc : 1 ≤ C_chart)
    {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hm1 : ContDiffOn ℝ 2 m₁ dilationBox4)
    (hm2 : ContDiffOn ℝ 2 m₂ dilationBox4)
    (hm3 : ContDiffOn ℝ 2 m₃ dilationBox4)
    (hm4 : ContDiffOn ℝ 2 m₄ dilationBox4)
    (hb1 : ∀ α : List (Fin 4), α.length ≤ 2 → |iterPderiv4 α m₁ z_base| ≤ C_chart)
    (hb2 : ∀ α : List (Fin 4), α.length ≤ 2 → |iterPderiv4 α m₂ z_base| ≤ C_chart)
    (hb3 : ∀ α : List (Fin 4), α.length ≤ 2 → |iterPderiv4 α m₃ z_base| ≤ C_chart)
    (hb4 : ∀ α : List (Fin 4), α.length ≤ 2 → |iterPderiv4 α m₄ z_base| ≤ C_chart) :
    let K : Vec4 → ℝ := fun w => m₁ w * m₂ w * m₃ w * m₄ w
    ContDiffOn ℝ 2 K dilationBox4 ∧
    |K z_base| ≤ C_chart ^ 4 ∧
    (∀ c : Fin 4, |pderiv4 c K z_base| ≤ 4 * C_chart ^ 4) ∧
    (∀ f c : Fin 4, |pderiv4 f (pderiv4 c K) z_base| ≤ 16 * C_chart ^ 4) := by
  intro K
  have hCc0 : 0 ≤ C_chart := by linarith
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hpair : ∀ {A B : Vec4 → ℝ} {CA CB : ℝ},
      0 ≤ CA → 0 ≤ CB →
      ContDiffOn ℝ 2 A dilationBox4 → ContDiffOn ℝ 2 B dilationBox4 →
      |A z_base| ≤ CA → |B z_base| ≤ CB →
      (∀ c, |pderiv4 c A z_base| ≤ CA) → (∀ c, |pderiv4 c B z_base| ≤ CB) →
      (∀ f c, |pderiv4 f (pderiv4 c A) z_base| ≤ CA) →
      (∀ f c, |pderiv4 f (pderiv4 c B) z_base| ≤ CB) →
      ContDiffOn ℝ 2 (fun w => A w * B w) dilationBox4 ∧
      |A z_base * B z_base| ≤ CA * CB ∧
      (∀ c, |pderiv4 c (fun w => A w * B w) z_base| ≤ 2 * (CA * CB)) ∧
      (∀ f c, |pderiv4 f (pderiv4 c (fun w => A w * B w)) z_base| ≤ 4 * (CA * CB)) := by
    intro A B CA CB hCA _hCB hAs hBs hA0 hB0 hA1 hB1 hA2 hB2
    have hAB_s : ContDiffOn ℝ 2 (fun w => A w * B w) dilationBox4 := hAs.mul hBs
    have hdA_on : ∀ w ∈ dilationBox4, DifferentiableAt ℝ A w := fun w hw =>
      (hAs.contDiffAt (isOpen_dilationBox4.mem_nhds hw)).differentiableAt (by norm_num)
    have hdB_on : ∀ w ∈ dilationBox4, DifferentiableAt ℝ B w := fun w hw =>
      (hBs.contDiffAt (isOpen_dilationBox4.mem_nhds hw)).differentiableAt (by norm_num)
    have hdpA : ∀ c, DifferentiableAt ℝ (pderiv4 c A) z_base := fun c =>
      (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 c)).contDiff.comp_contDiffOn
        (hAs.fderiv_of_isOpen isOpen_dilationBox4 (m := (1 : ℕ∞)) (by norm_num))).contDiffAt
          (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
    have hdpB : ∀ c, DifferentiableAt ℝ (pderiv4 c B) z_base := fun c =>
      (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 c)).contDiff.comp_contDiffOn
        (hBs.fderiv_of_isOpen isOpen_dilationBox4 (m := (1 : ℕ∞)) (by norm_num))).contDiffAt
          (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
    refine ⟨hAB_s, ?_, ?_, ?_⟩
    · rw [abs_mul]; exact mul_le_mul hA0 hB0 (abs_nonneg _) hCA
    · intro c
      rw [pderiv4_mul_cl (hdA_on z_base hzb_box) (hdB_on z_base hzb_box) c]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have q1 := mul_le_mul (hA1 c) hB0 (abs_nonneg _) hCA
      have q2 := mul_le_mul hA0 (hB1 c) (abs_nonneg _) hCA
      linarith
    · intro f c
      have hev : pderiv4 c (fun w => A w * B w) =ᶠ[nhds z_base]
          fun w => pderiv4 c A w * B w + A w * pderiv4 c B w := by
        filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
        exact pderiv4_mul_cl (hdA_on w hw) (hdB_on w hw) c
      have hp_eq : pderiv4 f (pderiv4 c (fun w => A w * B w)) z_base =
          pderiv4 f (fun w => pderiv4 c A w * B w) z_base +
            pderiv4 f (fun w => A w * pderiv4 c B w) z_base := by
        rw [pderiv4_congr_ev hev f]
        exact pderiv4_add_cl ((hdpA c).fun_mul (hdB_on z_base hzb_box))
          ((hdA_on z_base hzb_box).fun_mul (hdpB c)) f
      rw [hp_eq, pderiv4_mul_cl (hdpA c) (hdB_on z_base hzb_box) f,
        pderiv4_mul_cl (hdA_on z_base hzb_box) (hdpB c) f]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)) |>.trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have q1 := mul_le_mul (hA2 f c) hB0 (abs_nonneg _) hCA
      have q2 := mul_le_mul (hA1 c) (hB1 f) (abs_nonneg _) hCA
      have q3 := mul_le_mul (hA1 f) (hB1 c) (abs_nonneg _) hCA
      have q4 := mul_le_mul hA0 (hB2 f c) (abs_nonneg _) hCA
      linarith
  have p12 := hpair hCc0 hCc0 hm1 hm2
    (hb1 [] (by simp)) (hb2 [] (by simp))
    (fun c => hb1 [c] (by simp)) (fun c => hb2 [c] (by simp))
    (fun f c => hb1 [f, c] (by simp)) (fun f c => hb2 [f, c] (by simp))
  have p34 := hpair hCc0 hCc0 hm3 hm4
    (hb3 [] (by simp)) (hb4 [] (by simp))
    (fun c => hb3 [c] (by simp)) (fun c => hb4 [c] (by simp))
    (fun f c => hb3 [f, c] (by simp)) (fun f c => hb4 [f, c] (by simp))
  let A := fun w => m₁ w * m₂ w
  let B := fun w => m₃ w * m₄ w
  have hK_eq : K = fun w => A w * B w := by ext w; dsimp [K, A, B]; ring
  have hK_s : ContDiffOn ℝ 2 K dilationBox4 := hK_eq ▸ (p12.1.mul p34.1)
  have hdA_on : ∀ w ∈ dilationBox4, DifferentiableAt ℝ A w := fun w hw =>
    (p12.1.contDiffAt (isOpen_dilationBox4.mem_nhds hw)).differentiableAt (by norm_num)
  have hdB_on : ∀ w ∈ dilationBox4, DifferentiableAt ℝ B w := fun w hw =>
    (p34.1.contDiffAt (isOpen_dilationBox4.mem_nhds hw)).differentiableAt (by norm_num)
  refine ⟨hK_s, ?_, ?_, ?_⟩
  · rw [hK_eq]; dsimp only; rw [abs_mul (A z_base) (B z_base)]
    calc |A z_base| * |B z_base|
        ≤ (C_chart * C_chart) * (C_chart * C_chart) :=
          mul_le_mul p12.2.1 p34.2.1 (abs_nonneg _) (by positivity)
      _ = C_chart ^ 4 := by ring
  · intro c
    rw [hK_eq, pderiv4_mul_cl (hdA_on z_base hzb_box) (hdB_on z_base hzb_box) c]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (pderiv4 c A z_base) (B z_base), abs_mul (A z_base) (pderiv4 c B z_base)]
    have q1 : |pderiv4 c A z_base| * |B z_base| ≤ (2 * (C_chart * C_chart)) * (C_chart * C_chart) :=
      mul_le_mul (p12.2.2.1 c) p34.2.1 (abs_nonneg _) (by positivity)
    have q2 : |A z_base| * |pderiv4 c B z_base| ≤ (C_chart * C_chart) * (2 * (C_chart * C_chart)) :=
      mul_le_mul p12.2.1 (p34.2.2.1 c) (abs_nonneg _) (by positivity)
    linarith [show (2 * (C_chart * C_chart)) * (C_chart * C_chart) +
      (C_chart * C_chart) * (2 * (C_chart * C_chart)) = 4 * C_chart ^ 4 by ring]
  · intro f c
    have hdpA : DifferentiableAt ℝ (pderiv4 c A) z_base :=
      (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 c)).contDiff.comp_contDiffOn
        (p12.1.fderiv_of_isOpen isOpen_dilationBox4 (m := (1 : ℕ∞)) (by norm_num))).contDiffAt
          (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
    have hdpB : DifferentiableAt ℝ (pderiv4 c B) z_base :=
      (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 c)).contDiff.comp_contDiffOn
        (p34.1.fderiv_of_isOpen isOpen_dilationBox4 (m := (1 : ℕ∞)) (by norm_num))).contDiffAt
          (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
    have hev : pderiv4 c K =ᶠ[nhds z_base] fun w => pderiv4 c A w * B w + A w * pderiv4 c B w := by
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      rw [hK_eq]; exact pderiv4_mul_cl (hdA_on w hw) (hdB_on w hw) c
    have hp_eq : pderiv4 f (pderiv4 c K) z_base =
        pderiv4 f (fun w => pderiv4 c A w * B w) z_base +
          pderiv4 f (fun w => A w * pderiv4 c B w) z_base := by
      rw [pderiv4_congr_ev hev f]
      exact pderiv4_add_cl (hdpA.fun_mul (hdB_on z_base hzb_box))
        ((hdA_on z_base hzb_box).fun_mul hdpB) f
    rw [hp_eq, pderiv4_mul_cl hdpA (hdB_on z_base hzb_box) f,
      pderiv4_mul_cl (hdA_on z_base hzb_box) hdpB f]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)) |>.trans ?_
    rw [abs_mul (pderiv4 f (pderiv4 c A) z_base) (B z_base),
      abs_mul (pderiv4 c A z_base) (pderiv4 f B z_base),
      abs_mul (pderiv4 f A z_base) (pderiv4 c B z_base),
      abs_mul (A z_base) (pderiv4 f (pderiv4 c B) z_base)]
    have q1 : |pderiv4 f (pderiv4 c A) z_base| * |B z_base| ≤
        (4 * (C_chart * C_chart)) * (C_chart * C_chart) :=
      mul_le_mul (p12.2.2.2 f c) p34.2.1 (abs_nonneg _) (by positivity)
    have q2 : |pderiv4 c A z_base| * |pderiv4 f B z_base| ≤
        (2 * (C_chart * C_chart)) * (2 * (C_chart * C_chart)) :=
      mul_le_mul (p12.2.2.1 c) (p34.2.2.1 f) (abs_nonneg _) (by positivity)
    have q3 : |pderiv4 f A z_base| * |pderiv4 c B z_base| ≤
        (2 * (C_chart * C_chart)) * (2 * (C_chart * C_chart)) :=
      mul_le_mul (p12.2.2.1 f) (p34.2.2.1 c) (abs_nonneg _) (by positivity)
    have q4 : |A z_base| * |pderiv4 f (pderiv4 c B) z_base| ≤
        (C_chart * C_chart) * (4 * (C_chart * C_chart)) :=
      mul_le_mul p12.2.1 (p34.2.2.2 f c) (abs_nonneg _) (by positivity)
    linarith [show (4 * (C_chart * C_chart)) * (C_chart * C_chart) +
      (2 * (C_chart * C_chart)) * (2 * (C_chart * C_chart)) +
      (2 * (C_chart * C_chart)) * (2 * (C_chart * C_chart)) +
      (C_chart * C_chart) * (4 * (C_chart * C_chart)) = 16 * C_chart ^ 4 by ring]

/-- Second-derivative commutator bound for `tensorFrame13 (D w) (D w)⁻¹ (H · w)` on
`dilationBaseSlice4`: pulling `D` and `D⁻¹` outside `pderiv4 f (pderiv4 c ...)` produces only
`0`-th and `1`-st derivatives of `H` (`0 sorry`). -/
lemma pderiv2_tensorFrame13_adapter_sub_le
    {a₀ C_chart : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    {H : WaveIdx4 → Vec4 → ℝ}
    (hH_sm : ∀ idx' : WaveIdx4, ContDiffOn ℝ 2 (H idx') dilationBox4)
    (hD_bd2 : ∀ a b : Fin 4, ∀ α : List (Fin 4), α.length ≤ 2 →
      |iterPderiv4 α (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |iterPderiv4 α (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (f c e a b d : Fin 4) :
    let D := sphereGraphAdapterMat4 a₀ k σ_s
    let H0 := ∑ idx' : WaveIdx4, |H idx' z_base|
    let H1 := ∑ c' : Fin 4, ∑ idx' : WaveIdx4, |pderiv4 c' (H idx') z_base|
    |pderiv4 f (pderiv4 c (fun w =>
        tensorFrame13 (D w) (D w)⁻¹ (fun A B C F => H (A, B, C, F) w) e a b d)) z_base -
      tensorFrame13 (D z_base) (D z_base)⁻¹
        (fun A B C F => pderiv4 f (pderiv4 c (H (A, B, C, F))) z_base) e a b d| ≤
      16 * C_chart ^ 4 * (H0 + H1) := by
  intro D H0 H1
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  let K : WaveIdx4 → Vec4 → ℝ := fun idx' w =>
    (D w)⁻¹ e idx'.1 * D w idx'.2.1 a * D w idx'.2.2.1 b * D w idx'.2.2.2 d
  have hK_bds : ∀ idx' : WaveIdx4,
      ContDiffOn ℝ 2 (K idx') dilationBox4 ∧
      |K idx' z_base| ≤ C_chart ^ 4 ∧
      (∀ c' : Fin 4, |pderiv4 c' (K idx') z_base| ≤ 4 * C_chart ^ 4) ∧
      (∀ f' c' : Fin 4, |pderiv4 f' (pderiv4 c' (K idx')) z_base| ≤ 16 * C_chart ^ 4) :=
    fun idx' => pderiv2_mul4_chart_bounds hCc hzb
      ((hDi_sm e idx'.1).of_le (by simp))
      ((hD_sm idx'.2.1 a).of_le (by simp))
      ((hD_sm idx'.2.2.1 b).of_le (by simp))
      ((hD_sm idx'.2.2.2 d).of_le (by simp))
      (fun α hα => (hD_bd2 e idx'.1 α hα).2)
      (fun α hα => (hD_bd2 idx'.2.1 a α hα).1)
      (fun α hα => (hD_bd2 idx'.2.2.1 b α hα).1)
      (fun α hα => (hD_bd2 idx'.2.2.2 d α hα).1)
  have htf_eq_sum : ∀ (M : WaveIdx4 → ℝ) (w : Vec4),
      tensorFrame13 (D w) (D w)⁻¹ (fun A B C F => M (A, B, C, F)) e a b d =
        ∑ idx' : WaveIdx4, K idx' w * M idx' := by
    intro M w
    unfold tensorFrame13
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun A _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun B _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun C _ => ?_
    refine Finset.sum_congr rfl fun F _ => ?_
    dsimp only [K]; ring
  have hfn : (fun w => tensorFrame13 (D w) (D w)⁻¹ (fun A B C F => H (A, B, C, F) w) e a b d) =
      fun w => ∑ idx' : WaveIdx4, K idx' w * H idx' w := by
    ext w; exact htf_eq_sum (fun idx' => H idx' w) w
  rw [hfn, htf_eq_sum (fun idx' => pderiv4 f (pderiv4 c (H idx')) z_base) z_base]
  have hdK_on : ∀ idx', ∀ w ∈ dilationBox4, DifferentiableAt ℝ (K idx') w := fun idx' w hw =>
    (((hK_bds idx').1).contDiffAt (isOpen_dilationBox4.mem_nhds hw)).differentiableAt (by norm_num)
  have hdH_on : ∀ idx', ∀ w ∈ dilationBox4, DifferentiableAt ℝ (H idx') w := fun idx' w hw =>
    (((hH_sm idx').contDiffAt (isOpen_dilationBox4.mem_nhds hw)).differentiableAt (by norm_num))
  have hdpK : ∀ idx' c', DifferentiableAt ℝ (pderiv4 c' (K idx')) z_base := fun idx' c' =>
    (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 c')).contDiff.comp_contDiffOn
      (((hK_bds idx').1).fderiv_of_isOpen isOpen_dilationBox4
        (m := (1 : ℕ∞)) (by norm_num))).contDiffAt
        (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
  have hdpH : ∀ idx' c', DifferentiableAt ℝ (pderiv4 c' (H idx')) z_base := fun idx' c' =>
    (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 c')).contDiff.comp_contDiffOn
      ((hH_sm idx').fderiv_of_isOpen isOpen_dilationBox4
        (m := (1 : ℕ∞)) (by norm_num))).contDiffAt
        (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
  have hdpKH : ∀ idx', DifferentiableAt ℝ (pderiv4 c (fun w => K idx' w * H idx' w)) z_base :=
    fun idx' =>
      (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 c)).contDiff.comp_contDiffOn
        ((((hK_bds idx').1).mul (hH_sm idx')).fderiv_of_isOpen isOpen_dilationBox4
          (m := (1 : ℕ∞)) (by norm_num))).contDiffAt
          (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
  have hev_sum : pderiv4 c (fun w => ∑ idx' : WaveIdx4, K idx' w * H idx' w) =ᶠ[nhds z_base]
      fun w => ∑ idx' : WaveIdx4, pderiv4 c (fun u => K idx' u * H idx' u) w := by
    filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
    exact pderiv4_sum_cl Finset.univ (fun idx' _ => (hdK_on idx' w hw).fun_mul (hdH_on idx' w hw)) c
  have hp2_sum : pderiv4 f (pderiv4 c (fun w => ∑ idx' : WaveIdx4, K idx' w * H idx' w)) z_base =
      ∑ idx' : WaveIdx4, pderiv4 f (pderiv4 c (fun u => K idx' u * H idx' u)) z_base := by
    rw [pderiv4_congr_ev hev_sum f]
    exact pderiv4_sum_cl Finset.univ (fun idx' _ => hdpKH idx') f
  rw [hp2_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ idx' : WaveIdx4,
      |pderiv4 f (pderiv4 c (fun u => K idx' u * H idx' u)) z_base -
        K idx' z_base * pderiv4 f (pderiv4 c (H idx')) z_base| ≤
      16 * C_chart ^ 4 * |H idx' z_base| +
        4 * C_chart ^ 4 * |pderiv4 f (H idx') z_base| +
        4 * C_chart ^ 4 * |pderiv4 c (H idx') z_base| := by
    intro idx'
    have hev : pderiv4 c (fun u => K idx' u * H idx' u) =ᶠ[nhds z_base]
        fun w => pderiv4 c (K idx') w * H idx' w + K idx' w * pderiv4 c (H idx') w := by
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      exact pderiv4_mul_cl (hdK_on idx' w hw) (hdH_on idx' w hw) c
    have hp_eq : pderiv4 f (pderiv4 c (fun u => K idx' u * H idx' u)) z_base =
        pderiv4 f (fun w => pderiv4 c (K idx') w * H idx' w) z_base +
          pderiv4 f (fun w => K idx' w * pderiv4 c (H idx') w) z_base := by
      rw [pderiv4_congr_ev hev f]
      exact pderiv4_add_cl ((hdpK idx' c).fun_mul (hdH_on idx' z_base hzb_box))
        ((hdK_on idx' z_base hzb_box).fun_mul (hdpH idx' c)) f
    rw [hp_eq, pderiv4_mul_cl (hdpK idx' c) (hdH_on idx' z_base hzb_box) f,
      pderiv4_mul_cl (hdK_on idx' z_base hzb_box) (hdpH idx' c) f]
    have hsub : (pderiv4 f (pderiv4 c (K idx')) z_base * H idx' z_base +
        pderiv4 c (K idx') z_base * pderiv4 f (H idx') z_base +
        (pderiv4 f (K idx') z_base * pderiv4 c (H idx') z_base +
          K idx' z_base * pderiv4 f (pderiv4 c (H idx')) z_base)) -
        K idx' z_base * pderiv4 f (pderiv4 c (H idx')) z_base =
      pderiv4 f (pderiv4 c (K idx')) z_base * H idx' z_base +
        pderiv4 c (K idx') z_base * pderiv4 f (H idx') z_base +
        pderiv4 f (K idx') z_base * pderiv4 c (H idx') z_base := by ring
    rw [hsub]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
    rw [abs_mul (pderiv4 f (pderiv4 c (K idx')) z_base) (H idx' z_base),
      abs_mul (pderiv4 c (K idx') z_base) (pderiv4 f (H idx') z_base),
      abs_mul (pderiv4 f (K idx') z_base) (pderiv4 c (H idx') z_base)]
    exact add_le_add
      (add_le_add
        (mul_le_mul_of_nonneg_right ((hK_bds idx').2.2.2 f c) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ((hK_bds idx').2.2.1 c) (abs_nonneg _)))
      (mul_le_mul_of_nonneg_right ((hK_bds idx').2.2.1 f) (abs_nonneg _))
  calc |∑ idx' : WaveIdx4,
          (pderiv4 f (pderiv4 c (fun u => K idx' u * H idx' u)) z_base -
            K idx' z_base * pderiv4 f (pderiv4 c (H idx')) z_base)|
      ≤ ∑ idx' : WaveIdx4,
          (16 * C_chart ^ 4 * |H idx' z_base| +
            4 * C_chart ^ 4 * |pderiv4 f (H idx') z_base| +
            4 * C_chart ^ 4 * |pderiv4 c (H idx') z_base|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx' _ => hterm idx')
    _ = 16 * C_chart ^ 4 * H0 +
        4 * C_chart ^ 4 * (∑ idx' : WaveIdx4, |pderiv4 f (H idx') z_base|) +
        4 * C_chart ^ 4 * (∑ idx' : WaveIdx4, |pderiv4 c (H idx') z_base|) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    _ ≤ 16 * C_chart ^ 4 * (H0 + H1) := by
        have hf_le : (∑ idx' : WaveIdx4, |pderiv4 f (H idx') z_base|) ≤ H1 :=
          Finset.single_le_sum (f := fun c' => ∑ idx' : WaveIdx4, |pderiv4 c' (H idx') z_base|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ f)
        have hc_le : (∑ idx' : WaveIdx4, |pderiv4 c (H idx') z_base|) ≤ H1 :=
          Finset.single_le_sum (f := fun c' => ∑ idx' : WaveIdx4, |pderiv4 c' (H idx') z_base|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c)
        have m1 := mul_le_mul_of_nonneg_left hf_le (by positivity : 0 ≤ 4 * C_chart ^ 4)
        have m2 := mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ 4 * C_chart ^ 4)
        have hH1_nn : 0 ≤ H1 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hCc4_nn : 0 ≤ C_chart ^ 4 := by positivity
        nlinarith

end TruthMines.RotatingDegenerateHawkingRigidity
