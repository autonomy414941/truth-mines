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

/-! ### Section 3: Variable-Coefficient Sphere-Phase Wave `L²` Operator Bound (`0 sorry`) -/

/-- Uniform pole-isotropy quotient bound `|q_diff t y| ≤ 2 * C.K_var` on `t ≤ b`, `y ∈ Ioo (-1, 1)`
deduced via 1D Mean Value Theorem from vanishing of `C.wp t z - C.ayy t z = (1 - z²) q_diff t z`
at the poles `z = ±1`. -/
lemma abs_q_diff_le_two_K_var {b : ℝ} (C : VarCoeffSphereWaveCoeffs b)
    {q_diff : ℝ → ℝ → ℝ}
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    |q_diff t y| ≤ 2 * C.K_var := by
  let h : ℝ → ℝ := fun z => C.wp t z - C.ayy t z
  let h' : ℝ → ℝ := fun z => C.wp_y t z - C.ayy_y t z
  have hh_deriv : ∀ z : ℝ, HasDerivAt h (h' z) z :=
    fun z => (C.deriv_wp_y t z).sub (C.deriv_ayy_y t z)
  have hh'_bd : ∀ z ∈ Icc (-1 : ℝ) 1, |h' z| ≤ 2 * C.K_var := by
    intro z hz
    have h1 := (C.bds_wp t ht z hz).2.2.2
    have h2 := (C.bds_ayy t ht z hz).2.2.2
    dsimp [h']
    exact (abs_sub _ _).trans (by linarith)
  have hh1 : h 1 = 0 := by dsimp [h]; rw [hwp_decomp t 1]; ring
  have hhm1 : h (-1) = 0 := by dsimp [h]; rw [hwp_decomp t (-1)]; ring
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hq_eq : q_diff t y = h y / (1 - y ^ 2) := by
    dsimp [h]; rw [hwp_decomp t y]; field_simp [hy2_pos.ne']; ring
  rw [hq_eq, abs_div, abs_of_pos hy2_pos]
  by_cases hy0 : 0 ≤ y
  · have hsub : Icc y 1 ⊆ Icc (-1 : ℝ) 1 := fun z hz => ⟨by linarith [hy.1, hz.1], hz.2⟩
    have hup : h y ≤ 2 * C.K_var * (1 - y) := by
      let g₁ : ℝ → ℝ := fun z => 2 * C.K_var * z + h z
      have hg₁ : ∀ z : ℝ, HasDerivAt g₁ (2 * C.K_var + h' z) z := fun z => by
        have hlin : HasDerivAt (fun w : ℝ => 2 * C.K_var * w) (2 * C.K_var) z := by
          simpa using (hasDerivAt_id z).const_mul (2 * C.K_var)
        exact hlin.fun_add (hh_deriv z)
      have hmono : MonotoneOn g₁ (Icc y 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc y 1)
        · exact fun z _ => (hg₁ z).continuousAt.continuousWithinAt
        · exact fun z _ => (hg₁ z).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [(hg₁ z).deriv]
          linarith [(abs_le.mp (hh'_bd z (hsub (interior_subset hz)))).1]
      have hle := hmono ⟨le_rfl, hy.2.le⟩ ⟨hy.2.le, le_rfl⟩ hy.2.le
      dsimp [g₁] at hle
      rw [hh1] at hle; linarith
    have hlo : -(2 * C.K_var * (1 - y)) ≤ h y := by
      let g₂ : ℝ → ℝ := fun z => 2 * C.K_var * z - h z
      have hg₂ : ∀ z : ℝ, HasDerivAt g₂ (2 * C.K_var - h' z) z := fun z => by
        have hlin : HasDerivAt (fun w : ℝ => 2 * C.K_var * w) (2 * C.K_var) z := by
          simpa using (hasDerivAt_id z).const_mul (2 * C.K_var)
        exact hlin.fun_sub (hh_deriv z)
      have hmono : MonotoneOn g₂ (Icc y 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc y 1)
        · exact fun z _ => (hg₂ z).continuousAt.continuousWithinAt
        · exact fun z _ => (hg₂ z).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [(hg₂ z).deriv]
          linarith [(abs_le.mp (hh'_bd z (hsub (interior_subset hz)))).2]
      have hle := hmono ⟨le_rfl, hy.2.le⟩ ⟨hy.2.le, le_rfl⟩ hy.2.le
      dsimp [g₂] at hle
      rw [hh1] at hle; linarith
    have habs : |h y| ≤ 2 * C.K_var * (1 - y) := abs_le.mpr ⟨hlo, hup⟩
    rw [div_le_iff₀ hy2_pos]
    have h1y : 1 - y ≤ 1 - y ^ 2 := by nlinarith [hy.2]
    calc |h y| ≤ 2 * C.K_var * (1 - y) := habs
      _ ≤ 2 * C.K_var * (1 - y ^ 2) :=
          mul_le_mul_of_nonneg_left h1y (by linarith [C.hKv])
  · have hy0' : y < 0 := lt_of_not_ge hy0
    have hsub : Icc (-1 : ℝ) y ⊆ Icc (-1 : ℝ) 1 := fun z hz => ⟨hz.1, by linarith [hy.2, hz.2]⟩
    have hup : h y ≤ 2 * C.K_var * (1 + y) := by
      let g₁ : ℝ → ℝ := fun z => 2 * C.K_var * z - h z
      have hg₁ : ∀ z : ℝ, HasDerivAt g₁ (2 * C.K_var - h' z) z := fun z => by
        have hlin : HasDerivAt (fun w : ℝ => 2 * C.K_var * w) (2 * C.K_var) z := by
          simpa using (hasDerivAt_id z).const_mul (2 * C.K_var)
        exact hlin.fun_sub (hh_deriv z)
      have hmono : MonotoneOn g₁ (Icc (-1 : ℝ) y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) y)
        · exact fun z _ => (hg₁ z).continuousAt.continuousWithinAt
        · exact fun z _ => (hg₁ z).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [(hg₁ z).deriv]
          linarith [(abs_le.mp (hh'_bd z (hsub (interior_subset hz)))).2]
      have hle := hmono ⟨le_rfl, hy.1.le⟩ ⟨hy.1.le, le_rfl⟩ hy.1.le
      dsimp [g₁] at hle
      rw [hhm1] at hle; linarith
    have hlo : -(2 * C.K_var * (1 + y)) ≤ h y := by
      let g₂ : ℝ → ℝ := fun z => 2 * C.K_var * z + h z
      have hg₂ : ∀ z : ℝ, HasDerivAt g₂ (2 * C.K_var + h' z) z := fun z => by
        have hlin : HasDerivAt (fun w : ℝ => 2 * C.K_var * w) (2 * C.K_var) z := by
          simpa using (hasDerivAt_id z).const_mul (2 * C.K_var)
        exact hlin.fun_add (hh_deriv z)
      have hmono : MonotoneOn g₂ (Icc (-1 : ℝ) y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) y)
        · exact fun z _ => (hg₂ z).continuousAt.continuousWithinAt
        · exact fun z _ => (hg₂ z).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [(hg₂ z).deriv]
          linarith [(abs_le.mp (hh'_bd z (hsub (interior_subset hz)))).1]
      have hle := hmono ⟨le_rfl, hy.1.le⟩ ⟨hy.1.le, le_rfl⟩ hy.1.le
      dsimp [g₂] at hle
      rw [hhm1] at hle; linarith
    have habs : |h y| ≤ 2 * C.K_var * (1 + y) := abs_le.mpr ⟨hlo, hup⟩
    rw [div_le_iff₀ hy2_pos]
    have h1y : 1 + y ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy0']
    calc |h y| ≤ 2 * C.K_var * (1 + y) := habs
      _ ≤ 2 * C.K_var * (1 - y ^ 2) :=
          mul_le_mul_of_nonneg_left h1y (by linarith [C.hKv])

private lemma zero_integral_of_deriv_1d
    (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (f f_z : ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hfz_cont : ContinuousOn (Function.uncurry f_z)
      (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
    (hf_deriv : ∀ z ∈ Icc (t₀ - δ) (t₀ + δ), ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u => f u s) (f_z z s) z)
    (hzero : ∀ z ∈ Icc (t₀ - δ) (t₀ + δ),
      (∫ s in (0 : ℝ)..(2 * Real.pi), f z s) = 0) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), f_z t₀ s) = 0 := by
  have hd1 := hasDerivAt_intervalIntegral_1d Real.two_pi_pos.le hδ hf_cont hfz_cont hf_deriv
  have hev : (fun z => ∫ s in (0 : ℝ)..(2 * Real.pi), f z s) =ᶠ[nhds t₀] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - δ < t₀) (by linarith : t₀ < t₀ + δ)] with z hz
    exact hzero z ⟨hz.1.le, hz.2.le⟩
  exact hd1.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev)

/-- Zero `S¹_ψ`-mean of `physicalVarSpherePhaseWaveOp4D W t y φ`:
since `∫_0^{2π} W.w t' y' φ' ψ dψ = 0` for all `t' ≤ b, y' ∈ [-1, 1], φ' ∈ ℝ`, differentiating
under the `ψ`-integral and using `2π`-periodicity in `ψ` yields
`circleAvg (fun ψ => physicalVarSpherePhaseWaveOp4D W t y φ ψ) = 0` for all `t ≤ b`,
`y ∈ Ioo (-1, 1)`, and `φ ∈ ℝ` (`0 sorry`). -/
lemma zero_mean_psi_physicalVarSpherePhaseWaveOp4D
    {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (hzero : ∀ t' ≤ b, ∀ y' ∈ Icc (-1 : ℝ) 1, ∀ φ' : ℝ,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.w t' y' φ' ψ) = 0)
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    circleAvg (fun ψ => physicalVarSpherePhaseWaveOp4D W t y φ ψ) = 0 := by
  have hcont_op : Continuous (fun z : ℝ =>
      circleAvg (fun ψ => physicalVarSpherePhaseWaveOp4D W z y φ ψ)) := by
    have hop_c : Continuous (Function.uncurry fun z ψ : ℝ =>
        physicalVarSpherePhaseWaveOp4D W z y φ ψ) := by
      have hm : Continuous (fun p : ℝ × ℝ => (p.1, y, φ, p.2)) :=
        continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
      have c_ty : Continuous (fun p : ℝ × ℝ => (p.1, y)) :=
        continuous_fst.prodMk continuous_const
      unfold physicalVarSpherePhaseWaveOp4D
      exact (((W.cont_wtt.comp hm).add
        ((continuous_const.mul ((continuous_varAxialDrift C).comp c_ty)).mul
          (W.cont_wts.comp hm))).add
        ((continuous_const.mul (C.cont_cty.comp c_ty)).mul (W.cont_wty_norm.comp hm))).add
        (W.cont_ang_div.comp hm)
    unfold circleAvg
    exact continuous_const.mul
      (continuous_parametric_intervalIntegral_of_continuous' hop_c 0 (2 * Real.pi))
  have hlt_case : ∀ {t₁ : ℝ}, t₁ < b →
      circleAvg (fun ψ => physicalVarSpherePhaseWaveOp4D W t₁ y φ ψ) = 0 := by
    intro t₁ ht₁
    let δ : ℝ := min ((b - t₁) / 2) (min ((y + 1) / 2) ((1 - y) / 2))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
    have ht_sub : ∀ z ∈ Icc (t₁ - δ) (t₁ + δ), z ≤ b := by
      intro z hz
      have h1 : δ ≤ (b - t₁) / 2 := min_le_left _ _
      linarith [hz.2]
    have hy_sub : ∀ z ∈ Icc (y - δ) (y + δ), z ∈ Ioo (-1 : ℝ) 1 := by
      intro z hz
      have h1 : δ ≤ (y + 1) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : δ ≤ (1 - y) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    -- Continuity helpers for `(z, ψ)` maps into `ℝ × ℝ × ℝ × ℝ`
    have hm_t : Continuous (fun p : ℝ × ℝ => (p.1, y, φ, p.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
    have hm_y : ∀ t' : ℝ, Continuous (fun p : ℝ × ℝ => (t', p.1, φ, p.2)) := fun t' =>
      continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hm_p : ∀ y' : ℝ, Continuous (fun p : ℝ × ℝ => (t₁, y', p.1, p.2)) := fun y' =>
      continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    -- 1. ∫ wt(t', y', φ, ψ) dψ = 0 for all t' ∈ [t₁ - δ, t₁ + δ], y' ∈ [-1, 1]
    have h_wt_zero : ∀ t' ∈ Icc (t₁ - δ) (t₁ + δ), ∀ y' ∈ Icc (-1 : ℝ) 1,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wt t' y' φ ψ) = 0 := by
      intro t' ht' y' hy'
      let η : ℝ := (b - t₁) / 4
      have hη : 0 < η := by dsimp [η]; linarith
      have hd_le : δ ≤ (b - t₁) / 2 := min_le_left _ _
      have hm_ty' : Continuous (fun p : ℝ × ℝ => (p.1, y', φ, p.2)) :=
        continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
      exact zero_integral_of_deriv_1d t' hη
        (fun z ψ => W.w z y' φ ψ) (fun z ψ => W.wt z y' φ ψ)
        (W.cont_w.comp hm_ty').continuousOn
        (W.cont_wt.comp hm_ty').continuousOn
        (fun z _ ψ _ => W.deriv_w_t z y' φ ψ)
        (fun z hz => hzero z (by dsimp [η] at hz; linarith [hz.2, ht'.2, hd_le]) y' hy' φ)
    -- 2. ∫ wtt(t₁, y, φ, ψ) dψ = 0
    have h_wtt : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wtt t₁ y φ ψ) = 0 :=
      zero_integral_of_deriv_1d t₁ hδ
        (fun z ψ => W.wt z y φ ψ) (fun z ψ => W.wtt z y φ ψ)
        (W.cont_wt.comp hm_t).continuousOn
        (W.cont_wtt.comp hm_t).continuousOn
        (fun z _ ψ _ => W.deriv_wt_t z y φ ψ)
        (fun z hz => h_wt_zero z hz y hy_c)
    -- 3. ∫ wts(t₁, y, φ, ψ) dψ = 0 via FTC + 2π-periodicity in ψ
    have h_wts : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wts t₁ y φ ψ) = 0 := by
      have hc : Continuous (fun ψ : ℝ => W.wts t₁ y φ ψ) :=
        W.cont_wts.comp (continuous_const.prodMk
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ψ => W.wt t₁ y φ ψ) (f' := fun ψ => W.wts t₁ y φ ψ)
        (fun ψ _ => W.deriv_wt_s t₁ y φ ψ) (hc.intervalIntegrable 0 (2 * Real.pi))
      rw [hftc, (W.per_s t₁ y hy φ).2.1, sub_self]
    -- 4. ∫ wty(t₁, y, φ, ψ) dψ = 0, hence ∫ wty_norm(t₁, y, φ, ψ) dψ = 0
    have h_wty : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wty t₁ y φ ψ) = 0 :=
      zero_integral_of_deriv_1d y hδ
        (fun z ψ => W.wt t₁ z φ ψ) (fun z ψ => W.wty t₁ z φ ψ)
        (W.cont_wt.comp (hm_y t₁)).continuousOn
        (W.contOn_wty.comp (hm_y t₁).continuousOn fun p hp => hy_sub p.1 hp.1)
        (fun z hz ψ _ => W.deriv_wt_y t₁ z (hy_sub z hz) φ ψ)
        (fun z hz => h_wt_zero t₁ ⟨by linarith, by linarith⟩ z ⟨(hy_sub z hz).1.le, (hy_sub z hz).2.le⟩)
    have h_wty_norm : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wty_norm t₁ y φ ψ) = 0 := by
      simp_rw [W.wty_norm_eq t₁ y hy φ]
      rw [intervalIntegral.integral_const_mul, h_wty, mul_zero]
    -- 5. ∫ wy(t₁, y', φ, ψ) dψ = 0 on y' ∈ [y - δ/2, y + δ/2], hence ∫ wy(t₁, y, φ, ψ) = 0 & ∫ wyy = 0
    let δ₂ : ℝ := δ / 2
    have hδ₂ : 0 < δ₂ := half_pos hδ
    have hy_sub2 : ∀ y' ∈ Icc (y - δ₂) (y + δ₂), ∀ z ∈ Icc (y' - δ₂) (y' + δ₂),
        z ∈ Ioo (-1 : ℝ) 1 := fun y' hy' z hz =>
      hy_sub z ⟨by dsimp [δ₂] at hy' hz; linarith [hy'.1, hz.1],
        by dsimp [δ₂] at hy' hz; linarith [hy'.2, hz.2]⟩
    have h_wy_all : ∀ y' ∈ Icc (y - δ₂) (y + δ₂),
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wy t₁ y' φ ψ) = 0 := fun y' hy' =>
      zero_integral_of_deriv_1d y' hδ₂
        (fun z ψ => W.w t₁ z φ ψ) (fun z ψ => W.wy t₁ z φ ψ)
        (W.cont_w.comp (hm_y t₁)).continuousOn
        (W.contOn_wy.comp (hm_y t₁).continuousOn fun p hp => hy_sub2 y' hy' p.1 hp.1)
        (fun z hz ψ _ => W.deriv_w_y t₁ z (hy_sub2 y' hy' z hz) φ ψ)
        (fun z hz => hzero t₁ ht₁.le z ⟨(hy_sub2 y' hy' z hz).1.le, (hy_sub2 y' hy' z hz).2.le⟩ φ)
    have h_wy : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wy t₁ y φ ψ) = 0 :=
      h_wy_all y ⟨by linarith, by linarith⟩
    have h_wyy : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wyy t₁ y φ ψ) = 0 :=
      zero_integral_of_deriv_1d y hδ₂
        (fun z ψ => W.wy t₁ z φ ψ) (fun z ψ => W.wyy t₁ z φ ψ)
        (W.contOn_wy.comp (hm_y t₁).continuousOn fun p hp =>
          hy_sub p.1 ⟨by dsimp [δ₂] at hp; linarith [hp.1.1], by dsimp [δ₂] at hp; linarith [hp.1.2]⟩)
        (W.contOn_wyy.comp (hm_y t₁).continuousOn fun p hp =>
          hy_sub p.1 ⟨by dsimp [δ₂] at hp; linarith [hp.1.1], by dsimp [δ₂] at hp; linarith [hp.1.2]⟩)
        (fun z hz ψ _ => W.deriv_wy_y t₁ z
          (hy_sub z ⟨by dsimp [δ₂] at hz; linarith [hz.1], by dsimp [δ₂] at hz; linarith [hz.2]⟩) φ ψ)
        h_wy_all
    -- 6. ∫ wp(t₁, y', φ', ψ) dψ = 0 for all y' ∈ [y - δ, y + δ], φ' ∈ ℝ; hence ∫ wp, ∫ wyp, ∫ wpp = 0
    have h_wp_all : ∀ y' ∈ Icc (y - δ) (y + δ), ∀ φ' : ℝ,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wp t₁ y' φ' ψ) = 0 := fun y' hy' φ' =>
      zero_integral_of_deriv_1d φ' zero_lt_one
        (fun z ψ => W.w t₁ y' z ψ) (fun z ψ => W.wp t₁ y' z ψ)
        (W.cont_w.comp (hm_p y')).continuousOn
        (W.contOn_wp.comp (hm_p y').continuousOn fun _ _ => hy_sub y' hy')
        (fun z _ ψ _ => W.deriv_w_p t₁ y' (hy_sub y' hy') z ψ)
        (fun z _ => hzero t₁ ht₁.le y' ⟨(hy_sub y' hy').1.le, (hy_sub y' hy').2.le⟩ z)
    have h_wp : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wp t₁ y φ ψ) = 0 :=
      h_wp_all y ⟨by linarith, by linarith⟩ φ
    have h_wyp : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wyp t₁ y φ ψ) = 0 :=
      zero_integral_of_deriv_1d y hδ
        (fun z ψ => W.wp t₁ z φ ψ) (fun z ψ => W.wyp t₁ z φ ψ)
        (W.contOn_wp.comp (hm_y t₁).continuousOn fun p hp => hy_sub p.1 hp.1)
        (W.contOn_wyp.comp (hm_y t₁).continuousOn fun p hp => hy_sub p.1 hp.1)
        (fun z hz ψ _ => W.deriv_wp_y t₁ z (hy_sub z hz) φ ψ)
        (fun z hz => h_wp_all z hz φ)
    have h_wpp : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.wpp t₁ y φ ψ) = 0 :=
      zero_integral_of_deriv_1d φ zero_lt_one
        (fun z ψ => W.wp t₁ y z ψ) (fun z ψ => W.wpp t₁ y z ψ)
        (W.contOn_wp.comp (hm_p y).continuousOn fun _ _ => hy)
        (W.contOn_wpp.comp (hm_p y).continuousOn fun _ _ => hy)
        (fun z _ ψ _ => W.deriv_wp_p t₁ y hy z ψ)
        (fun z _ => h_wp_all y ⟨by linarith, by linarith⟩ z)
    -- 7. Assemble ∫ ang_div = 0 and ∫ physicalVarSpherePhaseWaveOp4D = 0
    have hm_ψ : Continuous (fun ψ : ℝ => (t₁, y, φ, ψ)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hi_wy : IntervalIntegrable (fun ψ => W.wy t₁ y φ ψ) volume 0 (2 * Real.pi) :=
      (W.contOn_wy.comp_continuous hm_ψ fun _ => hy).intervalIntegrable 0 (2 * Real.pi)
    have hi_wyy : IntervalIntegrable (fun ψ => W.wyy t₁ y φ ψ) volume 0 (2 * Real.pi) :=
      (W.contOn_wyy.comp_continuous hm_ψ fun _ => hy).intervalIntegrable 0 (2 * Real.pi)
    have hi_wp : IntervalIntegrable (fun ψ => W.wp t₁ y φ ψ) volume 0 (2 * Real.pi) :=
      (W.contOn_wp.comp_continuous hm_ψ fun _ => hy).intervalIntegrable 0 (2 * Real.pi)
    have hi_wyp : IntervalIntegrable (fun ψ => W.wyp t₁ y φ ψ) volume 0 (2 * Real.pi) :=
      (W.contOn_wyp.comp_continuous hm_ψ fun _ => hy).intervalIntegrable 0 (2 * Real.pi)
    have hi_wpp : IntervalIntegrable (fun ψ => W.wpp t₁ y φ ψ) volume 0 (2 * Real.pi) :=
      (W.contOn_wpp.comp_continuous hm_ψ fun _ => hy).intervalIntegrable 0 (2 * Real.pi)
    have h_ang : (∫ ψ in (0 : ℝ)..(2 * Real.pi), W.ang_div t₁ y φ ψ) = 0 := by
      simp_rw [W.ang_div_eq t₁ y hy φ]
      set c1 := -2 * y * C.ayy t₁ y + (1 - y ^ 2) * C.ayy_y t₁ y
      set c2 := (1 - y ^ 2) * C.ayy t₁ y
      set c3 := -2 * y * C.ayp t₁ y + (1 - y ^ 2) * C.ayp_y t₁ y
      set c4 := 2 * (1 - y ^ 2) * C.ayp t₁ y
      set c5 := C.wp t₁ y / (1 - y ^ 2)
      rw [intervalIntegral.integral_add
            ((((hi_wy.const_mul c1).add (hi_wyy.const_mul c2)).add (hi_wp.const_mul c3)).add
              (hi_wyp.const_mul c4))
            (hi_wpp.const_mul c5),
          intervalIntegral.integral_add
            (((hi_wy.const_mul c1).add (hi_wyy.const_mul c2)).add (hi_wp.const_mul c3))
            (hi_wyp.const_mul c4),
          intervalIntegral.integral_add
            ((hi_wy.const_mul c1).add (hi_wyy.const_mul c2))
            (hi_wp.const_mul c3),
          intervalIntegral.integral_add (hi_wy.const_mul c1) (hi_wyy.const_mul c2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          h_wy, h_wyy, h_wp, h_wyp, h_wpp]
      ring
    have hi_wtt : IntervalIntegrable (fun ψ => W.wtt t₁ y φ ψ) volume 0 (2 * Real.pi) :=
      (W.cont_wtt.comp hm_ψ).intervalIntegrable 0 (2 * Real.pi)
    have hi_wts : IntervalIntegrable (fun ψ => W.wts t₁ y φ ψ) volume 0 (2 * Real.pi) :=
      (W.cont_wts.comp hm_ψ).intervalIntegrable 0 (2 * Real.pi)
    have hi_wtyn : IntervalIntegrable (fun ψ => W.wty_norm t₁ y φ ψ) volume 0 (2 * Real.pi) :=
      (W.cont_wty_norm.comp hm_ψ).intervalIntegrable 0 (2 * Real.pi)
    have hi_ang : IntervalIntegrable (fun ψ => W.ang_div t₁ y φ ψ) volume 0 (2 * Real.pi) :=
      (W.cont_ang_div.comp hm_ψ).intervalIntegrable 0 (2 * Real.pi)
    unfold circleAvg physicalVarSpherePhaseWaveOp4D
    set d1 := 2 * varAxialDrift C t₁ y
    set d2 := 2 * Real.sqrt (1 - y ^ 2) * C.cty t₁ y
    rw [intervalIntegral.integral_add
          (((hi_wtt.add (hi_wts.const_mul d1)).add (hi_wtyn.const_mul d2))) hi_ang,
        intervalIntegral.integral_add
          (hi_wtt.add (hi_wts.const_mul d1)) (hi_wtyn.const_mul d2),
        intervalIntegral.integral_add hi_wtt (hi_wts.const_mul d1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        h_wtt, h_wts, h_wty_norm, h_ang]
    ring
  rcases lt_or_eq_of_le ht with ht_lt | rfl
  · exact hlt_case ht_lt
  · have h_tend : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (nhds t) := by
      have h0 := tendsto_const_nhds (x := t).sub tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at h0
    have h_ev : (fun n : ℕ =>
        circleAvg (fun ψ =>
          physicalVarSpherePhaseWaveOp4D W (t - 1 / ((n : ℝ) + 1)) y φ ψ)) =
        fun _ => (0 : ℝ) := by
      ext n
      refine hlt_case ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have h1 := (hcont_op.continuousAt.tendsto).comp h_tend
    rw [Function.comp_def, h_ev] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

private def rotZGenMat4 : Matrix (Fin 4) (Fin 4) ℝ := fun a b =>
  if a = 0 ∧ b = 1 then -1
  else if a = 1 ∧ b = 0 then 1
  else 0

private lemma abs_rotZGenMat4_le_one (a b : Fin 4) : |rotZGenMat4 a b| ≤ 1 := by
  fin_cases a <;> fin_cases b <;> dsimp [rotZGenMat4] <;> norm_num

private lemma hasDerivAt_rotZMat4_entry (φ : ℝ) (a b : Fin 4) :
    HasDerivAt (fun z => rotZMat4 z a b) ((rotZGenMat4 * rotZMat4 φ) a b) φ ∧
    HasDerivAt (fun z => rotZMat4 (-z) a b) (-((rotZMat4 (-φ) * rotZGenMat4) a b)) φ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        rotZMat4, rotZGenMat4, ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, neg_one_mul]
    · simpa using Real.hasDerivAt_cos φ
    · simpa using (Real.hasDerivAt_sin φ).fun_neg
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ 0
    · exact Real.hasDerivAt_sin φ
    · simpa using Real.hasDerivAt_cos φ
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ 1
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ 0
    · exact hasDerivAt_const φ 1
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        rotZMat4, rotZGenMat4, ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and,
        mul_zero, add_zero, zero_add, mul_one, mul_neg_one, Real.cos_neg, Real.sin_neg]
    · convert Real.hasDerivAt_cos φ using 1; ring
    · convert Real.hasDerivAt_sin φ using 1 <;> [ext z; skip] <;> ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert (Real.hasDerivAt_sin φ).fun_neg using 1
    · convert Real.hasDerivAt_cos φ using 1; ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (1 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (0 : ℝ) using 1; ring
    · convert hasDerivAt_const φ (1 : ℝ) using 1; ring

/-- Exact `SO(2)` spin-commutator bound for `collarWaveProfile4`:
on `t ≤ b`, `y ∈ Ioo (-1, 1)`, `(∂_φ - ∂_ψ) (W_i.wt)(t, y, φ, ψ)` cancels all second derivatives
and equals the infinitesimal `rotZGenMat4` action on the 4 frame indices of `W_l.wt(t, y, φ, ψ)`,
yielding `|(W i).wtp t y φ ψ - (W i).wts t y φ ψ| ≤ 4 * ∑ l : Fin 256, |(W l).wt t y φ ψ|`
(`0 sorry`). -/
lemma wtp_sub_wts_collarWaveProfile_le
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    {σ_side Ω_rot r₀ r_reg b b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1) (hr_lt : r_reg ≤ r₀)
    (hb_ext : b + 1 / 2 < b_ext) (hb_reg : Real.exp b_ext ≤ r_reg)
    (C : VarCoeffSphereWaveCoeffs b) {q_diff : ℝ → ℝ → ℝ}
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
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
    (W : Fin 256 → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (hW_def : ∀ i : Fin 256,
      W i = mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C
        (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i)
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
        hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
    (i : Fin 256) {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    |(W i).wtp t y φ ψ - (W i).wts t y φ ψ| ≤ 4 * ∑ l : Fin 256, |(W l).wt t y φ ψ| := by
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  let q₀ : Vec3 := sphereChart2 y 0
  have hq₀_S2 : q₀ ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_c 0
  have hchart_rot : ∀ α : ℝ, sphereChart2 y α = rotZ3 α q₀ := fun α => by
    ext k; fin_cases k <;> simp [sphereChart2, rotZ3, q₀, mkVec3] <;> ring
  rcases (collarWaveTransportProfiles_smooth_and_zero_mean hOpenU hO_sub hS2_O hσ hr_lt hb_reg
    hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm) with ⟨hWraw_sm, _, _, _⟩
  -- Pointwise SO(2) transformation of collarWeylRaw4
  have hraw_rot : ∀ (r α θ : ℝ) (idx' : WaveIdx4),
      collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r (rotZ3 α q₀) θ =
        tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
          (fun A B C' D' =>
            collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C', D') r q₀ (α + θ))
          idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2 := by
    intro r α θ idx'
    have hr3 : rotZ3 θ (rotZ3 α q₀) = rotZ3 (α + θ) q₀ := by
      rw [← rotZ3_add, add_comm]
    have hE_rot : collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q₀) θ =
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ (α + θ) * rotZMat4 (-α) := by
      unfold collarPhaseFrameMat4
      rw [hr3, Matrix.mul_assoc, ← rotZMat4_add]
      congr 2; ring
    have hEi_rot : collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q₀) θ =
        rotZMat4 α * collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q₀ (α + θ) := by
      unfold collarPhaseFrameInvMat4
      rw [hr3, ← Matrix.mul_assoc, ← rotZMat4_add]
      congr 2; ring
    unfold collarWeylRaw4
    rw [hE_rot, hEi_rot, hr3]
    exact tensorFrame13_mul_eq _ _ _ _ _ idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2
  -- S¹ average of shifted periodic collarWeylRaw4 at (r, q₀)
  have havg_shift : ∀ {t' : ℝ}, t' ≤ b → ∀ (α : ℝ) (idx' : WaveIdx4),
      circleAvg (fun θ =>
        collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' (σ_side * Real.exp t') q₀ (α + θ)) =
      circleAvg (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' (σ_side * Real.exp t') q₀) := by
    intro t' ht' α idx'
    let r' := σ_side * Real.exp t'
    let f_θ : ℝ → ℝ := collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r' q₀
    have hf_cont : Continuous f_θ := by
      have hm : Continuous (fun θ : ℝ => (t', q₀, θ)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      refine ((hWraw_sm idx').continuousOn.comp_continuous hm fun _ =>
        ⟨lt_of_le_of_lt ht' (by linarith), unitSphere2_subset_openSphereShell3 hq₀_S2,
          trivial⟩).congr fun θ => ?_
      dsimp only [Function.comp_apply, f_θ, r']; rw [unitSphereProj3_eq_self hq₀_S2]
    have hf_per : ∀ θ : ℝ, f_θ (θ + 2 * Real.pi) = f_θ θ := by
      intro θ
      dsimp [f_θ]
      unfold collarWeylRaw4 collarPhaseFrameMat4 collarPhaseFrameInvMat4
      have hr3 : rotZ3 (θ + 2 * Real.pi) q₀ = rotZ3 θ q₀ := by
        rw [rotZ3_add, rotZ3_two_pi]
      have hm1 : rotZMat4 (θ + 2 * Real.pi) = rotZMat4 θ := by
        rw [rotZMat4_add, rotZMat4_two_pi, Matrix.mul_one]
      have hm2 : rotZMat4 (-(θ + 2 * Real.pi)) = rotZMat4 (-θ) := by
        rw [show -(θ + 2 * Real.pi) = -θ + -(2 * Real.pi) by ring, rotZMat4_add]
        have hn : rotZMat4 (-(2 * Real.pi)) = 1 := by
          rw [← rotZMat4_transpose, rotZMat4_two_pi, Matrix.transpose_one]
        rw [hn, Matrix.mul_one]
      rw [hr3, hm1, hm2]
    unfold circleAvg
    congr 1
    have hcomm : (fun θ : ℝ => f_θ (α + θ)) = fun θ => f_θ (θ + α) := by
      ext θ; rw [add_comm]
    change (∫ θ in (0 : ℝ)..(2 * Real.pi), f_θ (α + θ)) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f_θ θ
    rw [hcomm, intervalIntegral.integral_comp_add_right f_θ α, zero_add]
    have hi : ∀ a₁ a₂ : ℝ, IntervalIntegrable f_θ volume a₁ a₂ :=
      fun a₁ a₂ => hf_cont.intervalIntegrable a₁ a₂
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 α) (hi α (2 * Real.pi + α))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * Real.pi))
      (hi (2 * Real.pi) (2 * Real.pi + α))
    have h3 : (∫ x in (2 * Real.pi)..(2 * Real.pi + α), f_θ x) = ∫ x in (0 : ℝ)..α, f_θ x := by
      have hsh := intervalIntegral.integral_comp_add_right f_θ (2 * Real.pi) (a := 0) (b := α)
      simp only [zero_add, add_comm α (2 * Real.pi)] at hsh
      rw [← hsh]
      exact intervalIntegral.integral_congr fun x _ => hf_per x
    linarith
  -- SO(2) relation for (W (waveIdxEquiv idx')).w t' y α β on t' ≤ b
  have hw_rot : ∀ {t' : ℝ}, t' ≤ b → ∀ (α β : ℝ) (idx' : WaveIdx4),
      (W (waveIdxEquiv idx')).w t' y α β =
        tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
          (fun A B C' D' =>
            (W (waveIdxEquiv (A, B, C', D'))).w t' y 0 (α + β))
          idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2 := by
    intro t' ht' α β idx'
    have hval : ∀ (γ δ : ℝ) (id0 : WaveIdx4),
        (W (waveIdxEquiv id0)).w t' y γ δ =
          circleFluct
            (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ id0 (σ_side * Real.exp t')
              (sphereChart2 y γ)) δ := by
      intro γ δ id0
      have h1 := ((mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C
        (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv id0))
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
        hwp_decomp hqdiff_cont (hFW_C2 (waveIdxEquiv id0))
        (hFW_per (waveIdxEquiv id0)) (hFW_mean (waveIdxEquiv id0)) ht').1 hy_c γ δ).1
      rw [hW_def (waveIdxEquiv id0), h1]
      dsimp only [collarWaveProfile4]
      rw [Equiv.symm_apply_apply,
        unitSphereProj3_eq_self (sphereChart2_mem_unitSphere2 hy_c γ)]
    rw [hval α β idx']
    simp_rw [hval 0 (α + β)]
    change circleFluct (fun θ =>
        collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' (σ_side * Real.exp t')
          (sphereChart2 y α) θ) β = _
    simp_rw [hchart_rot α, hraw_rot (σ_side * Real.exp t') α]
    unfold circleFluct circleAvg tensorFrame13
    -- Pull integral inside finite 4-fold sum of continuous functions
    let r' := σ_side * Real.exp t'
    have hc0 : ∀ id0 : WaveIdx4,
        Continuous (fun θ : ℝ =>
          collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ id0 r' q₀ (α + θ)) := by
      intro id0
      have hm : Continuous (fun θ : ℝ => (t', q₀, α + θ)) :=
        continuous_const.prodMk (continuous_const.prodMk (continuous_const.add continuous_id))
      refine ((hWraw_sm id0).continuousOn.comp_continuous hm fun _ =>
        ⟨lt_of_le_of_lt ht' (by linarith), unitSphere2_subset_openSphereShell3 hq₀_S2,
          trivial⟩).congr fun θ => ?_
      dsimp only [Function.comp_apply, r']; rw [unitSphereProj3_eq_self hq₀_S2]
    have hint4 :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
            rotZMat4 α idx'.1 A *
              collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C', D') r' q₀ (α + θ) *
              rotZMat4 (-α) B idx'.2.1 * rotZMat4 (-α) C' idx'.2.2.1 *
              rotZMat4 (-α) D' idx'.2.2.2) =
        ∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
          (rotZMat4 α idx'.1 A * rotZMat4 (-α) B idx'.2.1 *
            rotZMat4 (-α) C' idx'.2.2.1 * rotZMat4 (-α) D' idx'.2.2.2) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C', D') r' q₀ (α + θ)) := by
      let e4 : WaveIdx4 ≃ WaveIdx4 := Equiv.refl _
      have hsum_eq : ∀ θ : ℝ,
          (∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
            rotZMat4 α idx'.1 A *
              collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C', D') r' q₀ (α + θ) *
              rotZMat4 (-α) B idx'.2.1 * rotZMat4 (-α) C' idx'.2.2.1 *
              rotZMat4 (-α) D' idx'.2.2.2) =
          ∑ id0 : WaveIdx4,
            (rotZMat4 α idx'.1 id0.1 * rotZMat4 (-α) id0.2.1 idx'.2.1 *
              rotZMat4 (-α) id0.2.2.1 idx'.2.2.1 * rotZMat4 (-α) id0.2.2.2 idx'.2.2.2) *
              collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ id0 r' q₀ (α + θ) := by
        intro θ
        simp only [WaveIdx4, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
          Finset.sum_congr rfl fun C' _ => Finset.sum_congr rfl fun D' _ => by ring
      simp_rw [hsum_eq]
      rw [intervalIntegral.integral_finsetSum
        (f := fun (id0 : WaveIdx4) θ =>
          (rotZMat4 α idx'.1 id0.1 * rotZMat4 (-α) id0.2.1 idx'.2.1 *
            rotZMat4 (-α) id0.2.2.1 idx'.2.2.1 * rotZMat4 (-α) id0.2.2.2 idx'.2.2.2) *
            collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ id0 r' q₀ (α + θ))
        fun id0 _ => (continuous_const.mul (hc0 id0)).intervalIntegrable 0 (2 * Real.pi)]
      simp_rw [intervalIntegral.integral_const_mul]
      simp only [WaveIdx4, Fintype.sum_prod_type]
    dsimp only [r'] at hint4
    rw [hint4]
    have hsh_int : ∀ id0 : WaveIdx4,
        (1 / (2 * Real.pi)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ id0 (σ_side * Real.exp t') q₀ (α + θ)) =
        (1 / (2 * Real.pi)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ id0 (σ_side * Real.exp t') q₀ θ) :=
      fun id0 => havg_shift ht' α id0
    change _ - (1 / (2 * Real.pi)) * _ = _
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C' _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D' _ => ?_
    have hs := hsh_int (A, B, C', D')
    dsimp only [q₀] at hs ⊢
    linear_combination
      -(rotZMat4 α idx'.1 A * rotZMat4 (-α) B idx'.2.1 *
        rotZMat4 (-α) C' idx'.2.2.1 * rotZMat4 (-α) D' idx'.2.2.2) * hs
  -- Differentiate hw_rot in t' (first on t' < b, then extend to t' ≤ b by continuity)
  have hwt_rot : ∀ {t' : ℝ}, t' ≤ b → ∀ (α β : ℝ) (idx' : WaveIdx4),
      (W (waveIdxEquiv idx')).wt t' y α β =
        tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
          (fun A B C' D' =>
            (W (waveIdxEquiv (A, B, C', D'))).wt t' y 0 (α + β))
          idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2 := by
    have hlt : ∀ {t₁ : ℝ}, t₁ < b → ∀ (α β : ℝ) (idx' : WaveIdx4),
        (W (waveIdxEquiv idx')).wt t₁ y α β =
          tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
            (fun A B C' D' =>
              (W (waveIdxEquiv (A, B, C', D'))).wt t₁ y 0 (α + β))
            idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2 := by
      intro t₁ ht₁ α β idx'
      have hdL := (W (waveIdxEquiv idx')).deriv_w_t t₁ y α β
      have hdR : HasDerivAt
          (fun z => tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
            (fun A B C' D' =>
              (W (waveIdxEquiv (A, B, C', D'))).w z y 0 (α + β))
            idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2)
          (tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
            (fun A B C' D' =>
              (W (waveIdxEquiv (A, B, C', D'))).wt t₁ y 0 (α + β))
            idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2) t₁ := by
        unfold tensorFrame13
        simpa [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun A _ => by
          simpa [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun B _ => by
            simpa [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun C' _ => by
              simpa [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun D' _ =>
                (((((W (waveIdxEquiv (A, B, C', D'))).deriv_w_t t₁ y 0 (α + β)).const_mul
                  (rotZMat4 α idx'.1 A)).mul_const (rotZMat4 (-α) B idx'.2.1)).mul_const
                  (rotZMat4 (-α) C' idx'.2.2.1)).mul_const (rotZMat4 (-α) D' idx'.2.2.2)
      have hev : (fun z => (W (waveIdxEquiv idx')).w z y α β) =ᶠ[nhds t₁]
          fun z => tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
            (fun A B C' D' =>
              (W (waveIdxEquiv (A, B, C', D'))).w z y 0 (α + β))
            idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2 := by
        filter_upwards [Iio_mem_nhds ht₁] with z hz
        exact hw_rot (le_of_lt hz) α β idx'
      exact hdL.unique (hdR.congr_of_eventuallyEq hev)
    intro t' ht' α β idx'
    rcases lt_or_eq_of_le ht' with h_lt | rfl
    · exact hlt h_lt α β idx'
    · have h_tend : Tendsto (fun n : ℕ => t' - 1 / ((n : ℝ) + 1)) atTop (nhds t') := by
        have h0 := tendsto_const_nhds (x := t').sub tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [sub_zero] at h0
      have hcL : Continuous (fun z : ℝ => (W (waveIdxEquiv idx')).wt z y α β) :=
        (W (waveIdxEquiv idx')).cont_wt.comp
          (continuous_id.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const)))
      have hcR : Continuous (fun z : ℝ =>
          tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
            (fun A B C' D' =>
              (W (waveIdxEquiv (A, B, C', D'))).wt z y 0 (α + β))
            idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2) := by
        unfold tensorFrame13
        exact continuous_finsetSum Finset.univ fun A _ =>
          continuous_finsetSum Finset.univ fun B _ =>
            continuous_finsetSum Finset.univ fun C' _ =>
              continuous_finsetSum Finset.univ fun D' _ =>
                ((((continuous_const.mul ((W (waveIdxEquiv (A, B, C', D'))).cont_wt.comp
                  (continuous_id.prodMk (continuous_const.prodMk
                    (continuous_const.prodMk continuous_const))))).mul
                  continuous_const).mul continuous_const).mul continuous_const)
      have h_eq_seq : (fun n : ℕ => (W (waveIdxEquiv idx')).wt (t' - 1 / ((n : ℝ) + 1)) y α β) =
          fun n : ℕ => tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
            (fun A B C' D' =>
              (W (waveIdxEquiv (A, B, C', D'))).wt (t' - 1 / ((n : ℝ) + 1)) y 0 (α + β))
            idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2 := by
        ext n
        refine hlt ?_ α β idx'
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have h1 := (hcL.continuousAt.tendsto).comp h_tend
      have h2 := (hcR.continuousAt.tendsto).comp h_tend
      rw [Function.comp_def, h_eq_seq] at h1
      exact tendsto_nhds_unique h1 h2
  -- Now differentiate hwt_rot in φ and in ψ at (φ, ψ) and subtract!
  let idx := waveIdxEquiv.symm i
  have hi_eq : waveIdxEquiv idx = i := Equiv.apply_symm_apply _ i
  let wt0 : WaveIdx4 → ℝ → ℝ := fun id0 θ => (W (waveIdxEquiv id0)).wt t y 0 θ
  let wts0 : WaveIdx4 → ℝ → ℝ := fun id0 θ => (W (waveIdxEquiv id0)).wts t y 0 θ
  have hwt0_d_p : ∀ id0 : WaveIdx4, HasDerivAt (fun α : ℝ => wt0 id0 (α + ψ)) (wts0 id0 (φ + ψ)) φ := by
    intro id0
    have hl : HasDerivAt (fun α : ℝ => α + ψ) 1 φ := by
      simpa using (hasDerivAt_id φ).add_const ψ
    have hc := ((W (waveIdxEquiv id0)).deriv_wt_s t y 0 (φ + ψ)).comp φ hl
    rwa [mul_one] at hc
  have hwt0_d_s : ∀ id0 : WaveIdx4, HasDerivAt (fun β : ℝ => wt0 id0 (φ + β)) (wts0 id0 (φ + ψ)) ψ := by
    intro id0
    have hl : HasDerivAt (fun β : ℝ => φ + β) 1 ψ := by
      simpa using (hasDerivAt_id ψ).const_add φ
    have hc := ((W (waveIdxEquiv id0)).deriv_wt_s t y 0 (φ + ψ)).comp ψ hl
    rwa [mul_one] at hc
  have hwtp_eq : (W i).wtp t y φ ψ =
      tensorFrame13 (rotZMat4 (-φ)) (rotZGenMat4 * rotZMat4 φ)
        (fun A B C' D' => wt0 (A, B, C', D') (φ + ψ)) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 -
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          (rotZMat4 (-φ) * rotZGenMat4) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
          rotZMat4 (-φ) D' idx.2.2.2) -
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          rotZMat4 (-φ) B idx.2.1 * (rotZMat4 (-φ) * rotZGenMat4) C' idx.2.2.1 *
          rotZMat4 (-φ) D' idx.2.2.2) -
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
          (rotZMat4 (-φ) * rotZGenMat4) D' idx.2.2.2) +
      tensorFrame13 (rotZMat4 (-φ)) (rotZMat4 φ)
        (fun A B C' D' => wts0 (A, B, C', D') (φ + ψ)) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
    have hdL := (W i).deriv_wt_p t y hy φ ψ
    have hfn : (fun α : ℝ => (W i).wt t y α ψ) =
        fun α => tensorFrame13 (rotZMat4 (-α)) (rotZMat4 α)
          (fun A B C' D' => wt0 (A, B, C', D') (α + ψ)) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
      ext α; rw [← hi_eq]; exact hwt_rot ht α ψ idx
    rw [hfn] at hdL
    have hterm_d : ∀ A B C' D' : Fin 4,
        HasDerivAt
          (fun α : ℝ =>
            rotZMat4 α idx.1 A * wt0 (A, B, C', D') (α + ψ) *
              rotZMat4 (-α) B idx.2.1 * rotZMat4 (-α) C' idx.2.2.1 *
              rotZMat4 (-α) D' idx.2.2.2)
          ((rotZGenMat4 * rotZMat4 φ) idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
              rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
              rotZMat4 (-φ) D' idx.2.2.2 +
            rotZMat4 φ idx.1 A * wts0 (A, B, C', D') (φ + ψ) *
              rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
              rotZMat4 (-φ) D' idx.2.2.2 -
            rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
              (rotZMat4 (-φ) * rotZGenMat4) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
              rotZMat4 (-φ) D' idx.2.2.2 -
            rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
              rotZMat4 (-φ) B idx.2.1 * (rotZMat4 (-φ) * rotZGenMat4) C' idx.2.2.1 *
              rotZMat4 (-φ) D' idx.2.2.2 -
            rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
              rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
              (rotZMat4 (-φ) * rotZGenMat4) D' idx.2.2.2) φ := by
      intro A B C' D'
      have d1 := (hasDerivAt_rotZMat4_entry φ idx.1 A).1
      have d2 := hwt0_d_p (A, B, C', D')
      have d3 := (hasDerivAt_rotZMat4_entry φ B idx.2.1).2
      have d4 := (hasDerivAt_rotZMat4_entry φ C' idx.2.2.1).2
      have d5 := (hasDerivAt_rotZMat4_entry φ D' idx.2.2.2).2
      convert ((((d1.fun_mul d2).fun_mul d3).fun_mul d4).fun_mul d5) using 1
      ring
    have hdR := HasDerivAt.sum (u := Finset.univ) fun A (_ : A ∈ Finset.univ) =>
      HasDerivAt.sum (u := Finset.univ) fun B (_ : B ∈ Finset.univ) =>
        HasDerivAt.sum (u := Finset.univ) fun C' (_ : C' ∈ Finset.univ) =>
          HasDerivAt.sum (u := Finset.univ) fun D' (_ : D' ∈ Finset.univ) =>
            hterm_d A B C' D'
    simp only [Finset.sum_fn] at hdR
    unfold tensorFrame13 at hdL
    rw [hdL.unique hdR]
    unfold tensorFrame13
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hwts_eq : (W i).wts t y φ ψ =
      tensorFrame13 (rotZMat4 (-φ)) (rotZMat4 φ)
        (fun A B C' D' => wts0 (A, B, C', D') (φ + ψ)) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
    have hdL := (W i).deriv_wt_s t y φ ψ
    have hfn : (fun β : ℝ => (W i).wt t y φ β) =
        fun β => tensorFrame13 (rotZMat4 (-φ)) (rotZMat4 φ)
          (fun A B C' D' => wt0 (A, B, C', D') (φ + β)) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
      ext β; rw [← hi_eq]; exact hwt_rot ht φ β idx
    rw [hfn] at hdL
    have hdR : HasDerivAt
        (fun β : ℝ => tensorFrame13 (rotZMat4 (-φ)) (rotZMat4 φ)
          (fun A B C' D' => wt0 (A, B, C', D') (φ + β)) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
        (tensorFrame13 (rotZMat4 (-φ)) (rotZMat4 φ)
          (fun A B C' D' => wts0 (A, B, C', D') (φ + ψ)) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) ψ := by
      unfold tensorFrame13
      simpa [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun A _ => by
        simpa [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun B _ => by
          simpa [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun C' _ => by
            simpa [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun D' _ =>
              (((((hwt0_d_s (A, B, C', D')).const_mul
                (rotZMat4 φ idx.1 A)).mul_const (rotZMat4 (-φ) B idx.2.1)).mul_const
                (rotZMat4 (-φ) C' idx.2.2.1)).mul_const (rotZMat4 (-φ) D' idx.2.2.2))
    exact hdL.unique hdR
  -- Re-contract each of the 4 infinitesimal rotation terms back to `(W l).wt t y φ ψ`
  have ht_rhs : ∀ id0 : WaveIdx4,
      (W (waveIdxEquiv id0)).wt t y φ ψ =
        tensorFrame13 (rotZMat4 (-φ)) (rotZMat4 φ)
          (fun A B C' D' => wt0 (A, B, C', D') (φ + ψ)) id0.1 id0.2.1 id0.2.2.1 id0.2.2.2 :=
    fun id0 => hwt_rot ht φ ψ id0
  have ht1 : tensorFrame13 (rotZMat4 (-φ)) (rotZGenMat4 * rotZMat4 φ)
        (fun A B C' D' => wt0 (A, B, C', D') (φ + ψ)) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 =
      ∑ A' : Fin 4, rotZGenMat4 idx.1 A' *
        (W (waveIdxEquiv (A', idx.2.1, idx.2.2.1, idx.2.2.2))).wt t y φ ψ := by
    simp_rw [ht_rhs]
    unfold tensorFrame13
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    trans (∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ A' : Fin 4, ∑ D' : Fin 4,
      rotZGenMat4 idx.1 A' * rotZMat4 φ A' A * wt0 (A, B, C', D') (φ + ψ) *
        rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 * rotZMat4 (-φ) D' idx.2.2.2)
    · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun C' _ => ?_
      rw [Finset.sum_comm]
    · trans (∑ A : Fin 4, ∑ B : Fin 4, ∑ A' : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZGenMat4 idx.1 A' * rotZMat4 φ A' A * wt0 (A, B, C', D') (φ + ψ) *
          rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 * rotZMat4 (-φ) D' idx.2.2.2)
      · exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => Finset.sum_comm
      · trans (∑ A : Fin 4, ∑ A' : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
          rotZGenMat4 idx.1 A' * rotZMat4 φ A' A * wt0 (A, B, C', D') (φ + ψ) *
            rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 * rotZMat4 (-φ) D' idx.2.2.2)
        · exact Finset.sum_congr rfl fun A _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun A _ =>
            Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C' _ =>
              Finset.sum_congr rfl fun D' _ => by ring
  have ht2 : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          (rotZMat4 (-φ) * rotZGenMat4) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
          rotZMat4 (-φ) D' idx.2.2.2) =
      ∑ B' : Fin 4, (W (waveIdxEquiv (idx.1, B', idx.2.2.1, idx.2.2.2))).wt t y φ ψ *
        rotZGenMat4 B' idx.2.1 := by
    simp_rw [ht_rhs]
    unfold tensorFrame13
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    trans (∑ A : Fin 4, ∑ B' : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
      rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
        rotZMat4 (-φ) B B' * rotZMat4 (-φ) C' idx.2.2.1 *
        rotZMat4 (-φ) D' idx.2.2.2 * rotZGenMat4 B' idx.2.1)
    · refine Finset.sum_congr rfl fun A _ => ?_
      trans (∑ B : Fin 4, ∑ B' : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          rotZMat4 (-φ) B B' * rotZGenMat4 B' idx.2.1 *
          rotZMat4 (-φ) C' idx.2.2.1 * rotZMat4 (-φ) D' idx.2.2.2)
      · refine Finset.sum_congr rfl fun B _ => ?_
        trans (∑ C' : Fin 4, ∑ B' : Fin 4, ∑ D' : Fin 4,
          rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
            rotZMat4 (-φ) B B' * rotZGenMat4 B' idx.2.1 *
            rotZMat4 (-φ) C' idx.2.2.1 * rotZMat4 (-φ) D' idx.2.2.2)
        · refine Finset.sum_congr rfl fun C' _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun B' _ => Finset.sum_congr rfl fun D' _ => by ring
        · rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun B' _ => Finset.sum_congr rfl fun B _ =>
          Finset.sum_congr rfl fun C' _ => Finset.sum_congr rfl fun D' _ => by ring
    · rw [Finset.sum_comm]
  have ht3 : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          rotZMat4 (-φ) B idx.2.1 * (rotZMat4 (-φ) * rotZGenMat4) C' idx.2.2.1 *
          rotZMat4 (-φ) D' idx.2.2.2) =
      ∑ C'' : Fin 4, (W (waveIdxEquiv (idx.1, idx.2.1, C'', idx.2.2.2))).wt t y φ ψ *
        rotZGenMat4 C'' idx.2.2.1 := by
    simp_rw [ht_rhs]
    unfold tensorFrame13
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    trans (∑ A : Fin 4, ∑ B : Fin 4, ∑ C'' : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
      rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
        rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' C'' *
        rotZMat4 (-φ) D' idx.2.2.2 * rotZGenMat4 C'' idx.2.2.1)
    · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      trans (∑ C' : Fin 4, ∑ C'' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' C'' *
          rotZGenMat4 C'' idx.2.2.1 * rotZMat4 (-φ) D' idx.2.2.2)
      · refine Finset.sum_congr rfl fun C' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun C'' _ => Finset.sum_congr rfl fun D' _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun C'' _ => Finset.sum_congr rfl fun C' _ =>
          Finset.sum_congr rfl fun D' _ => by ring
    · trans (∑ A : Fin 4, ∑ C'' : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' C'' *
          rotZMat4 (-φ) D' idx.2.2.2 * rotZGenMat4 C'' idx.2.2.1)
      · exact Finset.sum_congr rfl fun A _ => Finset.sum_comm
      · rw [Finset.sum_comm]
  have ht4 : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
          (rotZMat4 (-φ) * rotZGenMat4) D' idx.2.2.2) =
      ∑ D'' : Fin 4, (W (waveIdxEquiv (idx.1, idx.2.1, idx.2.2.1, D''))).wt t y φ ψ *
        rotZGenMat4 D'' idx.2.2.2 := by
    simp_rw [ht_rhs]
    unfold tensorFrame13
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    trans (∑ A : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D'' : Fin 4, ∑ D' : Fin 4,
      rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
        rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
        rotZMat4 (-φ) D' D'' * rotZGenMat4 D'' idx.2.2.2)
    · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun C' _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun D'' _ => Finset.sum_congr rfl fun D' _ => by ring
    · trans (∑ A : Fin 4, ∑ B : Fin 4, ∑ D'' : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
        rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
          rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
          rotZMat4 (-φ) D' D'' * rotZGenMat4 D'' idx.2.2.2)
      · exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => Finset.sum_comm
      · trans (∑ A : Fin 4, ∑ D'' : Fin 4, ∑ B : Fin 4, ∑ C' : Fin 4, ∑ D' : Fin 4,
          rotZMat4 φ idx.1 A * wt0 (A, B, C', D') (φ + ψ) *
            rotZMat4 (-φ) B idx.2.1 * rotZMat4 (-φ) C' idx.2.2.1 *
            rotZMat4 (-φ) D' D'' * rotZGenMat4 D'' idx.2.2.2)
        · exact Finset.sum_congr rfl fun A _ => Finset.sum_comm
        · rw [Finset.sum_comm]
  have hslot_le : ∀ (f_idx : Fin 4 → Fin 256) (hf_inj : Function.Injective f_idx)
      (c_fn : Fin 4 → ℝ) (hc : ∀ k, |c_fn k| ≤ 1),
      |∑ k : Fin 4, c_fn k * (W (f_idx k)).wt t y φ ψ| ≤
        ∑ l : Fin 256, |(W l).wt t y φ ψ| := by
    intro f_idx hf_inj c_fn hc
    calc |∑ k : Fin 4, c_fn k * (W (f_idx k)).wt t y φ ψ|
        ≤ ∑ k : Fin 4, |c_fn k * (W (f_idx k)).wt t y φ ψ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 4, |(W (f_idx k)).wt t y φ ψ| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          simpa using mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _)
      _ = ∑ l ∈ Finset.univ.image f_idx, |(W l).wt t y φ ψ| :=
          (Finset.sum_image (f := fun l => |(W l).wt t y φ ψ|)
            (s := Finset.univ) (g := f_idx) fun _ _ _ _ h => hf_inj h).symm
      _ ≤ ∑ l : Fin 256, |(W l).wt t y φ ψ| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  have hdiff : (W i).wtp t y φ ψ - (W i).wts t y φ ψ =
      (∑ A' : Fin 4, rotZGenMat4 idx.1 A' *
        (W (waveIdxEquiv (A', idx.2.1, idx.2.2.1, idx.2.2.2))).wt t y φ ψ) -
      (∑ B' : Fin 4, rotZGenMat4 B' idx.2.1 *
        (W (waveIdxEquiv (idx.1, B', idx.2.2.1, idx.2.2.2))).wt t y φ ψ) -
      (∑ C'' : Fin 4, rotZGenMat4 C'' idx.2.2.1 *
        (W (waveIdxEquiv (idx.1, idx.2.1, C'', idx.2.2.2))).wt t y φ ψ) -
      (∑ D'' : Fin 4, rotZGenMat4 D'' idx.2.2.2 *
        (W (waveIdxEquiv (idx.1, idx.2.1, idx.2.2.1, D''))).wt t y φ ψ) := by
    rw [hwtp_eq, hwts_eq, ht1, ht2, ht3, ht4]
    simp only [mul_comm _ (rotZGenMat4 _ _)]
    ring
  rw [hdiff]
  have b1 := hslot_le (fun A' => waveIdxEquiv (A', idx.2.1, idx.2.2.1, idx.2.2.2))
    (fun a₁ a₂ h => (Prod.mk.inj (waveIdxEquiv.injective h)).1)
    (fun A' => rotZGenMat4 idx.1 A') (fun A' => abs_rotZGenMat4_le_one idx.1 A')
  have b2 := hslot_le (fun B' => waveIdxEquiv (idx.1, B', idx.2.2.1, idx.2.2.2))
    (fun b₁ b₂ h => (Prod.mk.inj (Prod.mk.inj (waveIdxEquiv.injective h)).2).1)
    (fun B' => rotZGenMat4 B' idx.2.1) (fun B' => abs_rotZGenMat4_le_one B' idx.2.1)
  have b3 := hslot_le (fun C'' => waveIdxEquiv (idx.1, idx.2.1, C'', idx.2.2.2))
    (fun c₁ c₂ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (waveIdxEquiv.injective h)).2).2).1)
    (fun C'' => rotZGenMat4 C'' idx.2.2.1) (fun C'' => abs_rotZGenMat4_le_one C'' idx.2.2.1)
  have b4 := hslot_le (fun D'' => waveIdxEquiv (idx.1, idx.2.1, idx.2.2.1, D''))
    (fun d₁ d₂ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (waveIdxEquiv.injective h)).2).2).2)
    (fun D'' => rotZGenMat4 D'' idx.2.2.2) (fun D'' => abs_rotZGenMat4_le_one D'' idx.2.2.2)
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_))
  have s1 := add_le_add (add_le_add (add_le_add b1 b2) b3) b4
  linarith only [s1]

/-- Orthonormal frame bound on `fderiv ℝ G (t, sphereChart2 y φ, ψ) (0, v, 0)` for any `C²`
profile `F` that is radially degree-`0` homogeneous (`F t' (unitSphereProj3 w) ψ' = F t' w ψ'`)
on `openSphereShell3`: the radial component `(0, sphereChart2 y φ, 0)` vanishes identically, and
every `v : Vec3` is controlled by `(|v 0| + |v 1| + |v 2|) * (|wy_norm| + |wp_norm|)` uniformly
across all `y ∈ [-1, 1]` including both poles (`0 sorry`). -/
private lemma fderiv_vec3_homog_le
    {b_ext : ℝ} {F : ℝ → Vec3 → ℝ → ℝ}
    (hC2 : ContDiffOn ℝ 2 (fun p : DomVec3Phase => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (h_homog : ∀ t' < b_ext, ∀ w ∈ openSphereShell3, ∀ ψ' : ℝ,
      F t' (unitSphereProj3 w) ψ' = F t' w ψ')
    {t y : ℝ} (ht : t < b_ext) (hy : y ∈ Icc (-1 : ℝ) 1) (φ ψ : ℝ) :
    let G : DomVec3Phase → ℝ := fun p => F p.1 p.2.1 p.2.2
    let q := sphereChart2 y φ
    fderiv ℝ G (t, q, ψ) (0, q, 0) = 0 ∧
    ∀ v : Vec3,
      |fderiv ℝ G (t, q, ψ) (0, v, 0)| ≤
        (|v 0| + |v 1| + |v 2|) *
          (|fderiv ℝ G (t, q, ψ) (0, sphereMeridianVec3 y φ, 0)| +
           |fderiv ℝ G (t, q, ψ) (0, sphereAzimuthVec3 φ, 0)|) := by
  intro G q
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hOpenDom : IsOpen Dom := isOpen_Iio.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have hq_S2 : q ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy φ
  have hp_dom : (t, q, ψ) ∈ Dom := ⟨ht, unitSphere2_subset_openSphereShell3 hq_S2, trivial⟩
  have hGd : DifferentiableAt ℝ G (t, q, ψ) :=
    (hC2.contDiffAt (hOpenDom.mem_nhds hp_dom)).differentiableAt (by norm_num)
  have hrad_zero : fderiv ℝ G (t, q, ψ) (0, q, 0) = 0 := by
    have hγ : HasDerivAt (fun τ : ℝ => (t, (1 + τ) • q, ψ)) ((0 : ℝ), q, (0 : ℝ)) 0 := by
      have hq_d : HasDerivAt (fun τ : ℝ => (1 + τ) • q) q 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const q)
      have hp := ((hasDerivAt_const (0 : ℝ) t).hasFDerivAt.prodMk
        (hq_d.hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) ψ).hasFDerivAt)).hasDerivAt
      have heq : (((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
          ((ContinuousLinearMap.toSpanSingleton ℝ q).prod
            (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)))) 1) = ((0 : ℝ), q, (0 : ℝ)) := by
        ext <;> simp
      rwa [heq] at hp
    have hz0 : (t, ((1 : ℝ) + 0) • q, ψ) = (t, q, ψ) := by simp
    have hf0 : HasFDerivAt G (fderiv ℝ G (t, q, ψ)) (t, ((1 : ℝ) + 0) • q, ψ) := by
      rw [hz0]; exact hGd.hasFDerivAt
    have hd1 : HasDerivAt (G ∘ fun τ : ℝ => (t, (1 + τ) • q, ψ))
        (fderiv ℝ G (t, q, ψ) (0, q, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 hγ
    have hev : (G ∘ fun τ : ℝ => (t, (1 + τ) • q, ψ)) =ᶠ[nhds (0 : ℝ)]
        fun _ => F t q ψ := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 4)] with τ hτ
      have h1 : 0 < 1 + τ := by linarith [hτ.1]
      have hsum : (((1 + τ) • q) 0) ^ 2 + (((1 + τ) • q) 1) ^ 2 + (((1 + τ) • q) 2) ^ 2 =
          (1 + τ) ^ 2 := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination (1 + τ) ^ 2 * unitSphere2_sq_sum hq_S2
      have hsh : (1 + τ) • q ∈ openSphereShell3 := by
        refine ⟨trivial, ?_⟩
        rw [hsum]; nlinarith [hτ.1]
      have hproj : unitSphereProj3 ((1 + τ) • q) = q := by
        unfold unitSphereProj3
        rw [hsum, Real.sqrt_sq h1.le, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
      dsimp only [Function.comp_apply, G]
      rw [← h_homog t ht _ hsh ψ, hproj]
    exact hd1.unique ((hasDerivAt_const (0 : ℝ) (F t q ψ)).congr_of_eventuallyEq hev)
  refine ⟨hrad_zero, fun v => ?_⟩
  have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy
  have hs_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hs_nn
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  set cq := @inner ℝ Vec3 _ q v
  set cm := @inner ℝ Vec3 _ (sphereMeridianVec3 y φ) v
  set ca := @inner ℝ Vec3 _ (sphereAzimuthVec3 φ) v
  have hv_dec : v = cq • q + cm • sphereMeridianVec3 y φ + ca • sphereAzimuthVec3 φ := by
    ext m
    fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, cq, cm, ca, q, vec3_inner_eq_sum, Fin.sum_univ_three,
        sphereChart2, sphereMeridianVec3, sphereAzimuthVec3, hcl,
        mkVec3_zero, mkVec3_one, mkVec3_two]
    · linear_combination
        -(v 0 * Real.cos φ ^ 2 + v 1 * Real.sin φ * Real.cos φ) * hs_sq -
        (v 0) * htrig
    · linear_combination
        -(v 0 * Real.sin φ * Real.cos φ + v 1 * Real.sin φ ^ 2) * hs_sq -
        (v 1) * htrig
    · linear_combination -(v 2) * hs_sq
  have hdom_dec : ((0 : ℝ), v, (0 : ℝ)) =
      cq • ((0 : ℝ), q, (0 : ℝ)) +
      cm • ((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ)) +
      ca • ((0 : ℝ), sphereAzimuthVec3 φ, (0 : ℝ)) := by
    conv_lhs => rw [hv_dec]
    ext <;> simp
  rw [hdom_dec, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hrad_zero, mul_zero, zero_add]
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hs_le1 : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg y])
  have hem_le : ∀ m : Fin 3, |sphereMeridianVec3 y φ m| ≤ 1 := by
    intro m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphereMeridianVec3, hcl,
        mkVec3_zero, mkVec3_one, mkVec3_two]
    · rw [abs_mul, abs_neg]
      simpa using mul_le_mul hy_abs (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
    · rw [abs_mul, abs_neg]
      simpa using mul_le_mul hy_abs (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
    · exact (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le hs_le1
  have hea_le : ∀ m : Fin 3, |sphereAzimuthVec3 φ m| ≤ 1 := by
    intro m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphereAzimuthVec3,
        mkVec3_zero, mkVec3_one, mkVec3_two]
    · rw [abs_neg]; exact Real.abs_sin_le_one φ
    · exact Real.abs_cos_le_one φ
    · norm_num
  have hdot_v : ∀ {e : Vec3}, (∀ m : Fin 3, |e m| ≤ 1) →
      |@inner ℝ Vec3 _ e v| ≤ |v 0| + |v 1| + |v 2| := by
    intro e he
    rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    have t0 : |e 0 * v 0| ≤ |v 0| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (he 0) (abs_nonneg _)
    have t1 : |e 1 * v 1| ≤ |v 1| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (he 1) (abs_nonneg _)
    have t2 : |e 2 * v 2| ≤ |v 2| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (he 2) (abs_nonneg _)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  have hcm_le : |cm| ≤ |v 0| + |v 1| + |v 2| := hdot_v hem_le
  have hca_le : |ca| ≤ |v 0| + |v 1| + |v 2| := hdot_v hea_le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have m1 := mul_le_mul_of_nonneg_right hcm_le
    (abs_nonneg (fderiv ℝ G (t, q, ψ) (0, sphereMeridianVec3 y φ, 0)))
  have m2 := mul_le_mul_of_nonneg_right hca_le
    (abs_nonneg (fderiv ℝ G (t, q, ψ) (0, sphereAzimuthVec3 φ, 0)))
  linarith

private def dilationWaveTanVec4
    (Ω_rot r_star : ℝ) (k : Fin 3) (σ_s : Bool) (ξ₁ ξ₂ : ℝ) : Fin 4 → DomVec3Phase
  | ⟨0, _⟩ => ((0 : ℝ), (0 : Vec3), -Ω_rot * r_star⁻¹)
  | ⟨1, _⟩ => ((1 : ℝ), (0 : Vec3), (0 : ℝ))
  | ⟨2, _⟩ => ((0 : ℝ), sphereGraphDu1 k σ_s ξ₁ ξ₂, (0 : ℝ))
  | ⟨3, _⟩ => ((0 : ℝ), sphereGraphDu2 k σ_s ξ₁ ξ₂, (0 : ℝ))

private def dilationWaveHessVec4
    (k : Fin 3) (σ_s : Bool) (ξ₁ ξ₂ : ℝ) (f c : Fin 4) : DomVec3Phase :=
  let h := Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2)
  let σ := sphereGraphSign σ_s
  if f = 1 ∧ c = 1 then ((-1 : ℝ), (0 : Vec3), (0 : ℝ))
  else if f = 2 ∧ c = 2 then
    ((0 : ℝ), (-(σ * (1 - ξ₂ ^ 2) / h ^ 3)) • basisVec3 k, (0 : ℝ))
  else if (f = 2 ∧ c = 3) ∨ (f = 3 ∧ c = 2) then
    ((0 : ℝ), (-(σ * (ξ₁ * ξ₂) / h ^ 3)) • basisVec3 k, (0 : ℝ))
  else if f = 3 ∧ c = 3 then
    ((0 : ℝ), (-(σ * (1 - ξ₁ ^ 2) / h ^ 3)) • basisVec3 k, (0 : ℝ))
  else 0

/-- Exact first- and second-order chain-rule decomposition of `G ∘ dilationWaveCurve4` on
`dilationBaseSlice4`, with `ψ`-independent tangent/Hessian vectors and uniform `O(1)` control of
the lower-order term `fderiv ℝ G (t, q, ψ) (dilationWaveHessVec4 k σ_s ξ₁ ξ₂ f c)` (`0 sorry`). -/
private lemma pderiv2_comp_dilationWaveCurve4_decomp
    {b b_ext : ℝ} (hb_ext : b + 1 / 2 < b_ext)
    {F : ℝ → Vec3 → ℝ → ℝ}
    (hC2 : ContDiffOn ℝ 2 (fun p : DomVec3Phase => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (h_homog : ∀ t' < b_ext, ∀ w ∈ openSphereShell3, ∀ ψ' : ℝ,
      F t' (unitSphereProj3 w) ψ' = F t' w ψ')
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Icc (-1 : ℝ) 1) (φ ψ Ω_rot r_star : ℝ)
    (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 / 4)
    (hq_eq : sphereGraphChart k σ_s ξ₁ ξ₂ = sphereChart2 y φ) :
    let z_base := mkVec4 0 1 ξ₁ ξ₂
    let γ := dilationWaveCurve4 t ψ Ω_rot r_star k σ_s
    let G : DomVec3Phase → ℝ := fun p => F p.1 p.2.1 p.2.2
    let p₀ : DomVec3Phase := (t, sphereChart2 y φ, ψ)
    let V := dilationWaveTanVec4 Ω_rot r_star k σ_s ξ₁ ξ₂
    let V₂ := dilationWaveHessVec4 k σ_s ξ₁ ξ₂
    (∀ c : Fin 4, pderiv4 c (G ∘ γ) z_base = fderiv ℝ G p₀ (V c)) ∧
    (∀ f c : Fin 4,
      pderiv4 f (pderiv4 c (G ∘ γ)) z_base =
        fderiv ℝ (fderiv ℝ G) p₀ (V f) (V c) + fderiv ℝ G p₀ (V₂ f c)) ∧
    (∀ f c : Fin 4,
      |fderiv ℝ G p₀ (V₂ f c)| ≤
        |fderiv ℝ G p₀ (1, 0, 0)| +
          8 * (|fderiv ℝ G p₀ (0, sphereMeridianVec3 y φ, 0)| +
               |fderiv ℝ G p₀ (0, sphereAzimuthVec3 φ, 0)|)) := by
  intro z_base γ G p₀ V V₂
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hOpenDom : IsOpen Dom := isOpen_Iio.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have hzb_slice : z_base ∈ dilationBaseSlice4 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [z_base, mkVec4, hξ]
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb_slice
  rcases contDiffOn_dilationWaveCurve4_and_maps ht hb_ext ψ Ω_rot r_star k σ_s with
    ⟨hγ_sm, hγ_maps⟩
  have hγ_zb : γ z_base = p₀ := by
    dsimp [γ, dilationWaveCurve4, z_base, p₀]
    simp [hq_eq]
  have hp₀_dom : p₀ ∈ Dom := hγ_zb ▸ hγ_maps hzb_box
  have hcomp_C2 : ContDiffOn ℝ 2 (G ∘ γ) dilationBox4 :=
    hC2.comp (hγ_sm.of_le (by simp)) hγ_maps
  have hpair3 : ∀ {f1 : ℝ → ℝ} {f2 : ℝ → Vec3} {f3 : ℝ → ℝ} {d1 : ℝ} {d2 : Vec3} {d3 : ℝ} {x : ℝ},
      HasDerivAt f1 d1 x → HasDerivAt f2 d2 x → HasDerivAt f3 d3 x →
      HasDerivAt (fun s => (f1 s, f2 s, f3 s)) (d1, d2, d3) x := by
    intro f1 f2 f3 d1 d2 d3 x h1 h2 h3
    have hp := (h1.hasFDerivAt.prodMk (h2.hasFDerivAt.prodMk h3.hasFDerivAt)).hasDerivAt
    have heq : (((ContinuousLinearMap.toSpanSingleton ℝ d1).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ d2).prod
          (ContinuousLinearMap.toSpanSingleton ℝ d3))) 1) = (d1, d2, d3) := by
      ext <;> simp
    rwa [heq] at hp
  -- First derivatives along basis lines at EVERY w ∈ dilationBox4
  let V_w : Vec4 → Fin 4 → DomVec3Phase := fun w c =>
    match c with
    | ⟨0, _⟩ => ((0 : ℝ), (0 : Vec3), -Ω_rot * r_star⁻¹)
    | ⟨1, _⟩ => ((w 1)⁻¹, (0 : Vec3), (0 : ℝ))
    | ⟨2, _⟩ => ((0 : ℝ), sphereGraphDu1 k σ_s (w 2) (w 3), (0 : ℝ))
    | ⟨3, _⟩ => ((0 : ℝ), sphereGraphDu2 k σ_s (w 2) (w 3), (0 : ℝ))
  have hVw_zb : ∀ c : Fin 4, V_w z_base c = V c := by
    intro c; fin_cases c <;> simp [V_w, V, dilationWaveTanVec4, z_base, mkVec4]
  have hγ_line : ∀ {w : Vec4}, w ∈ dilationBox4 → ∀ c : Fin 4,
      HasDerivAt (fun s : ℝ => γ (w + s • basisVec4 c)) (V_w w c) 0 := by
    intro w hw c
    have hw1_pos : 0 < w 1 := by linarith [hw.2.1.1]
    have hw_ξ : (w 2) ^ 2 + (w 3) ^ 2 < 7 / 8 := hw.2.2
    fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, V_w]
    · have hfn : (fun s : ℝ => γ (w + s • basisVec4 0)) =
          fun s : ℝ => (t + Real.log (w 1), sphereGraphChart k σ_s (w 2) (w 3),
            (ψ - Ω_rot * r_star⁻¹ * w 0) - Ω_rot * r_star⁻¹ * s) := by
        funext s
        refine Prod.ext
          (by simp [γ, dilationWaveCurve4, basisVec4, EuclideanSpace.single])
          (Prod.ext
            (by simp [γ, dilationWaveCurve4, basisVec4, EuclideanSpace.single])
            (by simp [γ, dilationWaveCurve4, basisVec4, EuclideanSpace.single]; ring))
      rw [hfn]
      have h3 : HasDerivAt (fun s : ℝ => (ψ - Ω_rot * r_star⁻¹ * w 0) - Ω_rot * r_star⁻¹ * s)
          (-Ω_rot * r_star⁻¹) 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) (ψ - Ω_rot * r_star⁻¹ * w 0)).fun_sub
          ((hasDerivAt_id' (0 : ℝ)).const_mul (Ω_rot * r_star⁻¹))
        convert h0 using 1; ring
      exact hpair3 (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) h3
    · have hfn : (fun s : ℝ => γ (w + s • basisVec4 1)) =
          fun s : ℝ => (t + Real.log (w 1 + s), sphereGraphChart k σ_s (w 2) (w 3),
            ψ - Ω_rot * r_star⁻¹ * w 0) := by
        ext s <;> simp [γ, dilationWaveCurve4, basisVec4, EuclideanSpace.single]
      rw [hfn]
      have h1 : HasDerivAt (fun s : ℝ => t + Real.log (w 1 + s)) ((w 1)⁻¹) 0 := by
        have hl : HasDerivAt (fun s : ℝ => w 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (w 1)
        have hlg0 : HasDerivAt Real.log ((w 1 + 0)⁻¹) (w 1 + 0) :=
          Real.hasDerivAt_log (by linarith)
        have hlg' := (hlg0.comp (0 : ℝ) hl).const_add t
        have heq1 : (w 1 + 0)⁻¹ * 1 = (w 1)⁻¹ := by ring
        rwa [heq1] at hlg'
      exact hpair3 h1 (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
    · have hfn : (fun s : ℝ => γ (w + s • basisVec4 2)) =
          fun s : ℝ => (t + Real.log (w 1), sphereGraphChart k σ_s (w 2 + s) (w 3),
            ψ - Ω_rot * r_star⁻¹ * w 0) := by
        ext s <;> simp [γ, dilationWaveCurve4, basisVec4, EuclideanSpace.single]
      rw [hfn]
      have h2 : HasDerivAt (fun s : ℝ => sphereGraphChart k σ_s (w 2 + s) (w 3))
          (sphereGraphDu1 k σ_s (w 2) (w 3)) 0 := by
        have hl : HasDerivAt (fun s : ℝ => w 2 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (w 2)
        have h0 : HasDerivAt (fun u : ℝ => sphereGraphChart k σ_s u (w 3))
            (sphereGraphDu1 k σ_s (w 2) (w 3)) (w 2 + 0) := by
          rw [add_zero]; exact (hasDerivAt_sphereGraphChart k σ_s hw_ξ).1
        have hc0 := h0.scomp (0 : ℝ) hl
        rwa [one_smul] at hc0
      exact hpair3 (hasDerivAt_const 0 _) h2 (hasDerivAt_const 0 _)
    · have hfn : (fun s : ℝ => γ (w + s • basisVec4 3)) =
          fun s : ℝ => (t + Real.log (w 1), sphereGraphChart k σ_s (w 2) (w 3 + s),
            ψ - Ω_rot * r_star⁻¹ * w 0) := by
        ext s <;> simp [γ, dilationWaveCurve4, basisVec4, EuclideanSpace.single]
      rw [hfn]
      have h2 : HasDerivAt (fun s : ℝ => sphereGraphChart k σ_s (w 2) (w 3 + s))
          (sphereGraphDu2 k σ_s (w 2) (w 3)) 0 := by
        have hl : HasDerivAt (fun s : ℝ => w 3 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (w 3)
        have h0 : HasDerivAt (fun u : ℝ => sphereGraphChart k σ_s (w 2) u)
            (sphereGraphDu2 k σ_s (w 2) (w 3)) (w 3 + 0) := by
          rw [add_zero]; exact (hasDerivAt_sphereGraphChart k σ_s hw_ξ).2
        have hc0 := h0.scomp (0 : ℝ) hl
        rwa [one_smul] at hc0
      exact hpair3 (hasDerivAt_const 0 _) h2 (hasDerivAt_const 0 _)
  have hpderiv1_on : ∀ {w : Vec4}, w ∈ dilationBox4 → ∀ c : Fin 4,
      pderiv4 c (G ∘ γ) w = fderiv ℝ G (γ w) (V_w w c) := by
    intro w hw c
    have hd_comp : DifferentiableAt ℝ (G ∘ γ) w :=
      (hcomp_C2.contDiffAt (isOpen_dilationBox4.mem_nhds hw)).differentiableAt (by norm_num)
    have hGd_w : DifferentiableAt ℝ G (γ w) :=
      (hC2.contDiffAt (hOpenDom.mem_nhds (hγ_maps hw))).differentiableAt (by norm_num)
    have hw0 : w + (0 : ℝ) • basisVec4 c = w := by simp
    have hline : HasDerivAt (fun s : ℝ => w + s • basisVec4 c) (basisVec4 c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 c)).const_add w
    have hf1 : HasFDerivAt (G ∘ γ) (fderiv ℝ (G ∘ γ) w) (w + (0 : ℝ) • basisVec4 c) := by
      rw [hw0]; exact hd_comp.hasFDerivAt
    have hd1 : HasDerivAt ((G ∘ γ) ∘ fun s : ℝ => w + s • basisVec4 c)
        (pderiv4 c (G ∘ γ) w) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf1 hline
    have hf2 : HasFDerivAt G (fderiv ℝ G (γ w)) (γ (w + (0 : ℝ) • basisVec4 c)) := by
      rw [hw0]; exact hGd_w.hasFDerivAt
    have hd2 : HasDerivAt (G ∘ fun s : ℝ => γ (w + s • basisVec4 c))
        (fderiv ℝ G (γ w) (V_w w c)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf2 (hγ_line hw c)
    exact hd1.unique hd2
  -- Derivatives of `s ↦ V_w (z_base + s • basisVec4 f) c` at `s = 0`
  have hpos_h : 0 < 1 - ξ₁ ^ 2 - ξ₂ ^ 2 := by linarith
  set h := Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hpos_h
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hh_sq : h ^ 2 = 1 - ξ₁ ^ 2 - ξ₂ ^ 2 := Real.sq_sqrt hpos_h.le
  let σ := sphereGraphSign σ_s
  have hds_u_u : HasDerivAt
      (fun s : ℝ => -(σ * (ξ₁ + s) / Real.sqrt (1 - (ξ₁ + s) ^ 2 - ξ₂ ^ 2)))
      (-(σ * (1 - ξ₂ ^ 2) / h ^ 3)) 0 := by
    have hnum : HasDerivAt (fun s : ℝ => σ * (ξ₁ + s)) σ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add ξ₁).const_mul σ
    have hrad : HasDerivAt (fun s : ℝ => 1 - (ξ₁ + s) ^ 2 - ξ₂ ^ 2) (-2 * ξ₁) 0 := by
      have hp : HasDerivAt (fun s : ℝ => (ξ₁ + s) ^ 2) (2 * ξ₁) 0 := by
        convert (((hasDerivAt_id' (0 : ℝ)).const_add ξ₁).fun_pow 2) using 1; norm_num
      have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hp).fun_sub
        (hasDerivAt_const (0 : ℝ) (ξ₂ ^ 2))
      convert h1 using 1; ring
    have hden : HasDerivAt (fun s : ℝ => Real.sqrt (1 - (ξ₁ + s) ^ 2 - ξ₂ ^ 2)) (-ξ₁ / h) 0 := by
      have hs0 := hrad.sqrt (by simp; linarith)
      convert hs0 using 1
      simp only [add_zero]; change -ξ₁ / h = (-2 * ξ₁) / (2 * h); field_simp [hh_ne]
    have hq0 := (hnum.fun_div hden (by simp; exact hh_ne)).fun_neg
    convert hq0 using 1
    simp only [add_zero]; change -(σ * (1 - ξ₂ ^ 2) / h ^ 3) = -((σ * h - σ * ξ₁ * (-ξ₁ / h)) / h ^ 2)
    field_simp [hh_ne]; linear_combination σ * hh_sq
  have hds_u_v : HasDerivAt
      (fun s : ℝ => -(σ * ξ₁ / Real.sqrt (1 - ξ₁ ^ 2 - (ξ₂ + s) ^ 2)))
      (-(σ * (ξ₁ * ξ₂) / h ^ 3)) 0 := by
    have hnum : HasDerivAt (fun _ : ℝ => σ * ξ₁) 0 0 := hasDerivAt_const 0 _
    have hrad : HasDerivAt (fun s : ℝ => 1 - ξ₁ ^ 2 - (ξ₂ + s) ^ 2) (-2 * ξ₂) 0 := by
      have hp : HasDerivAt (fun s : ℝ => (ξ₂ + s) ^ 2) (2 * ξ₂) 0 := by
        convert (((hasDerivAt_id' (0 : ℝ)).const_add ξ₂).fun_pow 2) using 1; norm_num
      have h1 := (hasDerivAt_const (0 : ℝ) (1 - ξ₁ ^ 2)).fun_sub hp
      convert h1 using 1; ring
    have hden : HasDerivAt (fun s : ℝ => Real.sqrt (1 - ξ₁ ^ 2 - (ξ₂ + s) ^ 2)) (-ξ₂ / h) 0 := by
      have hs0 := hrad.sqrt (by simp; linarith)
      convert hs0 using 1
      simp only [add_zero]; change -ξ₂ / h = (-2 * ξ₂) / (2 * h); field_simp [hh_ne]
    have hq0 := (hnum.fun_div hden (by simp; exact hh_ne)).fun_neg
    convert hq0 using 1
    simp only [add_zero]; field_simp [hh_ne]; ring
  have hds_v_u : HasDerivAt
      (fun s : ℝ => -(σ * ξ₂ / Real.sqrt (1 - (ξ₁ + s) ^ 2 - ξ₂ ^ 2)))
      (-(σ * (ξ₁ * ξ₂) / h ^ 3)) 0 := by
    have hnum : HasDerivAt (fun _ : ℝ => σ * ξ₂) 0 0 := hasDerivAt_const 0 _
    have hrad : HasDerivAt (fun s : ℝ => 1 - (ξ₁ + s) ^ 2 - ξ₂ ^ 2) (-2 * ξ₁) 0 := by
      have hp : HasDerivAt (fun s : ℝ => (ξ₁ + s) ^ 2) (2 * ξ₁) 0 := by
        convert (((hasDerivAt_id' (0 : ℝ)).const_add ξ₁).fun_pow 2) using 1; norm_num
      have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hp).fun_sub
        (hasDerivAt_const (0 : ℝ) (ξ₂ ^ 2))
      convert h1 using 1; ring
    have hden : HasDerivAt (fun s : ℝ => Real.sqrt (1 - (ξ₁ + s) ^ 2 - ξ₂ ^ 2)) (-ξ₁ / h) 0 := by
      have hs0 := hrad.sqrt (by simp; linarith)
      convert hs0 using 1
      simp only [add_zero]; change -ξ₁ / h = (-2 * ξ₁) / (2 * h); field_simp [hh_ne]
    have hq0 := (hnum.fun_div hden (by simp; exact hh_ne)).fun_neg
    convert hq0 using 1
    simp only [add_zero]; field_simp [hh_ne]; ring
  have hds_v_v : HasDerivAt
      (fun s : ℝ => -(σ * (ξ₂ + s) / Real.sqrt (1 - ξ₁ ^ 2 - (ξ₂ + s) ^ 2)))
      (-(σ * (1 - ξ₁ ^ 2) / h ^ 3)) 0 := by
    have hnum : HasDerivAt (fun s : ℝ => σ * (ξ₂ + s)) σ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add ξ₂).const_mul σ
    have hrad : HasDerivAt (fun s : ℝ => 1 - ξ₁ ^ 2 - (ξ₂ + s) ^ 2) (-2 * ξ₂) 0 := by
      have hp : HasDerivAt (fun s : ℝ => (ξ₂ + s) ^ 2) (2 * ξ₂) 0 := by
        convert (((hasDerivAt_id' (0 : ℝ)).const_add ξ₂).fun_pow 2) using 1; norm_num
      have h1 := (hasDerivAt_const (0 : ℝ) (1 - ξ₁ ^ 2)).fun_sub hp
      convert h1 using 1; ring
    have hden : HasDerivAt (fun s : ℝ => Real.sqrt (1 - ξ₁ ^ 2 - (ξ₂ + s) ^ 2)) (-ξ₂ / h) 0 := by
      have hs0 := hrad.sqrt (by simp; linarith)
      convert hs0 using 1
      simp only [add_zero]; change -ξ₂ / h = (-2 * ξ₂) / (2 * h); field_simp [hh_ne]
    have hq0 := (hnum.fun_div hden (by simp; exact hh_ne)).fun_neg
    convert hq0 using 1
    simp only [add_zero]; change -(σ * (1 - ξ₁ ^ 2) / h ^ 3) = -((σ * h - σ * ξ₂ * (-ξ₂ / h)) / h ^ 2)
    field_simp [hh_ne]; linear_combination σ * hh_sq
  have hmk_slot : ∀ {g : ℝ → ℝ} {dg c1 c2 : ℝ} (hk : Fin 3),
      HasDerivAt g dg 0 →
      HasDerivAt (fun s : ℝ =>
        match hk with
        | ⟨0, _⟩ => mkVec3 (g s) c1 c2
        | ⟨1, _⟩ => mkVec3 c1 (g s) c2
        | ⟨2, _⟩ => mkVec3 c1 c2 (g s)) (dg • basisVec3 hk) 0 := by
    intro g dg c1 c2 hk hg
    fin_cases hk
    · have hfn : (fun s : ℝ => mkVec3 (g s) c1 c2) =
          fun s => (g s) • basisVec3 0 + (c1 • basisVec3 1 + c2 • basisVec3 2) := by
        ext s m; fin_cases m <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn]; simpa using (hg.smul_const (basisVec3 0)).add_const
        (c1 • basisVec3 1 + c2 • basisVec3 2)
    · have hfn : (fun s : ℝ => mkVec3 c1 (g s) c2) =
          fun s => (g s) • basisVec3 1 + (c1 • basisVec3 0 + c2 • basisVec3 2) := by
        ext s m; fin_cases m <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn]; simpa using (hg.smul_const (basisVec3 1)).add_const
        (c1 • basisVec3 0 + c2 • basisVec3 2)
    · have hfn : (fun s : ℝ => mkVec3 c1 c2 (g s)) =
          fun s => (g s) • basisVec3 2 + (c1 • basisVec3 0 + c2 • basisVec3 1) := by
        ext s m; fin_cases m <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
      rw [hfn]; simpa using (hg.smul_const (basisVec3 2)).add_const
        (c1 • basisVec3 0 + c2 • basisVec3 1)
  have hVw_deriv : ∀ f c : Fin 4,
      HasDerivAt (fun s : ℝ => V_w (z_base + s • basisVec4 f) c) (V₂ f c) 0 := by
    intro f c
    fin_cases c <;> fin_cases f <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, V_w, V₂, dilationWaveHessVec4] <;>
      simp only [Fin.reduceEq, and_self, and_false, false_and, or_false, false_or, ↓reduceIte]
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · have hfn : (fun s : ℝ => (((z_base + s • basisVec4 0) 1)⁻¹, (0 : Vec3), (0 : ℝ))) =
          fun _ => ((1 : ℝ), (0 : Vec3), (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const (0 : ℝ) _
    · have hfn : (fun s : ℝ => (((z_base + s • basisVec4 1) 1)⁻¹, (0 : Vec3), (0 : ℝ))) =
          fun s => (((1 : ℝ) + s)⁻¹, (0 : Vec3), (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]
      have hinv : HasDerivAt (fun s : ℝ => ((1 : ℝ) + s)⁻¹) (-1) 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).fun_inv (by norm_num)
        convert h1 using 1; norm_num
      exact hpair3 hinv (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
    · have hfn : (fun s : ℝ => (((z_base + s • basisVec4 2) 1)⁻¹, (0 : Vec3), (0 : ℝ))) =
          fun _ => ((1 : ℝ), (0 : Vec3), (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const (0 : ℝ) _
    · have hfn : (fun s : ℝ => (((z_base + s • basisVec4 3) 1)⁻¹, (0 : Vec3), (0 : ℝ))) =
          fun _ => ((1 : ℝ), (0 : Vec3), (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const (0 : ℝ) _
    · have hfn : (fun s : ℝ => ((0 : ℝ),
          sphereGraphDu1 k σ_s ((z_base + s • basisVec4 0) 2) ((z_base + s • basisVec4 0) 3),
          (0 : ℝ))) = fun _ => ((0 : ℝ), sphereGraphDu1 k σ_s ξ₁ ξ₂, (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const (0 : ℝ) _
    · have hfn : (fun s : ℝ => ((0 : ℝ),
          sphereGraphDu1 k σ_s ((z_base + s • basisVec4 1) 2) ((z_base + s • basisVec4 1) 3),
          (0 : ℝ))) = fun _ => ((0 : ℝ), sphereGraphDu1 k σ_s ξ₁ ξ₂, (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const (0 : ℝ) _
    · have hfn : (fun s : ℝ => ((0 : ℝ),
          sphereGraphDu1 k σ_s ((z_base + s • basisVec4 2) 2) ((z_base + s • basisVec4 2) 3),
          (0 : ℝ))) = fun s => ((0 : ℝ), sphereGraphDu1 k σ_s (ξ₁ + s) ξ₂, (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]
      exact hpair3 (hasDerivAt_const 0 _) (hmk_slot k hds_u_u) (hasDerivAt_const 0 _)
    · have hfn : (fun s : ℝ => ((0 : ℝ),
          sphereGraphDu1 k σ_s ((z_base + s • basisVec4 3) 2) ((z_base + s • basisVec4 3) 3),
          (0 : ℝ))) = fun s => ((0 : ℝ), sphereGraphDu1 k σ_s ξ₁ (ξ₂ + s), (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]
      exact hpair3 (hasDerivAt_const 0 _) (hmk_slot k hds_u_v) (hasDerivAt_const 0 _)
    · have hfn : (fun s : ℝ => ((0 : ℝ),
          sphereGraphDu2 k σ_s ((z_base + s • basisVec4 0) 2) ((z_base + s • basisVec4 0) 3),
          (0 : ℝ))) = fun _ => ((0 : ℝ), sphereGraphDu2 k σ_s ξ₁ ξ₂, (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const (0 : ℝ) _
    · have hfn : (fun s : ℝ => ((0 : ℝ),
          sphereGraphDu2 k σ_s ((z_base + s • basisVec4 1) 2) ((z_base + s • basisVec4 1) 3),
          (0 : ℝ))) = fun _ => ((0 : ℝ), sphereGraphDu2 k σ_s ξ₁ ξ₂, (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]; exact hasDerivAt_const (0 : ℝ) _
    · have hfn : (fun s : ℝ => ((0 : ℝ),
          sphereGraphDu2 k σ_s ((z_base + s • basisVec4 2) 2) ((z_base + s • basisVec4 2) 3),
          (0 : ℝ))) = fun s => ((0 : ℝ), sphereGraphDu2 k σ_s (ξ₁ + s) ξ₂, (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]
      exact hpair3 (hasDerivAt_const 0 _) (hmk_slot k hds_v_u) (hasDerivAt_const 0 _)
    · have hfn : (fun s : ℝ => ((0 : ℝ),
          sphereGraphDu2 k σ_s ((z_base + s • basisVec4 3) 2) ((z_base + s • basisVec4 3) 3),
          (0 : ℝ))) = fun s => ((0 : ℝ), sphereGraphDu2 k σ_s ξ₁ (ξ₂ + s), (0 : ℝ)) := by
        ext s <;> simp [z_base, mkVec4, basisVec4, EuclideanSpace.single]
      rw [hfn]
      exact hpair3 (hasDerivAt_const 0 _) (hmk_slot k hds_v_v) (hasDerivAt_const 0 _)
  refine ⟨fun c => ?_, fun f c => ?_, fun f c => ?_⟩
  · rw [hpderiv1_on hzb_box c, hγ_zb, hVw_zb c]
  · have hdp_diff : DifferentiableAt ℝ (pderiv4 c (G ∘ γ)) z_base := by
      have h1 : ContDiffOn ℝ 1 (fderiv ℝ (G ∘ γ)) dilationBox4 :=
        hcomp_C2.fderiv_of_isOpen isOpen_dilationBox4 (m := (1 : ℕ∞)) (by norm_num)
      have h2 : ContDiffOn ℝ 1 (pderiv4 c (G ∘ γ)) dilationBox4 :=
        (ContinuousLinearMap.apply ℝ ℝ (basisVec4 c)).contDiff.comp_contDiffOn h1
      exact (h2.contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun s : ℝ => z_base + s • basisVec4 f) (basisVec4 f) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 f)).const_add z_base
    have hz0 : z_base + (0 : ℝ) • basisVec4 f = z_base := by simp
    have hf1 : HasFDerivAt (pderiv4 c (G ∘ γ)) (fderiv ℝ (pderiv4 c (G ∘ γ)) z_base)
        (z_base + (0 : ℝ) • basisVec4 f) := by
      rw [hz0]; exact hdp_diff.hasFDerivAt
    have hd1 : HasDerivAt (pderiv4 c (G ∘ γ) ∘ fun s : ℝ => z_base + s • basisVec4 f)
        (pderiv4 f (pderiv4 c (G ∘ γ)) z_base) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf1 hline
    have hD1_cd : ContDiffOn ℝ 1 (fderiv ℝ G) Dom :=
      hC2.fderiv_of_isOpen hOpenDom (by norm_num)
    have hD1_diff : DifferentiableAt ℝ (fderiv ℝ G) (γ (z_base + (0 : ℝ) • basisVec4 f)) := by
      rw [hz0, hγ_zb]; exact (hD1_cd.contDiffAt (hOpenDom.mem_nhds hp₀_dom)).differentiableAt one_ne_zero
    have hL_d : HasDerivAt (fun s : ℝ => fderiv ℝ G (γ (z_base + s • basisVec4 f)))
        (fderiv ℝ (fderiv ℝ G) p₀ (V f)) 0 := by
      have h0 := hD1_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγ_line hzb_box f)
      rwa [hz0, hγ_zb, hVw_zb f] at h0
    have hd2 := hL_d.clm_apply (hVw_deriv f c)
    rw [hz0, hγ_zb, hVw_zb c] at hd2
    have hev : (pderiv4 c (G ∘ γ) ∘ fun s : ℝ => z_base + s • basisVec4 f) =ᶠ[nhds (0 : ℝ)]
        fun s : ℝ => fderiv ℝ G (γ (z_base + s • basisVec4 f))
          (V_w (z_base + s • basisVec4 f) c) := by
      have hc_line : Continuous (fun s : ℝ => z_base + s • basisVec4 f) :=
        continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [hc_line.continuousAt.preimage_mem_nhds
        (by rw [hz0]; exact isOpen_dilationBox4.mem_nhds hzb_box)] with s hs
      exact hpderiv1_on hs c
    exact hd1.unique (hd2.congr_of_eventuallyEq hev)
  · have ht_lt : t < b_ext := lt_of_le_of_lt ht (by linarith)
    have hvec_bd := (fderiv_vec3_homog_le hC2 h_homog ht_lt hy φ ψ).2
    have hh_half : (1 / 2 : ℝ) ≤ h := Real.le_sqrt_of_sq_le (by linarith)
    have hh3_lo : (1 / 8 : ℝ) ≤ h ^ 3 := by nlinarith
    have hh3_pos : 0 < h ^ 3 := by positivity
    have hσ_abs : |σ| = 1 := abs_sphereGraphSign σ_s
    have hbasis_sum : |basisVec3 k 0| + |basisVec3 k 1| + |basisVec3 k 2| = 1 := by
      fin_cases k <;> simp [basisVec3, EuclideanSpace.single]
    have hsmul_bd : ∀ {α : ℝ}, |α| ≤ 8 →
        |fderiv ℝ G p₀ ((0 : ℝ), α • basisVec3 k, (0 : ℝ))| ≤
          8 * (|fderiv ℝ G p₀ (0, sphereMeridianVec3 y φ, 0)| +
               |fderiv ℝ G p₀ (0, sphereAzimuthVec3 φ, 0)|) := by
      intro α hα
      refine (hvec_bd (α • basisVec3 k)).trans ?_
      have hsum : |(α • basisVec3 k) 0| + |(α • basisVec3 k) 1| + |(α • basisVec3 k) 2| ≤ 8 := by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
        calc |α| * |basisVec3 k 0| + |α| * |basisVec3 k 1| + |α| * |basisVec3 k 2|
            = |α| * (|basisVec3 k 0| + |basisVec3 k 1| + |basisVec3 k 2|) := by ring
          _ = |α| := by rw [hbasis_sum, mul_one]
          _ ≤ 8 := hα
      exact mul_le_mul_of_nonneg_right hsum (add_nonneg (abs_nonneg _) (abs_nonneg _))
    dsimp only [V₂, dilationWaveHessVec4]
    split_ifs with h11 h22 h23 h33
    · have hneg : ((-1 : ℝ), (0 : Vec3), (0 : ℝ)) = (-1 : ℝ) • ((1 : ℝ), (0 : Vec3), (0 : ℝ)) := by
        ext <;> simp
      rw [hneg, map_smul, smul_eq_mul, neg_one_mul, abs_neg]
      linarith [abs_nonneg (fderiv ℝ G p₀ (0, sphereMeridianVec3 y φ, 0)),
        abs_nonneg (fderiv ℝ G p₀ (0, sphereAzimuthVec3 φ, 0))]
    · refine le_add_of_nonneg_of_le (abs_nonneg _) (hsmul_bd ?_)
      rw [abs_neg, abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos hh3_pos, div_le_iff₀ hh3_pos]
      have h1 : |1 - ξ₂ ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ξ₁], by nlinarith [sq_nonneg ξ₂]⟩
      linarith
    · refine le_add_of_nonneg_of_le (abs_nonneg _) (hsmul_bd ?_)
      rw [abs_neg, abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos hh3_pos, div_le_iff₀ hh3_pos]
      have h1 : |ξ₁ * ξ₂| ≤ 1 := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (ξ₁ + ξ₂)], by nlinarith [sq_nonneg (ξ₁ - ξ₂)]⟩
      linarith
    · refine le_add_of_nonneg_of_le (abs_nonneg _) (hsmul_bd ?_)
      rw [abs_neg, abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos hh3_pos, div_le_iff₀ hh3_pos]
      have h1 : |1 - ξ₁ ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ξ₂], by nlinarith [sq_nonneg ξ₁]⟩
      linarith
    · rw [map_zero, abs_zero]; positivity

private def meridianWaveBasisVec4 (Ω_rot r_star y φ : ℝ) : Fin 4 → DomVec3Phase
  | ⟨0, _⟩ => ((0 : ℝ), (0 : Vec3), -Ω_rot)
  | ⟨1, _⟩ => (r_star⁻¹, (0 : Vec3), (0 : ℝ))
  | ⟨2, _⟩ => ((0 : ℝ), sphereChartDy3 y φ, (0 : ℝ))
  | ⟨3, _⟩ => ((0 : ℝ), sphereChartDphi3 y φ, (0 : ℝ))

private lemma dilationWaveTanVec4_eq_Q_mul_X
    {a₀ y φ Ω_rot r_star : ℝ} (ha₀ : 0 < a₀) (hr_ne : r_star ≠ 0)
    (hy : y ∈ Ioo (-1 : ℝ) 1)
    (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 / 4)
    (hq_eq : sphereGraphChart k σ_s ξ₁ ξ₂ = sphereChart2 y φ) :
    let z_base := mkVec4 0 1 ξ₁ ξ₂
    let D_zb := sphereGraphAdapterMat4 a₀ k σ_s z_base
    let q := sphereChart2 y φ
    let Γ₀ := a₀ ^ 2 * (1 + y ^ 2)
    let Q_mat := meridianAdapterInvMat4 Γ₀ y * rotZMat4 (-φ) * boostScaleMat4 r_star q * D_zb
    let V := dilationWaveTanVec4 Ω_rot r_star k σ_s ξ₁ ξ₂
    let X_vec := meridianWaveBasisVec4 Ω_rot r_star y φ
    ∀ c : Fin 4, V c = ∑ m : Fin 4, Q_mat m c • X_vec m := by
  intro z_base D_zb q Γ₀ Q_mat V X_vec
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hy2_pos).ne'
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  have hΓ₀_ne : Γ₀ ≠ 0 := (by dsimp [Γ₀]; positivity : 0 < Γ₀).ne'
  have hq_S2 : q ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_c φ
  have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := unitSphere2_sq_sum hq_S2
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hzb1 : z_base 1 = 1 := rfl
  have hzb_q : sphereGraphChart k σ_s (z_base 2) (z_base 3) = q := by
    simpa [z_base, mkVec4] using hq_eq
  have horth_g := sphereGraphChart_orth_and_area k σ_s (by linarith : ξ₁ ^ 2 + ξ₂ ^ 2 < 7 / 8)
  have hqu1 : s * Real.cos φ * sphereGraphDu1 k σ_s ξ₁ ξ₂ 0 +
      s * Real.sin φ * sphereGraphDu1 k σ_s ξ₁ ξ₂ 1 +
      y * sphereGraphDu1 k σ_s ξ₁ ξ₂ 2 = 0 := by
    have h1 : @inner ℝ Vec3 _ q (sphereGraphDu1 k σ_s ξ₁ ξ₂) = 0 := by
      dsimp [q]; rw [← hq_eq]; exact horth_g.1
    simpa only [vec3_inner_eq_sum, Fin.sum_univ_three, q, sphereChart2,
      mkVec3_zero, mkVec3_one, mkVec3_two] using h1
  have hqu2 : s * Real.cos φ * sphereGraphDu2 k σ_s ξ₁ ξ₂ 0 +
      s * Real.sin φ * sphereGraphDu2 k σ_s ξ₁ ξ₂ 1 +
      y * sphereGraphDu2 k σ_s ξ₁ ξ₂ 2 = 0 := by
    have h1 : @inner ℝ Vec3 _ q (sphereGraphDu2 k σ_s ξ₁ ξ₂) = 0 := by
      dsimp [q]; rw [← hq_eq]; exact horth_g.2.1
    simpa only [vec3_inner_eq_sum, Fin.sum_univ_three, q, sphereChart2,
      mkVec3_zero, mkVec3_one, mkVec3_two] using h1
  have htan_col : ∀ (u : Vec3) (jc : Fin 4),
      D_zb 0 jc = u 0 → D_zb 1 jc = u 1 → D_zb 2 jc = u 2 → D_zb 3 jc = 0 →
      s * Real.cos φ * u 0 + s * Real.sin φ * u 1 + y * u 2 = 0 →
      ((0 : ℝ), u, (0 : ℝ)) = ∑ m : Fin 4, Q_mat m jc • X_vec m := by
    intro u jc hd0 hd1 hd2 hd3 hqu
    have hSD0 : (boostScaleMat4 r_star q * D_zb) 0 jc = u 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
      simp only [boostScaleMat4, hq_sum, div_one, Fin.isValue, Fin.reduceEq, and_false,
        ne_eq, not_false_eq_true, and_self, ↓reduceIte, padVec3_4_zero, padVec3_4_one,
        padVec3_4_two, mul_zero, add_zero]
      dsimp only [q, sphereChart2]; simp only [mkVec3_zero, mkVec3_one, mkVec3_two]
      change (1 + (r_star - 1) * (s * Real.cos φ) * (s * Real.cos φ)) * u 0 +
        (0 + (r_star - 1) * (s * Real.cos φ) * (s * Real.sin φ)) * u 1 +
        (0 + (r_star - 1) * (s * Real.cos φ) * y) * u 2 = u 0
      linear_combination ((r_star - 1) * (s * Real.cos φ)) * hqu
    have hSD1 : (boostScaleMat4 r_star q * D_zb) 1 jc = u 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
      simp only [boostScaleMat4, hq_sum, div_one, Fin.isValue, Fin.reduceEq, and_false,
        ne_eq, not_false_eq_true, and_self, ↓reduceIte, padVec3_4_zero, padVec3_4_one,
        padVec3_4_two, mul_zero, add_zero]
      dsimp only [q, sphereChart2]; simp only [mkVec3_zero, mkVec3_one, mkVec3_two]
      change (0 + (r_star - 1) * (s * Real.sin φ) * (s * Real.cos φ)) * u 0 +
        (1 + (r_star - 1) * (s * Real.sin φ) * (s * Real.sin φ)) * u 1 +
        (0 + (r_star - 1) * (s * Real.sin φ) * y) * u 2 = u 1
      linear_combination ((r_star - 1) * (s * Real.sin φ)) * hqu
    have hSD2 : (boostScaleMat4 r_star q * D_zb) 2 jc = u 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
      simp only [boostScaleMat4, hq_sum, div_one, Fin.isValue, Fin.reduceEq, and_false,
        ne_eq, not_false_eq_true, and_self, ↓reduceIte, padVec3_4_zero, padVec3_4_one,
        padVec3_4_two, mul_zero, add_zero]
      dsimp only [q, sphereChart2]; simp only [mkVec3_zero, mkVec3_one, mkVec3_two]
      change (0 + (r_star - 1) * y * (s * Real.cos φ)) * u 0 +
        (0 + (r_star - 1) * y * (s * Real.sin φ)) * u 1 +
        (1 + (r_star - 1) * y * y) * u 2 = u 2
      linear_combination ((r_star - 1) * y) * hqu
    have hSD3 : (boostScaleMat4 r_star q * D_zb) 3 jc = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
      simp [boostScaleMat4]
    have hRSD : ∀ m : Fin 4,
        (rotZMat4 (-φ) * (boostScaleMat4 r_star q * D_zb)) m jc =
          if m = 0 then Real.cos φ * u 0 + Real.sin φ * u 1
          else if m = 1 then -Real.sin φ * u 0 + Real.cos φ * u 1
          else if m = 2 then u 2
          else 0 := by
      intro m
      rw [Matrix.mul_apply, Fin.sum_univ_four, hSD0, hSD1, hSD2, hSD3]
      fin_cases m <;> simp [rotZMat4, Real.cos_neg, Real.sin_neg]
    have hQ_m : ∀ m : Fin 4,
        Q_mat m jc =
          if m = 2 then -s * y * (Real.cos φ * u 0 + Real.sin φ * u 1) + s ^ 2 * u 2
          else if m = 3 then (-Real.sin φ * u 0 + Real.cos φ * u 1) / s
          else 0 := by
      intro m
      have hassoc : Q_mat =
          meridianAdapterInvMat4 Γ₀ y * (rotZMat4 (-φ) * (boostScaleMat4 r_star q * D_zb)) := by
        dsimp [Q_mat]; simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply, Fin.sum_univ_four]
      simp only [hRSD, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have hs_def : Real.sqrt (1 - y ^ 2) = s := rfl
      fin_cases m <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, meridianAdapterInvMat4, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
          hs_def]
      · ring
      · field_simp [hΓ₀_ne]; linear_combination hqu
      · ring
      · ring
    rw [Fin.sum_univ_four, hQ_m 0, hQ_m 1, hQ_m 2, hQ_m 3]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul, zero_add]
    set c2 : ℝ := -s * y * (Real.cos φ * u 0 + Real.sin φ * u 1) + s ^ 2 * u 2
    set c3 : ℝ := (-Real.sin φ * u 0 + Real.cos φ * u 1) / s
    change ((0 : ℝ), u, (0 : ℝ)) =
      c2 • ((0 : ℝ), sphereChartDy3 y φ, (0 : ℝ)) +
      c3 • ((0 : ℝ), sphereChartDphi3 y φ, (0 : ℝ))
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    change u = c2 • sphereChartDy3 y φ + c3 • sphereChartDphi3 y φ
    have hs_def : Real.sqrt (1 - y ^ 2) = s := rfl
    ext idx3
    fin_cases idx3 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, sphereChartDy3, sphereChartDphi3, sphereAzimuthVec3, hs_def,
        mkVec3_zero, mkVec3_one, mkVec3_two, c2, c3]
    · field_simp [hs_ne]
      linear_combination
        (s * Real.cos φ) * hqu -
        (u 0 * Real.cos φ ^ 2 + u 1 * Real.sin φ * Real.cos φ) * hs_sq -
        (u 0) * htrig
    · field_simp [hs_ne]
      linear_combination
        (s * Real.sin φ) * hqu -
        (u 0 * Real.sin φ * Real.cos φ + u 1 * Real.sin φ ^ 2) * hs_sq -
        (u 1) * htrig
    · field_simp [hs_ne]
      linear_combination y * hqu - (u 2) * hs_sq
  intro c
  fin_cases c <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hQ0 : ∀ m : Fin 4, Q_mat m 0 = if m = 0 then r_star⁻¹ else 0 := by
      intro m
      have hSD : ∀ l : Fin 4, (boostScaleMat4 r_star q * D_zb) l 0 =
          if l = 3 then r_star⁻¹ else 0 := by
        intro l
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases l <;> simp [D_zb, sphereGraphAdapterMat4, z_base, mkVec4, boostScaleMat4]
      have hRSD : ∀ l : Fin 4, (rotZMat4 (-φ) * (boostScaleMat4 r_star q * D_zb)) l 0 =
          if l = 3 then r_star⁻¹ else 0 := by
        intro l
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        simp only [hSD, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        fin_cases l <;> simp [rotZMat4]
      have hassoc : Q_mat =
          meridianAdapterInvMat4 Γ₀ y * (rotZMat4 (-φ) * (boostScaleMat4 r_star q * D_zb)) := by
        dsimp [Q_mat]; simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply, Fin.sum_univ_four]
      simp only [hRSD, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      fin_cases m <;> simp [meridianAdapterInvMat4]
    rw [Fin.sum_univ_four, hQ0 0, hQ0 1, hQ0 2, hQ0 3]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul, add_zero]
    change ((0 : ℝ), (0 : Vec3), -Ω_rot * r_star⁻¹) =
      r_star⁻¹ • ((0 : ℝ), (0 : Vec3), -Ω_rot)
    refine Prod.ext (by simp) (Prod.ext (by simp) (by dsimp; ring))
  · have hD1 : D_zb 0 1 = Γ₀ * q 0 ∧ D_zb 1 1 = Γ₀ * q 1 ∧ D_zb 2 1 = Γ₀ * q 2 ∧ D_zb 3 1 = 0 := by
      have hΓ_eq : a₀ ^ 2 * (1 + (q 2) ^ 2) = Γ₀ := by
        dsimp [Γ₀, q, sphereChart2, mkVec3]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [D_zb, sphereGraphAdapterMat4, hzb1, hzb_q, hΓ_eq]
    have hSD : ∀ l : Fin 4, (boostScaleMat4 r_star q * D_zb) l 1 =
        if l = 0 then r_star * Γ₀ * q 0
        else if l = 1 then r_star * Γ₀ * q 1
        else if l = 2 then r_star * Γ₀ * q 2
        else 0 := by
      intro l
      rw [Matrix.mul_apply, Fin.sum_univ_four, hD1.1, hD1.2.1, hD1.2.2.1, hD1.2.2.2]
      fin_cases l <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_false, ne_eq, not_false_eq_true, and_self, ↓reduceIte, boostScaleMat4,
          hq_sum, div_one, padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three,
          mul_zero, zero_mul, add_zero]
      · linear_combination ((r_star - 1) * Γ₀ * q 0) * hq_sum
      · linear_combination ((r_star - 1) * Γ₀ * q 1) * hq_sum
      · linear_combination ((r_star - 1) * Γ₀ * q 2) * hq_sum
    have hRSD : ∀ l : Fin 4, (rotZMat4 (-φ) * (boostScaleMat4 r_star q * D_zb)) l 1 =
        if l = 0 then r_star * Γ₀ * s
        else if l = 2 then r_star * Γ₀ * y
        else 0 := by
      intro l
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [hSD, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have hs_def : Real.sqrt (1 - y ^ 2) = s := rfl
      fin_cases l <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, ↓reduceIte, rotZMat4, Real.cos_neg, Real.sin_neg,
          q, sphereChart2, mkVec3_zero, mkVec3_one, mkVec3_two, hs_def]
      · linear_combination (r_star * Γ₀ * s) * htrig
      · ring
      · ring
      · ring
    have hQ1 : ∀ m : Fin 4, Q_mat m 1 = if m = 1 then r_star else 0 := by
      intro m
      have hassoc : Q_mat =
          meridianAdapterInvMat4 Γ₀ y * (rotZMat4 (-φ) * (boostScaleMat4 r_star q * D_zb)) := by
        dsimp [Q_mat]; simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply, Fin.sum_univ_four]
      simp only [hRSD, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have hs_def : Real.sqrt (1 - y ^ 2) = s := rfl
      fin_cases m <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, meridianAdapterInvMat4, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
          hs_def]
      · ring
      · field_simp [hΓ₀_ne]; linear_combination r_star * hs_sq
      · ring
      · ring
    rw [Fin.sum_univ_four, hQ1 0, hQ1 1, hQ1 2, hQ1 3]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul, zero_add, add_zero]
    change ((1 : ℝ), (0 : Vec3), (0 : ℝ)) = r_star • (r_star⁻¹, (0 : Vec3), (0 : ℝ))
    refine Prod.ext (by simp [mul_inv_cancel₀ hr_ne]) (Prod.ext (by simp) (by simp))
  · exact htan_col (sphereGraphDu1 k σ_s ξ₁ ξ₂) 2
      (by simp [D_zb, sphereGraphAdapterMat4, z_base, mkVec4])
      (by simp [D_zb, sphereGraphAdapterMat4, z_base, mkVec4])
      (by simp [D_zb, sphereGraphAdapterMat4, z_base, mkVec4])
      (by simp [D_zb, sphereGraphAdapterMat4, z_base, mkVec4]) hqu1
  · exact htan_col (sphereGraphDu2 k σ_s ξ₁ ξ₂) 3
      (by simp [D_zb, sphereGraphAdapterMat4, z_base, mkVec4])
      (by simp [D_zb, sphereGraphAdapterMat4, z_base, mkVec4])
      (by simp [D_zb, sphereGraphAdapterMat4, z_base, mkVec4])
      (by simp [D_zb, sphereGraphAdapterMat4, z_base, mkVec4]) hqu2

private lemma meridianWaveAdapter_inv_mul_eq_one
    {a₀ y φ r_star : ℝ} (ha₀ : 0 < a₀) (hr_ne : r_star ≠ 0)
    (hy : y ∈ Ioo (-1 : ℝ) 1)
    (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 / 4) :
    let D_zb := sphereGraphAdapterMat4 a₀ k σ_s (mkVec4 0 1 ξ₁ ξ₂)
    let q := sphereChart2 y φ
    let Γ₀ := a₀ ^ 2 * (1 + y ^ 2)
    (meridianAdapterInvMat4 Γ₀ y * rotZMat4 (-φ) * boostScaleMat4 r_star q * D_zb) *
      (D_zb⁻¹ * boostScaleMat4 r_star⁻¹ q * rotZMat4 φ * meridianAdapterMat4 Γ₀ y) = 1 := by
  intro D_zb q Γ₀
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hzb_slice : mkVec4 0 1 ξ₁ ξ₂ ∈ dilationBaseSlice4 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [mkVec4, hξ]
  have hzb_box : mkVec4 0 1 ξ₁ ξ₂ ∈ dilationBox4 :=
    dilationBaseSlice4_subset_dilationBox4 hzb_slice
  have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
    rw [unitSphere2_sq_sum (sphereChart2_mem_unitSphere2 hy_c φ)]; exact one_ne_zero
  have hΓ₀_ne : Γ₀ ≠ 0 := (by dsimp [Γ₀]; positivity : 0 < Γ₀).ne'
  have hDDi : D_zb * D_zb⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D_zb
      (isUnit_iff_ne_zero.mpr (sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hzb_box))
  have hSSi : boostScaleMat4 r_star q * boostScaleMat4 r_star⁻¹ q = 1 :=
    boostScaleMat4_mul_inv hr_ne hq_nsq
  have hRRi : rotZMat4 (-φ) * rotZMat4 φ = 1 := rotZMat4_neg_mul φ
  have hAAi : meridianAdapterInvMat4 Γ₀ y * meridianAdapterMat4 Γ₀ y = 1 :=
    meridianAdapterInvMat4_mul hΓ₀_ne hy
  calc meridianAdapterInvMat4 Γ₀ y * rotZMat4 (-φ) * boostScaleMat4 r_star q * D_zb *
        (D_zb⁻¹ * boostScaleMat4 r_star⁻¹ q * rotZMat4 φ * meridianAdapterMat4 Γ₀ y)
      = meridianAdapterInvMat4 Γ₀ y * rotZMat4 (-φ) * boostScaleMat4 r_star q *
          (D_zb * D_zb⁻¹) * boostScaleMat4 r_star⁻¹ q * rotZMat4 φ *
          meridianAdapterMat4 Γ₀ y := by simp only [Matrix.mul_assoc]
    _ = meridianAdapterInvMat4 Γ₀ y * rotZMat4 (-φ) *
          (boostScaleMat4 r_star q * boostScaleMat4 r_star⁻¹ q) * rotZMat4 φ *
          meridianAdapterMat4 Γ₀ y := by rw [hDDi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = meridianAdapterInvMat4 Γ₀ y * (rotZMat4 (-φ) * rotZMat4 φ) *
          meridianAdapterMat4 Γ₀ y := by rw [hSSi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = meridianAdapterInvMat4 Γ₀ y * meridianAdapterMat4 Γ₀ y := by
          rw [hRRi, Matrix.mul_one]
    _ = 1 := hAAi

/-- Principal-symbol & pole-free first-order comparison on `dilationBaseSlice4`:
for `M_avg = P_mat * Gbar * P_matᵀ` (`P_mat = D_zb⁻¹ * boostScaleMat4 r_star⁻¹ q * rotZMat4 φ *
meridianAdapterMat4 Γ₀ y`), multiplying `∑ f, ∑ c, M_avg f c * pderiv4 f (pderiv4 c (G ∘ γ)) z_base`
by `μ_scale = Γ₀ / α_rr` reproduces `physicalVarSpherePhaseWaveOp4D W_i t y φ ψ` up to the
`SO(2)` spin commutator `W_i.wtp - W_i.wts` and `O(1)` multiples of `|W_i.wt|`, `|W_i.wy_norm|`,
and `|W_i.wp_norm|` (`0 sorry`). -/
private lemma principal_symbol_avg_invMetric_sub_waveOp_le
    {b b_ext : ℝ} (hb0 : b ≤ 0) (hb_ext : b + 1 / 2 < b_ext)
    (C : VarCoeffSphereWaveCoeffs b)
    {q_diff : ℝ → ℝ → ℝ}
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (F : ℝ → Vec3 → ℝ → ℝ)
    (hC2 : ContDiffOn ℝ 2 (fun p : DomVec3Phase => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (h_per : ∀ t' < b_ext, ∀ w ∈ openSphereShell3, ∀ ψ' : ℝ,
      F t' w (ψ' + 2 * Real.pi) = F t' w ψ')
    (h_mean : ∀ t' ≤ b, ∀ w ∈ unitSphere2,
      (∫ ψ' in (0 : ℝ)..(2 * Real.pi), F t' w ψ') = 0)
    (h_homog : ∀ t' < b_ext, ∀ w ∈ openSphereShell3, ∀ ψ' : ℝ,
      F t' (unitSphereProj3 w) ψ' = F t' w ψ')
    {a₀ C_chart M_spin : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart) (_hMspin : 0 ≤ M_spin)
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ)
    (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 / 4)
    (hq_eq : sphereGraphChart k σ_s ξ₁ ξ₂ = sphereChart2 y φ)
    {α_rr : ℝ} {Gbar P_mat : Matrix (Fin 4) (Fin 4) ℝ} {M_avg : Fin 4 → Fin 4 → ℝ}
    (hα_lo : (1 / 2 : ℝ) ≤ α_rr) (_hα_hi : α_rr ≤ 2)
    (hGb_symm : Gbar.IsSymm)
    (hGb00 : Gbar 0 0 = 0)
    (_hGb01 : Gbar 0 1 = 1 / (a₀ ^ 2 * (1 + y ^ 2)))
    (hGb02 : Gbar 0 2 = 0)
    (hGb03 : Gbar 0 3 = 0)
    (hGb11 : ((a₀ ^ 2 * (1 + y ^ 2)) / α_rr) * Gbar 1 1 = (C.σ_side * Real.exp t) ^ 2)
    (hGb_dr : ((a₀ ^ 2 * (1 + y ^ 2)) / α_rr) * (1 / (C.σ_side * Real.exp t)) *
      (-C.Ω_rot * Gbar 0 1 + Gbar 1 3) = varAxialDrift C t y)
    (hGb12 : ((a₀ ^ 2 * (1 + y ^ 2)) / α_rr) * (1 / (C.σ_side * Real.exp t)) * Gbar 1 2 =
      (1 - y ^ 2) * C.cty t y)
    (hGb22 : ((a₀ ^ 2 * (1 + y ^ 2)) / α_rr) * Gbar 2 2 = (1 - y ^ 2) * C.ayy t y)
    (hGb23 : ((a₀ ^ 2 * (1 + y ^ 2)) / α_rr) * Gbar 2 3 = (1 - y ^ 2) * C.ayp t y)
    (hGb33 : ((a₀ ^ 2 * (1 + y ^ 2)) / α_rr) * Gbar 3 3 = C.wp t y / (1 - y ^ 2))
    (hGb13_spin : |((a₀ ^ 2 * (1 + y ^ 2)) / α_rr) * (1 / (C.σ_side * Real.exp t)) * Gbar 1 3| ≤
      M_spin)
    (hQP :
      (meridianAdapterInvMat4 (a₀ ^ 2 * (1 + y ^ 2)) y * rotZMat4 (-φ) *
        boostScaleMat4 (C.σ_side * Real.exp t) (sphereChart2 y φ) *
        sphereGraphAdapterMat4 a₀ k σ_s (mkVec4 0 1 ξ₁ ξ₂)) * P_mat = 1)
    (hM_eq : ∀ f c : Fin 4, M_avg f c = (P_mat * Gbar * P_mat.transpose) f c)
    (hM_bd : ∀ f c : Fin 4, |M_avg f c| ≤ C_chart)
    (W_i : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (hWi_def : W_i = mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C F hb_ext
      isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
      hwp_decomp hqdiff_cont hC2 h_per h_mean) :
    let z_base := mkVec4 0 1 ξ₁ ξ₂
    let Γ₀ := a₀ ^ 2 * (1 + y ^ 2)
    let r_star := C.σ_side * Real.exp t
    let μ_scale := Γ₀ / α_rr
    let γ := dilationWaveCurve4 t ψ C.Ω_rot r_star k σ_s
    let G : DomVec3Phase → ℝ := fun p => F p.1 p.2.1 p.2.2
    |μ_scale * (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * pderiv4 f (pderiv4 c (G ∘ γ)) z_base) -
      physicalVarSpherePhaseWaveOp4D W_i t y φ ψ| ≤
      64 * a₀ ^ 2 * C_chart * |W_i.wt t y φ ψ| +
      2 * M_spin * |W_i.wtp t y φ ψ - W_i.wts t y φ ψ| +
      (512 * a₀ ^ 2 * C_chart + 10 * C.K_var) *
        (|W_i.wy_norm t y φ ψ| + |W_i.wp_norm t y φ ψ|) := by
  intro z_base Γ₀ r_star μ_scale γ G
  let D_zb := sphereGraphAdapterMat4 a₀ k σ_s z_base
  let q := sphereChart2 y φ
  have hy1 : -1 < y := hy.1
  have hy2 : y < 1 := hy.2
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy1.le, hy2.le⟩
  have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy_c
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith only [hy1, hy2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  have hs_le1 : s ≤ 1 := Real.sqrt_le_one.mpr (by have h := sq_nonneg y; linarith only [h])
  have hq_S2 : q ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_c φ
  have hσ_ne : C.σ_side ≠ 0 := by intro h0; have := C.hσ; rw [h0] at this; norm_num at this
  have hr_ne : r_star ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos t).ne'
  have hΓ₀_pos : 0 < Γ₀ := by dsimp [Γ₀]; positivity
  have hΓ₀_hi : Γ₀ ≤ 2 * a₀ ^ 2 := by
    have hy_sq : y ^ 2 ≤ 1 := by nlinarith only [hy1, hy2]
    dsimp [Γ₀]; have ha2 := sq_pos_of_pos ha₀; nlinarith only [ha2, hy_sq]
  have hα_pos : 0 < α_rr := by linarith only [hα_lo]
  have hμ_pos : 0 < μ_scale := div_pos hΓ₀_pos hα_pos
  have hμ_hi : μ_scale ≤ 4 * a₀ ^ 2 := by
    dsimp [μ_scale]
    rw [div_le_iff₀ hα_pos]
    have ha2 := sq_pos_of_pos ha₀
    nlinarith only [hΓ₀_hi, hα_lo, ha2]
  let p₀ : DomVec3Phase := (t, q, ψ)
  let V := dilationWaveTanVec4 C.Ω_rot r_star k σ_s ξ₁ ξ₂
  let V₂ := dilationWaveHessVec4 k σ_s ξ₁ ξ₂
  rcases pderiv2_comp_dilationWaveCurve4_decomp hb_ext hC2 h_homog ht hy_c φ ψ
    C.Ω_rot r_star k σ_s hξ hq_eq with ⟨_, hpd2_eq, hV2_bd⟩
  have hW_on1 := (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C F hb_ext
    isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
    hwp_decomp hqdiff_cont hC2 h_per h_mean ht).1 hy_c φ ψ
  have hW_on2 := (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C F hb_ext
    isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
    hwp_decomp hqdiff_cont hC2 h_per h_mean ht).2 hy φ ψ
  rw [← hWi_def] at hW_on1 hW_on2
  -- Step 1: Bound the V₂ lower-order sum from `pderiv2_comp_dilationWaveCurve4_decomp`
  have hpd2_eq' : ∀ f c : Fin 4,
      pderiv4 f (pderiv4 c (G ∘ γ)) z_base =
        fderiv ℝ (fderiv ℝ G) p₀ (V f) (V c) + fderiv ℝ G p₀ (V₂ f c) := hpd2_eq
  have hrem_V2 :
      |μ_scale * (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * pderiv4 f (pderiv4 c (G ∘ γ)) z_base) -
        μ_scale * (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * fderiv ℝ (fderiv ℝ G) p₀ (V f) (V c))| ≤
      64 * a₀ ^ 2 * C_chart * |W_i.wt t y φ ψ| +
      512 * a₀ ^ 2 * C_chart * (|W_i.wy_norm t y φ ψ| + |W_i.wp_norm t y φ ψ|) := by
    simp_rw [hpd2_eq', mul_add, Finset.sum_add_distrib]
    have hsub_eq :
        μ_scale * ((∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * fderiv ℝ (fderiv ℝ G) p₀ (V f) (V c)) +
          (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * fderiv ℝ G p₀ (V₂ f c))) -
        μ_scale * (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * fderiv ℝ (fderiv ℝ G) p₀ (V f) (V c)) =
        μ_scale * (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * fderiv ℝ G p₀ (V₂ f c)) := by ring
    rw [hsub_eq, abs_mul, abs_of_pos hμ_pos]
    set B_v2 : ℝ := |W_i.wt t y φ ψ| + 8 * (|W_i.wy_norm t y φ ψ| + |W_i.wp_norm t y φ ψ|)
    have hsum16 :
        |∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * fderiv ℝ G p₀ (V₂ f c)| ≤
          16 * C_chart * B_v2 := by
      calc |∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * fderiv ℝ G p₀ (V₂ f c)|
          ≤ ∑ _f : Fin 4, ∑ _c : Fin 4, C_chart * B_v2 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
            rw [abs_mul]
            refine mul_le_mul (hM_bd f c) ?_ (abs_nonneg _) (le_trans zero_le_one hCc)
            dsimp [B_v2]
            rw [hW_on1.2.1, hW_on1.2.2.2.1, hW_on1.2.2.2.2]
            exact hV2_bd f c
        _ = 16 * C_chart * B_v2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat]
            ring
    have hm := mul_le_mul hμ_hi hsum16 (abs_nonneg _) (by positivity)
    dsimp [B_v2] at hm
    linarith only [hm]
  -- Step 2: Inverse adapter matrix `Q_mat` with `Q_mat * P_mat = 1` and `V c = ∑ m, Q_mat m c • X_vec m`
  let Q_mat : Matrix (Fin 4) (Fin 4) ℝ :=
    meridianAdapterInvMat4 Γ₀ y * rotZMat4 (-φ) * boostScaleMat4 r_star q * D_zb
  have hQP' : Q_mat * P_mat = 1 := hQP
  let X_vec := meridianWaveBasisVec4 C.Ω_rot r_star y φ
  have hV_eq_QX : ∀ c : Fin 4, V c = ∑ m : Fin 4, Q_mat m c • X_vec m :=
    dilationWaveTanVec4_eq_Q_mul_X ha₀ hr_ne hy k σ_s hξ hq_eq
  -- Step 3: Contract `M_avg = P_mat * Gbar * P_matᵀ` against `B_H (V f) (V c)`
  let B_H := fderiv ℝ (fderiv ℝ G) p₀
  have hB_contract :
      (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * B_H (V f) (V c)) =
        ∑ a : Fin 4, ∑ b : Fin 4, Gbar a b * B_H (X_vec a) (X_vec b) := by
    have hB_bilin : ∀ f c : Fin 4,
        B_H (V f) (V c) =
          ∑ m : Fin 4, ∑ n : Fin 4, Q_mat m f * Q_mat n c * B_H (X_vec m) (X_vec n) := by
      intro f c
      calc B_H (V f) (V c)
          = (∑ m : Fin 4, Q_mat m f • B_H (X_vec m)) (V c) := by
              rw [hV_eq_QX f, map_sum]; simp only [map_smul]
        _ = ∑ m : Fin 4, Q_mat m f * (B_H (X_vec m) (V c)) := by
              simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
        _ = ∑ m : Fin 4, Q_mat m f * (∑ n : Fin 4, Q_mat n c * B_H (X_vec m) (X_vec n)) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [hV_eq_QX c, map_sum]; simp only [map_smul, smul_eq_mul]
        _ = ∑ m : Fin 4, ∑ n : Fin 4, Q_mat m f * Q_mat n c * B_H (X_vec m) (X_vec n) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => (mul_assoc _ _ _).symm
    have hM_entry : ∀ f c : Fin 4,
        M_avg f c = ∑ a : Fin 4, ∑ b : Fin 4, P_mat f a * Gbar a b * P_mat c b := by
      intro f c
      rw [hM_eq f c, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hM_entry, hB_bilin]
    have hQP_entry : ∀ m a : Fin 4, ∑ f : Fin 4, P_mat f a * Q_mat m f = if m = a then 1 else 0 := by
      intro m a
      calc ∑ f : Fin 4, P_mat f a * Q_mat m f
          = ∑ f : Fin 4, Q_mat m f * P_mat f a := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = (Q_mat * P_mat) m a := Matrix.mul_apply.symm
        _ = if m = a then 1 else 0 := by rw [hQP', Matrix.one_apply]
    trans (∑ a : Fin 4, ∑ b : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
      (∑ f : Fin 4, P_mat f a * Q_mat m f) * (∑ c : Fin 4, P_mat c b * Q_mat n c) *
        (Gbar a b * B_H (X_vec m) (X_vec n)))
    · let e24 : (Fin 4 × Fin 4) × (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
          (Fin 4 × Fin 4 × Fin 4 × Fin 4) × (Fin 4 × Fin 4) := Equiv.prodComm _ _
      trans (∑ f : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        (P_mat f a * Q_mat m f) * (P_mat c b * Q_mat n c) *
          (Gbar a b * B_H (X_vec m) (X_vec n)))
      · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
      · trans (∑ a : Fin 4, ∑ b : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, ∑ f : Fin 4, ∑ c : Fin 4,
          (P_mat f a * Q_mat m f) * (P_mat c b * Q_mat n c) *
            (Gbar a b * B_H (X_vec m) (X_vec n)))
        · have hs := e24.sum_comp (fun p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
            (P_mat p.2.1 p.1.1 * Q_mat p.1.2.2.1 p.2.1) *
              (P_mat p.2.2 p.1.2.1 * Q_mat p.1.2.2.2 p.2.2) *
              (Gbar p.1.1 p.1.2.1 * B_H (X_vec p.1.2.2.1) (X_vec p.1.2.2.2)))
          dsimp only [e24, Equiv.prodComm_apply, Prod.swap] at hs
          simpa only [Fintype.sum_prod_type] using hs
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          symm; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    · simp_rw [hQP_entry]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Step 4: Match `μ_scale * ∑ a, ∑ b, Gbar a b * B_H (X_vec a) (X_vec b)` against `physicalVarSpherePhaseWaveOp4D`
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hOpenDom : IsOpen Dom := isOpen_Iio.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have ht_lt : t < b_ext := lt_of_le_of_lt ht (by linarith only [hb_ext])
  have hp₀_dom : p₀ ∈ Dom := ⟨ht_lt, unitSphere2_subset_openSphereShell3 hq_S2, trivial⟩
  have hB_symm : ∀ u v : DomVec3Phase, B_H u v = B_H v u := fun u v =>
    (hC2.contDiffAt (hOpenDom.mem_nhds hp₀_dom)).isSymmSndFDerivAt (by norm_num) u v
  have hGb_symm_entry : ∀ a b : Fin 4, Gbar b a = Gbar a b := fun a b => by
    have h1 := congr_fun (congr_fun hGb_symm a) b
    simpa [Matrix.transpose_apply] using h1
  -- Express each `B_H (X_vec a) (X_vec b)` in terms of `W_i` fields
  have hx0_eq : X_vec 0 = (-C.Ω_rot) • ((0 : ℝ), (0 : Vec3), (1 : ℝ)) := by
    change meridianWaveBasisVec4 C.Ω_rot r_star y φ 0 = _
    ext <;> simp [meridianWaveBasisVec4]
  have hx1_eq : X_vec 1 = r_star⁻¹ • ((1 : ℝ), (0 : Vec3), (0 : ℝ)) := by
    change meridianWaveBasisVec4 C.Ω_rot r_star y φ 1 = _
    ext <;> simp [meridianWaveBasisVec4]
  have hx2_eq : X_vec 2 = (1 / s) • ((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ)) := by
    change ((0 : ℝ), sphereChartDy3 y φ, (0 : ℝ)) = _
    unfold sphereChartDy3 sphereMeridianVec3
    rw [hcl]; ext <;> simp [s]
  have hx3_dp : X_vec 3 = ((0 : ℝ), sphereChartDphi3 y φ, (0 : ℝ)) := rfl
  have hx3_ep : X_vec 3 = s • ((0 : ℝ), sphereAzimuthVec3 φ, (0 : ℝ)) := by
    change ((0 : ℝ), sphereChartDphi3 y φ, (0 : ℝ)) = _
    unfold sphereChartDphi3
    ext <;> simp [s]
  have hB11 : B_H (X_vec 1) (X_vec 1) = (r_star⁻¹) ^ 2 * W_i.wtt t y φ ψ := by
    rw [hx1_eq, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      ← hW_on2.2.2.1]; ring
  have hB01 : B_H (X_vec 0) (X_vec 1) = (-C.Ω_rot * r_star⁻¹) * W_i.wts t y φ ψ := by
    rw [hB_symm (X_vec 0) (X_vec 1), hx1_eq, hx0_eq, map_smul, map_smul,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← hW_on2.2.2.2.1]; ring
  have hB12 : B_H (X_vec 1) (X_vec 2) = (r_star⁻¹ / s) * W_i.wty_norm t y φ ψ := by
    rw [hx1_eq, hx2_eq, map_smul, map_smul, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, ← hW_on2.2.2.2.2.1]; ring
  have hwtp_val : W_i.wtp t y φ ψ = B_H (1, 0, 0) (0, sphereChartDphi3 y φ, 0) := by
    have hc := (clampUpperC2_properties b).2 t ht
    have hq_cl := sphereChartClamped2_eq_of_mem hy_c φ
    have hdp_cl : sphereChartClampedDphi3 y φ = sphereChartDphi3 y φ := by
      unfold sphereChartClampedDphi3 sphereChartDphi3; rw [hcl]
    have hwtp_raw : W_i.wtp t y φ ψ =
        clampUpperC2Deriv b t *
          fderiv ℝ (fderiv ℝ G) (clampUpperC2 b t, sphereChartClamped2 y φ, ψ)
            lift4Et (0, sphereChartClampedDphi3 y φ, 0) := by
      rw [hWi_def]; rfl
    rw [hwtp_raw]
    dsimp only [lift4Et, B_H, p₀, q]
    rw [hc.1, hc.2.1, hq_cl, hdp_cl, one_mul]
  have hB13 : B_H (X_vec 1) (X_vec 3) = r_star⁻¹ * W_i.wtp t y φ ψ := by
    rw [hx1_eq, hx3_dp, map_smul, _root_.smul_apply, smul_eq_mul, ← hwtp_val]
  have hB22 : B_H (X_vec 2) (X_vec 2) =
      (1 / (1 - y ^ 2)) * B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) := by
    rw [hx2_eq, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      ← hs_sq]; field_simp [hs_ne]
  have hB23 : B_H (X_vec 2) (X_vec 3) =
      B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0) := by
    rw [hx2_eq, hx3_ep, map_smul, map_smul, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul]; field_simp [hs_ne]
  have hB33_split :
      (C.wp t y / (1 - y ^ 2)) * B_H (X_vec 3) (X_vec 3) =
        C.ayy t y * B_H (0, sphereAzimuthVec3 φ, 0) (0, sphereAzimuthVec3 φ, 0) +
        q_diff t y * B_H (0, sphereChartDphi3 y φ, 0) (0, sphereChartDphi3 y φ, 0) := by
    have h1 : (1 / (1 - y ^ 2)) *
        B_H (0, sphereChartDphi3 y φ, 0) (0, sphereChartDphi3 y φ, 0) =
        B_H (0, sphereAzimuthVec3 φ, 0) (0, sphereAzimuthVec3 φ, 0) := by
      rw [← hx3_dp, hx3_ep, map_smul, map_smul, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, ← hs_sq]
      field_simp [hs_ne]
    rw [hwp_decomp t y, hx3_dp]
    have h2 : (C.ayy t y + (1 - y ^ 2) * q_diff t y) / (1 - y ^ 2) =
        C.ayy t y * (1 / (1 - y ^ 2)) + q_diff t y := by
      field_simp [hy2_pos.ne']
    rw [h2]; linear_combination (C.ayy t y) * h1
  -- Expand `W_i.ang_div t y φ ψ` directly from `lift4AngDiv` (pole-free!)
  have hrad_zero := (fderiv_vec3_homog_le hC2 h_homog ht_lt hy_c φ ψ).1
  have hang_polefree :
      W_i.ang_div t y φ ψ =
        C.ayy t y *
          (B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) +
           B_H (0, sphereAzimuthVec3 φ, 0) (0, sphereAzimuthVec3 φ, 0)) +
        2 * (1 - y ^ 2) * C.ayp t y *
          B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0) +
        q_diff t y *
          B_H (0, sphereChartDphi3 y φ, 0) (0, sphereChartDphi3 y φ, 0) +
        (s * C.ayy_y t y * W_i.wy_norm t y φ ψ +
         (-4 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * s * W_i.wp_norm t y φ ψ +
         q_diff t y * fderiv ℝ G p₀ (0, sphereChartDpp3 y φ, 0)) := by
    have hc := (clampUpperC2_properties b).2 t ht
    have hq_cl := sphereChartClamped2_eq_of_mem hy_c φ
    have hdp_cl : sphereChartClampedDphi3 y φ = sphereChartDphi3 y φ := by
      unfold sphereChartClampedDphi3 sphereChartDphi3; rw [hcl]
    have hdpp_cl : sphereChartClampedDphi2_3 y φ = sphereChartDpp3 y φ := by
      unfold sphereChartClampedDphi2_3 sphereChartDpp3; rw [hcl]
    have hwp_n : fderiv ℝ G p₀ (0, sphereChartDphi3 y φ, 0) = s * W_i.wp_norm t y φ ψ := by
      rw [← hx3_dp, hx3_ep, map_smul, smul_eq_mul, ← hW_on1.2.2.2.2]
    have hang_raw : W_i.ang_div t y φ ψ = lift4AngDiv C G q_diff t y φ ψ := by
      rw [hWi_def]; rfl
    rw [hang_raw]
    unfold lift4AngDiv
    dsimp only
    rw [hc.1, hq_cl, hdp_cl, hdpp_cl]
    change C.ayy t y *
        (B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) +
         B_H (0, sphereAzimuthVec3 φ, 0) (0, sphereAzimuthVec3 φ, 0) -
         2 * fderiv ℝ G (t, q, ψ) (0, q, 0)) +
      s * C.ayy_y t y * fderiv ℝ G p₀ (0, sphereMeridianVec3 y φ, 0) +
      (-2 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) *
        fderiv ℝ G p₀ (0, sphereChartDphi3 y φ, 0) +
      2 * C.ayp t y *
        ((1 - y ^ 2) * B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0) -
         y * fderiv ℝ G p₀ (0, sphereChartDphi3 y φ, 0)) +
      q_diff t y *
        (B_H (0, sphereChartDphi3 y φ, 0) (0, sphereChartDphi3 y φ, 0) +
         fderiv ℝ G p₀ (0, sphereChartDpp3 y φ, 0)) = _
    rw [hrad_zero, ← hW_on1.2.2.2.1, hwp_n]
    ring
  have hmain_diff :
      μ_scale * (∑ a : Fin 4, ∑ b : Fin 4, Gbar a b * B_H (X_vec a) (X_vec b)) -
        physicalVarSpherePhaseWaveOp4D W_i t y φ ψ =
      2 * (μ_scale * (1 / r_star) * Gbar 1 3) * (W_i.wtp t y φ ψ - W_i.wts t y φ ψ) -
      (s * C.ayy_y t y * W_i.wy_norm t y φ ψ +
       (-4 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * s * W_i.wp_norm t y φ ψ +
       q_diff t y * fderiv ℝ G p₀ (0, sphereChartDpp3 y φ, 0)) := by
    simp only [Fin.sum_univ_four]
    rw [hGb_symm_entry 0 1, hGb_symm_entry 0 2, hGb_symm_entry 0 3,
        hGb_symm_entry 1 2, hGb_symm_entry 1 3, hGb_symm_entry 2 3,
        hB_symm (X_vec 1) (X_vec 0), hB_symm (X_vec 2) (X_vec 1),
        hB_symm (X_vec 3) (X_vec 1), hB_symm (X_vec 3) (X_vec 2),
        hGb00, hGb02, hGb03]
    simp only [zero_mul, add_zero, zero_add, Fin.isValue]
    rw [hB01, hB11, hB12, hB13, hB22, hB23]
    unfold physicalVarSpherePhaseWaveOp4D
    rw [hang_polefree]
    have ht_wtt : μ_scale * (Gbar 1 1 * ((r_star⁻¹) ^ 2 * W_i.wtt t y φ ψ)) =
        W_i.wtt t y φ ψ := by
      calc μ_scale * (Gbar 1 1 * ((r_star⁻¹) ^ 2 * W_i.wtt t y φ ψ))
          = (μ_scale * Gbar 1 1) * (r_star⁻¹) ^ 2 * W_i.wtt t y φ ψ := by ring
        _ = r_star ^ 2 * (r_star⁻¹) ^ 2 * W_i.wtt t y φ ψ := by
              dsimp [μ_scale, Γ₀, r_star]; rw [hGb11]
        _ = W_i.wtt t y φ ψ := by field_simp [hr_ne]
    have ht_wty : 2 * μ_scale * (Gbar 1 2 * ((r_star⁻¹ / s) * W_i.wty_norm t y φ ψ)) =
        2 * s * C.cty t y * W_i.wty_norm t y φ ψ := by
      have h12 : μ_scale * (1 / r_star) * Gbar 1 2 = s ^ 2 * C.cty t y := by
        rw [hs_sq]; exact hGb12
      calc 2 * μ_scale * (Gbar 1 2 * ((r_star⁻¹ / s) * W_i.wty_norm t y φ ψ))
          = 2 * (μ_scale * (1 / r_star) * Gbar 1 2) * (1 / s) * W_i.wty_norm t y φ ψ := by
              field_simp [hr_ne, hs_ne]
        _ = 2 * (s ^ 2 * C.cty t y) * (1 / s) * W_i.wty_norm t y φ ψ := by rw [h12]
        _ = 2 * s * C.cty t y * W_i.wty_norm t y φ ψ := by field_simp [hs_ne]
    have ht_22 : μ_scale * (Gbar 2 2 *
        ((1 / (1 - y ^ 2)) *
          B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0))) =
        C.ayy t y * B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) := by
      calc μ_scale * (Gbar 2 2 *
            ((1 / (1 - y ^ 2)) *
              B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0)))
          = (μ_scale * Gbar 2 2) * (1 / (1 - y ^ 2)) *
              B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) := by ring
        _ = ((1 - y ^ 2) * C.ayy t y) * (1 / (1 - y ^ 2)) *
              B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) := by
              dsimp [μ_scale, Γ₀]; rw [hGb22]
        _ = C.ayy t y * B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) := by
              field_simp [hy2_pos.ne']
    have ht_23 : 2 * μ_scale * (Gbar 2 3 *
        B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0)) =
        2 * (1 - y ^ 2) * C.ayp t y *
          B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0) := by
      calc 2 * μ_scale * (Gbar 2 3 *
            B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0))
          = 2 * (μ_scale * Gbar 2 3) *
              B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0) := by ring
        _ = 2 * (1 - y ^ 2) * C.ayp t y *
              B_H (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0) := by
              dsimp [μ_scale, Γ₀]; rw [hGb23]; ring
    have ht_33 : μ_scale * (Gbar 3 3 * B_H (X_vec 3) (X_vec 3)) =
        C.ayy t y * B_H (0, sphereAzimuthVec3 φ, 0) (0, sphereAzimuthVec3 φ, 0) +
        q_diff t y * B_H (0, sphereChartDphi3 y φ, 0) (0, sphereChartDphi3 y φ, 0) := by
      calc μ_scale * (Gbar 3 3 * B_H (X_vec 3) (X_vec 3))
          = (μ_scale * Gbar 3 3) * B_H (X_vec 3) (X_vec 3) := by ring
        _ = (C.wp t y / (1 - y ^ 2)) * B_H (X_vec 3) (X_vec 3) := by
              dsimp [μ_scale, Γ₀]; rw [hGb33]
        _ = _ := hB33_split
    have ht_drift :
        2 * μ_scale * (Gbar 0 1 * ((-C.Ω_rot * r_star⁻¹) * W_i.wts t y φ ψ)) +
          2 * μ_scale * (Gbar 1 3 * (r_star⁻¹ * W_i.wtp t y φ ψ)) =
        2 * varAxialDrift C t y * W_i.wts t y φ ψ +
          2 * (μ_scale * (1 / r_star) * Gbar 1 3) * (W_i.wtp t y φ ψ - W_i.wts t y φ ψ) := by
      have hdr : μ_scale * (1 / r_star) * (-C.Ω_rot * Gbar 0 1 + Gbar 1 3) = varAxialDrift C t y :=
        hGb_dr
      rw [← hdr]
      field_simp [hr_ne]; ring
    linear_combination
      ht_wtt + ht_wty + ht_22 + ht_23 + ht_33 + ht_drift
  -- Step 5: Bound the remaining spin commutator and pole-free first-order angular terms
  have hexp_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (le_trans ht hb0)
  have hKv_nn : 0 ≤ C.K_var := le_trans zero_le_one C.hKv
  have hayy_y_bd : |C.ayy_y t y| ≤ C.K_var := (C.bds_ayy t ht y hy_c).2.2.2
  have hayp_bd : |C.ayp t y| ≤ C.K_var :=
    ((C.bds_ayp t ht y hy_c).1).trans (mul_le_of_le_one_right hKv_nn hexp_le1)
  have hayp_y_bd : |C.ayp_y t y| ≤ C.K_var :=
    ((C.bds_ayp t ht y hy_c).2.2).trans (mul_le_of_le_one_right hKv_nn hexp_le1)
  have hqd_bd : |q_diff t y| ≤ 2 * C.K_var := abs_q_diff_le_two_K_var C hwp_decomp ht hy
  have hdpp_bd : |fderiv ℝ G p₀ (0, sphereChartDpp3 y φ, 0)| ≤
      2 * (|W_i.wy_norm t y φ ψ| + |W_i.wp_norm t y φ ψ|) := by
    have h1 := (fderiv_vec3_homog_le hC2 h_homog ht_lt hy_c φ ψ).2 (sphereChartDpp3 y φ)
    rw [← hW_on1.2.2.2.1, ← hW_on1.2.2.2.2] at h1
    refine h1.trans ?_
    have hsum : |sphereChartDpp3 y φ 0| + |sphereChartDpp3 y φ 1| + |sphereChartDpp3 y φ 2| ≤ 2 := by
      unfold sphereChartDpp3
      simp only [mkVec3_zero, mkVec3_one, mkVec3_two, abs_zero, add_zero]
      have c1 : |-Real.sqrt (1 - y ^ 2) * Real.cos φ| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        simpa using mul_le_mul hs_le1 (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
      have c2 : |-Real.sqrt (1 - y ^ 2) * Real.sin φ| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        simpa using mul_le_mul hs_le1 (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
      linarith only [c1, c2]
    exact mul_le_mul_of_nonneg_right hsum (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hrem_ang :
      |s * C.ayy_y t y * W_i.wy_norm t y φ ψ +
        (-4 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * s * W_i.wp_norm t y φ ψ +
        q_diff t y * fderiv ℝ G p₀ (0, sphereChartDpp3 y φ, 0)| ≤
      10 * C.K_var * (|W_i.wy_norm t y φ ψ| + |W_i.wp_norm t y φ ψ|) := by
    have b1 : |s * C.ayy_y t y * W_i.wy_norm t y φ ψ| ≤ C.K_var * |W_i.wy_norm t y φ ψ| := by
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      have m1 : s * |C.ayy_y t y| ≤ 1 * C.K_var :=
        mul_le_mul hs_le1 hayy_y_bd (abs_nonneg _) zero_le_one
      simpa using mul_le_mul_of_nonneg_right m1 (abs_nonneg _)
    have b2 : |(-4 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * s * W_i.wp_norm t y φ ψ| ≤
        5 * C.K_var * |W_i.wp_norm t y φ ψ| := by
      have hy_abs : |y| ≤ 1 := abs_le.mpr hy_c
      have hy2_le1 : |1 - y ^ 2| ≤ 1 := by
        rw [abs_of_pos hy2_pos]; have hsq := sq_nonneg y; linarith only [hsq]
      have hcoef : |-4 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y| ≤ 5 * C.K_var := by
        refine (abs_add_le _ _).trans ?_
        have c1 : |-4 * y * C.ayp t y| ≤ 4 * C.K_var := by
          rw [abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
          have p1 : |y| * |C.ayp t y| ≤ 1 * C.K_var :=
            mul_le_mul hy_abs hayp_bd (abs_nonneg _) zero_le_one
          linarith only [p1]
        have c2 : |(1 - y ^ 2) * C.ayp_y t y| ≤ C.K_var := by
          rw [abs_mul]
          simpa using mul_le_mul hy2_le1 hayp_y_bd (abs_nonneg _) zero_le_one
        linarith only [c1, c2]
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      have m1 : |-4 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y| * s ≤ (5 * C.K_var) * 1 :=
        mul_le_mul hcoef hs_le1 hs_pos.le (by positivity)
      simpa using mul_le_mul_of_nonneg_right m1 (abs_nonneg _)
    have b3 : |q_diff t y * fderiv ℝ G p₀ (0, sphereChartDpp3 y φ, 0)| ≤
        4 * C.K_var * (|W_i.wy_norm t y φ ψ| + |W_i.wp_norm t y φ ψ|) := by
      rw [abs_mul]
      calc |q_diff t y| * |fderiv ℝ G p₀ (0, sphereChartDpp3 y φ, 0)|
          ≤ (2 * C.K_var) * (2 * (|W_i.wy_norm t y φ ψ| + |W_i.wp_norm t y φ ψ|)) :=
            mul_le_mul hqd_bd hdpp_bd (abs_nonneg _) (by positivity)
        _ = 4 * C.K_var * (|W_i.wy_norm t y φ ψ| + |W_i.wp_norm t y φ ψ|) := by ring
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hwy_nn : 0 ≤ C.K_var * |W_i.wy_norm t y φ ψ| := by positivity
    have hwp_nn : 0 ≤ C.K_var * |W_i.wp_norm t y φ ψ| := by positivity
    linarith only [b1, b2, b3, hwy_nn, hwp_nn]
  have hspin_bd :
      |2 * (μ_scale * (1 / r_star) * Gbar 1 3) * (W_i.wtp t y φ ψ - W_i.wts t y φ ψ)| ≤
        2 * M_spin * |W_i.wtp t y φ ψ - W_i.wts t y φ ψ| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGb13_spin (by norm_num)) (abs_nonneg _)
  have hsplit_tot :
      μ_scale * (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * pderiv4 f (pderiv4 c (G ∘ γ)) z_base) -
        physicalVarSpherePhaseWaveOp4D W_i t y φ ψ =
      (μ_scale * (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * pderiv4 f (pderiv4 c (G ∘ γ)) z_base) -
        μ_scale * (∑ f : Fin 4, ∑ c : Fin 4, M_avg f c * B_H (V f) (V c))) +
      (μ_scale * (∑ a : Fin 4, ∑ b : Fin 4, Gbar a b * B_H (X_vec a) (X_vec b)) -
        physicalVarSpherePhaseWaveOp4D W_i t y φ ψ) := by
    rw [hB_contract]; ring
  rw [hsplit_tot, hmain_diff]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_sub _ _)).trans ?_)
  have s_tot := add_le_add hrem_V2 (add_le_add hspin_bd hrem_ang)
  linarith only [s_tot]

end TruthMines.RotatingDegenerateHawkingRigidity
