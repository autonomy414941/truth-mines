/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HamiltonianDilutionImpossibility.Statement
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.InterpolationVariational

/-!
# Unified General-Graph `2`-Local Block Hamiltonians and Spectral Overlap Separation

This module establishes:
1. Rectangular and square `L²`-operator-norm bounds (`l2_opNorm_mulVec_sq_le`,
   `l2_opNorm_le_of_mulVec_sq`, `l2_opNorm_isometry_le_one`, `l2_opNorm_spinLift_le`),
   `gap_and_quasiGroundspace_of_operator_lower_bound`, and the `M₀(n)`-term trivial
   self-simulation witness `self_simulation_of_quasiGroundspace`.
2. For any vertex count `K ≥ 2` and any edge set `E ⊆ powersetCard 2 univ` with no isolated
   vertices, a `2`-local `K`-qubit Hamiltonian `graphBlockHam K E` with `|E|` genuine two-site
   bounded-norm interaction terms (`HasStrengthBound 1`), unique real unit ground state
   `graphBlockGroundVec K E`, operator gap `H_E - λ₀ I ≽ (1 / 5) (I - |g_E⟩⟨g_E|)`, and
   pairwise inner-product upper bound `‖star g_E ⬝ᵥ g_{E'}‖ ≤ 1 - 1 / 2000000` whenever
   `E.card = E'.card` and `2 * (E ∩ E').card ≤ E.card`.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator ComplexOrder

namespace TruthMines.Results.HamiltonianDilutionImpossibility

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

/-! ## Section 1: `L²` operator-norm and positive-semidefinite utilities -/

/-- Squared Euclidean norm `∑ b, ‖v b‖^2` equals `‖WithLp.toLp 2 v‖^2`. -/
lemma sum_norm_sq_eq_toLp_norm_sq {B : Type*} [Fintype B] (v : B → ℂ) :
    (∑ b : B, ‖v b‖ ^ 2) = ‖WithLp.toLp 2 v‖ ^ 2 := by
  simpa only [vectorNormSq] using (Kitaev.vectorNormSq_eq_norm v)

/-- `‖A *ᵥ v‖₂² ≤ ‖A‖² · ‖v‖₂²` for any rectangular matrix `A` under `Matrix.Norms.L2Operator`. -/
lemma l2_opNorm_mulVec_sq_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) (v : β → ℂ) :
    (∑ a : α, ‖(A *ᵥ v) a‖ ^ 2) ≤ ‖A‖ ^ 2 * (∑ b : β, ‖v b‖ ^ 2) := by
  rw [sum_norm_sq_eq_toLp_norm_sq, sum_norm_sq_eq_toLp_norm_sq, ← mul_pow]
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Pointwise `ℓ²` `mulVec` bound implies `L²` operator-norm bound `‖A‖ ≤ C`. -/
lemma l2_opNorm_le_of_mulVec_sq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : β → ℂ, (∑ a : α, ‖(A *ᵥ v) a‖ ^ 2) ≤ C ^ 2 * (∑ b : β, ‖v b‖ ^ 2)) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hx := h x.ofLp
  have hLHS : (∑ a : α, ‖(A *ᵥ x.ofLp) a‖ ^ 2) =
      ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x‖ ^ 2 :=
    sum_norm_sq_eq_toLp_norm_sq (A *ᵥ x.ofLp)
  have hRHS : (∑ b : β, ‖x.ofLp b‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [sum_norm_sq_eq_toLp_norm_sq, WithLp.toLp_ofLp]
  rw [hLHS, hRHS, ← mul_pow] at hx
  have hmul : 0 ≤ C * ‖x‖ := mul_nonneg hC (norm_nonneg x)
  rw [sq, sq] at hx
  exact nonneg_le_nonneg_of_sq_le_sq hmul hx

/-- Rectangular product operator-norm submultiplicativity `‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
lemma l2_opNorm_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine l2_opNorm_le_of_mulVec_sq (A * B) (mul_nonneg (norm_nonneg A) (norm_nonneg B)) fun v => ?_
  rw [← Matrix.mulVec_mulVec]
  calc (∑ a : α, ‖(A *ᵥ (B *ᵥ v)) a‖ ^ 2)
      ≤ ‖A‖ ^ 2 * (∑ b : β, ‖(B *ᵥ v) b‖ ^ 2) := l2_opNorm_mulVec_sq_le A (B *ᵥ v)
    _ ≤ ‖A‖ ^ 2 * (‖B‖ ^ 2 * (∑ c : γ, ‖v c‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_mulVec_sq_le B v) (sq_nonneg _)
    _ = (‖A‖ * ‖B‖) ^ 2 * (∑ c : γ, ‖v c‖ ^ 2) := by ring

/-- Cauchy–Schwarz bound `‖star u ⬝ᵥ v‖ ≤ √(∑ ‖u‖²) · √(∑ ‖v‖²)`. -/
lemma norm_dotProduct_le {α : Type*} [Fintype α] (u v : α → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ Real.sqrt (∑ a : α, ‖u a‖ ^ 2) * Real.sqrt (∑ a : α, ‖v a‖ ^ 2) := by
  have h1 : star u ⬝ᵥ v = @inner ℂ (EuclideanSpace ℂ α) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
    simpa only [Kitaev.overlap] using (Kitaev.overlap_eq_inner u v)
  rw [h1, sum_norm_sq_eq_toLp_norm_sq, sum_norm_sq_eq_toLp_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Bilinear form bound `‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ ‖A‖ · √(∑ ‖u‖²) · √(∑ ‖v‖²)`. -/
lemma norm_dotProduct_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) (u : α → ℂ) (v : β → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤
      ‖A‖ * Real.sqrt (∑ a : α, ‖u a‖ ^ 2) * Real.sqrt (∑ b : β, ‖v b‖ ^ 2) := by
  calc ‖star u ⬝ᵥ (A *ᵥ v)‖
      ≤ Real.sqrt (∑ a : α, ‖u a‖ ^ 2) * Real.sqrt (∑ a : α, ‖(A *ᵥ v) a‖ ^ 2) :=
        norm_dotProduct_le u (A *ᵥ v)
    _ ≤ Real.sqrt (∑ a : α, ‖u a‖ ^ 2) *
          Real.sqrt (‖A‖ ^ 2 * (∑ b : β, ‖v b‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (l2_opNorm_mulVec_sq_le A v))
          (Real.sqrt_nonneg _)
    _ = ‖A‖ * Real.sqrt (∑ a : α, ‖u a‖ ^ 2) * Real.sqrt (∑ b : β, ‖v b‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg A)]
        ring

private lemma l2_opNorm_conjTranspose_le {γ δ : Type*} [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ] (M : Matrix γ δ ℂ) :
    ‖Mᴴ‖ ≤ ‖M‖ := by
  refine l2_opNorm_le_of_mulVec_sq Mᴴ (norm_nonneg M) fun u => ?_
  let S : ℝ := ∑ d : δ, ‖(Mᴴ *ᵥ u) d‖ ^ 2
  change S ≤ ‖M‖ ^ 2 * ∑ c : γ, ‖u c‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases h0 : S = 0
  · rw [h0]; positivity
  · have hpos : 0 < Real.sqrt S := Real.sqrt_pos.mpr (lt_of_le_of_ne hS_nn (Ne.symm h0))
    have hdot : star (Mᴴ *ᵥ u) ⬝ᵥ (Mᴴ *ᵥ u) = star u ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ u)) := by
      let w := Mᴴ *ᵥ u
      change star (Mᴴ *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (M *ᵥ w)
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have hnorm : S = ‖star (Mᴴ *ᵥ u) ⬝ᵥ (Mᴴ *ᵥ u)‖ := by
      have hs : star (Mᴴ *ᵥ u) ⬝ᵥ (Mᴴ *ᵥ u) = (S : ℂ) := by
        simpa only [S, Kitaev.overlap, Kitaev.vectorNormSq] using (Kitaev.overlap_self (Mᴴ *ᵥ u))
      rw [hs, Complex.norm_real, Real.norm_of_nonneg hS_nn]
    have hcs : S ≤ ‖M‖ * Real.sqrt (∑ c : γ, ‖u c‖ ^ 2) * Real.sqrt S := by
      have h1 := norm_dotProduct_mulVec_le M u (Mᴴ *ᵥ u)
      rwa [← hdot, ← hnorm] at h1
    have h1 : Real.sqrt S ≤ ‖M‖ * Real.sqrt (∑ c : γ, ‖u c‖ ^ 2) := by
      have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_nn
      nlinarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hS_nn, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2

/-- Rectangular conjugate-transpose norm invariance `‖Aᴴ‖ = ‖A‖`. -/
lemma l2_opNorm_conjTranspose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℂ) :
    ‖Aᴴ‖ = ‖A‖ :=
  le_antisymm (l2_opNorm_conjTranspose_le A)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using l2_opNorm_conjTranspose_le Aᴴ)

/-- Any isometry matrix `V` (`Vᴴ * V = 1`) has operator norm `‖V‖ ≤ 1`. -/
lemma l2_opNorm_isometry_le_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {V : Matrix α β ℂ} (hV : IsIsometryMatrix V) :
    ‖V‖ ≤ 1 := by
  refine l2_opNorm_le_of_mulVec_sq V zero_le_one fun v => ?_
  have h1 : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV, Matrix.vecMul_one]
  have ha : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = ((∑ a : α, ‖(V *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Kitaev.overlap, Kitaev.vectorNormSq] using (Kitaev.overlap_self (V *ᵥ v))
  have hb : star v ⬝ᵥ v = ((∑ b : β, ‖v b‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Kitaev.overlap, Kitaev.vectorNormSq] using (Kitaev.overlap_self v)
  have h3 : (∑ a : α, ‖(V *ᵥ v) a‖ ^ 2) = ∑ b : β, ‖v b‖ ^ 2 :=
    Complex.ofReal_injective (ha.symm.trans (h1.trans hb))
  linarith

/-- Any Hermitian projector `P` has operator norm `‖P‖ ≤ 1`. -/
lemma l2_opNorm_projector_le_one {B : Type*} [Fintype B] [DecidableEq B]
    {P : Matrix B B ℂ} (hP : IsHermitianProjector P) :
    ‖P‖ ≤ 1 := by
  refine l2_opNorm_le_of_mulVec_sq P zero_le_one fun v => ?_
  have hP1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1.eq, sub_mul, one_mul, mul_sub,
      mul_one, hP.2]
    abel
  have hP0 : Pᴴ * P = P := by rw [hP.1.eq, hP.2]
  have h1 : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) + star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hP0,
      Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hP1,
      ← add_dotProduct, ← Matrix.vecMul_add, add_sub_cancel, Matrix.vecMul_one]
  have ha : (star (P *ᵥ v) ⬝ᵥ (P *ᵥ v)).re = ∑ b : B, ‖(P *ᵥ v) b‖ ^ 2 := by
    have h := Kitaev.overlap_self (P *ᵥ v)
    simpa only [Kitaev.overlap, Kitaev.vectorNormSq, Complex.ofReal_re] using congrArg Complex.re h
  have hb : (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re = ∑ b : B, ‖((1 - P) *ᵥ v) b‖ ^ 2 := by
    have h := Kitaev.overlap_self ((1 - P) *ᵥ v)
    simpa only [Kitaev.overlap, Kitaev.vectorNormSq, Complex.ofReal_re] using congrArg Complex.re h
  have hc : (star v ⬝ᵥ v).re = ∑ b : B, ‖v b‖ ^ 2 := by
    have h := Kitaev.overlap_self v
    simpa only [Kitaev.overlap, Kitaev.vectorNormSq, Complex.ofReal_re] using congrArg Complex.re h
  have hre := congrArg Complex.re h1
  rw [Complex.add_re, ha, hb, hc] at hre
  have hnn : 0 ≤ ∑ b : B, ‖((1 - P) *ᵥ v) b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Lifting a local operator `A` via `spinLift X A` does not increase its `L²` operator norm. -/
lemma l2_opNorm_spinLift_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (X : Finset ι) (A : Matrix (WordOn d X) (WordOn d X) ℂ) :
    ‖spinLift (d := d) X A‖ ≤ ‖A‖ := by
  let e := splitSpinSites d X
  refine l2_opNorm_le_of_mulVec_sq (spinLift (d := d) X A) (norm_nonneg A) fun v => ?_
  have hmul : ∀ u : WordOn d X, ∀ z : WordOff d X,
      ((spinLift (d := d) X A) *ᵥ v) (e.symm (u, z)) =
        (A *ᵥ (fun u' => v (e.symm (u', z)))) u := by
    intro u z
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single z]
    · simp [e, spinLift, Kitaev.inflate_apply]
    · intro z' _ hz'
      have hne : z ≠ z' := hz'.symm
      simp [e, spinLift, Kitaev.inflate_apply, hne]
    · simp
  calc (∑ x : SpinWord d, ‖((spinLift (d := d) X A) *ᵥ v) x‖ ^ 2)
      = ∑ p : WordOn d X × WordOff d X,
          ‖((spinLift (d := d) X A) *ᵥ v) (e.symm p)‖ ^ 2 := by
        rw [← Equiv.sum_comp e.symm]
    _ = ∑ z : WordOff d X, ∑ u : WordOn d X,
          ‖(A *ᵥ (fun u' => v (e.symm (u', z)))) u‖ ^ 2 := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by rw [hmul u z]
    _ ≤ ∑ z : WordOff d X, (‖A‖ ^ 2 * ∑ u : WordOn d X, ‖v (e.symm (u, z))‖ ^ 2) :=
        Finset.sum_le_sum fun z _ => l2_opNorm_mulVec_sq_le A _
    _ = ‖A‖ ^ 2 * ∑ x : SpinWord d, ‖v x‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]

/-- Lifting a positive-semidefinite local operator via `spinLift` yields a positive-semidefinite
operator on the full spin register. -/
lemma spinLift_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (X : Finset ι) {A : Matrix (WordOn d X) (WordOn d X) ℂ} (hA : A.PosSemidef) :
    (spinLift (d := d) X A).PosSemidef := by
  let e := splitSpinSites d X
  have hHerm : (spinLift (d := d) X A).IsHermitian := by
    change (spinLift (d := d) X A)ᴴ = spinLift (d := d) X A
    rw [spinLift_adjoint, hA.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
  rw [Complex.nonneg_iff]
  have hQuad : star v ⬝ᵥ ((spinLift (d := d) X A) *ᵥ v) =
      ∑ z : WordOff d X,
        star (fun u => v (e.symm (u, z))) ⬝ᵥ (A *ᵥ (fun u => v (e.symm (u, z)))) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single z]
    · simp [e, spinLift, Kitaev.inflate_apply]
    · intro z' _ hz'
      have hne : z ≠ z' := hz'.symm
      simp [e, spinLift, Kitaev.inflate_apply, hne]
    · simp
  rw [hQuad]
  have hterm := fun z : WordOff d X =>
    Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (fun u => v (e.symm (u, z))))
  exact ⟨by rw [Complex.re_sum]; exact Finset.sum_nonneg fun z _ => (hterm z).1,
    by rw [Complex.im_sum]; exact (Finset.sum_eq_zero fun z _ => (hterm z).2.symm).symm⟩

/-! ## Section 2: Operator-gap to `IsQuasiGroundspace` and self-simulation -/

/-- Rank-one pure-state projector `|g⟩⟨g|` of a unit vector `g` is a Hermitian projector. -/
lemma isHermitianProjector_vecMulVec {B : Type*} [Fintype B] [DecidableEq B]
    {g : B → ℂ} (hg : (star g ⬝ᵥ g).re = 1) :
    IsHermitianProjector (Matrix.vecMulVec g (star g)) := by
  have hgC : star g ⬝ᵥ g = 1 := by
    have h := Kitaev.overlap_self g
    have hre : Kitaev.vectorNormSq g = 1 := by
      simpa only [Kitaev.overlap, Complex.ofReal_re] using (congrArg Complex.re h).symm.trans hg
    simpa only [Kitaev.overlap, hre, Complex.ofReal_one] using h
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc (∑ k : B, g i * star (g k) * (g k * star (g j)))
        = g i * (∑ k : B, star (g k) * g k) * star (g j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = g i * 1 * star (g j) := by
          have hd : (∑ k : B, star (g k) * g k) = star g ⬝ᵥ g := rfl
          rw [hd, hgC]
      _ = g i * star (g j) := by ring

/-- If a Hermitian operator `H` on a space of dimension `≥ 2` annihilates a unit vector `g` after
shifting by `Λ₀` and satisfies `H - Λ₀ I ≽ γ₀ (I - |g⟩⟨g|)` with `γ₀ > 0`, then `groundEnergy H = Λ₀`,
`γ₀ ≤ spectralGap H`, and `P = |g⟩⟨g|` satisfies `IsRankOneProjector P` and
`IsQuasiGroundspace H P (spectralGap H) 0`. -/
theorem gap_and_quasiGroundspace_of_operator_lower_bound {B : Type*} [Fintype B] [DecidableEq B]
    (hcard : 2 ≤ Fintype.card B) {H : Matrix B B ℂ} (hH : H.IsHermitian)
    {g : B → ℂ} (hg : (star g ⬝ᵥ g).re = 1) {Λ₀ γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (heig : H *ᵥ g = (Λ₀ : ℂ) • g)
    (hgapOp : ((H - (Λ₀ : ℂ) • (1 : Matrix B B ℂ)) -
      (γ₀ : ℂ) • ((1 : Matrix B B ℂ) - Matrix.vecMulVec g (star g))).PosSemidef) :
    let P := Matrix.vecMulVec g (star g)
    groundEnergy H = Λ₀ ∧
    IsRankOneProjector P ∧
    γ₀ ≤ spectralGap H ∧
    IsQuasiGroundspace H P (spectralGap H) 0 := by
  intro P
  have hP_proj : IsHermitianProjector P := isHermitianProjector_vecMulVec hg
  have hg_normSq : Kitaev.vectorNormSq g = 1 := by
    have h := Kitaev.overlap_self g
    simpa only [Kitaev.overlap, Complex.ofReal_re] using (congrArg Complex.re h).symm.trans hg
  have hgC : star g ⬝ᵥ g = 1 := by
    simpa only [Kitaev.overlap, hg_normSq, Complex.ofReal_one] using Kitaev.overlap_self g
  have hP_mulVec : ∀ v : B → ℂ, P *ᵥ v = (star g ⬝ᵥ v) • g := by
    intro v; funext i
    simp only [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hEnergy_diff : ∀ v : B → ℂ,
      Kitaev.energy (H - (Λ₀ : ℂ) • (1 : Matrix B B ℂ)) v =
        Kitaev.energy H v - Λ₀ * Kitaev.vectorNormSq v := by
    intro v
    simp only [Kitaev.energy, Kitaev.overlap, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re]
    have hv := Kitaev.overlap_self v
    simp only [Kitaev.overlap] at hv
    rw [hv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hEnergy_1mP : ∀ v : B → ℂ,
      Kitaev.energy ((1 : Matrix B B ℂ) - P) v =
        Kitaev.vectorNormSq v - ‖star g ⬝ᵥ v‖ ^ 2 := by
    intro v
    simp only [Kitaev.energy, Kitaev.overlap, Matrix.sub_mulVec, Matrix.one_mulVec, hP_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re]
    have hv := Kitaev.overlap_self v
    simp only [Kitaev.overlap] at hv
    have hvg : star v ⬝ᵥ g = star (star g ⬝ᵥ v) := by
      simp [dotProduct, mul_comm]
    rw [hv, Complex.ofReal_re, hvg, mul_comm (star g ⬝ᵥ v),
      TruthMines.Core.complex_star_mul_eq_norm_sq, Complex.ofReal_re]
  have hLowerAll : ∀ v : B → ℂ,
      γ₀ * (Kitaev.vectorNormSq v - ‖star g ⬝ᵥ v‖ ^ 2) ≤
        Kitaev.energy H v - Λ₀ * Kitaev.vectorNormSq v := by
    intro v
    have hnn : 0 ≤ Kitaev.energy
        ((H - (Λ₀ : ℂ) • (1 : Matrix B B ℂ)) - (γ₀ : ℂ) • ((1 : Matrix B B ℂ) - P)) v :=
      (Complex.nonneg_iff.mp (hgapOp.dotProduct_mulVec_nonneg v)).1
    have hexp : Kitaev.energy
        ((H - (Λ₀ : ℂ) • (1 : Matrix B B ℂ)) - (γ₀ : ℂ) • ((1 : Matrix B B ℂ) - P)) v =
        (Kitaev.energy H v - Λ₀ * Kitaev.vectorNormSq v) -
          γ₀ * (Kitaev.vectorNormSq v - ‖star g ⬝ᵥ v‖ ^ 2) := by
      have hsub : ∀ (M₁ M₂ : Matrix B B ℂ),
          Kitaev.energy (M₁ - M₂) v = Kitaev.energy M₁ v - Kitaev.energy M₂ v := by
        intro M₁ M₂
        simp [Kitaev.energy, Kitaev.overlap, Matrix.sub_mulVec, dotProduct_sub]
      rw [hsub, Kitaev.energy_real_scale, hEnergy_diff, hEnergy_1mP]
    linarith
  have hEig_ge : ∀ j : B, Λ₀ ≤ hH.eigenvalues j := by
    intro j
    let u : B → ℂ := ⇑(hH.eigenvectorBasis j)
    have hu_norm : Kitaev.vectorNormSq u = 1 := Kitaev.vectorNormSq_eigenvectorBasis hH j
    have hu_en : Kitaev.energy H u = hH.eigenvalues j := (hH.eigenvalues_eq j).symm
    have hcs : ‖star g ⬝ᵥ u‖ ^ 2 ≤ 1 := by
      have h1 := norm_dotProduct_le g u
      have hg1 : (∑ b : B, ‖g b‖ ^ 2) = 1 := hg_normSq
      have hu1 : (∑ b : B, ‖u b‖ ^ 2) = 1 := hu_norm
      rw [hg1, hu1, Real.sqrt_one, mul_one] at h1
      nlinarith [norm_nonneg (star g ⬝ᵥ u)]
    have hL := hLowerAll u
    rw [hu_norm, hu_en, mul_one] at hL
    nlinarith
  have hne_univ : (Finset.univ : Finset B).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  have hEg_def : groundEnergy H = (Finset.univ : Finset B).inf' hne_univ hH.eigenvalues := by
    simp only [groundEnergy, hH, hne_univ, ↓reduceDIte]
  have hEg_eq : groundEnergy H = Λ₀ := by
    rw [hEg_def]
    apply le_antisymm
    · let a := (Finset.univ : Finset B).inf' hne_univ hH.eigenvalues
      have ha_le : ∀ j : B, a ≤ hH.eigenvalues j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
      have hen_g : Kitaev.energy H g = Λ₀ := by
        simp only [Kitaev.energy, Kitaev.overlap, heig, dotProduct_smul, smul_eq_mul, hgC,
          mul_one, Complex.ofReal_re]
      have h1 := Kitaev.eigenvalue_lower_energy hH ha_le g
      rw [hg_normSq, mul_one, hen_g] at h1
      exact h1
    · exact Finset.le_inf' hne_univ _ fun j _ => hEig_ge j
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne_univ hH.eigenvalues
  have hi₀ : hH.eigenvalues i₀ = Λ₀ := by linarith
  have hHyper : ∀ v : B → ℂ, Kitaev.overlap g v = 0 →
      (Λ₀ + γ₀) * Kitaev.vectorNormSq v ≤ Kitaev.energy H v := by
    intro v hv0
    have hL := hLowerAll v
    have hzv : star g ⬝ᵥ v = 0 := hv0
    rw [hzv, norm_zero, sq, mul_zero, sub_zero] at hL
    linarith
  have hExc_ge : ∀ j : B, j ≠ i₀ → Λ₀ + γ₀ ≤ hH.eigenvalues j := by
    intro j hj
    have hmax := Kitaev.hyperplane_eigenvalue_pair hH g hHyper hj.symm
    rw [hi₀] at hmax
    rcases max_choice Λ₀ (hH.eigenvalues j) with h1 | h2
    · rw [h1] at hmax; linarith
    · rwa [h2] at hmax
  have hexists_ne : ∃ j₁ : B, j₁ ≠ i₀ := by
    by_contra hall
    have hall' : ∀ x : B, x = i₀ := fun x => Classical.not_not.mp fun hx => hall ⟨x, hx⟩
    have hsub : Finset.univ ⊆ ({i₀} : Finset B) := fun x _ => Finset.mem_singleton.mpr (hall' x)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_singleton] at hle
    omega
  obtain ⟨j₁, hj₁_ne⟩ := hexists_ne
  let excited : Finset B := (Finset.univ : Finset B).filter fun b => groundEnergy H < hH.eigenvalues b
  have hj₁_mem : j₁ ∈ excited := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, ?_⟩
    rw [hEg_eq]; linarith [hExc_ge j₁ hj₁_ne]
  have hne_exc : excited.Nonempty := ⟨j₁, hj₁_mem⟩
  have hGap_def : spectralGap H = excited.inf' hne_exc (fun b => hH.eigenvalues b - groundEnergy H) := by
    simp only [spectralGap, hH, ↓reduceDIte, excited, hne_exc]
  have hGap_ge : γ₀ ≤ spectralGap H := by
    rw [hGap_def]
    refine Finset.le_inf' hne_exc _ fun b hb => ?_
    have hb_lt : Λ₀ < hH.eigenvalues b := by
      have h := (Finset.mem_filter.mp hb).2; rwa [hEg_eq] at h
    have hb_ne : b ≠ i₀ := fun hbe => by subst b; linarith
    rw [hEg_eq]
    linarith [hExc_ge b hb_ne]
  have hHP : H * P = (Λ₀ : ℂ) • P := by
    ext x y
    change (∑ z : B, H x z * (g z * star (g y))) = (Λ₀ : ℂ) * (g x * star (g y))
    have hx : (∑ z : B, H x z * (g z * star (g y))) = (H *ᵥ g) x * star (g y) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hx, heig, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hPH : P * H = (Λ₀ : ℂ) • P := by
    have h1 : (H * P)ᴴ = ((Λ₀ : ℂ) • P)ᴴ := congrArg Matrix.conjTranspose hHP
    rw [Matrix.conjTranspose_mul, hH.eq, hP_proj.1.eq, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hP_proj.1.eq] at h1
    exact h1
  have hComm : H * P = P * H := hHP.trans hPH.symm
  have hSpread : ‖P * (H - (groundEnergy H : ℂ) • (1 : Matrix B B ℂ)) * P‖ ≤
      0 * spectralGap H := by
    have hzero : P * (H - (groundEnergy H : ℂ) • (1 : Matrix B B ℂ)) * P = 0 := by
      rw [hEg_eq, mul_sub, hPH, mul_smul_comm, mul_one, sub_self, zero_mul]
    rw [hzero, norm_zero, zero_mul]
  let γ := spectralGap H
  have hγ_pos : 0 < γ := lt_of_lt_of_le hγ₀ hGap_ge
  have hExc_exact : ∀ j : B, j ≠ i₀ → Λ₀ + γ ≤ hH.eigenvalues j := by
    intro j hj
    have hj_gt : groundEnergy H < hH.eigenvalues j := by
      rw [hEg_eq]; linarith [hExc_ge j hj]
    have hj_mem : j ∈ excited := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_gt⟩
    have hle := Finset.inf'_le (f := fun b => hH.eigenvalues b - groundEnergy H) hj_mem
    have hγ_eq : γ = excited.inf' hne_exc (fun b => hH.eigenvalues b - groundEnergy H) := hGap_def
    rw [← hγ_eq, hEg_eq] at hle
    linarith
  have hMgap_psd :
      (((1 - P) * (H - (groundEnergy H : ℂ) • (1 : Matrix B B ℂ)) * (1 - P)) +
        (γ : ℂ) • P - (γ : ℂ) • (1 : Matrix B B ℂ)).PosSemidef := by
    let M_gap := ((1 - P) * (H - (groundEnergy H : ℂ) • (1 : Matrix B B ℂ)) * (1 - P)) +
        (γ : ℂ) • P - (γ : ℂ) • (1 : Matrix B B ℂ)
    have hM_eq : M_gap = H - ((Λ₀ + γ : ℝ) : ℂ) • (1 : Matrix B B ℂ) + (γ : ℂ) • P := by
      have h1 : (1 - P) * (H - (Λ₀ : ℂ) • (1 : Matrix B B ℂ)) =
          H - (Λ₀ : ℂ) • (1 : Matrix B B ℂ) := by
        rw [sub_mul, one_mul, mul_sub, hPH, mul_smul_comm, mul_one]
        abel
      have h2 : (H - (Λ₀ : ℂ) • (1 : Matrix B B ℂ)) * (1 - P) =
          H - (Λ₀ : ℂ) • (1 : Matrix B B ℂ) := by
        rw [mul_sub, mul_one, sub_mul, hHP, smul_mul_assoc, one_mul]
        abel
      change (1 - P) * (H - (groundEnergy H : ℂ) • (1 : Matrix B B ℂ)) * (1 - P) +
        (γ : ℂ) • P - (γ : ℂ) • (1 : Matrix B B ℂ) = _
      rw [hEg_eq, h1, h2]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Complex.ofReal_add]
      ring
    have hM_herm : M_gap.IsHermitian := by
      rw [hM_eq]
      ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_add, star_sub, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      have hHx : (starRingEnd ℂ) (H y x) = H x y := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq x) y
      have hPx : (starRingEnd ℂ) (P y x) = P x y := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP_proj.1.eq x) y
      rw [hHx, hPx]
      by_cases hxy : x = y
      · subst hxy; simp [mul_comm]
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx, mul_comm]
    let U : Matrix B B ℂ := hH.eigenvectorUnitary.val
    have hU_mem : U ∈ Matrix.unitaryGroup B ℂ := hH.eigenvectorUnitary.property
    have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
    let u₀ : B → ℂ := ⇑(hH.eigenvectorBasis i₀)
    have hu₀_norm : Kitaev.vectorNormSq u₀ = 1 := Kitaev.vectorNormSq_eigenvectorBasis hH i₀
    have hu₀_en : Kitaev.energy H u₀ = Λ₀ := by
      rw [← hi₀]; exact (hH.eigenvalues_eq i₀).symm
    have hgu₀_sq : ‖star g ⬝ᵥ u₀‖ ^ 2 = 1 := by
      have hL := hLowerAll u₀
      rw [hu₀_norm, hu₀_en, mul_one, sub_self] at hL
      have hcs : ‖star g ⬝ᵥ u₀‖ ^ 2 ≤ 1 := by
        have h1 := norm_dotProduct_le g u₀
        have hg1 : (∑ b : B, ‖g b‖ ^ 2) = 1 := hg_normSq
        have hu1 : (∑ b : B, ‖u₀ b‖ ^ 2) = 1 := hu₀_norm
        rw [hg1, hu1, Real.sqrt_one, mul_one] at h1
        nlinarith [norm_nonneg (star g ⬝ᵥ u₀)]
      nlinarith
    have hu₀_eq : u₀ = (star g ⬝ᵥ u₀) • g := by
      let c₀_ov : ℂ := star g ⬝ᵥ u₀
      let w : B → ℂ := u₀ - c₀_ov • g
      have hw : Kitaev.vectorNormSq w = 0 := by
        have h1 : Kitaev.overlap w w = (Kitaev.vectorNormSq w : ℂ) := Kitaev.overlap_self w
        have h2 : Kitaev.overlap w w = 0 := by
          change star (u₀ - c₀_ov • g) ⬝ᵥ (u₀ - c₀_ov • g) = 0
          have hexp : star (u₀ - c₀_ov • g) ⬝ᵥ (u₀ - c₀_ov • g) =
              (star u₀ ⬝ᵥ u₀) - c₀_ov * (star u₀ ⬝ᵥ g) - star c₀_ov * (star g ⬝ᵥ u₀) +
                (star c₀_ov * c₀_ov) * (star g ⬝ᵥ g) := by
            simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              star_sub, star_mul, Finset.mul_sum]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
          have hrev : star u₀ ⬝ᵥ g = star c₀_ov := by
            dsimp [c₀_ov]; simp [dotProduct, mul_comm]
          have huu : star u₀ ⬝ᵥ u₀ = 1 := by
            simpa only [Kitaev.overlap, hu₀_norm, Complex.ofReal_one] using Kitaev.overlap_self u₀
          have hcc : star c₀_ov * c₀_ov = 1 := by
            rw [TruthMines.Core.complex_star_mul_eq_norm_sq, hgu₀_sq, Complex.ofReal_one]
          have hcc' : c₀_ov * star c₀_ov = 1 := by rw [mul_comm, hcc]
          rw [hexp, hrev, huu, hgC, mul_one]
          change (1 : ℂ) - c₀_ov * star c₀_ov - star c₀_ov * c₀_ov + star c₀_ov * c₀_ov = 0
          rw [hcc, hcc']; ring
        simpa only [Complex.ofReal_re, Complex.zero_re] using
          (congrArg Complex.re h1).symm.trans (congrArg Complex.re h2)
      exact sub_eq_zero.mp ((Kitaev.vectorNormSq_eq_zero w).mp hw)
    have hM_eig : ∀ j : B,
        M_gap *ᵥ (⇑(hH.eigenvectorBasis j)) =
          ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) : ℂ) •
            (⇑(hH.eigenvectorBasis j)) := by
      intro j
      let uj : B → ℂ := ⇑(hH.eigenvectorBasis j)
      have huj_H : H *ᵥ uj = (hH.eigenvalues j : ℂ) • uj := by
        calc H *ᵥ uj = (hH.eigenvalues j) • uj := hH.mulVec_eigenvectorBasis j
          _ = (hH.eigenvalues j : ℂ) • uj := by funext x; simp [Complex.real_smul]
      rw [hM_eq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec]
      change H *ᵥ uj - ((Λ₀ + γ : ℝ) : ℂ) • uj + (γ : ℂ) • (P *ᵥ uj) =
        ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) : ℂ) • uj
      rw [huj_H, hP_mulVec]
      by_cases hji : j = i₀
      · subst hji
        have hu_same : uj = u₀ := rfl
        rw [ite_eq_left rfl, hu_same, hi₀, ← hu₀_eq]
        funext x; simp [Complex.ofReal_add]; ring
      · have horth : star g ⬝ᵥ uj = 0 := by
          have hip : @inner ℂ (EuclideanSpace ℂ B) _ (hH.eigenvectorBasis i₀)
              (hH.eigenvectorBasis j) = 0 :=
            hH.eigenvectorBasis.orthonormal.2 (Ne.symm hji)
          have h1 : Kitaev.overlap u₀ uj = 0 := by
            rw [Kitaev.overlap_eq_inner]
            simpa only [u₀, uj, WithLp.toLp_ofLp] using hip
          change star u₀ ⬝ᵥ uj = 0 at h1
          rw [hu₀_eq] at h1
          have h2 : star (star g ⬝ᵥ u₀) * (star g ⬝ᵥ uj) = 0 := by
            rw [← h1]
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          have hnz : star (star g ⬝ᵥ u₀) ≠ 0 := by
            intro hz
            have hnm : ‖star g ⬝ᵥ u₀‖ = 0 := by simpa using congrArg norm hz
            nlinarith
          exact (mul_eq_zero.mp h2).resolve_left hnz
        rw [ite_eq_right hji, horth, zero_smul, smul_zero, add_zero]
        funext x; simp [Complex.ofReal_add]; ring
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun v => ?_
    rw [Complex.nonneg_iff]
    have hU_col : ∀ j : B, (fun x => U x j) = ⇑(hH.eigenvectorBasis j) := by
      intro j; funext x
      simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    let c : B → ℂ := Uᴴ *ᵥ v
    have hv_exp : v = ∑ j : B, c j • (⇑(hH.eigenvectorBasis j)) := by
      have h1 : v = U *ᵥ c := by
        dsimp [c]; rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
      funext x
      conv_lhs => rw [h1]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← hU_col, mul_comm (U x _)]
    have hMv_exp : M_gap *ᵥ v =
        ∑ j : B, (c j * ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) : ℂ)) •
          (⇑(hH.eigenvectorBasis j)) := by
      conv_lhs => rw [hv_exp]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, hM_eig j, smul_smul]
    have hQuad : star v ⬝ᵥ (M_gap *ᵥ v) =
        ∑ j : B, ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) : ℂ) *
          ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hMv_exp]
      conv_lhs => arg 1; rw [hv_exp]
      simp only [star_sum, dotProduct_sum, sum_dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · have hnorm_j : star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (⇑(hH.eigenvectorBasis j)) = 1 := by
          have hn := Kitaev.vectorNormSq_eigenvectorBasis hH j
          simpa only [Kitaev.overlap, hn, Complex.ofReal_one] using
            Kitaev.overlap_self (⇑(hH.eigenvectorBasis j))
        have hpull : star (c j • (⇑(hH.eigenvectorBasis j))) ⬝ᵥ
            ((c j * ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) : ℂ)) •
              (⇑(hH.eigenvectorBasis j))) =
            star (c j) * (c j * ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) : ℂ)) *
              (star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (⇑(hH.eigenvectorBasis j))) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hpull, hnorm_j, mul_one]
        have hcc : star (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) :=
          TruthMines.Core.complex_star_mul_eq_norm_sq (c j)
        calc star (c j) * (c j * ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) : ℂ))
            = ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) : ℂ) *
                (star (c j) * c j) := by ring
          _ = _ := by rw [hcc]
      · intro k _ hkj
        have horth : star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (⇑(hH.eigenvectorBasis k)) = 0 := by
          have hip : @inner ℂ (EuclideanSpace ℂ B) _ (hH.eigenvectorBasis j)
              (hH.eigenvectorBasis k) = 0 :=
            hH.eigenvectorBasis.orthonormal.2 hkj.symm
          have h1 : Kitaev.overlap (⇑(hH.eigenvectorBasis j)) (⇑(hH.eigenvectorBasis k)) = 0 := by
            rw [Kitaev.overlap_eq_inner]
            simpa only [WithLp.toLp_ofLp] using hip
          exact h1
        have hpull : star (c j • (⇑(hH.eigenvectorBasis j))) ⬝ᵥ
            ((c k * ((if k = i₀ then (0 : ℝ) else hH.eigenvalues k - (Λ₀ + γ)) : ℂ)) •
              (⇑(hH.eigenvectorBasis k))) =
            star (c j) * (c k * ((if k = i₀ then (0 : ℝ) else hH.eigenvalues k - (Λ₀ + γ)) : ℂ)) *
              (star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (⇑(hH.eigenvectorBasis k))) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hpull, horth, mul_zero]
      · simp
    change 0 ≤ (star v ⬝ᵥ (M_gap *ᵥ v)).re ∧ 0 = (star v ⬝ᵥ (M_gap *ᵥ v)).im
    rw [hQuad]
    have hcoeff_nn : ∀ j : B,
        0 ≤ (if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) * ‖c j‖ ^ 2 := by
      intro j
      by_cases hj : j = i₀
      · simp [hj]
      · rw [ite_eq_right hj]
        exact mul_nonneg (by linarith [hExc_exact j hj]) (sq_nonneg _)
    have hreal : (∑ j : B, ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) : ℂ) *
        ((‖c j‖ ^ 2 : ℝ) : ℂ)) =
        ((∑ j : B, (if j = i₀ then (0 : ℝ) else hH.eigenvalues j - (Λ₀ + γ)) *
          ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i₀
      · simp [hj]
      · simp [ite_eq_right hj]
    rw [hreal]
    exact ⟨by simp only [Complex.ofReal_re]; exact Finset.sum_nonneg fun j _ => hcoeff_nn j,
      by simp⟩
  exact ⟨hEg_eq, ⟨g, hg, rfl⟩, hGap_ge,
    ⟨hH, hγ_pos, le_rfl, zero_lt_one, hP_proj, hComm, hSpread, hMgap_psd⟩⟩

/-- Every `n`-qubit Hamiltonian `(H, P)` with `IsQuasiGroundspace H P γ 0` trivially self-simulates
at `δ = ε = w_sim = 0` via the `1`-localized identity encoding `V_self`. -/
theorem self_simulation_of_quasiGroundspace {n : ℕ} {H P : UniformOp 2 n} {γ : ℝ}
    (hQ : IsQuasiGroundspace H P γ 0) :
    ∃ V_self : Matrix (UniformWord 2 n) (UniformWord 2 n × Fin 1) ℂ,
      IsEtaLocalizedEncoding 1 0 1 0 V_self ∧
      IncoherentGapSimulates H P γ H V_self 0 0 ∧
      CoherentGapSimulates H P γ H V_self 0 0 := by
  let V_self : Matrix (UniformWord 2 n) (UniformWord 2 n × Fin 1) ℂ :=
    Matrix.of fun y p => if y = p.1 then 1 else 0
  have hIso : IsIsometryMatrix V_self := by
    ext ⟨x₁, a₁⟩ ⟨x₂, a₂⟩
    have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
    subst ha
    simp only [V_self, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, and_true]
    rw [Finset.sum_eq_single x₁]
    · by_cases hx : x₁ = x₂ <;> simp [hx]
    · intro y _ hy; simp [hy]
    · simp
  have hConj : V_self * (P ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) * V_selfᴴ = P := by
    ext y₁ y₂
    have h1 : (V_self * (P ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ))) y₁ = fun p => P y₁ p.1 := by
      funext ⟨x₂, a₂⟩
      have ha₂ : a₂ = 0 := Subsingleton.elim a₂ 0
      subst ha₂
      simp only [V_self, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y₁]
      · rw [Finset.sum_eq_single (0 : Fin 1)]
        · simp
        · intro b _ hb; exact (hb (Subsingleton.elim b 0)).elim
        · simp
      · intro x₁ _ hx₁; simp [Ne.symm hx₁]
      · simp
    change (∑ p : UniformWord 2 n × Fin 1,
      (V_self * (P ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ))) y₁ p * V_selfᴴ p y₂) = P y₁ y₂
    rw [h1, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y₂]
    · rw [Finset.sum_eq_single (0 : Fin 1)]
      · simp [V_self]
      · intro b _ hb; exact (hb (Subsingleton.elim b 0)).elim
      · simp
    · intro x₂ _ hx₂
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [V_self, Ne.symm hx₂]
    · simp
  have hBlock : IsBlockIsometricEncoding 1 V_self := by
    let S : Fin n → Finset (Fin n) := fun i => {i}
    let dA : Fin n → ℕ := fun _ => 1
    let S_free : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ Finset.univ.biUnion S
    have hS_free_empty : ∀ j : Fin n, j ∉ S_free := by
      intro j hj
      have h1 := (Finset.mem_sdiff.mp hj).2
      exact h1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_singleton_self j⟩)
    let Vi : (i : Fin n) → Matrix (UniformWordOn 2 n (S i)) (Fin 2 × Fin (dA i)) ℂ :=
      fun i => Matrix.of fun u p => if u ⟨i, Finset.mem_singleton_self i⟩ = p.1 then 1 else 0
    let V_free :
        Matrix (UniformWordOn 2 n ((Finset.univ : Finset (Fin n)) \ Finset.univ.biUnion S))
          (Fin 1) ℂ :=
      Matrix.of fun _ _ => 1
    let eAnc : Fin 1 ≃ ((i : Fin n) → Fin (dA i)) × Fin 1 :=
      { toFun := fun _ => (fun _ => 0, 0)
        invFun := fun _ => 0
        left_inv := fun a => Subsingleton.elim _ a
        right_inv := fun ⟨f, b⟩ => Prod.ext (funext fun i => Subsingleton.elim _ (f i))
          (Subsingleton.elim _ b) }
    refine ⟨S, dA, 1, Vi, V_free, eAnc, ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hne
      exact Finset.disjoint_singleton.mpr hne
    · intro i; simp [S]
    · intro i
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
      subst ha
      simp only [Vi, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, and_true]
      let u₁ : UniformWordOn 2 n (S i) := fun _ => b₁
      rw [Finset.sum_eq_single u₁]
      · by_cases hb : b₁ = b₂ <;> simp [u₁, hb]
      · intro u _ hu
        have hne : u ⟨i, Finset.mem_singleton_self i⟩ ≠ b₁ := by
          intro heq; apply hu; funext ⟨j, hj⟩
          have hji : j = i := Finset.mem_singleton.mp hj
          subst j; exact heq
        simp [hne]
      · simp
    · ext a₁ a₂
      have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
      subst ha
      simp only [V_free, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, ↓reduceIte, star_one, mul_one]
      have hsub : Subsingleton (UniformWordOn 2 n S_free) :=
        ⟨fun f₁ f₂ => funext fun ⟨j, hj⟩ => (hS_free_empty j hj).elim⟩
      let u₀ : UniformWordOn 2 n S_free := fun ⟨j, hj⟩ => (hS_free_empty j hj).elim
      rw [Finset.sum_eq_single u₀]
      · intro u _ hu; exact (hu (hsub.elim u u₀)).elim
      · simp
    · ext y ⟨x, α⟩
      simp only [V_self, Vi, V_free, Matrix.of_apply, mul_one, restrictWord]
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne : ∃ i : Fin n, y i ≠ x i := by
          by_contra hall
          have hall' : ∀ i : Fin n, y i = x i :=
            fun i => Classical.not_not.mp fun hi => hall ⟨i, hi⟩
          exact hyx (funext hall')
        obtain ⟨i₀, hi₀⟩ := hne
        rw [ite_eq_right hyx, eq_comm]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  have hCirc : IsDepthBoundedCircuit 2 n 0 1 (1 : UniformOp 2 n) :=
    ⟨[], le_rfl, fun _ h => (List.not_mem_nil h).elim, rfl⟩
  have hLoc : IsLocalizedEncoding 1 0 1 V_self :=
    ⟨V_self, 1, hBlock, hCirc, (Matrix.one_mul V_self).symm⟩
  have hEta : IsEtaLocalizedEncoding 1 0 1 0 V_self :=
    ⟨le_rfl, hIso, ⟨V_self, hLoc, by simp⟩⟩
  have hIncoh : IncoherentGapSimulates H P γ H V_self 0 0 := by
    refine ⟨⟨0, hQ⟩, le_rfl, hIso, ⟨P, hQ, ?_⟩⟩
    rw [hConj, hQ.2.2.2.2.1.2, sub_self, norm_zero]
  have hCoh : CoherentGapSimulates H P γ H V_self 0 0 := by
    refine ⟨⟨0, hQ⟩, le_rfl, hIso, ⟨P, 1, hQ, ?_, ?_⟩⟩
    · exact ⟨Matrix.isHermitian_one, Matrix.one_mul 1⟩
    · rw [hConj, sub_self, norm_zero]
  exact ⟨V_self, hEta, hIncoh, hCoh⟩

/-! ## Section 3: General-graph `2`-local block Hamiltonian -/

noncomputable section

/-- Coupling amplitude parameter `θ = 1 / 200` of each `2`-local graph block. -/
def θBlock : ℝ := 1 / 200

/-- Uniform block spectral gap lower bound `γ_inf = 1 / 5`. -/
def γBlock : ℝ := 1 / 5

/-- Pairwise ground-state overlap separation constant `c₀ = 1 / 2000000`. -/
def cOverlap : ℝ := 1 / 2000000

lemma θBlock_pos : 0 < θBlock := by norm_num [θBlock]
lemma γBlock_pos : 0 < γBlock := by norm_num [γBlock]
lemma cOverlap_pos : 0 < cOverlap := by norm_num [cOverlap]

/-- Valid `2`-uniform edge set on `Fin K`: nonempty, all edges of cardinality `2`, and no isolated
vertices (`∀ v, ∃ e ∈ E, v ∈ e`). -/
def IsValidEdgeSet (K : ℕ) (E : Finset (Finset (Fin K))) : Prop :=
  E.Nonempty ∧ (∀ e ∈ E, e.card = 2) ∧ (∀ v : Fin K, ∃ e ∈ E, v ∈ e)

/-- Chosen incident edge owning vertex `v`'s single-site `(1/4) |1⟩⟨1|_v` penalty. -/
def edgeOwner {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E)
    (v : Fin K) : Finset (Fin K) :=
  Classical.choose (hE.2.2 v)

lemma edgeOwner_mem {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E)
    (v : Fin K) : edgeOwner E hE v ∈ E ∧ v ∈ edgeOwner E hE v :=
  Classical.choose_spec (hE.2.2 v)

/-- Diagonal local energy on `X ⊆ Fin K`. -/
def graphEdgeDiag {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E)
    (X : Finset (Fin K)) (u : UniformWordOn 2 K X) : ℝ :=
  (1 / 4) * (∑ i : {j // j ∈ X}, if edgeOwner E hE i.1 = X ∧ u i = 1 then (1 : ℝ) else 0) +
    (1 / 4) * (if ∀ i : {j // j ∈ X}, u i = 1 then (1 : ℝ) else 0)

/-- Off-diagonal simultaneous pair-flip amplitude `- (θ / √m₀) (|00⟩⟨11| + |11⟩⟨00|)` on `X`. -/
def graphEdgeOff {K : ℕ} (m₀ : ℕ) (X : Finset (Fin K))
    (u₁ u₂ : UniformWordOn 2 K X) : ℝ :=
  - (θBlock / Real.sqrt (m₀ : ℝ)) *
    (if ((∀ i : {j // j ∈ X}, u₁ i = 0) ∧ (∀ i : {j // j ∈ X}, u₂ i = 1)) ∨
        ((∀ i : {j // j ∈ X}, u₁ i = 1) ∧ (∀ i : {j // j ∈ X}, u₂ i = 0))
      then (1 : ℝ) else 0)

/-- Local `2`-qubit interaction matrix on `X`. -/
def graphEdgeTerm {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E)
    (X : Finset (Fin K)) : Matrix (UniformWordOn 2 K X) (UniformWordOn 2 K X) ℂ :=
  Matrix.of fun u₁ u₂ =>
    (((if u₁ = u₂ then graphEdgeDiag E hE X u₁ else 0) + graphEdgeOff E.card X u₁ u₂ : ℝ) : ℂ)

lemma graphEdgeTerm_isHermitian {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E)
    (X : Finset (Fin K)) : (graphEdgeTerm E hE X).IsHermitian := by
  ext u₁ u₂
  simp only [graphEdgeTerm, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  have hoff : graphEdgeOff E.card X u₂ u₁ = graphEdgeOff E.card X u₁ u₂ := by
    unfold graphEdgeOff
    have hiff :
        (((∀ i : {j // j ∈ X}, u₂ i = 0) ∧ (∀ i : {j // j ∈ X}, u₁ i = 1)) ∨
          ((∀ i : {j // j ∈ X}, u₂ i = 1) ∧ (∀ i : {j // j ∈ X}, u₁ i = 0))) ↔
        (((∀ i : {j // j ∈ X}, u₁ i = 0) ∧ (∀ i : {j // j ∈ X}, u₂ i = 1)) ∨
          ((∀ i : {j // j ∈ X}, u₁ i = 1) ∧ (∀ i : {j // j ∈ X}, u₂ i = 0))) := by
      tauto
    by_cases hc : ((∀ i : {j // j ∈ X}, u₁ i = 0) ∧ (∀ i : {j // j ∈ X}, u₂ i = 1)) ∨
        ((∀ i : {j // j ∈ X}, u₁ i = 1) ∧ (∀ i : {j // j ∈ X}, u₂ i = 0))
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
  rw [hoff]
  by_cases hu : u₂ = u₁
  · subst hu; simp
  · have hu' : u₁ ≠ u₂ := Ne.symm hu
    simp [hu, hu']

/-- The `2`-local `K`-qubit block Hamiltonian associated with edge set `E`. -/
def graphBlockHam {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    LocalHamiltonian 2 K 2 where
  supports := E
  card_support_le := fun X hX => le_of_eq (hE.2.1 X hX)
  term := graphEdgeTerm E hE
  hermitian_term := fun X _ => graphEdgeTerm_isHermitian E hE X

lemma graphBlockHam_matrix_isHermitian {K : ℕ} (E : Finset (Finset (Fin K)))
    (hE : IsValidEdgeSet K E) : (graphBlockHam E hE).matrix.IsHermitian := by
  change (∑ X ∈ (graphBlockHam E hE).supports,
      spinLift (d := fun _ : Fin K => 2) X ((graphBlockHam E hE).term X))ᴴ =
    ∑ X ∈ (graphBlockHam E hE).supports,
      spinLift (d := fun _ : Fin K => 2) X ((graphBlockHam E hE).term X)
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  change (spinLift (d := fun _ : Fin K => 2) X (graphEdgeTerm E hE X))ᴴ =
    spinLift (d := fun _ : Fin K => 2) X (graphEdgeTerm E hE X)
  rw [spinLift_adjoint, (graphEdgeTerm_isHermitian E hE X).eq]

lemma graphBlockHam_supports_flip {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    ∀ X ∈ (graphBlockHam E hE).supports,
      X.card = 2 ∧ HasSimultaneousSiteFlip ((graphBlockHam E hE).term X) := by
  intro X hX
  have hcard : X.card = 2 := hE.2.1 X hX
  refine ⟨hcard, ?_⟩
  obtain ⟨v₀, hv₀⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
  let u₀ : UniformWordOn 2 K X := fun _ => 0
  let u₁ : UniformWordOn 2 K X := fun _ => 1
  have hu_ne : u₀ ≠ u₁ := by
    intro heq
    have h := congrFun heq ⟨v₀, hv₀⟩
    norm_num [u₀, u₁] at h
  refine ⟨u₀, u₁, fun _ => by simp [u₀, u₁], ?_⟩
  change graphEdgeTerm E hE X u₀ u₁ ≠ 0
  have hcond : (((∀ i : {j // j ∈ X}, u₀ i = 0) ∧ (∀ i : {j // j ∈ X}, u₁ i = 1)) ∨
      ((∀ i : {j // j ∈ X}, u₀ i = 1) ∧ (∀ i : {j // j ∈ X}, u₁ i = 0))) :=
    Or.inl ⟨fun _ => rfl, fun _ => rfl⟩
  simp only [graphEdgeTerm, Matrix.of_apply, ite_eq_right hu_ne, zero_add, graphEdgeOff,
    ite_eq_left hcond, mul_one, ne_eq, Complex.ofReal_eq_zero, neg_eq_zero, div_eq_zero_iff,
    Real.sqrt_eq_zero']
  push Not
  have hm_pos : 0 < E.card := Finset.card_pos.mpr hE.1
  exact ⟨by norm_num [θBlock], by positivity⟩

lemma graphBlockHam_strengthBound {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    (graphBlockHam E hE).HasStrengthBound 1 := by
  intro X hX
  have hcard : X.card = 2 := hE.2.1 X hX
  obtain ⟨v₀, hv₀⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
  let D : Matrix (UniformWordOn 2 K X) (UniformWordOn 2 K X) ℂ :=
    Matrix.of fun u₁ u₂ => ((if u₁ = u₂ then graphEdgeDiag E hE X u₁ else 0 : ℝ) : ℂ)
  let O : Matrix (UniformWordOn 2 K X) (UniformWordOn 2 K X) ℂ :=
    Matrix.of fun u₁ u₂ => ((graphEdgeOff E.card X u₁ u₂ : ℝ) : ℂ)
  have hsplit : (graphBlockHam E hE).term X = D + O := by
    ext u₁ u₂
    simp [graphBlockHam, graphEdgeTerm, D, O]
  have hD_le : ‖D‖ ≤ 3 / 4 := by
    refine l2_opNorm_le_of_mulVec_sq D (by norm_num) fun v => ?_
    have hdiag_bounds : ∀ u : UniformWordOn 2 K X,
        0 ≤ graphEdgeDiag E hE X u ∧ graphEdgeDiag E hE X u ≤ 3 / 4 := by
      intro u
      unfold graphEdgeDiag
      have hs0 : 0 ≤ ∑ i : {j // j ∈ X},
          if edgeOwner E hE i.1 = X ∧ u i = 1 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hs2 : (∑ i : {j // j ∈ X},
          if edgeOwner E hE i.1 = X ∧ u i = 1 then (1 : ℝ) else 0) ≤ 2 := by
        calc _ ≤ ∑ _i : {j // j ∈ X}, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (Fintype.card {j // j ∈ X} : ℝ) := by simp
          _ = 2 := by rw [Fintype.card_coe, hcard]; norm_num
      have h11 : 0 ≤ (if ∀ i : {j // j ∈ X}, u i = 1 then (1 : ℝ) else 0) ∧
          (if ∀ i : {j // j ∈ X}, u i = 1 then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      constructor <;> linarith
    have hmul : ∀ u : UniformWordOn 2 K X, (D *ᵥ v) u = (graphEdgeDiag E hE X u : ℂ) * v u := by
      intro u
      simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hu'; simp [Ne.symm hu']
      · simp
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [hmul u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdiag_bounds u).1, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hdiag_bounds u).1 (hdiag_bounds u).2 2) (sq_nonneg _)
  have hO_le : ‖O‖ ≤ θBlock := by
    refine l2_opNorm_le_of_mulVec_sq O (by norm_num [θBlock]) fun v => ?_
    let u₀ : UniformWordOn 2 K X := fun _ => 0
    let u₁ : UniformWordOn 2 K X := fun _ => 1
    have hu_ne : u₀ ≠ u₁ := by
      intro heq
      have h := congrFun heq ⟨v₀, hv₀⟩
      norm_num [u₀, u₁] at h
    let c : ℝ := θBlock / Real.sqrt (E.card : ℝ)
    have hc_bounds : 0 ≤ c ∧ c ≤ θBlock := by
      dsimp [c]
      have hm1 : (1 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE.1
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (E.card : ℝ) := by
        simpa using Real.sqrt_le_sqrt hm1
      exact ⟨by unfold θBlock; positivity, div_le_self (by norm_num [θBlock]) hsq1⟩
    have hO_entry : ∀ a b : UniformWordOn 2 K X,
        O a b = if (a = u₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = u₀) then (-c : ℂ) else 0 := by
      intro a b
      have hz : ∀ w : UniformWordOn 2 K X, (∀ i : {j // j ∈ X}, w i = 0) ↔ w = u₀ :=
        fun w => ⟨fun h => funext h, fun h i => by rw [h]⟩
      have ho : ∀ w : UniformWordOn 2 K X, (∀ i : {j // j ∈ X}, w i = 1) ↔ w = u₁ :=
        fun w => ⟨fun h => funext h, fun h i => by rw [h]⟩
      simp only [O, Matrix.of_apply, graphEdgeOff, hz, ho]
      by_cases hcond : (a = u₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = u₀)
      · simp [hcond, c]
      · simp [hcond]
    have hmul : ∀ u : UniformWordOn 2 K X,
        (O *ᵥ v) u =
          if u = u₀ then (-c : ℂ) * v u₁ else if u = u₁ then (-c : ℂ) * v u₀ else 0 := by
      intro u
      simp only [Matrix.mulVec, dotProduct, hO_entry]
      by_cases h0 : u = u₀
      · subst h0
        rw [ite_eq_left rfl, Finset.sum_eq_single u₁]
        · simp
        · intro w _ hw1
          have hf : ¬ ((u₀ = u₀ ∧ w = u₁) ∨ (u₀ = u₁ ∧ w = u₀)) := by simp [hw1, hu_ne]
          rw [ite_eq_right hf, zero_mul]
        · simp
      · rw [ite_eq_right h0]
        by_cases h1 : u = u₁
        · subst h1
          rw [ite_eq_left rfl, Finset.sum_eq_single u₀]
          · simp
          · intro w _ hw0
            have hf : ¬ ((u₁ = u₀ ∧ w = u₁) ∨ (u₁ = u₁ ∧ w = u₀)) := by
              simp [hw0, Ne.symm hu_ne]
            rw [ite_eq_right hf, zero_mul]
          · simp
        · rw [ite_eq_right h1]
          refine Finset.sum_eq_zero fun w _ => ?_
          have hf : ¬ ((u = u₀ ∧ w = u₁) ∨ (u = u₁ ∧ w = u₀)) := by simp [h0, h1]
          rw [ite_eq_right hf, zero_mul]
    have hsum : (∑ u : UniformWordOn 2 K X, ‖(O *ᵥ v) u‖ ^ 2) =
        c ^ 2 * (‖v u₁‖ ^ 2 + ‖v u₀‖ ^ 2) := by
      have hpair : ({u₀, u₁} : Finset (UniformWordOn 2 K X)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hpair]
      have hrest : ∑ u ∈ Finset.univ \ {u₀, u₁}, ‖(O *ᵥ v) u‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hnot := (Finset.mem_sdiff.mp hu).2
        have h0 : u ≠ u₀ := fun h => hnot (by simp [h])
        have h1 : u ≠ u₁ := fun h => hnot (by simp [h])
        rw [hmul u, ite_eq_right h0, ite_eq_right h1, norm_zero, sq, mul_zero]
      rw [hrest, zero_add, Finset.sum_pair hu_ne, hmul u₀, hmul u₁,
        ite_eq_left rfl, ite_eq_right (Ne.symm hu_ne), ite_eq_left rfl]
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc_bounds.1]
      ring
    have hsub : ‖v u₁‖ ^ 2 + ‖v u₀‖ ^ 2 ≤ ∑ u : UniformWordOn 2 K X, ‖v u‖ ^ 2 := by
      have hpair : ({u₀, u₁} : Finset (UniformWordOn 2 K X)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hpair, Finset.sum_pair hu_ne]
      have hnn : 0 ≤ ∑ u ∈ Finset.univ \ {u₀, u₁}, ‖v u‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [hsum]
    calc c ^ 2 * (‖v u₁‖ ^ 2 + ‖v u₀‖ ^ 2)
        ≤ θBlock ^ 2 * (‖v u₁‖ ^ 2 + ‖v u₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_bounds.1 hc_bounds.2 2) (by positivity)
      _ ≤ θBlock ^ 2 * ∑ u : UniformWordOn 2 K X, ‖v u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
  rw [hsplit]
  calc ‖D + O‖ ≤ ‖D‖ + ‖O‖ := norm_add_le D O
    _ ≤ 3 / 4 + θBlock := add_le_add hD_le hO_le
    _ ≤ 1 := by norm_num [θBlock]

/-! ### Computational-basis action and `{vac}⊥` Rayleigh gap -/

/-- All-zero vacuum configuration `|0⋯0⟩` on `K` qubits. -/
def vacWord (K : ℕ) : UniformWord 2 K := fun _ => 0

/-- Indicator word of a subset `S ⊆ Fin K` (`1` on `S`, `0` outside `S`). -/
def indWord {K : ℕ} (S : Finset (Fin K)) : UniformWord 2 K :=
  fun i => if i ∈ S then 1 else 0

lemma indWord_inj {K : ℕ} {S₁ S₂ : Finset (Fin K)} (h : indWord S₁ = indWord S₂) : S₁ = S₂ := by
  ext i
  have hi := congrFun h i
  simp only [indWord] at hi
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

/-- Single-qubit bit flip `0 ↔ 1` on `Fin 2`. -/
def flipBit (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

lemma flipBit_involutive (a : Fin 2) : flipBit (flipBit a) = a := by
  fin_cases a <;> rfl

lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Flip all sites in `e` (`0 ↔ 1`) and leave `eᶜ` unchanged. -/
def flipEdge {K : ℕ} (e : Finset (Fin K)) (x : UniformWord 2 K) : UniformWord 2 K :=
  fun i => if i ∈ e then flipBit (x i) else x i

lemma flipEdge_involutive {K : ℕ} (e : Finset (Fin K)) (x : UniformWord 2 K) :
    flipEdge e (flipEdge e x) = x := by
  funext i
  unfold flipEdge
  by_cases hi : i ∈ e
  · simp [hi, flipBit_involutive]
  · simp [hi]

/-- An edge `e` is active on word `x` if `x|_e` is either all-`0` or all-`1`. -/
def edgeActive {K : ℕ} (e : Finset (Fin K)) (x : UniformWord 2 K) : Prop :=
  (∀ i ∈ e, x i = 0) ∨ (∀ i ∈ e, x i = 1)

instance instDecidableEdgeActive {K : ℕ} (e : Finset (Fin K)) (x : UniformWord 2 K) :
    Decidable (edgeActive e x) := by
  unfold edgeActive
  infer_instance

/-- Number of `1`s (Hamming weight) of `x : UniformWord 2 K`. -/
def hammingWeight {K : ℕ} (x : UniformWord 2 K) : ℕ :=
  (Finset.univ.filter fun i : Fin K => x i = 1).card

/-- Number of edges `e ∈ E` on which `x` is identically `1`. -/
def edgeOnes {K : ℕ} (E : Finset (Finset (Fin K))) (x : UniformWord 2 K) : ℕ :=
  (E.filter fun e => ∀ i ∈ e, x i = 1).card

/-- Summed diagonal value `(1/4) W(x) + (1/4) edgeOnes(E, x)` of `graphBlockHam E hE`. -/
def graphDiagVal {K : ℕ} (E : Finset (Finset (Fin K))) (x : UniformWord 2 K) : ℝ :=
  (1 / 4) * (hammingWeight x : ℝ) + (1 / 4) * (edgeOnes E x : ℝ)

lemma sum_graphEdgeDiag_eq {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E)
    (x : UniformWord 2 K) :
    (∑ e ∈ E, graphEdgeDiag E hE e (restrictWord (d := fun _ : Fin K => 2) e x)) =
      graphDiagVal E x := by
  unfold graphEdgeDiag graphDiagVal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · congr 1
    have h1 : (∑ e ∈ E, ∑ i : {j // j ∈ e},
        if edgeOwner E hE i.1 = e ∧ restrictWord (d := fun _ : Fin K => 2) e x i = 1
        then (1 : ℝ) else 0) =
        ∑ e ∈ E, ∑ v : Fin K,
          if v ∈ e ∧ edgeOwner E hE v = e ∧ x v = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hsub : (∑ i : {j // j ∈ e},
          if edgeOwner E hE i.1 = e ∧ restrictWord (d := fun _ : Fin K => 2) e x i = 1
          then (1 : ℝ) else 0) =
          ∑ i ∈ e.attach, if edgeOwner E hE i.1 = e ∧ x i.1 = 1 then (1 : ℝ) else 0 := rfl
      rw [hsub, Finset.sum_attach (s := e) (f := fun v =>
        if edgeOwner E hE v = e ∧ x v = 1 then (1 : ℝ) else 0)]
      rw [← Finset.sum_filter]
      symm
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    rw [h1, Finset.sum_comm]
    have h2 : (∑ v : Fin K, ∑ e ∈ E,
        if v ∈ e ∧ edgeOwner E hE v = e ∧ x v = 1 then (1 : ℝ) else 0) =
        ∑ v : Fin K, if x v = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hown := edgeOwner_mem E hE v
      rw [Finset.sum_eq_single (edgeOwner E hE v)]
      · simp [hown.2]
      · intro e _ he_ne
        simp [he_ne.symm]
      · intro hnot; exact (hnot hown.1).elim
    rw [h2]
    unfold hammingWeight
    rw [← Finset.sum_filter]
    simp
  · congr 1
    unfold edgeOnes
    have hs : (∑ e ∈ E, if ∀ i : {j // j ∈ e}, restrictWord (d := fun _ : Fin K => 2) e x i = 1
        then (1 : ℝ) else 0) =
        ∑ e ∈ E, if ∀ i ∈ e, x i = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : (∀ i : {j // j ∈ e}, restrictWord (d := fun _ : Fin K => 2) e x i = 1) ↔
          (∀ i ∈ e, x i = 1) :=
        ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩
      by_cases hc : ∀ i ∈ e, x i = 1
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
    rw [hs, ← Finset.sum_filter]
    simp

/-- Explicit `mulVec` formula for `(graphBlockHam E hE).matrix`. -/
lemma graphBlockHam_mulVec {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E)
    (v : UniformWord 2 K → ℂ) (x : UniformWord 2 K) :
    ((graphBlockHam E hE).matrix *ᵥ v) x =
      (graphDiagVal E x : ℂ) * v x +
        ∑ e ∈ E,
          if edgeActive e x then
            (- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) * v (flipEdge e x)
          else 0 := by
  have hmat : (graphBlockHam E hE).matrix =
      ∑ e ∈ E, spinLift (d := fun _ : Fin K => 2) e (graphEdgeTerm E hE e) := rfl
  rw [hmat, Matrix.sum_mulVec, Finset.sum_apply]
  have hterm : ∀ e ∈ E,
      ((spinLift (d := fun _ : Fin K => 2) e (graphEdgeTerm E hE e)) *ᵥ v) x =
        (graphEdgeDiag E hE e (restrictWord (d := fun _ : Fin K => 2) e x) : ℂ) * v x +
          if edgeActive e x then
            (- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) * v (flipEdge e x)
          else 0 := by
    intro e _
    let D : Matrix (UniformWordOn 2 K e) (UniformWordOn 2 K e) ℂ :=
      Matrix.of fun u₁ u₂ => ((if u₁ = u₂ then graphEdgeDiag E hE e u₁ else 0 : ℝ) : ℂ)
    let O : Matrix (UniformWordOn 2 K e) (UniformWordOn 2 K e) ℂ :=
      Matrix.of fun u₁ u₂ => ((graphEdgeOff E.card e u₁ u₂ : ℝ) : ℂ)
    have hsplit : graphEdgeTerm E hE e = D + O := by
      ext u₁ u₂; simp [graphEdgeTerm, D, O]
    rw [hsplit, spinLift_add, Matrix.add_mulVec, Pi.add_apply]
    congr 1
    · simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x]
      · have hEq : EqOutside (d := fun _ : Fin K => 2) e x x := fun _ _ => rfl
        rw [spinLift_entry_of_eqOutside D hEq]
        simp [D]
      · intro y _ hyx
        by_cases hEq : EqOutside (d := fun _ : Fin K => 2) e x y
        · rw [spinLift_entry_of_eqOutside D hEq]
          have hne_r : restrictWord (d := fun _ : Fin K => 2) e x ≠
              restrictWord (d := fun _ : Fin K => 2) e y := by
            intro hr
            apply hyx; funext i
            by_cases hie : i ∈ e
            · exact (congrFun hr ⟨i, hie⟩).symm
            · exact (hEq i hie).symm
          simp [D, hne_r]
        · rw [spinLift_entry_of_not_eqOutside D hEq, zero_mul]
      · simp
    · simp only [Matrix.mulVec, dotProduct]
      by_cases hact : edgeActive e x
      · rw [ite_eq_left hact, Finset.sum_eq_single (flipEdge e x)]
        · have hEq : EqOutside (d := fun _ : Fin K => 2) e x (flipEdge e x) :=
            fun i hi => by simp [flipEdge, hi]
          rw [spinLift_entry_of_eqOutside O hEq]
          rcases hact with h0 | h1
          · have hc1 : ((∀ i : {j // j ∈ e}, restrictWord (d := fun _ : Fin K => 2) e x i = 0) ∧
                (∀ i : {j // j ∈ e},
                  restrictWord (d := fun _ : Fin K => 2) e (flipEdge e x) i = 1)) ∨
              ((∀ i : {j // j ∈ e}, restrictWord (d := fun _ : Fin K => 2) e x i = 1) ∧
                (∀ i : {j // j ∈ e},
                  restrictWord (d := fun _ : Fin K => 2) e (flipEdge e x) i = 0)) := by
              refine Or.inl ⟨fun i => h0 i.1 i.2, fun i => ?_⟩
              simp [restrictWord, flipEdge, i.2, h0 i.1 i.2, flipBit]
            simp only [O, Matrix.of_apply, graphEdgeOff, ite_eq_left hc1]
            push_cast; ring
          · have hc2 : ((∀ i : {j // j ∈ e}, restrictWord (d := fun _ : Fin K => 2) e x i = 0) ∧
                (∀ i : {j // j ∈ e},
                  restrictWord (d := fun _ : Fin K => 2) e (flipEdge e x) i = 1)) ∨
              ((∀ i : {j // j ∈ e}, restrictWord (d := fun _ : Fin K => 2) e x i = 1) ∧
                (∀ i : {j // j ∈ e},
                  restrictWord (d := fun _ : Fin K => 2) e (flipEdge e x) i = 0)) := by
              refine Or.inr ⟨fun i => h1 i.1 i.2, fun i => ?_⟩
              simp [restrictWord, flipEdge, i.2, h1 i.1 i.2, flipBit]
            simp only [O, Matrix.of_apply, graphEdgeOff, ite_eq_left hc2]
            push_cast; ring
        · intro y _ hy_ne
          by_cases hEq : EqOutside (d := fun _ : Fin K => 2) e x y
          · rw [spinLift_entry_of_eqOutside O hEq]
            have hfalse : ¬ (((∀ i : {j // j ∈ e},
                  restrictWord (d := fun _ : Fin K => 2) e x i = 0) ∧
                (∀ i : {j // j ∈ e},
                  restrictWord (d := fun _ : Fin K => 2) e y i = 1)) ∨
              ((∀ i : {j // j ∈ e},
                  restrictWord (d := fun _ : Fin K => 2) e x i = 1) ∧
                (∀ i : {j // j ∈ e},
                  restrictWord (d := fun _ : Fin K => 2) e y i = 0))) := by
              rintro (⟨hx0, hy1⟩ | ⟨hx1, hy0⟩)
              · apply hy_ne; funext i
                by_cases hie : i ∈ e
                · have hx_i : x i = 0 := hx0 ⟨i, hie⟩
                  have hy_i : y i = 1 := hy1 ⟨i, hie⟩
                  simp [flipEdge, hie, hx_i, hy_i, flipBit]
                · simp [flipEdge, hie, hEq i hie]
              · apply hy_ne; funext i
                by_cases hie : i ∈ e
                · have hx_i : x i = 1 := hx1 ⟨i, hie⟩
                  have hy_i : y i = 0 := hy0 ⟨i, hie⟩
                  simp [flipEdge, hie, hx_i, hy_i, flipBit]
                · simp [flipEdge, hie, hEq i hie]
            simp only [O, Matrix.of_apply, graphEdgeOff, ite_eq_right hfalse, mul_zero,
              Complex.ofReal_zero, zero_mul]
          · rw [spinLift_entry_of_not_eqOutside O hEq, zero_mul]
        · simp
      · rw [ite_eq_right hact]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hEq : EqOutside (d := fun _ : Fin K => 2) e x y
        · rw [spinLift_entry_of_eqOutside O hEq]
          have hfalse : ¬ (((∀ i : {j // j ∈ e},
                restrictWord (d := fun _ : Fin K => 2) e x i = 0) ∧
              (∀ i : {j // j ∈ e},
                restrictWord (d := fun _ : Fin K => 2) e y i = 1)) ∨
            ((∀ i : {j // j ∈ e},
                restrictWord (d := fun _ : Fin K => 2) e x i = 1) ∧
              (∀ i : {j // j ∈ e},
                restrictWord (d := fun _ : Fin K => 2) e y i = 0))) := by
            rintro (⟨hx0, _⟩ | ⟨hx1, _⟩)
            · exact hact (Or.inl fun i hi => hx0 ⟨i, hi⟩)
            · exact hact (Or.inr fun i hi => hx1 ⟨i, hi⟩)
          simp only [O, Matrix.of_apply, graphEdgeOff, ite_eq_right hfalse, mul_zero,
            Complex.ofReal_zero, zero_mul]
        · rw [spinLift_entry_of_not_eqOutside O hEq, zero_mul]
  calc (∑ e ∈ E, ((spinLift (d := fun _ : Fin K => 2) e (graphEdgeTerm E hE e)) *ᵥ v) x)
      = ∑ e ∈ E,
          ((graphEdgeDiag E hE e (restrictWord (d := fun _ : Fin K => 2) e x) : ℂ) * v x +
            if edgeActive e x then
              (- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) * v (flipEdge e x)
            else 0) := Finset.sum_congr rfl hterm
    _ = (∑ e ∈ E, (graphEdgeDiag E hE e (restrictWord (d := fun _ : Fin K => 2) e x) : ℂ)) * v x +
          ∑ e ∈ E,
            if edgeActive e x then
              (- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) * v (flipEdge e x)
            else 0 := by rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by
        rw [← sum_graphEdgeDiag_eq E hE x]
        push_cast
        rfl

/-- Uniform Rayleigh lower bound `energy H_E v ≥ (1 / 5) ‖v‖₂²` on `{vac}⊥` (`v (vacWord K) = 0`). -/
lemma graphBlock_perp_energy_lower {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E)
    (v : UniformWord 2 K → ℂ) (hv0 : v (vacWord K) = 0) :
    γBlock * Kitaev.vectorNormSq v ≤ Kitaev.energy (graphBlockHam E hE).matrix v := by
  have hm_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE.1
  let c : ℝ := θBlock / Real.sqrt (E.card : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg (le_of_lt θBlock_pos) (Real.sqrt_nonneg _)
  have hc_sq : c ^ 2 = θBlock ^ 2 / (E.card : ℝ) := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt (le_of_lt hm_pos)]
  have hEn : Kitaev.energy (graphBlockHam E hE).matrix v =
      (∑ x : UniformWord 2 K, graphDiagVal E x * ‖v x‖ ^ 2) +
        ∑ e ∈ E, ∑ x : UniformWord 2 K,
          (star (v x) * (if edgeActive e x then (-c : ℂ) * v (flipEdge e x) else 0)).re := by
    simp only [Kitaev.energy, Kitaev.overlap, dotProduct, Complex.re_sum]
    have h1 : ∀ x : UniformWord 2 K,
        (star (v x) * ((graphBlockHam E hE).matrix *ᵥ v) x).re =
          graphDiagVal E x * ‖v x‖ ^ 2 +
            ∑ e ∈ E,
              (star (v x) * (if edgeActive e x then (-c : ℂ) * v (flipEdge e x) else 0)).re := by
      intro x
      rw [graphBlockHam_mulVec E hE v x, mul_add, Complex.add_re, Finset.mul_sum, Complex.re_sum]
      congr 1
      · have hvv : star (v x) * ((graphDiagVal E x : ℂ) * v x) =
            (graphDiagVal E x : ℂ) * ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
          calc star (v x) * ((graphDiagVal E x : ℂ) * v x)
              = (graphDiagVal E x : ℂ) * (star (v x) * v x) := by ring
            _ = _ := by rw [TruthMines.Core.complex_star_mul_eq_norm_sq]
        rw [hvv, ← Complex.ofReal_mul, Complex.ofReal_re]
      · refine Finset.sum_congr rfl fun e _ => ?_
        dsimp [c]; push_cast; rfl
    calc (∑ x : UniformWord 2 K, (star (v x) * ((graphBlockHam E hE).matrix *ᵥ v) x).re)
        = ∑ x : UniformWord 2 K,
            (graphDiagVal E x * ‖v x‖ ^ 2 +
              ∑ e ∈ E,
                (star (v x) *
                  (if edgeActive e x then (-c : ℂ) * v (flipEdge e x) else 0)).re) :=
          Finset.sum_congr rfl fun x _ => h1 x
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  let wLow : Finset (Fin K) → UniformWord 2 K → ℝ := fun e x =>
    (if x ≠ vacWord K then (θBlock / (2 * (E.card : ℝ))) * ‖v x‖ ^ 2 else 0) +
      (if ∀ i ∈ e, x i = 1 then (θBlock / 2) * ‖v x‖ ^ 2 else 0)
  have hw_part1_nn : ∀ x : UniformWord 2 K,
      0 ≤ (if x ≠ vacWord K then (θBlock / (2 * (E.card : ℝ))) * ‖v x‖ ^ 2 else 0) := by
    intro x
    split_ifs
    · exact mul_nonneg (div_nonneg (le_of_lt θBlock_pos) (by positivity)) (sq_nonneg _)
    · exact le_rfl
  have hw_part2_nn : ∀ (e : Finset (Fin K)) (x : UniformWord 2 K),
      0 ≤ (if ∀ i ∈ e, x i = 1 then (θBlock / 2) * ‖v x‖ ^ 2 else 0) := by
    intro e x
    split_ifs
    · exact mul_nonneg (div_nonneg (le_of_lt θBlock_pos) (by norm_num)) (sq_nonneg _)
    · exact le_rfl
  have hwLow_nn : ∀ e x, 0 ≤ wLow e x := fun e x => add_nonneg (hw_part1_nn x) (hw_part2_nn e x)
  have hAmGm : ∀ a b : ℝ,
      c * a * b ≤ (θBlock / (2 * (E.card : ℝ))) * a ^ 2 + (θBlock / 2) * b ^ 2 := by
    intro a b
    have hθ_pos : (0 : ℝ) < 2 * θBlock := by norm_num [θBlock]
    have hsq : 0 ≤ (c * a - θBlock * b) ^ 2 / (2 * θBlock) :=
      div_nonneg (sq_nonneg _) (le_of_lt hθ_pos)
    have hid : ((θBlock / (2 * (E.card : ℝ))) * a ^ 2 + (θBlock / 2) * b ^ 2) - c * a * b =
        (c * a - θBlock * b) ^ 2 / (2 * θBlock) := by
      have hθ_ne : θBlock ≠ 0 := by norm_num [θBlock]
      field_simp [hθ_ne, ne_of_gt hm_pos]
      have hcs : c ^ 2 * (E.card : ℝ) = θBlock ^ 2 := by
        rw [hc_sq, div_mul_cancel₀ _ (ne_of_gt hm_pos)]
      nlinarith [hcs]
    linarith
  have hpt : ∀ e ∈ E, ∀ x : UniformWord 2 K,
      - (wLow e x + wLow e (flipEdge e x)) ≤
        (star (v x) * (if edgeActive e x then (-c : ℂ) * v (flipEdge e x) else 0)).re := by
    intro e _ x
    by_cases hact : edgeActive e x
    · rw [ite_eq_left hact]
      have hre_ge : - (c * ‖v x‖ * ‖v (flipEdge e x)‖) ≤
          (star (v x) * ((-c : ℂ) * v (flipEdge e x))).re := by
        have h1 : ‖star (v x) * ((-c : ℂ) * v (flipEdge e x))‖ =
            c * ‖v x‖ * ‖v (flipEdge e x)‖ := by
          rw [norm_mul, norm_star, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg hc_nn]
          ring
        have habs := Complex.abs_re_le_norm (star (v x) * ((-c : ℂ) * v (flipEdge e x)))
        linarith [(abs_le.mp habs).1, h1]
      rcases hact with hx0 | hx1
      · by_cases hxv : x = vacWord K
        · subst hxv
          rw [hv0, star_zero, zero_mul, Complex.zero_re]
          linarith [hwLow_nn e (vacWord K), hwLow_nn e (flipEdge e (vacWord K))]
        · have hy1 : ∀ i ∈ e, flipEdge e x i = 1 := by
            intro i hi; simp [flipEdge, hi, hx0 i hi, flipBit]
          have hw1 : (θBlock / (2 * (E.card : ℝ))) * ‖v x‖ ^ 2 ≤ wLow e x := by
            dsimp [wLow]; rw [ite_eq_left hxv]; linarith [hw_part2_nn e x]
          have hw2 : (θBlock / 2) * ‖v (flipEdge e x)‖ ^ 2 ≤ wLow e (flipEdge e x) := by
            dsimp [wLow]; rw [ite_eq_left hy1]; linarith [hw_part1_nn (flipEdge e x)]
          linarith [hre_ge, hAmGm ‖v x‖ ‖v (flipEdge e x)‖, hw1, hw2]
      · by_cases hyv : flipEdge e x = vacWord K
        · rw [hyv, hv0, mul_zero, mul_zero, Complex.zero_re]
          linarith [hwLow_nn e x, hwLow_nn e (vacWord K)]
        · have hw1 : (θBlock / 2) * ‖v x‖ ^ 2 ≤ wLow e x := by
            dsimp [wLow]; rw [ite_eq_left hx1]; linarith [hw_part1_nn x]
          have hw2 : (θBlock / (2 * (E.card : ℝ))) * ‖v (flipEdge e x)‖ ^ 2 ≤
              wLow e (flipEdge e x) := by
            dsimp [wLow]; rw [ite_eq_left hyv]; linarith [hw_part2_nn e (flipEdge e x)]
          linarith [hre_ge, hAmGm ‖v (flipEdge e x)‖ ‖v x‖, hw1, hw2]
    · rw [ite_eq_right hact, mul_zero, Complex.zero_re]
      linarith [hwLow_nn e x, hwLow_nn e (flipEdge e x)]
  have hflipSum : ∀ e ∈ E,
      (∑ x : UniformWord 2 K, (wLow e x + wLow e (flipEdge e x))) =
        2 * ∑ x : UniformWord 2 K, wLow e x := by
    intro e _
    rw [Finset.sum_add_distrib]
    let permFlip : UniformWord 2 K ≃ UniformWord 2 K :=
      { toFun := flipEdge e
        invFun := flipEdge e
        left_inv := flipEdge_involutive e
        right_inv := flipEdge_involutive e }
    have hperm : (∑ x : UniformWord 2 K, wLow e (flipEdge e x)) =
        ∑ x : UniformWord 2 K, wLow e x :=
      Equiv.sum_comp permFlip (wLow e)
    rw [hperm]; ring
  have hoff_ge :
      - (∑ x : UniformWord 2 K,
          ((if x ≠ vacWord K then θBlock * ‖v x‖ ^ 2 else 0) +
            θBlock * (edgeOnes E x : ℝ) * ‖v x‖ ^ 2)) ≤
        ∑ e ∈ E, ∑ x : UniformWord 2 K,
          (star (v x) * (if edgeActive e x then (-c : ℂ) * v (flipEdge e x) else 0)).re := by
    have h1 : - (∑ e ∈ E, 2 * ∑ x : UniformWord 2 K, wLow e x) ≤
        ∑ e ∈ E, ∑ x : UniformWord 2 K,
          (star (v x) * (if edgeActive e x then (-c : ℂ) * v (flipEdge e x) else 0)).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      rw [← hflipSum e he, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun x _ => hpt e he x
    have h2 : (∑ e ∈ E, 2 * ∑ x : UniformWord 2 K, wLow e x) =
        ∑ x : UniformWord 2 K,
          ((if x ≠ vacWord K then θBlock * ‖v x‖ ^ 2 else 0) +
            θBlock * (edgeOnes E x : ℝ) * ‖v x‖ ^ 2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [wLow]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hxv : x = vacWord K
        · simp [hxv]
        · simp only [ite_eq_left hxv, Finset.sum_const, nsmul_eq_mul]
          field_simp [ne_of_gt hm_pos]
      · unfold edgeOnes
        have hs : (∑ e ∈ E, 2 * (if ∀ i ∈ e, x i = 1 then (θBlock / 2) * ‖v x‖ ^ 2 else 0)) =
            ∑ e ∈ E, if ∀ i ∈ e, x i = 1 then θBlock * ‖v x‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        rw [hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
    linarith
  rw [hEn]
  have hcomb : γBlock * Kitaev.vectorNormSq v ≤
      (∑ x : UniformWord 2 K, graphDiagVal E x * ‖v x‖ ^ 2) -
        ∑ x : UniformWord 2 K,
          ((if x ≠ vacWord K then θBlock * ‖v x‖ ^ 2 else 0) +
            θBlock * (edgeOnes E x : ℝ) * ‖v x‖ ^ 2) := by
    rw [Kitaev.vectorNormSq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxv : x = vacWord K
    · subst hxv; simp [hv0]
    · have hhw1 : (1 : ℝ) ≤ (hammingWeight x : ℝ) := by
        have hex : ∃ i : Fin K, x i = 1 := by
          by_contra hall
          apply hxv; funext i
          rcases fin2_eq_zero_or_one (x i) with h0 | h1
          · exact h0
          · exact (hall ⟨i, h1⟩).elim
        obtain ⟨i₀, hi₀⟩ := hex
        have hpos : 1 ≤ hammingWeight x :=
          Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
        exact_mod_cast hpos
      have heo0 : (0 : ℝ) ≤ (edgeOnes E x : ℝ) := Nat.cast_nonneg _
      rw [ite_eq_left hxv]
      unfold graphDiagVal γBlock θBlock
      nlinarith [sq_nonneg ‖v x‖]
  linarith


/-! ### Two-level subspace vectors `vacVec`, `bVec`, `w4Vec` and unique real ground state -/

/-- Unit computational basis vector `|0⋯0⟩`. -/
def vacVec (K : ℕ) : UniformWord 2 K → ℂ :=
  fun x => if x = vacWord K then 1 else 0

/-- Normalized symmetric edge-pair superposition `b_E = |E|^{-1/2} ∑_{e ∈ E} |1_e⟩`. -/
def bVec {K : ℕ} (E : Finset (Finset (Fin K))) : UniformWord 2 K → ℂ :=
  fun x => ((Real.sqrt (E.card : ℝ))⁻¹ : ℂ) * ∑ e ∈ E, if x = indWord e then (1 : ℂ) else 0

/-- Weight-`4` leakage vector `w_4 = (θ / |E|) ∑_{(e, e₀) ∈ E², e ∩ e₀ = ∅} |1_{e ∪ e₀}⟩`. -/
def w4Vec {K : ℕ} (E : Finset (Finset (Fin K))) : UniformWord 2 K → ℂ :=
  fun x =>
    ((θBlock / (E.card : ℝ) : ℝ) : ℂ) *
      ((((E ×ˢ E).filter fun p => Disjoint p.1 p.2 ∧ indWord (p.1 ∪ p.2) = x).card : ℝ) : ℂ)

lemma vacVec_normSq (K : ℕ) : Kitaev.vectorNormSq (vacVec K) = 1 := by
  unfold Kitaev.vectorNormSq vacVec
  rw [Finset.sum_eq_single (vacWord K)]
  · simp
  · intro x _ hx; simp [hx]
  · simp

lemma vacWord_ne_indWord_of_nonempty {K : ℕ} {S : Finset (Fin K)} (hS : S.Nonempty) :
    vacWord K ≠ indWord S := by
  obtain ⟨v₀, hv₀⟩ := hS
  intro h
  have hv := congrFun h v₀
  simp [vacWord, indWord, hv₀] at hv

lemma bVec_apply_vac {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    bVec E (vacWord K) = 0 := by
  unfold bVec
  suffices hs : (∑ e ∈ E, if vacWord K = indWord e then (1 : ℂ) else 0) = 0 by
    rw [hs, mul_zero]
  refine Finset.sum_eq_zero fun e he => ?_
  have hne : e.Nonempty := Finset.card_pos.mp (by rw [hE.2.1 e he]; norm_num)
  exact ite_eq_right (vacWord_ne_indWord_of_nonempty hne)

lemma w4Vec_apply_vac {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    w4Vec E (vacWord K) = 0 := by
  unfold w4Vec
  suffices hempty : ((E ×ˢ E).filter fun p =>
      Disjoint p.1 p.2 ∧ indWord (p.1 ∪ p.2) = vacWord K) = ∅ by
    rw [hempty]; simp
  rw [Finset.filter_eq_empty_iff]
  intro p hp
  have hp1 : p.1 ∈ E := (Finset.mem_product.mp hp).1
  have hne : (p.1 ∪ p.2).Nonempty := by
    obtain ⟨v₀, hv₀⟩ : p.1.Nonempty := Finset.card_pos.mp (by rw [hE.2.1 p.1 hp1]; norm_num)
    exact ⟨v₀, Finset.mem_union_left _ hv₀⟩
  exact fun h => vacWord_ne_indWord_of_nonempty hne h.2.symm

lemma bVec_dotProduct {K : ℕ} (E E' : Finset (Finset (Fin K))) :
    star (bVec E) ⬝ᵥ bVec E' =
      ((((E ∩ E').card : ℝ) / (Real.sqrt (E.card : ℝ) * Real.sqrt (E'.card : ℝ)) : ℝ) : ℂ) := by
  simp only [dotProduct, bVec, Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_inv]
  have hterm : ∀ x : UniformWord 2 K,
      (starRingEnd ℂ) (∑ e ∈ E, if x = indWord e then (1 : ℂ) else 0) *
        (∑ e' ∈ E', if x = indWord e' then (1 : ℂ) else 0) =
        ∑ e ∈ E, ∑ e' ∈ E', if x = indWord e ∧ x = indWord e' then (1 : ℂ) else 0 := by
    intro x
    have hconj : (starRingEnd ℂ) (∑ e ∈ E, if x = indWord e then (1 : ℂ) else 0) =
        ∑ e ∈ E, if x = indWord e then (1 : ℂ) else 0 := by
      rw [map_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [hconj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    by_cases h1 : x = indWord e <;> by_cases h2 : x = indWord e' <;> simp [h1, h2]
  calc _ = (((Real.sqrt (E.card : ℝ))⁻¹ * (Real.sqrt (E'.card : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ x : UniformWord 2 K,
            ∑ e ∈ E, ∑ e' ∈ E', if x = indWord e ∧ x = indWord e' then (1 : ℂ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [← hterm x]; push_cast; ring
    _ = (((Real.sqrt (E.card : ℝ))⁻¹ * (Real.sqrt (E'.card : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ e ∈ E, ∑ e' ∈ E', ∑ x : UniformWord 2 K,
            if x = indWord e ∧ x = indWord e' then (1 : ℂ) else 0 := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = (((Real.sqrt (E.card : ℝ))⁻¹ * (Real.sqrt (E'.card : ℝ))⁻¹ : ℝ) : ℂ) *
          (((E ∩ E').card : ℝ) : ℂ) := by
        congr 1
        have hinner : ∀ e ∈ E, ∀ e' ∈ E',
            (∑ x : UniformWord 2 K, if x = indWord e ∧ x = indWord e' then (1 : ℂ) else 0) =
              if e = e' then 1 else 0 := by
          intro e _ e' _
          by_cases hee : e = e'
          · subst hee
            rw [ite_eq_left rfl, Finset.sum_eq_single (indWord e)]
            · simp
            · intro x _ hx; simp [hx]
            · simp
          · rw [ite_eq_right hee]
            refine Finset.sum_eq_zero fun x _ => ?_
            have hf : ¬ (x = indWord e ∧ x = indWord e') := by
              rintro ⟨h1, h2⟩; exact hee (indWord_inj (h1.symm.trans h2))
            exact ite_eq_right hf
        have hs1 : (∑ e ∈ E, ∑ e' ∈ E',
            ∑ x : UniformWord 2 K, if x = indWord e ∧ x = indWord e' then (1 : ℂ) else 0) =
            ∑ e ∈ E, if e ∈ E' then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun e he => ?_
          calc _ = ∑ e' ∈ E', if e = e' then (1 : ℂ) else 0 :=
                Finset.sum_congr rfl fun e' he' => hinner e he e' he'
            _ = if e ∈ E' then (1 : ℂ) else 0 := by
                by_cases he' : e ∈ E'
                · rw [ite_eq_left he', Finset.sum_eq_single e]
                  · simp
                  · intro b _ hb; exact ite_eq_right hb.symm
                  · intro hn; exact (hn he').elim
                · rw [ite_eq_right he']
                  refine Finset.sum_eq_zero fun b hb => ?_
                  have hne : e ≠ b := fun h => he' (h ▸ hb)
                  exact ite_eq_right hne
        have hfilt_eq : E.filter (fun e => e ∈ E') = E ∩ E' := by
          ext e; simp
        rw [hs1, ← Finset.sum_filter, hfilt_eq]
        simp
    _ = _ := by push_cast; ring

lemma bVec_normSq {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    Kitaev.vectorNormSq (bVec E) = 1 := by
  have hm_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE.1
  have h1 := Kitaev.overlap_self (bVec E)
  change star (bVec E) ⬝ᵥ bVec E = (Kitaev.vectorNormSq (bVec E) : ℂ) at h1
  rw [bVec_dotProduct E E, Finset.inter_self, Real.mul_self_sqrt (le_of_lt hm_pos),
    div_self (ne_of_gt hm_pos), Complex.ofReal_one] at h1
  exact Complex.ofReal_injective h1.symm

lemma overlap_bVec_w4Vec {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    Kitaev.overlap (bVec E) (w4Vec E) = 0 := by
  change star (bVec E) ⬝ᵥ w4Vec E = 0
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hex : ∃ e ∈ E, x = indWord e
  · obtain ⟨e₁, he₁, rfl⟩ := hex
    have hw0 : w4Vec E (indWord e₁) = 0 := by
      unfold w4Vec
      suffices hempty : ((E ×ˢ E).filter fun p =>
          Disjoint p.1 p.2 ∧ indWord (p.1 ∪ p.2) = indWord e₁) = ∅ by
        rw [hempty]; simp
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have hp1 : p.1 ∈ E := (Finset.mem_product.mp hp).1
      have hp2 : p.2 ∈ E := (Finset.mem_product.mp hp).2
      rintro ⟨hdisj, hind⟩
      have heq : p.1 ∪ p.2 = e₁ := indWord_inj hind
      have hc : (p.1 ∪ p.2).card = e₁.card := congrArg Finset.card heq
      rw [Finset.card_union_of_disjoint hdisj, hE.2.1 p.1 hp1, hE.2.1 p.2 hp2,
        hE.2.1 e₁ he₁] at hc
      omega
    rw [hw0, mul_zero]
  · have hb0 : bVec E x = 0 := by
      unfold bVec
      suffices hs : (∑ e ∈ E, if x = indWord e then (1 : ℂ) else 0) = 0 by
        rw [hs, mul_zero]
      refine Finset.sum_eq_zero fun e he => ?_
      have hne : x ≠ indWord e := fun h => hex ⟨e, he, h⟩
      exact ite_eq_right hne
    simp [hb0]

lemma w4Vec_normSq_le {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    Kitaev.vectorNormSq (w4Vec E) ≤ 6 * θBlock ^ 2 := by
  have hm_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE.1
  let pairsAt : UniformWord 2 K → Finset (Finset (Fin K) × Finset (Fin K)) :=
    fun x => (E ×ˢ E).filter fun p => Disjoint p.1 p.2 ∧ indWord (p.1 ∪ p.2) = x
  have hcard_le_6 : ∀ x : UniformWord 2 K, (pairsAt x).card ≤ 6 := by
    intro x
    by_cases hne : (pairsAt x).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_prod := (Finset.mem_filter.mp hp₀).1
      have hp₀_prop := (Finset.mem_filter.mp hp₀).2
      let S : Finset (Fin K) := p₀.1 ∪ p₀.2
      have hS_card : S.card = 4 := by
        dsimp [S]
        rw [Finset.card_union_of_disjoint hp₀_prop.1,
          hE.2.1 p₀.1 (Finset.mem_product.mp hp₀_prod).1,
          hE.2.1 p₀.2 (Finset.mem_product.mp hp₀_prod).2]
      have hmap : ∀ p ∈ pairsAt x, p.1 ∈ S.powersetCard 2 := by
        intro p hp
        have hp_prod := (Finset.mem_filter.mp hp).1
        have hp_prop := (Finset.mem_filter.mp hp).2
        have hEqS : p.1 ∪ p.2 = S := indWord_inj (hp_prop.2.trans hp₀_prop.2.symm)
        refine Finset.mem_powersetCard.mpr ⟨?_, hE.2.1 p.1 (Finset.mem_product.mp hp_prod).1⟩
        rw [← hEqS]; exact Finset.subset_union_left
      have hinj : Set.InjOn Prod.fst (pairsAt x : Set (Finset (Fin K) × Finset (Fin K))) := by
        intro p₁ hp₁ p₂ hp₂ hfst
        have hp₁_prop := (Finset.mem_filter.mp hp₁).2
        have hp₂_prop := (Finset.mem_filter.mp hp₂).2
        have hEq1 : p₁.1 ∪ p₁.2 = S := indWord_inj (hp₁_prop.2.trans hp₀_prop.2.symm)
        have hEq2 : p₂.1 ∪ p₂.2 = S := indWord_inj (hp₂_prop.2.trans hp₀_prop.2.symm)
        have hsnd1 : p₁.2 = S \ p₁.1 := by
          rw [← hEq1, Finset.union_sdiff_cancel_left hp₁_prop.1]
        have hsnd2 : p₂.2 = S \ p₂.1 := by
          rw [← hEq2, Finset.union_sdiff_cancel_left hp₂_prop.1]
        exact Prod.ext hfst (by rw [hsnd1, hsnd2, hfst])
      have hle := Finset.card_le_card_of_injOn Prod.fst hmap hinj
      rw [Finset.card_powersetCard, hS_card] at hle
      exact le_trans hle (by decide)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hsum_cards : (∑ x : UniformWord 2 K, (pairsAt x).card) ≤ E.card * E.card := by
    let allDisj := (E ×ˢ E).filter fun p => Disjoint p.1 p.2
    have hEq : (∑ x : UniformWord 2 K, (pairsAt x).card) = allDisj.card := by
      have h1 : ∀ x : UniformWord 2 K,
          (pairsAt x).card = ∑ p ∈ allDisj, if indWord (p.1 ∪ p.2) = x then 1 else 0 := by
        intro x
        rw [← Finset.card_filter]
        congr 1; ext p
        simp [pairsAt, allDisj, and_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ p ∈ allDisj,
          (∑ x : UniformWord 2 K, if indWord (p.1 ∪ p.2) = x then 1 else 0) = 1 := by
        intro p _
        rw [Finset.sum_eq_single (indWord (p.1 ∪ p.2))]
        · simp
        · intro x _ hx; exact ite_eq_right hx.symm
        · simp
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hEq]
    calc allDisj.card ≤ (E ×ˢ E).card := Finset.card_filter_le _ _
      _ = E.card * E.card := Finset.card_product E E
  have hnorm_x : ∀ x : UniformWord 2 K,
      ‖w4Vec E x‖ ^ 2 = (θBlock / (E.card : ℝ)) ^ 2 * ((pairsAt x).card : ℝ) ^ 2 := by
    intro x
    have hc_nn : 0 ≤ (θBlock / (E.card : ℝ)) * ((pairsAt x).card : ℝ) :=
      mul_nonneg (div_nonneg (le_of_lt θBlock_pos) (le_of_lt hm_pos)) (Nat.cast_nonneg _)
    have hwx : w4Vec E x = (((θBlock / (E.card : ℝ)) * ((pairsAt x).card : ℝ) : ℝ) : ℂ) := by
      unfold w4Vec; push_cast; rfl
    rw [hwx, Complex.norm_real, Real.norm_of_nonneg hc_nn, mul_pow]
  unfold Kitaev.vectorNormSq
  simp_rw [hnorm_x]
  rw [← Finset.mul_sum]
  calc (θBlock / (E.card : ℝ)) ^ 2 * ∑ x : UniformWord 2 K, ((pairsAt x).card : ℝ) ^ 2
      ≤ (θBlock / (E.card : ℝ)) ^ 2 * ∑ x : UniformWord 2 K, (6 : ℝ) * ((pairsAt x).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
        have h6 : ((pairsAt x).card : ℝ) ≤ 6 := by exact_mod_cast hcard_le_6 x
        have h0 : (0 : ℝ) ≤ ((pairsAt x).card : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ = (θBlock / (E.card : ℝ)) ^ 2 * ((6 : ℝ) * ∑ x : UniformWord 2 K, ((pairsAt x).card : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (θBlock / (E.card : ℝ)) ^ 2 * ((6 : ℝ) * ((E.card : ℝ) * (E.card : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
        exact_mod_cast hsum_cards
    _ = 6 * θBlock ^ 2 := by
        field_simp [ne_of_gt hm_pos]

lemma graphBlockHam_mulVec_vacVec {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    (graphBlockHam E hE).matrix *ᵥ vacVec K = (- θBlock : ℂ) • bVec E := by
  funext x
  rw [graphBlockHam_mulVec E hE (vacVec K) x]
  have hdiag : (graphDiagVal E x : ℂ) * vacVec K x = 0 := by
    by_cases hx : x = vacWord K
    · subst hx
      have hhw : hammingWeight (vacWord K) = 0 := by
        unfold hammingWeight vacWord; simp
      have heo : edgeOnes E (vacWord K) = 0 := by
        unfold edgeOnes
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h1
        obtain ⟨v₀, hv₀⟩ : e.Nonempty := Finset.card_pos.mp (by rw [hE.2.1 e he]; norm_num)
        have := h1 v₀ hv₀
        simp [vacWord] at this
      simp [graphDiagVal, hhw, heo]
    · simp [vacVec, hx]
  rw [hdiag, zero_add]
  simp only [Pi.smul_apply, bVec, smul_eq_mul]
  have hflip_iff : ∀ e ∈ E,
      (if edgeActive e x then
          (- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) * vacVec K (flipEdge e x)
        else 0) =
        (- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) * (if x = indWord e then (1 : ℂ) else 0) := by
    intro e _
    by_cases hxe : x = indWord e
    · subst hxe
      have hact : edgeActive e (indWord e) :=
        Or.inr fun i hi => by simp [indWord, hi]
      have hfv : flipEdge e (indWord e) = vacWord K := by
        funext i
        by_cases hi : i ∈ e <;> simp [flipEdge, indWord, vacWord, hi, flipBit]
      rw [ite_eq_left hact]
      simp [hfv, vacVec]
    · rw [ite_eq_right hxe, mul_zero]
      have hfv : flipEdge e x ≠ vacWord K := by
        intro heq
        apply hxe
        have h1 := congrArg (flipEdge e) heq
        rw [flipEdge_involutive] at h1
        have h2 : flipEdge e (vacWord K) = indWord e := by
          funext i
          by_cases hi : i ∈ e <;> simp [flipEdge, indWord, vacWord, hi, flipBit]
        exact h1.trans h2
      by_cases hact : edgeActive e x
      · rw [ite_eq_left hact]; simp [vacVec, hfv]
      · rw [ite_eq_right hact]
  rw [Finset.sum_congr rfl hflip_iff, ← Finset.mul_sum]
  ring

lemma graphBlockHam_mulVec_bVec {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    (graphBlockHam E hE).matrix *ᵥ bVec E =
      (- θBlock : ℂ) • vacVec K + (3 / 4 : ℂ) • bVec E - w4Vec E := by
  have hm_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE.1
  let basisInd : Finset (Fin K) → UniformWord 2 K → ℂ :=
    fun e₀ y => if y = indWord e₀ then 1 else 0
  have hb_eq : bVec E = ((Real.sqrt (E.card : ℝ))⁻¹ : ℂ) • ∑ e₀ ∈ E, basisInd e₀ := by
    funext y
    simp [bVec, basisInd, Finset.sum_apply]
  rw [hb_eq, Matrix.mulVec_smul, Matrix.mulVec_sum]
  have hEach : ∀ e₀ ∈ E, ∀ x : UniformWord 2 K,
      ((graphBlockHam E hE).matrix *ᵥ basisInd e₀) x =
        (3 / 4 : ℂ) * basisInd e₀ x +
          (- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) * vacVec K x -
          ((θBlock / Real.sqrt (E.card : ℝ) : ℝ) : ℂ) *
            ∑ e ∈ E.filter (fun e => Disjoint e e₀),
              if x = indWord (e ∪ e₀) then (1 : ℂ) else 0 := by
    intro e₀ he₀ x
    rw [graphBlockHam_mulVec E hE (basisInd e₀) x]
    have hdiag : (graphDiagVal E x : ℂ) * basisInd e₀ x = (3 / 4 : ℂ) * basisInd e₀ x := by
      by_cases hx : x = indWord e₀
      · subst hx
        have hhw : hammingWeight (indWord e₀) = 2 := by
          have heq : (Finset.univ.filter fun i : Fin K => indWord e₀ i = 1) = e₀ := by
            ext i; simp [indWord]
          unfold hammingWeight; rw [heq]; exact hE.2.1 e₀ he₀
        have heo : edgeOnes E (indWord e₀) = 1 := by
          have heq : (E.filter fun e => ∀ i ∈ e, indWord e₀ i = 1) = {e₀} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨heE, hsub⟩
              have hs : e ⊆ e₀ := fun i hi => by
                have := hsub i hi; simpa [indWord] using this
              exact Finset.eq_of_subset_of_card_le hs (by rw [hE.2.1 e heE, hE.2.1 e₀ he₀])
            · rintro rfl
              exact ⟨he₀, fun i hi => by simp [indWord, hi]⟩
          unfold edgeOnes; rw [heq, Finset.card_singleton]
        unfold graphDiagVal; rw [hhw, heo]; norm_num
      · simp [basisInd, hx]
    rw [hdiag]
    have hoff_term : ∀ e ∈ E,
        (if edgeActive e x then
            (- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) * basisInd e₀ (flipEdge e x)
          else 0) =
          (- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) *
            ((if e = e₀ then vacVec K x else 0) +
              (if Disjoint e e₀ ∧ x = indWord (e ∪ e₀) then (1 : ℂ) else 0)) := by
      intro e he
      obtain ⟨v₀, hv₀⟩ : e₀.Nonempty := Finset.card_pos.mp (by rw [hE.2.1 e₀ he₀]; norm_num)
      by_cases hfx : flipEdge e x = indWord e₀
      · have hx_eq : x = flipEdge e (indWord e₀) := by
          have h1 := congrArg (flipEdge e) hfx
          rwa [flipEdge_involutive] at h1
        have hact_iff : edgeActive e x ↔ (e = e₀ ∨ Disjoint e e₀) := by
          have hact_f : edgeActive e x ↔ edgeActive e (indWord e₀) := by
            rw [hx_eq]
            unfold edgeActive
            constructor
            · rintro (h0 | h1)
              · refine Or.inr fun i hi => ?_
                have := h0 i hi
                rcases fin2_eq_zero_or_one (indWord e₀ i) with hz | ho
                · simp [flipEdge, hi, hz, flipBit] at this
                · exact ho
              · refine Or.inl fun i hi => ?_
                have := h1 i hi
                rcases fin2_eq_zero_or_one (indWord e₀ i) with hz | ho
                · exact hz
                · simp [flipEdge, hi, ho, flipBit] at this
            · rintro (h0 | h1)
              · exact Or.inr fun i hi => by simp [flipEdge, hi, h0 i hi, flipBit]
              · exact Or.inl fun i hi => by simp [flipEdge, hi, h1 i hi, flipBit]
          rw [hact_f]
          unfold edgeActive
          constructor
          · rintro (h0 | h1)
            · refine Or.inr (Finset.disjoint_left.mpr fun i hi hie₀ => ?_)
              have := h0 i hi; simp [indWord, hie₀] at this
            · refine Or.inl (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
                (by rw [hE.2.1 e he, hE.2.1 e₀ he₀]))
              have := h1 i hi; simpa [indWord] using this
          · rintro (rfl | hdisj)
            · exact Or.inr fun i hi => by simp [indWord, hi]
            · exact Or.inl fun i hi => by
                have hni : i ∉ e₀ := Finset.disjoint_left.mp hdisj hi
                simp [indWord, hni]
        by_cases hee : e = e₀
        · subst hee
          have hact : edgeActive e x := hact_iff.mpr (Or.inl rfl)
          have hndisj : ¬ Disjoint e e := by
            intro hd; exact Finset.disjoint_left.mp hd hv₀ hv₀
          have hxv : x = vacWord K := by
            rw [hx_eq]; funext i
            by_cases hi : i ∈ e <;> simp [flipEdge, indWord, vacWord, hi, flipBit]
          have hne_e : e ≠ ∅ := Finset.Nonempty.ne_empty ⟨v₀, hv₀⟩
          rw [ite_eq_left hact, hfx]
          simp [basisInd, hne_e, vacVec, hxv]
        · by_cases hdisj : Disjoint e e₀
          · have hact : edgeActive e x := hact_iff.mpr (Or.inr hdisj)
            have hxu : x = indWord (e ∪ e₀) := by
              rw [hx_eq]; funext i
              by_cases hie : i ∈ e
              · have hnie₀ : i ∉ e₀ := Finset.disjoint_left.mp hdisj hie
                simp [flipEdge, indWord, hie, hnie₀, flipBit]
              · by_cases hie₀ : i ∈ e₀ <;> simp [flipEdge, indWord, hie, hie₀]
            rw [ite_eq_left hact, hfx]
            simp [basisInd, hee, hdisj, hxu]
          · have hnact : ¬ edgeActive e x := fun ha =>
              (hact_iff.mp ha).elim hee hdisj
            simp [ite_eq_right hnact, hee, hdisj]
      · have h1 : (if e = e₀ then vacVec K x else 0) = 0 := by
          by_cases hee : e = e₀
          · subst hee
            have hnv : x ≠ vacWord K := by
              intro hxv; apply hfx; rw [hxv]; funext i
              by_cases hi : i ∈ e <;> simp [flipEdge, vacWord, indWord, hi, flipBit]
            simp [vacVec, hnv]
          · simp [hee]
        have h2 : ¬ (Disjoint e e₀ ∧ x = indWord (e ∪ e₀)) := by
          rintro ⟨hdisj, hxu⟩; apply hfx; rw [hxu]; funext i
          by_cases hie : i ∈ e
          · have hnie₀ : i ∉ e₀ := Finset.disjoint_left.mp hdisj hie
            simp [flipEdge, indWord, hie, hnie₀, flipBit]
          · by_cases hie₀ : i ∈ e₀ <;> simp [flipEdge, indWord, hie, hie₀]
        rw [h1, ite_eq_right h2, add_zero, mul_zero]
        by_cases hact : edgeActive e x
        · rw [ite_eq_left hact]; simp [basisInd, hfx]
        · rw [ite_eq_right hact]
    rw [Finset.sum_congr rfl hoff_term, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hs1 : (∑ e ∈ E, if e = e₀ then vacVec K x else 0) = vacVec K x := by
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ he_ne; exact ite_eq_right he_ne
      · intro hn; exact (hn he₀).elim
    have hs2 : (∑ e ∈ E, if Disjoint e e₀ ∧ x = indWord (e ∪ e₀) then (1 : ℂ) else 0) =
        ∑ e ∈ E.filter (fun e => Disjoint e e₀), if x = indWord (e ∪ e₀) then (1 : ℂ) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hd : Disjoint e e₀ <;> by_cases hx : x = indWord (e ∪ e₀) <;> simp [hd, hx]
    rw [hs1, hs2]
    push_cast; ring
  funext x
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun e₀ he₀ => hEach e₀ he₀ x]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hw4_sum : (∑ e₀ ∈ E, ∑ e ∈ E.filter (fun e => Disjoint e e₀),
      if x = indWord (e ∪ e₀) then (1 : ℂ) else 0) =
      ((((E ×ˢ E).filter fun p => Disjoint p.1 p.2 ∧ indWord (p.1 ∪ p.2) = x).card : ℝ) : ℂ) := by
    have h1 : (∑ e₀ ∈ E, ∑ e ∈ E.filter (fun e => Disjoint e e₀),
        if x = indWord (e ∪ e₀) then (1 : ℂ) else 0) =
        ∑ e₀ ∈ E, ∑ e ∈ E, if Disjoint e e₀ ∧ indWord (e ∪ e₀) = x then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun e₀ _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hd : Disjoint e e₀ <;> by_cases hx : x = indWord (e ∪ e₀)
      · simp [hd, hx]
      · have hx' : indWord (e ∪ e₀) ≠ x := fun h => hx h.symm
        simp [hd, hx, hx']
      · simp [hd]
      · simp [hd]
    rw [h1, Finset.sum_comm, ← Finset.sum_product']
    rw [← Finset.sum_filter]
    simp
  rw [hw4_sum, Finset.sum_const, nsmul_eq_mul]
  simp only [w4Vec, basisInd]
  have hsq : Real.sqrt (E.card : ℝ) * Real.sqrt (E.card : ℝ) = (E.card : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hm_pos)
  have h1 : ((Real.sqrt (E.card : ℝ))⁻¹ : ℂ) *
      ((- (θBlock / Real.sqrt (E.card : ℝ)) : ℂ) * ((E.card : ℂ) * vacVec K x)) =
      (- θBlock : ℂ) * vacVec K x := by
    have hr : (Real.sqrt (E.card : ℝ))⁻¹ * (- (θBlock / Real.sqrt (E.card : ℝ)) * (E.card : ℝ)) =
        - θBlock := by
      calc (Real.sqrt (E.card : ℝ))⁻¹ * (- (θBlock / Real.sqrt (E.card : ℝ)) * (E.card : ℝ))
          = - (θBlock * ((Real.sqrt (E.card : ℝ) * Real.sqrt (E.card : ℝ))⁻¹ * (E.card : ℝ))) := by
            rw [div_eq_mul_inv, mul_inv]; ring
        _ = - θBlock := by
            rw [hsq, inv_mul_cancel₀ (ne_of_gt hm_pos), mul_one]
    calc _ = (((Real.sqrt (E.card : ℝ))⁻¹ *
              (- (θBlock / Real.sqrt (E.card : ℝ)) * (E.card : ℝ)) : ℝ) : ℂ) * vacVec K x := by
          push_cast; ring
      _ = _ := by rw [hr]; push_cast; rfl
  have h2 : ((Real.sqrt (E.card : ℝ))⁻¹ : ℂ) *
      (((θBlock / Real.sqrt (E.card : ℝ) : ℝ) : ℂ) *
        ((((E ×ˢ E).filter fun p => Disjoint p.1 p.2 ∧ indWord (p.1 ∪ p.2) = x).card : ℝ) : ℂ)) =
      (((θBlock / (E.card : ℝ) : ℝ) : ℂ) *
        ((((E ×ˢ E).filter fun p => Disjoint p.1 p.2 ∧ indWord (p.1 ∪ p.2) = x).card : ℝ) : ℂ)) := by
    have hr : (Real.sqrt (E.card : ℝ))⁻¹ * (θBlock / Real.sqrt (E.card : ℝ)) =
        θBlock / (E.card : ℝ) := by
      rw [inv_mul_eq_div, div_div, hsq]
    let cnt : ℂ :=
      ((((E ×ˢ E).filter fun p => Disjoint p.1 p.2 ∧ indWord (p.1 ∪ p.2) = x).card : ℝ) : ℂ)
    calc ((Real.sqrt (E.card : ℝ))⁻¹ : ℂ) * (((θBlock / Real.sqrt (E.card : ℝ) : ℝ) : ℂ) * cnt)
        = (((Real.sqrt (E.card : ℝ))⁻¹ * (θBlock / Real.sqrt (E.card : ℝ)) : ℝ) : ℂ) * cnt := by
          push_cast; ring
      _ = _ := by rw [hr]
  linear_combination h1 - h2

lemma graphBlock_groundEnergy_bounds {K : ℕ} (E : Finset (Finset (Fin K)))
    (hE : IsValidEdgeSet K E) :
    - (2 * θBlock) ≤ groundEnergy (graphBlockHam E hE).matrix ∧
      groundEnergy (graphBlockHam E hE).matrix < 0 := by
  let H := (graphBlockHam E hE).matrix
  have hH : H.IsHermitian := graphBlockHam_matrix_isHermitian E hE
  have hne_univ : (Finset.univ : Finset (UniformWord 2 K)).Nonempty :=
    ⟨vacWord K, Finset.mem_univ _⟩
  have hEg_def : groundEnergy H =
      (Finset.univ : Finset (UniformWord 2 K)).inf' hne_univ hH.eigenvalues := by
    simp only [groundEnergy, hH, hne_univ, ↓reduceDIte]
  constructor
  · rw [hEg_def]
    refine Finset.le_inf' hne_univ _ fun j _ => ?_
    let u : UniformWord 2 K → ℂ := ⇑(hH.eigenvectorBasis j)
    have hu_norm : Kitaev.vectorNormSq u = 1 := Kitaev.vectorNormSq_eigenvectorBasis hH j
    have hu_en : Kitaev.energy H u = hH.eigenvalues j := (hH.eigenvalues_eq j).symm
    let c₀_u : ℂ := u (vacWord K)
    let v : UniformWord 2 K → ℂ := u - c₀_u • vacVec K
    have hv0 : v (vacWord K) = 0 := by simp [v, c₀_u, vacVec]
    have hu_decomp : u = c₀_u • vacVec K + v := by
      funext x; simp [v]
    have hc_le1 : ‖c₀_u‖ ≤ 1 := by
      have h1 : ‖u (vacWord K)‖ ^ 2 ≤ Kitaev.vectorNormSq u := by
        unfold Kitaev.vectorNormSq
        exact Finset.single_le_sum (fun x _ => sq_nonneg ‖u x‖) (Finset.mem_univ (vacWord K))
      rw [hu_norm] at h1
      nlinarith [norm_nonneg c₀_u]
    have hv_le1 : Real.sqrt (Kitaev.vectorNormSq v) ≤ 1 := by
      have hv_eq : Kitaev.vectorNormSq v + ‖c₀_u‖ ^ 2 = Kitaev.vectorNormSq u := by
        unfold Kitaev.vectorNormSq
        have hpair : ({vacWord K} : Finset (UniformWord 2 K)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair]
        have hs1 : ∑ x ∈ Finset.univ \ {vacWord K}, ‖v x‖ ^ 2 =
            ∑ x ∈ Finset.univ \ {vacWord K}, ‖u x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ vacWord K := fun h =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mpr h)
          simp [v, vacVec, hne]
        rw [hs1, Finset.sum_singleton, Finset.sum_singleton, hv0]
        simp [c₀_u]
      rw [hu_norm] at hv_eq
      exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖c₀_u‖])
    have hEn_u : Kitaev.energy H u =
        Kitaev.energy H v + 2 * (star c₀_u * ((-θBlock : ℂ) * (star (bVec E) ⬝ᵥ v))).re := by
      have hHv0 : H *ᵥ (c₀_u • vacVec K) = (c₀_u * (-θBlock : ℂ)) • bVec E := by
        rw [Matrix.mulVec_smul, graphBlockHam_mulVec_vacVec E hE, smul_smul]
      have hvac_Hv : star (vacVec K) ⬝ᵥ (H *ᵥ v) = (-θBlock : ℂ) * (star (bVec E) ⬝ᵥ v) := by
        have hm := (Kitaev.overlap_mulVec_left Hᴴ (vacVec K) v).symm
        rw [Matrix.conjTranspose_conjTranspose, hH.eq, graphBlockHam_mulVec_vacVec E hE] at hm
        change star (vacVec K) ⬝ᵥ (H *ᵥ v) = star ((-θBlock : ℂ) • bVec E) ⬝ᵥ v at hm
        rw [hm]
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
          star_neg, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hvac_Hvac : star (c₀_u • vacVec K) ⬝ᵥ (H *ᵥ (c₀_u • vacVec K)) = 0 := by
        rw [hHv0]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = vacWord K
        · subst hx; simp [bVec_apply_vac E hE]
        · simp [vacVec, hx]
      have hv_Hvac : (star v ⬝ᵥ (H *ᵥ (c₀_u • vacVec K))).re =
          (star (c₀_u • vacVec K) ⬝ᵥ (H *ᵥ v)).re := by
        have hm := (Kitaev.overlap_mulVec_left Hᴴ v (c₀_u • vacVec K)).symm
        rw [Matrix.conjTranspose_conjTranspose, hH.eq] at hm
        change star v ⬝ᵥ (H *ᵥ (c₀_u • vacVec K)) = star (H *ᵥ v) ⬝ᵥ (c₀_u • vacVec K) at hm
        have hconj : star (H *ᵥ v) ⬝ᵥ (c₀_u • vacVec K) =
            star (star (c₀_u • vacVec K) ⬝ᵥ (H *ᵥ v)) := by
          simp [dotProduct, mul_comm]
        rw [hm, hconj, Complex.star_def, Complex.conj_re]
      have hvc : star (c₀_u • vacVec K) ⬝ᵥ (H *ᵥ v) =
          star c₀_u * (star (vacVec K) ⬝ᵥ (H *ᵥ v)) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      change (star u ⬝ᵥ (H *ᵥ u)).re = _
      conv_lhs => rw [hu_decomp]
      rw [Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hvac_Hvac, zero_add]
      simp only [Complex.add_re]
      rw [hv_Hvac, hvc, hvac_Hv]
      change (star c₀_u * (-↑θBlock * star (bVec E) ⬝ᵥ v)).re +
          ((star c₀_u * (-↑θBlock * star (bVec E) ⬝ᵥ v)).re + Kitaev.energy H v) = _
      ring
    have hcs_bv : ‖star c₀_u * ((-θBlock : ℂ) * (star (bVec E) ⬝ᵥ v))‖ ≤ θBlock := by
      rw [norm_mul, norm_star, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt θBlock_pos)]
      have hbv := norm_dotProduct_le (bVec E) v
      have hb1 : (∑ a : UniformWord 2 K, ‖bVec E a‖ ^ 2) = 1 := bVec_normSq E hE
      have hv_eq : (∑ a : UniformWord 2 K, ‖v a‖ ^ 2) = Kitaev.vectorNormSq v := rfl
      rw [hb1, Real.sqrt_one, one_mul, hv_eq] at hbv
      have h1 : θBlock * ‖star (bVec E) ⬝ᵥ v‖ ≤ θBlock * 1 :=
        mul_le_mul_of_nonneg_left (le_trans hbv hv_le1) (le_of_lt θBlock_pos)
      have h1_nn : 0 ≤ θBlock * ‖star (bVec E) ⬝ᵥ v‖ :=
        mul_nonneg (le_of_lt θBlock_pos) (norm_nonneg _)
      calc ‖c₀_u‖ * (θBlock * ‖star (bVec E) ⬝ᵥ v‖)
          ≤ 1 * (θBlock * 1) :=
            mul_le_mul hc_le1 h1 h1_nn zero_le_one
        _ = θBlock := by ring
    have hre_ge : -θBlock ≤ (star c₀_u * ((-θBlock : ℂ) * (star (bVec E) ⬝ᵥ v))).re := by
      have habs := Complex.abs_re_le_norm (star c₀_u * ((-θBlock : ℂ) * (star (bVec E) ⬝ᵥ v)))
      linarith [(abs_le.mp habs).1, hcs_bv]
    have hv_en_ge : 0 ≤ Kitaev.energy H v :=
      le_trans (mul_nonneg (le_of_lt γBlock_pos) (Kitaev.vectorNormSq_nonneg v))
        (graphBlock_perp_energy_lower E hE v hv0)
    linarith [hu_en, hEn_u, hv_en_ge, hre_ge]
  · let α_tr : ℝ := 4 * θBlock / 3
    let ψ : UniformWord 2 K → ℂ := vacVec K + (α_tr : ℂ) • bVec E
    have hEn_ψ : Kitaev.energy H ψ = - (4 / 3) * θBlock ^ 2 := by
      have hHψ : H *ᵥ ψ = ((-θBlock * α_tr : ℝ) : ℂ) • vacVec K +
          ((-θBlock + (3 / 4) * α_tr : ℝ) : ℂ) • bVec E - (α_tr : ℂ) • w4Vec E := by
        dsimp [ψ]
        rw [Matrix.mulVec_add, graphBlockHam_mulVec_vacVec E hE, Matrix.mulVec_smul,
          graphBlockHam_mulVec_bVec E hE]
        funext x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        norm_num; ring
      have hov_vb : star (vacVec K) ⬝ᵥ bVec E = 0 := by
        rw [dotProduct, Finset.sum_eq_single (vacWord K)]
        · simp [vacVec, bVec_apply_vac E hE]
        · intro x _ hx; simp [vacVec, hx]
        · simp
      have hov_bv : star (bVec E) ⬝ᵥ vacVec K = 0 := by
        have h : star (bVec E) ⬝ᵥ vacVec K = star (star (vacVec K) ⬝ᵥ bVec E) := by
          simp [dotProduct, mul_comm]
        rw [h, hov_vb, star_zero]
      have hov_vw : star (vacVec K) ⬝ᵥ w4Vec E = 0 := by
        rw [dotProduct, Finset.sum_eq_single (vacWord K)]
        · simp [vacVec, w4Vec_apply_vac E hE]
        · intro x _ hx; simp [vacVec, hx]
        · simp
      have hov_bw : star (bVec E) ⬝ᵥ w4Vec E = 0 := overlap_bVec_w4Vec E hE
      have hov_vv : star (vacVec K) ⬝ᵥ vacVec K = 1 := by
        simpa only [Kitaev.overlap, vacVec_normSq K, Complex.ofReal_one] using
          Kitaev.overlap_self (vacVec K)
      have hov_bb : star (bVec E) ⬝ᵥ bVec E = 1 := by
        simpa only [Kitaev.overlap, bVec_normSq E hE, Complex.ofReal_one] using
          Kitaev.overlap_self (bVec E)
      have hdot_ψ : star ψ ⬝ᵥ (H *ᵥ ψ) = ((- (4 / 3) * θBlock ^ 2 : ℝ) : ℂ) := by
        rw [hHψ]
        dsimp [ψ]
        simp only [star_add, star_smul, add_dotProduct, dotProduct_sub, dotProduct_add,
          smul_dotProduct, dotProduct_smul, hov_vv, hov_vb, hov_bv, hov_bb, hov_vw, hov_bw,
          smul_zero, add_zero, zero_add, sub_zero, star_trivial, Complex.real_smul, mul_one]
        dsimp [α_tr]
        push_cast; ring
      change (star ψ ⬝ᵥ (H *ᵥ ψ)).re = _
      rw [hdot_ψ, Complex.ofReal_re]
    by_contra hge
    have h0_le : 0 ≤ groundEnergy H := le_of_not_gt hge
    have ha_le : ∀ j, groundEnergy H ≤ hH.eigenvalues j := fun j => by
      rw [hEg_def]; exact Finset.inf'_le _ (Finset.mem_univ j)
    have hlow := Kitaev.eigenvalue_lower_energy hH ha_le ψ
    have hnn : 0 ≤ groundEnergy H * Kitaev.vectorNormSq ψ :=
      mul_nonneg h0_le (Kitaev.vectorNormSq_nonneg ψ)
    rw [hEn_ψ] at hlow
    have hneg : - (4 / 3) * θBlock ^ 2 < 0 := by norm_num [θBlock]
    linarith

/-- Every entry of `(graphBlockHam E hE).matrix` has zero imaginary part. -/
lemma graphBlockHam_matrix_im_zero {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E)
    (x y : UniformWord 2 K) : ((graphBlockHam E hE).matrix x y).im = 0 := by
  have hmat : (graphBlockHam E hE).matrix =
      ∑ e ∈ E, spinLift (d := fun _ : Fin K => 2) e (graphEdgeTerm E hE e) := rfl
  rw [hmat, Matrix.sum_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases hEq : EqOutside (d := fun _ : Fin K => 2) e x y
  · rw [spinLift_entry_of_eqOutside _ hEq]
    simp [graphEdgeTerm]
  · rw [spinLift_entry_of_not_eqOutside _ hEq]
    simp

/-- Real-amplitude ground-state vector `gR : UniformWord 2 K → ℝ` of `graphBlockHam E hE`, chosen
with strictly positive vacuum amplitude `0 < gR (vacWord K)`. -/
def graphBlockGroundReal {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    UniformWord 2 K → ℝ :=
  let hH := graphBlockHam_matrix_isHermitian E hE
  let hne : (Finset.univ : Finset (UniformWord 2 K)).Nonempty := ⟨vacWord K, Finset.mem_univ _⟩
  let i₀ := Classical.choose (Finset.exists_mem_eq_inf' hne hH.eigenvalues)
  let u₀ : UniformWord 2 K → ℂ := ⇑(hH.eigenvectorBasis i₀)
  let ph : ℂ := star (u₀ (vacWord K)) / (‖u₀ (vacWord K)‖ : ℂ)
  fun x => (ph * u₀ x).re

/-- Complexified canonical unit ground state `g_E` of `graphBlockHam E hE`. -/
def graphBlockGroundVec {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    UniformWord 2 K → ℂ :=
  fun x => (graphBlockGroundReal E hE x : ℂ)

/-- Fundamental spectral properties of `graphBlockGroundVec E hE`: unit norm, strictly positive
vacuum amplitude, exact ground-state eigenvector equation, and operator gap
`H_E - λ₀ I ≽ (1 / 5) (I - |g_E⟩⟨g_E|)`. -/
theorem graphBlockGroundVec_spec {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    let H := (graphBlockHam E hE).matrix
    let g := graphBlockGroundVec E hE
    let Λ₀ := groundEnergy H
    (star g ⬝ᵥ g).re = 1 ∧
    Kitaev.vectorNormSq g = 1 ∧
    0 < graphBlockGroundReal E hE (vacWord K) ∧
    H *ᵥ g = (Λ₀ : ℂ) • g ∧
    ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) -
      (γBlock : ℂ) • ((1 : UniformOp 2 K) - Matrix.vecMulVec g (star g))).PosSemidef := by
  intro H g Λ₀
  let hH := graphBlockHam_matrix_isHermitian E hE
  let hne : (Finset.univ : Finset (UniformWord 2 K)).Nonempty := ⟨vacWord K, Finset.mem_univ _⟩
  let i₀ := Classical.choose (Finset.exists_mem_eq_inf' hne hH.eigenvalues)
  have hi₀_spec := (Classical.choose_spec (Finset.exists_mem_eq_inf' hne hH.eigenvalues)).2
  have hEg_def : Λ₀ = (Finset.univ : Finset (UniformWord 2 K)).inf' hne hH.eigenvalues := by
    dsimp [Λ₀, H]; simp only [groundEnergy, hH, hne, ↓reduceDIte]
  have hi₀ : hH.eigenvalues i₀ = Λ₀ := hi₀_spec.symm.trans hEg_def.symm
  have hΛ_lt : Λ₀ < 0 := (graphBlock_groundEnergy_bounds E hE).2
  let u₀ : UniformWord 2 K → ℂ := ⇑(hH.eigenvectorBasis i₀)
  have hu₀_norm : Kitaev.vectorNormSq u₀ = 1 := Kitaev.vectorNormSq_eigenvectorBasis hH i₀
  have hu₀_eig : H *ᵥ u₀ = (Λ₀ : ℂ) • u₀ := by
    calc H *ᵥ u₀ = (hH.eigenvalues i₀) • u₀ := hH.mulVec_eigenvectorBasis i₀
      _ = (Λ₀ : ℂ) • u₀ := by rw [hi₀]; funext x; simp [Complex.real_smul]
  have hu₀_vac_ne : u₀ (vacWord K) ≠ 0 := by
    intro hz
    have hen : Kitaev.energy H u₀ = Λ₀ := by rw [← hi₀]; exact (hH.eigenvalues_eq i₀).symm
    have hlow := graphBlock_perp_energy_lower E hE u₀ hz
    rw [hu₀_norm, mul_one, hen] at hlow
    linarith [γBlock_pos]
  let ph : ℂ := star (u₀ (vacWord K)) / (‖u₀ (vacWord K)‖ : ℂ)
  have hph_norm : ‖ph‖ = 1 := by
    change ‖star (u₀ (vacWord K)) / (‖u₀ (vacWord K)‖ : ℂ)‖ = 1
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hu₀_vac_ne)]
  let g_ph : UniformWord 2 K → ℂ := ph • u₀
  have hg_ph_eig : H *ᵥ g_ph = (Λ₀ : ℂ) • g_ph := by
    dsimp [g_ph]
    rw [Matrix.mulVec_smul, hu₀_eig]
    funext x; simp [Pi.smul_apply, mul_left_comm]
  have hg_ph_vac : g_ph (vacWord K) = (‖u₀ (vacWord K)‖ : ℂ) := by
    have hst := TruthMines.Core.complex_star_mul_eq_norm_sq (u₀ (vacWord K))
    have hnz : (‖u₀ (vacWord K)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu₀_vac_ne)
    change (star (u₀ (vacWord K)) / (‖u₀ (vacWord K)‖ : ℂ)) * u₀ (vacWord K) = _
    rw [div_mul_eq_mul_div, hst]
    push_cast; rw [sq]
    exact mul_div_cancel_right₀ _ hnz
  -- Imaginary part of `g_ph` vanishes identically because `H` is real and `g_ph (vacWord K)` is real:
  let g_im : UniformWord 2 K → ℂ := fun x => ((g_ph x).im : ℂ)
  have hg_im_vac : g_im (vacWord K) = 0 := by
    dsimp [g_im]; rw [hg_ph_vac]; simp
  have hH_real_entry : ∀ x y : UniformWord 2 K, H x y = ((H x y).re : ℂ) := by
    intro x y
    apply Complex.ext
    · simp
    · simpa using graphBlockHam_matrix_im_zero E hE x y
  have hg_im_eig : H *ᵥ g_im = (Λ₀ : ℂ) • g_im := by
    funext x
    have hx := congrFun hg_ph_eig x
    have him : ((H *ᵥ g_ph) x).im = (((Λ₀ : ℂ) • g_ph) x).im := congrArg Complex.im hx
    have hL : ((H *ᵥ g_ph) x).im = ∑ y : UniformWord 2 K, (H x y).re * (g_ph y).im := by
      simp only [Matrix.mulVec, dotProduct, Complex.im_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hH_real_entry x y]; simp
    have hR : (((Λ₀ : ℂ) • g_ph) x).im = Λ₀ * (g_ph x).im := by
      simp [Pi.smul_apply]
    rw [hL, hR] at him
    simp only [Matrix.mulVec, dotProduct, g_im, Pi.smul_apply, smul_eq_mul]
    calc (∑ y : UniformWord 2 K, H x y * ((g_ph y).im : ℂ))
        = ∑ y : UniformWord 2 K, (((H x y).re * (g_ph y).im : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun y _ => by rw [hH_real_entry x y]; push_cast; rfl
      _ = ((∑ y : UniformWord 2 K, (H x y).re * (g_ph y).im : ℝ) : ℂ) := by push_cast; rfl
      _ = ((Λ₀ * (g_ph x).im : ℝ) : ℂ) := by rw [him]
      _ = (Λ₀ : ℂ) * ((g_ph x).im : ℂ) := by push_cast; rfl
  have hg_im_zero : ∀ x : UniformWord 2 K, (g_ph x).im = 0 := by
    have hen : Kitaev.energy H g_im = Λ₀ * Kitaev.vectorNormSq g_im := by
      simp only [Kitaev.energy, Kitaev.overlap, hg_im_eig, dotProduct_smul, smul_eq_mul]
      have hs := Kitaev.overlap_self g_im
      simp only [Kitaev.overlap] at hs
      rw [hs, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hlow := graphBlock_perp_energy_lower E hE g_im hg_im_vac
    rw [hen] at hlow
    have hnn := Kitaev.vectorNormSq_nonneg g_im
    have hpos_diff : 0 < γBlock - Λ₀ := by linarith [γBlock_pos]
    have hsq0 : Kitaev.vectorNormSq g_im = 0 := by nlinarith
    have hzero : g_im = 0 := (Kitaev.vectorNormSq_eq_zero g_im).mp hsq0
    intro x
    have hx := congrFun hzero x
    simpa [g_im] using hx
  have hg_eq_ph : g = g_ph := by
    funext x
    apply Complex.ext
    · rfl
    · simp [g, graphBlockGroundVec, hg_im_zero x]
  have hg_normSq : Kitaev.vectorNormSq g = 1 := by
    rw [hg_eq_ph]
    unfold Kitaev.vectorNormSq
    have hs : (∑ x : UniformWord 2 K, ‖g_ph x‖ ^ 2) = ∑ x : UniformWord 2 K, ‖u₀ x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change ‖ph * u₀ x‖ ^ 2 = ‖u₀ x‖ ^ 2
      rw [norm_mul, hph_norm, one_mul]
    rw [hs]; exact hu₀_norm
  have hg_re1 : (star g ⬝ᵥ g).re = 1 := by
    have hs := Kitaev.overlap_self g
    simpa only [Kitaev.overlap, hg_normSq, Complex.ofReal_one, Complex.one_re] using
      congrArg Complex.re hs
  have hg_vac_pos : 0 < graphBlockGroundReal E hE (vacWord K) := by
    have h1 : (graphBlockGroundReal E hE (vacWord K) : ℂ) = g (vacWord K) := rfl
    rw [hg_eq_ph, hg_ph_vac] at h1
    have h2 : graphBlockGroundReal E hE (vacWord K) = ‖u₀ (vacWord K)‖ :=
      Complex.ofReal_injective h1
    rw [h2]; exact norm_pos_iff.mpr hu₀_vac_ne
  have hg_eig : H *ᵥ g = (Λ₀ : ℂ) • g := by rwa [hg_eq_ph]
  -- Operator lower bound `H - Λ₀ I ≽ γBlock (I - |g⟩⟨g|)` via `hyperplane_eigenvalue_pair` on `vacVec K`:
  have hHyper_vac : ∀ v : UniformWord 2 K → ℂ, Kitaev.overlap (vacVec K) v = 0 →
      γBlock * Kitaev.vectorNormSq v ≤ Kitaev.energy H v := by
    intro v hv
    have hv0 : v (vacWord K) = 0 := by
      change star (vacVec K) ⬝ᵥ v = 0 at hv
      rw [dotProduct, Finset.sum_eq_single (vacWord K)] at hv
      · simpa [vacVec] using hv
      · intro x _ hx; simp [vacVec, hx]
      · simp
    exact graphBlock_perp_energy_lower E hE v hv0
  have hExc_ge : ∀ j : UniformWord 2 K, j ≠ i₀ → γBlock ≤ hH.eigenvalues j := by
    intro j hj
    have hmax := Kitaev.hyperplane_eigenvalue_pair hH (vacVec K) hHyper_vac hj.symm
    rw [hi₀] at hmax
    rcases max_choice Λ₀ (hH.eigenvalues j) with h1 | h2
    · rw [h1] at hmax; linarith [γBlock_pos]
    · rwa [h2] at hmax
  have hProj_eq : Matrix.vecMulVec g (star g) = Matrix.vecMulVec u₀ (star u₀) := by
    rw [hg_eq_ph]
    ext x y
    simp only [g_ph, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    calc _ = (star ph * ph) * (u₀ x * star (u₀ y)) := by ring
      _ = u₀ x * star (u₀ y) := by
          rw [TruthMines.Core.complex_star_mul_eq_norm_sq, hph_norm, one_pow,
            Complex.ofReal_one, one_mul]
  have hGapOp : ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) -
      (γBlock : ℂ) • ((1 : UniformOp 2 K) - Matrix.vecMulVec g (star g))).PosSemidef := by
    let P := Matrix.vecMulVec g (star g)
    have hP_proj : IsHermitianProjector P := isHermitianProjector_vecMulVec hg_re1
    let M := (H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) - (γBlock : ℂ) • ((1 : UniformOp 2 K) - P)
    have hM_herm : M.IsHermitian := by
      ext x y
      simp only [M, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hHx : (starRingEnd ℂ) (H y x) = H x y := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq x) y
      have hPx : (starRingEnd ℂ) (P y x) = P x y := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP_proj.1.eq x) y
      rw [hHx, hPx]
      by_cases hxy : x = y
      · subst hxy; simp [mul_comm]
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx, mul_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun v => ?_
    rw [Complex.nonneg_iff]
    let U : UniformOp 2 K := hH.eigenvectorUnitary.val
    have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    have hU_col : ∀ j : UniformWord 2 K, (fun x => U x j) = ⇑(hH.eigenvectorBasis j) := by
      intro j; funext x; simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    let c : UniformWord 2 K → ℂ := Uᴴ *ᵥ v
    have hv_exp : v = ∑ j : UniformWord 2 K, c j • (⇑(hH.eigenvectorBasis j)) := by
      have h1 : v = U *ᵥ c := by dsimp [c]; rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
      funext x; conv_lhs => rw [h1]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← hU_col, mul_comm (U x _)]
    have hP_eig : ∀ j : UniformWord 2 K,
        P *ᵥ (⇑(hH.eigenvectorBasis j)) =
          (if j = i₀ then (1 : ℂ) else 0) • (⇑(hH.eigenvectorBasis j)) := by
      intro j
      change Matrix.vecMulVec g (star g) *ᵥ (⇑(hH.eigenvectorBasis j)) = _
      rw [hProj_eq]
      have hmul : Matrix.vecMulVec u₀ (star u₀) *ᵥ (⇑(hH.eigenvectorBasis j)) =
          (star u₀ ⬝ᵥ (⇑(hH.eigenvectorBasis j))) • u₀ := by
        funext x
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hmul]
      by_cases hj : j = i₀
      · subst hj
        have huu : star u₀ ⬝ᵥ u₀ = 1 := by
          simpa only [Kitaev.overlap, hu₀_norm, Complex.ofReal_one] using Kitaev.overlap_self u₀
        rw [ite_eq_left rfl]; exact congrArg (· • u₀) huu
      · have horth : star u₀ ⬝ᵥ (⇑(hH.eigenvectorBasis j)) = 0 := by
          have hip : @inner ℂ (EuclideanSpace ℂ (UniformWord 2 K)) _ (hH.eigenvectorBasis i₀)
              (hH.eigenvectorBasis j) = 0 :=
            hH.eigenvectorBasis.orthonormal.2 (Ne.symm hj)
          have h1 : Kitaev.overlap u₀ (⇑(hH.eigenvectorBasis j)) = 0 := by
            rw [Kitaev.overlap_eq_inner]; simpa only [u₀, WithLp.toLp_ofLp] using hip
          exact h1
        rw [ite_eq_right hj, horth, zero_smul, zero_smul]
    have hM_eig : ∀ j : UniformWord 2 K,
        M *ᵥ (⇑(hH.eigenvectorBasis j)) =
          ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - Λ₀ - γBlock) : ℂ) •
            (⇑(hH.eigenvectorBasis j)) := by
      intro j
      let uj : UniformWord 2 K → ℂ := ⇑(hH.eigenvectorBasis j)
      have huj_H : H *ᵥ uj = (hH.eigenvalues j : ℂ) • uj := by
        calc H *ᵥ uj = (hH.eigenvalues j) • uj := hH.mulVec_eigenvectorBasis j
          _ = (hH.eigenvalues j : ℂ) • uj := by funext x; simp [Complex.real_smul]
      dsimp [M]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      change (H *ᵥ uj - (Λ₀ : ℂ) • uj) - (γBlock : ℂ) • (uj - P *ᵥ uj) =
        ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - Λ₀ - γBlock) : ℂ) • uj
      rw [huj_H, hP_eig j]
      by_cases hj : j = i₀
      · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl, hi₀]
        funext x; dsimp [uj]; simp
      · rw [ite_eq_right hj, ite_eq_right hj]
        funext x; simp; ring
    have hMv_exp : M *ᵥ v =
        ∑ j : UniformWord 2 K,
          (c j * ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - Λ₀ - γBlock) : ℂ)) •
            (⇑(hH.eigenvectorBasis j)) := by
      conv_lhs => rw [hv_exp]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, hM_eig j, smul_smul]
    have hQuad : star v ⬝ᵥ (M *ᵥ v) =
        ((∑ j : UniformWord 2 K,
          (if j = i₀ then (0 : ℝ) else hH.eigenvalues j - Λ₀ - γBlock) * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hMv_exp]
      conv_lhs => arg 1; rw [hv_exp]
      simp only [star_sum, dotProduct_sum, sum_dotProduct]
      rw [Finset.sum_comm]
      calc _ = ∑ j : UniformWord 2 K,
            ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - Λ₀ - γBlock) : ℂ) *
              ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · have hnorm_j : star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (⇑(hH.eigenvectorBasis j)) = 1 := by
                have hn := Kitaev.vectorNormSq_eigenvectorBasis hH j
                simpa only [Kitaev.overlap, hn, Complex.ofReal_one] using
                  Kitaev.overlap_self (⇑(hH.eigenvectorBasis j))
              have hpull : star (c j • (⇑(hH.eigenvectorBasis j))) ⬝ᵥ
                  ((c j * ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - Λ₀ - γBlock) : ℂ)) •
                    (⇑(hH.eigenvectorBasis j))) =
                  star (c j) * (c j * ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - Λ₀ - γBlock) : ℂ)) *
                    (star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (⇑(hH.eigenvectorBasis j))) := by
                simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
              rw [hpull, hnorm_j, mul_one]
              have hcc := TruthMines.Core.complex_star_mul_eq_norm_sq (c j)
              calc _ = ((if j = i₀ then (0 : ℝ) else hH.eigenvalues j - Λ₀ - γBlock) : ℂ) *
                    (star (c j) * c j) := by ring
                _ = _ := by rw [hcc]
            · intro k _ hkj
              have horth : star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (⇑(hH.eigenvectorBasis k)) = 0 := by
                have hip : @inner ℂ (EuclideanSpace ℂ (UniformWord 2 K)) _ (hH.eigenvectorBasis j)
                    (hH.eigenvectorBasis k) = 0 :=
                  hH.eigenvectorBasis.orthonormal.2 hkj.symm
                have h1 : Kitaev.overlap (⇑(hH.eigenvectorBasis j)) (⇑(hH.eigenvectorBasis k)) = 0 := by
                  rw [Kitaev.overlap_eq_inner]; simpa only [WithLp.toLp_ofLp] using hip
                exact h1
              have hpull : star (c j • (⇑(hH.eigenvectorBasis j))) ⬝ᵥ
                  ((c k * ((if k = i₀ then (0 : ℝ) else hH.eigenvalues k - Λ₀ - γBlock) : ℂ)) •
                    (⇑(hH.eigenvectorBasis k))) =
                  star (c j) * (c k * ((if k = i₀ then (0 : ℝ) else hH.eigenvalues k - Λ₀ - γBlock) : ℂ)) *
                    (star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (⇑(hH.eigenvectorBasis k))) := by
                simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
              rw [hpull, horth, mul_zero]
            · simp
        _ = _ := by
            push_cast
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = i₀ <;> simp [hj]
    change 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re ∧ 0 = (star v ⬝ᵥ (M *ᵥ v)).im
    rw [hQuad]
    refine ⟨?_, by simp⟩
    simp only [Complex.ofReal_re]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hj : j = i₀
    · simp [hj]
    · rw [ite_eq_right hj]
      exact mul_nonneg (by linarith [hExc_ge j hj]) (sq_nonneg _)
  exact ⟨hg_re1, hg_normSq, hg_vac_pos, hg_eig, hGapOp⟩

/-! ### Resolvent expansion and pairwise ground-state overlap separation -/

/-- Resolvent perturbation bound for `graphBlockGroundVec E hE`: decomposing
`g_E = c₀ |vac⟩ + v_E` (`v_E (vacWord K) = 0`), we have `7 / 8 ≤ c₀ ≤ 1`,
`Kitaev.vectorNormSq v_E ≤ 1 / 1600`, and there exists `α_E ∈ [θBlock, (4 / 3) * θBlock]` such that
`‖WithLp.toLp 2 (v_E - (α_E : ℂ) • bVec E)‖ ≤ 17 * θBlock ^ 2`. -/
lemma graphBlockGroundVec_resolvent {K : ℕ} (E : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) :
    let g := graphBlockGroundVec E hE
    let c₀ := graphBlockGroundReal E hE (vacWord K)
    let v := g - (c₀ : ℂ) • vacVec K
    7 / 8 ≤ c₀ ∧ c₀ ≤ 1 ∧
    Kitaev.vectorNormSq v ≤ 1 / 1600 ∧
    ∃ α : ℝ, θBlock ≤ α ∧ α ≤ (4 / 3) * θBlock ∧
      ‖WithLp.toLp 2 (v - (α : ℂ) • bVec E)‖ ≤ 17 * θBlock ^ 2 := by
  intro g c₀ v
  let H := (graphBlockHam E hE).matrix
  let Λ₀ := groundEnergy H
  obtain ⟨_, hg_normSq, hc₀_pos, hg_eig, _⟩ := graphBlockGroundVec_spec E hE
  obtain ⟨hΛ_lo, hΛ_lt⟩ := graphBlock_groundEnergy_bounds E hE
  have hv0 : v (vacWord K) = 0 := by
    simp [v, g, c₀, graphBlockGroundVec, vacVec]
  have hnorm_split : c₀ ^ 2 + Kitaev.vectorNormSq v = 1 := by
    have h1 : Kitaev.vectorNormSq v + ‖(c₀ : ℂ)‖ ^ 2 = Kitaev.vectorNormSq g := by
      unfold Kitaev.vectorNormSq
      have hpair : ({vacWord K} : Finset (UniformWord 2 K)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair]
      have hs1 : ∑ x ∈ Finset.univ \ {vacWord K}, ‖v x‖ ^ 2 =
          ∑ x ∈ Finset.univ \ {vacWord K}, ‖g x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ vacWord K := fun h =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mpr h)
        simp [v, vacVec, hne]
      rw [hs1, Finset.sum_singleton, Finset.sum_singleton, hv0]
      have hgv : g (vacWord K) = (c₀ : ℂ) := rfl
      rw [hgv]; simp
    rw [hg_normSq, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc₀_pos)] at h1
    linarith
  -- General `{vac}⊥` resolvent coercivity: for `w (vacWord K) = 0`, `‖w‖² ≤ 25 ∑_{x ≠ vac} ‖((H - Λ₀)w) x‖²`!
  have hCoerce : ∀ (w u : UniformWord 2 K → ℂ),
      w (vacWord K) = 0 →
      u (vacWord K) = 0 →
      (∀ x : UniformWord 2 K, x ≠ vacWord K → ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) *ᵥ w) x = u x) →
      Kitaev.vectorNormSq w ≤ 25 * Kitaev.vectorNormSq u := by
    intro w u hw0 hu0 heq
    have hdot : star w ⬝ᵥ ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) *ᵥ w) = star w ⬝ᵥ u := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = vacWord K
      · subst hx; simp [hw0]
      · rw [heq x hx]
    have hre_ge : γBlock * Kitaev.vectorNormSq w ≤ (star w ⬝ᵥ u).re := by
      rw [← hdot]
      have h1 : (star w ⬝ᵥ ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) *ᵥ w)).re =
          Kitaev.energy H w - Λ₀ * Kitaev.vectorNormSq w := by
        simp only [Kitaev.energy, Kitaev.overlap, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re]
        have hw := Kitaev.overlap_self w
        simp only [Kitaev.overlap] at hw
        rw [hw, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h1]
      have hlow := graphBlock_perp_energy_lower E hE w hw0
      have hwnn := Kitaev.vectorNormSq_nonneg w
      nlinarith
    have hcs : (star w ⬝ᵥ u).re ≤
        Real.sqrt (Kitaev.vectorNormSq w) * Real.sqrt (Kitaev.vectorNormSq u) := by
      have h1 : (star w ⬝ᵥ u).re ≤ ‖star w ⬝ᵥ u‖ :=
        le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      exact le_trans h1 (norm_dotProduct_le w u)
    have hcomb : (1 / 5 : ℝ) * Kitaev.vectorNormSq w ≤
        Real.sqrt (Kitaev.vectorNormSq w) * Real.sqrt (Kitaev.vectorNormSq u) := by
      simpa [γBlock] using le_trans hre_ge hcs
    by_cases hw_z : Kitaev.vectorNormSq w = 0
    · rw [hw_z]; exact mul_nonneg (by norm_num) (Kitaev.vectorNormSq_nonneg u)
    · have hw_pos : 0 < Real.sqrt (Kitaev.vectorNormSq w) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (Kitaev.vectorNormSq_nonneg w) (Ne.symm hw_z))
      have hsq_w : Real.sqrt (Kitaev.vectorNormSq w) * Real.sqrt (Kitaev.vectorNormSq w) =
          Kitaev.vectorNormSq w := Real.mul_self_sqrt (Kitaev.vectorNormSq_nonneg w)
      have h1 : Real.sqrt (Kitaev.vectorNormSq w) ≤ 5 * Real.sqrt (Kitaev.vectorNormSq u) := by
        nlinarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (Kitaev.vectorNormSq_nonneg w), mul_pow,
        Real.sq_sqrt (Kitaev.vectorNormSq_nonneg u)] at h2
      nlinarith
  -- Step 1: `(H - Λ₀) v = (θ c₀) b_E` on `{vac}⊥`:
  have hv_eq_on_perp : ∀ x : UniformWord 2 K, x ≠ vacWord K →
      ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) *ᵥ v) x = ((θBlock * c₀ : ℝ) : ℂ) * bVec E x := by
    intro x hx
    have hg_zero : ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) *ᵥ g) x = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hg_eig, sub_self, Pi.zero_apply]
    have hv_def : v = g - (c₀ : ℂ) • vacVec K := rfl
    rw [hv_def, Matrix.mulVec_sub, Pi.sub_apply, hg_zero, zero_sub,
      Matrix.mulVec_smul, Matrix.sub_mulVec, graphBlockHam_mulVec_vacVec E hE,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.smul_apply, Pi.sub_apply, vacVec, ite_eq_right hx, smul_eq_mul, mul_zero,
      sub_zero]
    push_cast; ring
  have hv_normSq_le : Kitaev.vectorNormSq v ≤ 1 / 1600 := by
    have hc1 : c₀ ≤ 1 := by nlinarith [Kitaev.vectorNormSq_nonneg v]
    have hu0 : (((θBlock * c₀ : ℝ) : ℂ) • bVec E) (vacWord K) = 0 := by
      simp [bVec_apply_vac E hE]
    have hc_v := hCoerce v (((θBlock * c₀ : ℝ) : ℂ) • bVec E) hv0 hu0 fun x hx => by
      rw [hv_eq_on_perp x hx]; simp
    have hnorm_u : Kitaev.vectorNormSq (((θBlock * c₀ : ℝ) : ℂ) • bVec E) =
        (θBlock * c₀) ^ 2 := by
      have hs := Kitaev.vectorNormSq_smul_real (θBlock * c₀) (bVec E)
      have heq : (((θBlock * c₀ : ℝ) : ℂ) • bVec E) = (θBlock * c₀) • bVec E := by
        funext x; simp [Complex.real_smul]
      rw [heq, hs, bVec_normSq E hE, mul_one]
    rw [hnorm_u] at hc_v
    have hθc : (θBlock * c₀) ^ 2 ≤ θBlock ^ 2 := by
      have h1 : θBlock * c₀ ≤ θBlock := mul_le_of_le_one_right (le_of_lt θBlock_pos) hc1
      exact pow_le_pow_left₀ (mul_nonneg (le_of_lt θBlock_pos) (le_of_lt hc₀_pos)) h1 2
    have hnum : 25 * θBlock ^ 2 = 1 / 1600 := by norm_num [θBlock]
    nlinarith
  have hc₀_le1 : c₀ ≤ 1 := by nlinarith [Kitaev.vectorNormSq_nonneg v]
  have hc₀_ge : 7 / 8 ≤ c₀ := by
    have h1 : (7 / 8 : ℝ) ^ 2 ≤ c₀ ^ 2 := by linarith
    nlinarith
  -- Step 2: Resolvent correction `α = (θ c₀) / (3/4 - Λ₀)`:
  let α : ℝ := (θBlock * c₀) / (3 / 4 - Λ₀)
  have hden_bounds : 3 / 4 < 3 / 4 - Λ₀ ∧ 3 / 4 - Λ₀ ≤ 4 / 5 := by
    unfold θBlock at hΛ_lo
    constructor <;> linarith
  have hα_ge : θBlock ≤ α := by
    dsimp [α]
    rw [le_div_iff₀ (by linarith)]
    unfold θBlock; nlinarith
  have hα_le : α ≤ (4 / 3) * θBlock := by
    dsimp [α]
    rw [div_le_iff₀ (by linarith)]
    unfold θBlock; nlinarith
  let rem : UniformWord 2 K → ℂ := v - (α : ℂ) • bVec E
  have hrem0 : rem (vacWord K) = 0 := by
    simp [rem, hv0, bVec_apply_vac E hE]
  have hw4_0 : ((α : ℂ) • w4Vec E) (vacWord K) = 0 := by
    simp [w4Vec_apply_vac E hE]
  have hrem_on_perp : ∀ x : UniformWord 2 K, x ≠ vacWord K →
      ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) *ᵥ rem) x = ((α : ℂ) • w4Vec E) x := by
    intro x hx
    have hsub_rem : ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) *ᵥ rem) x =
        ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) *ᵥ v) x -
          ((H - (Λ₀ : ℂ) • (1 : UniformOp 2 K)) *ᵥ ((α : ℂ) • bVec E)) x := by
      dsimp [rem]; rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hsub_rem, hv_eq_on_perp x hx, Matrix.mulVec_smul,
      Matrix.sub_mulVec, graphBlockHam_mulVec_bVec E hE, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, vacVec, ite_eq_right hx,
      smul_eq_mul, mul_zero, zero_add]
    have hcancel : θBlock * c₀ - α * (3 / 4 - Λ₀) = 0 := by
      dsimp [α]; rw [div_mul_cancel₀ _ (by linarith)]; ring
    calc ((θBlock * c₀ : ℝ) : ℂ) * bVec E x -
          (α : ℂ) * ((3 / 4 : ℂ) * bVec E x - w4Vec E x - (Λ₀ : ℂ) * bVec E x)
        = ((θBlock * c₀ - α * (3 / 4 - Λ₀) : ℝ) : ℂ) * bVec E x + (α : ℂ) * w4Vec E x := by
          push_cast; ring
      _ = (α : ℂ) * w4Vec E x := by rw [hcancel]; simp
  have hrem_normSq := hCoerce rem ((α : ℂ) • w4Vec E) hrem0 hw4_0 hrem_on_perp
  have hnorm_αw4 : Kitaev.vectorNormSq ((α : ℂ) • w4Vec E) ≤ 6 * α ^ 2 * θBlock ^ 2 := by
    have hs := Kitaev.vectorNormSq_smul_real α (w4Vec E)
    have heq : ((α : ℂ) • w4Vec E) = α • w4Vec E := by funext x; simp [Complex.real_smul]
    rw [heq, hs]
    have hw4 := w4Vec_normSq_le E hE
    nlinarith [sq_nonneg α]
  have hrem_le_sq : ‖WithLp.toLp 2 rem‖ ^ 2 ≤ (17 * θBlock ^ 2) ^ 2 := by
    rw [← Kitaev.vectorNormSq_eq_norm]
    have hα_sq : α ^ 2 ≤ ((4 / 3) * θBlock) ^ 2 :=
      pow_le_pow_left₀ (le_trans (le_of_lt θBlock_pos) hα_ge) hα_le 2
    have h1 : 25 * (6 * α ^ 2 * θBlock ^ 2) ≤ 25 * (6 * ((4 / 3) * θBlock) ^ 2 * θBlock ^ 2) := by
      have hθ2 : 0 ≤ θBlock ^ 2 := sq_nonneg _
      nlinarith
    have h2 : 25 * (6 * ((4 / 3) * θBlock) ^ 2 * θBlock ^ 2) ≤ (17 * θBlock ^ 2) ^ 2 := by
      norm_num [θBlock]
    linarith
  have hrem_le : ‖WithLp.toLp 2 rem‖ ≤ 17 * θBlock ^ 2 := by
    have hmul : 0 ≤ 17 * θBlock ^ 2 := by norm_num [θBlock]
    rw [sq, sq] at hrem_le_sq
    exact nonneg_le_nonneg_of_sq_le_sq hmul hrem_le_sq
  exact ⟨hc₀_ge, hc₀_le1, hv_normSq_le, ⟨α, hα_ge, hα_le, hrem_le⟩⟩

/-- Pairwise ground-state overlap bound: for any two valid `2`-uniform edge sets `E, E'` on `Fin K`
of equal cardinality `E.card = E'.card` and intersection `2 * (E ∩ E').card ≤ E.card`,
`‖star (graphBlockGroundVec E hE) ⬝ᵥ (graphBlockGroundVec E' hE')‖ ≤ 1 - cOverlap`. -/
theorem graphBlockGroundVec_overlap_le {K : ℕ}
    (E E' : Finset (Finset (Fin K))) (hE : IsValidEdgeSet K E) (hE' : IsValidEdgeSet K E')
    (hcard_eq : E.card = E'.card) (hinter : 2 * (E ∩ E').card ≤ E.card) :
    ‖star (graphBlockGroundVec E hE) ⬝ᵥ (graphBlockGroundVec E' hE')‖ ≤ 1 - cOverlap := by
  have hm_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE.1
  let g := graphBlockGroundVec E hE
  let g' := graphBlockGroundVec E' hE'
  let gR := graphBlockGroundReal E hE
  let gR' := graphBlockGroundReal E' hE'
  let c₀ := gR (vacWord K)
  let c₀' := gR' (vacWord K)
  let v := g - (c₀ : ℂ) • vacVec K
  let v' := g' - (c₀' : ℂ) • vacVec K
  obtain ⟨hc₀_ge, _, hv_sq, ⟨α, hα_ge, _, hrem⟩⟩ := graphBlockGroundVec_resolvent E hE
  obtain ⟨hc₀'_ge, _, hv'_sq, ⟨α', hα'_ge, _, hrem'⟩⟩ := graphBlockGroundVec_resolvent E' hE'
  obtain ⟨_, hg_normSq, _, _, _⟩ := graphBlockGroundVec_spec E hE
  obtain ⟨_, hg'_normSq, _, _, _⟩ := graphBlockGroundVec_spec E' hE'
  -- Step 1: Lower bound `‖WithLp.toLp 2 ((α : ℂ) • bVec E - (α' : ℂ) • bVec E')‖ ≥ (86 / 100) * θBlock`:
  have hb_diff_ge : (86 / 100) * θBlock ≤
      ‖WithLp.toLp 2 ((α : ℂ) • bVec E - (α' : ℂ) • bVec E')‖ := by
    let Δb := (α : ℂ) • bVec E - (α' : ℂ) • bVec E'
    have hnorm_eq : ‖WithLp.toLp 2 Δb‖ ^ 2 = (star Δb ⬝ᵥ Δb).re := by
      rw [← Kitaev.vectorNormSq_eq_norm]
      have hs := Kitaev.overlap_self Δb
      simpa only [Kitaev.overlap, Complex.ofReal_re] using (congrArg Complex.re hs).symm
    have hbb : star (bVec E) ⬝ᵥ bVec E = 1 := by
      simpa only [Kitaev.overlap, bVec_normSq E hE, Complex.ofReal_one] using
        Kitaev.overlap_self (bVec E)
    have hb'b' : star (bVec E') ⬝ᵥ bVec E' = 1 := by
      simpa only [Kitaev.overlap, bVec_normSq E' hE', Complex.ofReal_one] using
        Kitaev.overlap_self (bVec E')
    have hbb' : star (bVec E) ⬝ᵥ bVec E' = ((((E ∩ E').card : ℝ) / (E.card : ℝ) : ℝ) : ℂ) := by
      rw [bVec_dotProduct E E', ← hcard_eq, Real.mul_self_sqrt (le_of_lt hm_pos)]
    have hb'b : star (bVec E') ⬝ᵥ bVec E = ((((E ∩ E').card : ℝ) / (E.card : ℝ) : ℝ) : ℂ) := by
      rw [bVec_dotProduct E' E, Finset.inter_comm, ← hcard_eq, Real.mul_self_sqrt (le_of_lt hm_pos)]
    have hexp : (star Δb ⬝ᵥ Δb).re =
        α ^ 2 + α' ^ 2 - 2 * α * α' * (((E ∩ E').card : ℝ) / (E.card : ℝ)) := by
      have hdot_Δ : star Δb ⬝ᵥ Δb =
          ((α ^ 2 + α' ^ 2 - 2 * α * α' * (((E ∩ E').card : ℝ) / (E.card : ℝ)) : ℝ) : ℂ) := by
        dsimp [Δb]
        simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, hbb, hb'b', hbb', hb'b, star_trivial, Complex.real_smul, mul_one]
        push_cast; ring
      rw [hdot_Δ, Complex.ofReal_re]
    have hratio : ((E ∩ E').card : ℝ) / (E.card : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hm_pos]
      have h2 : (2 : ℝ) * ((E ∩ E').card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hinter
      linarith
    have hα_nn : 0 ≤ α * α' :=
      mul_nonneg (le_trans (le_of_lt θBlock_pos) hα_ge) (le_trans (le_of_lt θBlock_pos) hα'_ge)
    have hquad_ge : ((86 / 100) * θBlock) ^ 2 ≤ ‖WithLp.toLp 2 Δb‖ ^ 2 := by
      rw [hnorm_eq, hexp]
      have h1 : 2 * α * α' * (((E ∩ E').card : ℝ) / (E.card : ℝ)) ≤ α * α' := by
        nlinarith
      have h2 : (3 / 4) * α' ^ 2 ≤ α ^ 2 + α' ^ 2 - α * α' := by
        have hsq : 0 ≤ (α - α' / 2) ^ 2 := sq_nonneg _
        linarith
      have h3 : θBlock ^ 2 ≤ α' ^ 2 :=
        pow_le_pow_left₀ (le_of_lt θBlock_pos) hα'_ge 2
      have h4 : ((86 / 100) * θBlock) ^ 2 ≤ (3 / 4) * θBlock ^ 2 := by norm_num [θBlock]
      nlinarith
    rw [sq, sq] at hquad_ge
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hquad_ge
  -- Step 2: Triangle inequality gives `1 / 300 ≤ ‖WithLp.toLp 2 (v - v')‖`:
  have hv_diff_ge : (1 / 300 : ℝ) ≤ ‖WithLp.toLp 2 (v - v')‖ := by
    let A := WithLp.toLp 2 ((α : ℂ) • bVec E)
    let A' := WithLp.toLp 2 ((α' : ℂ) • bVec E')
    let V := WithLp.toLp 2 v
    let V' := WithLp.toLp 2 v'
    have hdecomp : A - A' = (A - V) + ((V - V') + (V' - A')) := by abel
    have htri : ‖A - A'‖ ≤ ‖V - A‖ + ‖V - V'‖ + ‖V' - A'‖ := by
      calc ‖A - A'‖ = ‖(A - V) + ((V - V') + (V' - A'))‖ := by rw [hdecomp]
        _ ≤ ‖A - V‖ + ‖(V - V') + (V' - A')‖ := norm_add_le _ _
        _ ≤ ‖A - V‖ + (‖V - V'‖ + ‖V' - A'‖) :=
            add_le_add le_rfl (norm_add_le _ _)
        _ = ‖V - A‖ + ‖V - V'‖ + ‖V' - A'‖ := by rw [norm_sub_rev A V]; ring
    have hVA : ‖V - A‖ ≤ 17 * θBlock ^ 2 := hrem
    have hV'A' : ‖V' - A'‖ ≤ 17 * θBlock ^ 2 := hrem'
    have hAA' : (86 / 100) * θBlock ≤ ‖A - A'‖ := hb_diff_ge
    have hVV'_eq : ‖V - V'‖ = ‖WithLp.toLp 2 (v - v')‖ := rfl
    rw [← hVV'_eq]
    unfold θBlock at hAA' hVA hV'A'
    linarith
  -- Step 3: `Kitaev.vectorNormSq (g - g') ≥ Kitaev.vectorNormSq (v - v') ≥ 1 / 90000`:
  have hg_diff_sq : (1 / 90000 : ℝ) ≤ Kitaev.vectorNormSq (g - g') := by
    have hvv' : (1 / 90000 : ℝ) ≤ Kitaev.vectorNormSq (v - v') := by
      rw [Kitaev.vectorNormSq_eq_norm]
      have h1 := pow_le_pow_left₀ (by norm_num) hv_diff_ge 2
      norm_num at h1
      exact h1
    have hle_gv : Kitaev.vectorNormSq (v - v') ≤ Kitaev.vectorNormSq (g - g') := by
      unfold Kitaev.vectorNormSq
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x = vacWord K
      · subst hx
        have hvz : (v - v') (vacWord K) = 0 := by
          simp [v, v', g, g', c₀, c₀', gR, gR', graphBlockGroundVec, vacVec]
        rw [hvz, norm_zero, sq, mul_zero]
        exact sq_nonneg _
      · have hgx : (v - v') x = (g - g') x := by
          simp [v, v', vacVec, hx]
        rw [hgx]
    exact le_trans hvv' hle_gv
  -- Step 4: Purely real unit-vector polarization `star g ⬝ᵥ g' = ∑ gR * gR'`:
  have hdot_real : star g ⬝ᵥ g' = ((∑ x : UniformWord 2 K, gR x * gR' x : ℝ) : ℂ) := by
    simp only [dotProduct, g, g', graphBlockGroundVec, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal]
    push_cast; rfl
  have hsum_sq_gR : (∑ x : UniformWord 2 K, (gR x) ^ 2) = 1 := by
    have h1 : (∑ x : UniformWord 2 K, (gR x) ^ 2) = Kitaev.vectorNormSq g := by
      unfold Kitaev.vectorNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [g, gR, graphBlockGroundVec, Complex.norm_real, sq_abs]
    rw [h1, hg_normSq]
  have hsum_sq_gR' : (∑ x : UniformWord 2 K, (gR' x) ^ 2) = 1 := by
    have h1 : (∑ x : UniformWord 2 K, (gR' x) ^ 2) = Kitaev.vectorNormSq g' := by
      unfold Kitaev.vectorNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [g', gR', graphBlockGroundVec, Complex.norm_real, sq_abs]
    rw [h1, hg'_normSq]
  have hdiff_real : Kitaev.vectorNormSq (g - g') =
      ∑ x : UniformWord 2 K, (gR x - gR' x) ^ 2 := by
    unfold Kitaev.vectorNormSq
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : (g - g') x = ((gR x - gR' x : ℝ) : ℂ) := by
      simp [g, g', gR, gR', graphBlockGroundVec]
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpolar : 2 * (∑ x : UniformWord 2 K, gR x * gR' x) =
      2 - Kitaev.vectorNormSq (g - g') := by
    rw [hdiff_real]
    have h1 : (∑ x : UniformWord 2 K, (gR x - gR' x) ^ 2) =
        (∑ x : UniformWord 2 K, (gR x) ^ 2) + (∑ x : UniformWord 2 K, (gR' x) ^ 2) -
          2 * (∑ x : UniformWord 2 K, gR x * gR' x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  -- Step 5: Positivity `0 ≤ ∑ gR * gR'` (since `c₀, c₀' ≥ 7/8` and `‖v‖, ‖v'‖ ≤ 1/40`):
  have hdot_nonneg : 0 ≤ ∑ x : UniformWord 2 K, gR x * gR' x := by
    have hsplit : ((∑ x : UniformWord 2 K, gR x * gR' x : ℝ) : ℂ) =
        ((c₀ * c₀' : ℝ) : ℂ) + star v ⬝ᵥ v' := by
      rw [← hdot_real]
      have hg_eq : g = (c₀ : ℂ) • vacVec K + v := by funext x; simp [v]
      have hg'_eq : g' = (c₀' : ℂ) • vacVec K + v' := by funext x; simp [v']
      have hv_vac : star (vacVec K) ⬝ᵥ v' = 0 := by
        rw [dotProduct, Finset.sum_eq_single (vacWord K)]
        · simp [v', g', c₀', gR', graphBlockGroundVec, vacVec]
        · intro x _ hx; simp [vacVec, hx]
        · simp
      have hv'_vac : star v ⬝ᵥ vacVec K = 0 := by
        rw [dotProduct, Finset.sum_eq_single (vacWord K)]
        · simp [v, g, c₀, gR, graphBlockGroundVec, vacVec]
        · intro x _ hx; simp [vacVec, hx]
        · simp
      have hvv : star (vacVec K) ⬝ᵥ vacVec K = 1 := by
        simpa only [Kitaev.overlap, vacVec_normSq K, Complex.ofReal_one] using
          Kitaev.overlap_self (vacVec K)
      conv_lhs => rw [hg_eq, hg'_eq]
      simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, hvv, hv_vac, hv'_vac, smul_zero, add_zero, zero_add]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, mul_one]
      push_cast; ring
    have hre := congrArg Complex.re hsplit
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hcs_vv' : ‖star v ⬝ᵥ v'‖ ≤ 1 / 1600 := by
      have h1 := norm_dotProduct_le v v'
      have hs1 : Real.sqrt (∑ a : UniformWord 2 K, ‖v a‖ ^ 2) ≤ 1 / 40 := by
        have h2 : (∑ a : UniformWord 2 K, ‖v a‖ ^ 2) ≤ (1 / 40 : ℝ) ^ 2 := by
          have hv_eq : (∑ a : UniformWord 2 K, ‖v a‖ ^ 2) = Kitaev.vectorNormSq v := rfl
          rw [hv_eq]; linarith
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, h2⟩
      have hs2 : Real.sqrt (∑ a : UniformWord 2 K, ‖v' a‖ ^ 2) ≤ 1 / 40 := by
        have h2 : (∑ a : UniformWord 2 K, ‖v' a‖ ^ 2) ≤ (1 / 40 : ℝ) ^ 2 := by
          have hv'_eq : (∑ a : UniformWord 2 K, ‖v' a‖ ^ 2) = Kitaev.vectorNormSq v' := rfl
          rw [hv'_eq]; linarith
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, h2⟩
      calc ‖star v ⬝ᵥ v'‖
          ≤ (1 / 40) * (1 / 40) :=
            le_trans h1 (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by norm_num))
        _ = 1 / 1600 := by norm_num
    have habs := Complex.abs_re_le_norm (star v ⬝ᵥ v')
    have hre_ge : - (1 / 1600 : ℝ) ≤ (star v ⬝ᵥ v').re := by
      linarith [(abs_le.mp habs).1, hcs_vv']
    have hcc : (7 / 8 : ℝ) * (7 / 8) ≤ c₀ * c₀' :=
      mul_le_mul hc₀_ge hc₀'_ge (by norm_num) (by linarith)
    linarith
  rw [hdot_real, Complex.norm_real, Real.norm_of_nonneg hdot_nonneg]
  unfold cOverlap
  linarith

end
end TruthMines.Results.HamiltonianDilutionImpossibility
