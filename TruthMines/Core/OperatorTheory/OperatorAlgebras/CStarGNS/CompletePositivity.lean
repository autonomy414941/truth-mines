module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.States

/-!
# Completely positive maps and the Stinespring positivity kernel

This module builds directly on Mathlib's `CStarMatrix`, `CompletelyPositiveMap` (`A →CP B`),
and `CompletelyPositiveMapClass` for linear maps `Φ : A →ₗ[ℂ] (H →L[ℂ] H)` from a unital
C*-algebra `A` into the bounded operators on a complex Hilbert space `H`:

- Unital `*`-algebra isomorphism `cstarMatrixCLMEquiv` identifying
  `CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)` with bounded operators on the `ℓ²`-direct sum
  `PiLp 2 (fun _ : Fin k => H)`.
- Positivity characterization `cstarMatrix_clm_nonneg_iff`:
  `0 ≤ M ↔ ∀ v : Fin k → H, 0 ≤ ∑ i, ∑ j, ⟪v i, M i j (v j)⟫_ℂ`.
- `n`-positivity (`IsNPositive k Φ`) and complete positivity (`IsCompletelyPositive Φ`), bridged
  directly to Mathlib's `CompletelyPositiveMap` (`isCompletelyPositive_iff_exists_cpMap`).
- Equivalence theorem `isCompletelyPositive_iff_sum_inner_nonneg`:
  `Φ` is completely positive if and only if
  `∀ k (a : Fin k → A) (v : Fin k → H), 0 ≤ ∑ i, ∑ j, ⟪v i, Φ (star (a i) * a j) (v j)⟫_ℂ`.
- Adjoint preservation `cpMap_map_star : Φ (star a) = star (Φ a)`.
- Bridge `cpOfPositiveLinearMap` viewing any positive linear functional `f : A →ₚ[ℂ] ℂ` as a
  completely positive map `A →CP (ℂ →L[ℂ] ℂ)`.

## References

* W. F. Stinespring, *Positive functions on C*-algebras*, Proc. AMS 6 (1955), 211–216.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Chapter 1 and Chapter 4.
* M. Takesaki, *Theory of Operator Algebras I*, Section IV.3.
-/

@[expose] public section

noncomputable section

open Complex
open scoped BigOperators ComplexOrder InnerProductSpace CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras

section MatrixCLM

variable {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinate projection `PiLp 2 (fun _ : Fin k => H) →L[ℂ] H`. -/
def piLpProjCLM (i : Fin k) : PiLp 2 (fun _ : Fin k => H) →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun v => by
      rw [one_mul]
      exact PiLp.norm_apply_le v i

@[simp]
theorem piLpProjCLM_apply (i : Fin k) (v : PiLp 2 (fun _ : Fin k => H)) :
    piLpProjCLM i v = v i := rfl

/-- Coordinate inclusion `H →L[ℂ] PiLp 2 (fun _ : Fin k => H)`. -/
def piLpSingleCLM (j : Fin k) : H →L[ℂ] PiLp 2 (fun _ : Fin k => H) :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin k => if i = j then x else 0)
      map_add' := fun x y => by ext i; by_cases h : i = j <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i = j <;> simp [h] }
    1 fun x => by
      rw [one_mul]
      apply le_of_eq
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h

@[simp]
theorem piLpSingleCLM_apply (j : Fin k) (x : H) (i : Fin k) :
    piLpSingleCLM j x i = if i = j then x else 0 := rfl

/-- Action of a matrix of bounded operators on `PiLp 2 (fun _ : Fin k => H)`. -/
def cstarMatrixToCLM (M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin k => H) →L[ℂ] PiLp 2 (fun _ : Fin k => H) :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 fun i => ∑ j : Fin k, M i j (v j)
      map_add' := fun v w => by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by ext i; simp [Finset.smul_sum] }
    (√(∑ i : Fin k, (∑ j : Fin k, ‖M i j‖) ^ 2)) fun v => by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖∑ j : Fin k, M i j (v j)‖ ^ 2 ≤ (∑ j : Fin k, ‖M i j‖) ^ 2 * ‖v‖ ^ 2
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖∑ j : Fin k, M i j (v j)‖
          ≤ ∑ j : Fin k, ‖M i j (v j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin k, ‖M i j‖ * ‖v j‖ :=
            Finset.sum_le_sum fun j _ => (M i j).le_opNorm (v j)
        _ ≤ ∑ j : Fin k, ‖M i j‖ * ‖v‖ :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _)
        _ = (∑ j : Fin k, ‖M i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm

@[simp]
theorem cstarMatrixToCLM_apply (M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k => H)) (i : Fin k) :
    cstarMatrixToCLM M v i = ∑ j : Fin k, M i j (v j) := rfl

/-- Extract the matrix entries of a bounded operator on `PiLp 2 (fun _ : Fin k => H)`. -/
def clmToCStarMatrix (T : PiLp 2 (fun _ : Fin k => H) →L[ℂ] PiLp 2 (fun _ : Fin k => H)) :
    CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) :=
  CStarMatrix.ofMatrix fun i j => (piLpProjCLM i).comp (T.comp (piLpSingleCLM j))

@[simp]
theorem clmToCStarMatrix_apply (T : PiLp 2 (fun _ : Fin k => H) →L[ℂ] PiLp 2 (fun _ : Fin k => H))
    (i j : Fin k) (x : H) :
    clmToCStarMatrix T i j x = T (piLpSingleCLM j x) i := rfl

variable [CompleteSpace H]

/-- Unital `*`-algebra isomorphism between `k × k` matrices over `H →L[ℂ] H` and bounded operators
on `PiLp 2 (fun _ : Fin k => H)`. -/
def cstarMatrixCLMEquiv (k : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) ≃⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin k => H) →L[ℂ] PiLp 2 (fun _ : Fin k => H)) where
  toFun := cstarMatrixToCLM
  invFun := clmToCStarMatrix
  left_inv M := by
    ext i j x
    simp only [clmToCStarMatrix_apply, cstarMatrixToCLM_apply, piLpSingleCLM_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ j) h
  right_inv T := by
    ext v i
    simp only [cstarMatrixToCLM_apply, clmToCStarMatrix_apply]
    have hv : v = ∑ j : Fin k, piLpSingleCLM j (v j) := by
      ext l
      have hsum : (∑ j : Fin k, piLpSingleCLM j (v j)) l =
          ∑ j : Fin k, (piLpSingleCLM j (v j)) l := by
        simp [WithLp.ofLp_sum]
      rw [hsum, Finset.sum_eq_single l]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ l) h
    conv_rhs => rw [hv]
    rw [map_sum]
    simp [WithLp.ofLp_sum]
  map_mul' M N := by
    ext v i
    change ∑ j : Fin k, (M * N) i j (v j) =
      ∑ l : Fin k, M i l (∑ j : Fin k, N l j (v j))
    calc ∑ j : Fin k, (M * N) i j (v j)
        = ∑ j : Fin k, (∑ l : Fin k, M i l * N l j) (v j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [CStarMatrix.mul_apply]
      _ = ∑ j : Fin k, ∑ l : Fin k, M i l (N l j (v j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp
      _ = ∑ l : Fin k, ∑ j : Fin k, M i l (N l j (v j)) := Finset.sum_comm
      _ = ∑ l : Fin k, M i l (∑ j : Fin k, N l j (v j)) := by
            refine Finset.sum_congr rfl fun l _ => (map_sum (M i l) _ _).symm
  map_add' M N := by
    ext v i
    simp [Finset.sum_add_distrib]
  map_smul' c M := by
    ext v i
    simp [Finset.smul_sum]
  map_star' M := by
    refine (ContinuousLinearMap.eq_adjoint_iff (cstarMatrixToCLM (star M))
      (cstarMatrixToCLM M)).mpr fun v w => ?_
    simp only [PiLp.inner_apply, cstarMatrixToCLM_apply, sum_inner, inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [CStarMatrix.star_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

private theorem starAlgHom_nonneg {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [PartialOrder A] [StarOrderedRing A]
    [Ring B] [StarRing B] [Algebra ℂ B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) {y : A} (hy : 0 ≤ y) : 0 ≤ f y := by
  have hmap : ∀ z : A, z ∈ AddSubmonoid.closure (Set.range fun s : A => star s * s) →
      f z ∈ AddSubmonoid.closure (Set.range fun s : B => star s * s) := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem _ hw =>
      obtain ⟨c, rfl⟩ := hw
      rw [map_mul, map_star]
      exact AddSubmonoid.subset_closure ⟨f c, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact AddSubmonoid.add_mem _ ha hb
  exact StarOrderedRing.nonneg_iff.mpr (hmap y (StarOrderedRing.nonneg_iff.mp hy))

private theorem starAlgEquiv_nonneg_iff {R S : Type*}
    [Ring R] [StarRing R] [Algebra ℂ R] [PartialOrder R] [StarOrderedRing R]
    [Ring S] [StarRing S] [Algebra ℂ S] [PartialOrder S] [StarOrderedRing S]
    (e : R ≃⋆ₐ[ℂ] S) (x : R) : 0 ≤ x ↔ 0 ≤ e x :=
  ⟨fun hx => starAlgHom_nonneg e.toStarAlgHom hx,
   fun hx => by simpa using starAlgHom_nonneg e.symm.toStarAlgHom hx⟩

/-- Positivity characterization for matrices of bounded Hilbert-space operators:
`0 ≤ M` if and only if the quadratic form `∑ i, ∑ j, ⟪v i, M i j (v j)⟫_ℂ` is nonnegative (in
`ComplexOrder`) for every `v : Fin k → H`. -/
theorem cstarMatrix_clm_nonneg_iff (M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    0 ≤ M ↔ ∀ v : Fin k → H, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ := by
  rw [starAlgEquiv_nonneg_iff (cstarMatrixCLMEquiv k H) M,
    ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hinner : ∀ v : PiLp 2 (fun _ : Fin k => H),
      ⟪v, cstarMatrixCLMEquiv k H M v⟫_ℂ =
        ∑ i : Fin k, ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ := by
    intro v
    change ⟪v, cstarMatrixToCLM M v⟫_ℂ = _
    simp [PiLp.inner_apply, inner_sum]
  have hcomplex : ∀ z : ℂ, ((z.re : ℂ) = z ∧ 0 ≤ z.re) ↔ 0 ≤ star z := by
    intro z
    rw [Complex.nonneg_iff, Complex.star_def, Complex.conj_re, Complex.conj_im]
    constructor
    · rintro ⟨hre, hnn⟩
      refine ⟨hnn, ?_⟩
      have him := congr_arg Complex.im hre
      simp only [Complex.ofReal_im] at him
      simp [← him]
    · rintro ⟨hnn, him⟩
      refine ⟨Complex.ext rfl ?_, hnn⟩
      simp only [Complex.ofReal_im]
      linarith
  constructor
  · intro h v
    have hv := (hcomplex _).mp (h (WithLp.toLp 2 v))
    rw [← inner_conj_symm, ← Complex.star_def, hinner (WithLp.toLp 2 v), star_star] at hv
    exact hv
  · intro h v
    refine (hcomplex _).mpr ?_
    rw [← inner_conj_symm, ← Complex.star_def, hinner v, star_star]
    exact h (fun i => v i)

end MatrixCLM

section CompletePositivity

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A linear map `Φ : A →ₗ[ℂ] (H →L[ℂ] H)` is **`k`-positive** if its `k × k` matrix
amplification preserves positivity in `CStarMatrix`. -/
def IsNPositive (k : ℕ) (Φ : A →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ M : CStarMatrix (Fin k) (Fin k) A, 0 ≤ M → 0 ≤ M.map Φ

/-- A linear map `Φ : A →ₗ[ℂ] (H →L[ℂ] H)` is **completely positive** if it is `k`-positive for
every `k : ℕ`. -/
def IsCompletelyPositive (Φ : A →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ k : ℕ, IsNPositive k Φ

/-- Exact equivalence between `IsCompletelyPositive` and Mathlib's `CompletelyPositiveMap`. -/
theorem isCompletelyPositive_iff_exists_cpMap (Φ : A →ₗ[ℂ] (H →L[ℂ] H)) :
    IsCompletelyPositive Φ ↔ ∃ Ψ : A →CP (H →L[ℂ] H), Ψ.toLinearMap = Φ := by
  constructor
  · intro h
    exact ⟨{ toLinearMap := Φ, map_cstarMatrix_nonneg' := h }, rfl⟩
  · rintro ⟨Ψ, rfl⟩ k M hM
    exact Ψ.map_cstarMatrix_nonneg' k M hM

/-- **Stinespring positivity kernel characterization**: a `ℂ`-linear map `Φ : A →ₗ[ℂ] (H →L[ℂ] H)`
is completely positive if and only if for all `k : ℕ`, `a : Fin k → A`, and `v : Fin k → H`,
`0 ≤ ∑ i, ∑ j, ⟪v i, Φ (star (a i) * a j) (v j)⟫_ℂ`. -/
theorem isCompletelyPositive_iff_sum_inner_nonneg (Φ : A →ₗ[ℂ] (H →L[ℂ] H)) :
    IsCompletelyPositive Φ ↔
      ∀ (k : ℕ) (a : Fin k → A) (v : Fin k → H),
        0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * a j) (v j)⟫_ℂ := by
  constructor
  · intro hΦ k a v
    by_cases hk : k = 0
    · subst hk; simp
    · let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      let B : CStarMatrix (Fin k) (Fin k) A :=
        CStarMatrix.ofMatrix fun l i => if l = i0 then a i else 0
      have hB : 0 ≤ star B * B := star_mul_self_nonneg B
      have hmap : 0 ≤ (star B * B).map Φ := hΦ k (star B * B) hB
      have hentry : ∀ i j : Fin k, (star B * B) i j = star (a i) * a j := by
        intro i j
        rw [CStarMatrix.mul_apply, Finset.sum_eq_single i0]
        · change star ((fun l i => if l = i0 then a i else 0) i0 i) * ((fun l i => if l = i0 then a i else 0) i0 j) = star (a i) * a j; simp
        · intro l _ hl
          change star ((fun l i => if l = i0 then a i else 0) l i) * ((fun l i => if l = i0 then a i else 0) l j) = 0; simp [hl]
        · intro h; exact absurd (Finset.mem_univ i0) h
      have hquad := (cstarMatrix_clm_nonneg_iff ((star B * B).map Φ)).mp hmap v
      convert hquad using 2 with i
      refine Finset.sum_congr rfl fun j _ => ?_
      change ⟪v i, Φ (star (a i) * a j) (v j)⟫_ℂ = ⟪v i, Φ ((star B * B) i j) (v j)⟫_ℂ
      rw [hentry i j]
  · intro hker k M hM
    rw [cstarMatrix_clm_nonneg_iff]
    have hcl : M ∈ AddSubmonoid.closure
        (Set.range fun B : CStarMatrix (Fin k) (Fin k) A => star B * B) :=
      StarOrderedRing.nonneg_iff.mp hM
    have hind : ∀ N : CStarMatrix (Fin k) (Fin k) A,
        N ∈ AddSubmonoid.closure
          (Set.range fun B : CStarMatrix (Fin k) (Fin k) A => star B * B) →
        ∀ v : Fin k → H, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, (N.map Φ) i j (v j)⟫_ℂ := by
      intro N hN
      induction hN using AddSubmonoid.closure_induction with
      | mem _ hmem =>
        obtain ⟨B, rfl⟩ := hmem
        intro v
        have hstep1 : ∀ i j : Fin k,
            ((star B * B).map Φ) i j = ∑ l : Fin k, Φ (star (B l i) * B l j) := by
          intro i j
          change Φ ((star B * B) i j) = _
          rw [CStarMatrix.mul_apply, map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [CStarMatrix.star_apply]
        have hrew : ∑ i : Fin k, ∑ j : Fin k, ⟪v i, ((star B * B).map Φ) i j (v j)⟫_ℂ =
            ∑ l : Fin k, ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (B l i) * B l j) (v j)⟫_ℂ := by
          calc ∑ i : Fin k, ∑ j : Fin k, ⟪v i, ((star B * B).map Φ) i j (v j)⟫_ℂ
              = ∑ i : Fin k, ∑ j : Fin k,
                  ∑ l : Fin k, ⟪v i, Φ (star (B l i) * B l j) (v j)⟫_ℂ := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  rw [hstep1 i j, sum_apply, inner_sum]
            _ = ∑ i : Fin k, ∑ l : Fin k, ∑ j : Fin k,
                  ⟪v i, Φ (star (B l i) * B l j) (v j)⟫_ℂ := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ l : Fin k, ∑ i : Fin k, ∑ j : Fin k,
                  ⟪v i, Φ (star (B l i) * B l j) (v j)⟫_ℂ := Finset.sum_comm
        rw [hrew]
        exact Finset.sum_nonneg fun l _ => hker k (fun i => B l i) v
      | zero =>
        intro v
        simp
      | add X Y _ _ hX hY =>
        intro v
        have hadd : ∑ i : Fin k, ∑ j : Fin k, ⟪v i, ((X + Y).map Φ) i j (v j)⟫_ℂ =
            (∑ i : Fin k, ∑ j : Fin k, ⟪v i, (X.map Φ) i j (v j)⟫_ℂ) +
            (∑ i : Fin k, ∑ j : Fin k, ⟪v i, (Y.map Φ) i j (v j)⟫_ℂ) := by
          simp [map_add, Finset.sum_add_distrib]
        rw [hadd]
        exact add_nonneg (hX v) (hY v)
    exact hind M hcl

/-- Stinespring positivity kernel inequality for any `CompletelyPositiveMap`. -/
theorem cpMap_sum_inner_nonneg (Φ : A →CP (H →L[ℂ] H)) (k : ℕ) (a : Fin k → A) (v : Fin k → H) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * a j) (v j)⟫_ℂ :=
  (isCompletelyPositive_iff_sum_inner_nonneg Φ.toLinearMap).mp
    (fun m M hM => Φ.map_cstarMatrix_nonneg' m M hM) k a v

/-- Real-part version of the Stinespring positivity kernel inequality. -/
theorem cpMap_sum_inner_re_nonneg (Φ : A →CP (H →L[ℂ] H)) (k : ℕ) (a : Fin k → A) (v : Fin k → H) :
    0 ≤ (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * a j) (v j)⟫_ℂ).re :=
  (Complex.nonneg_iff.mp (cpMap_sum_inner_nonneg Φ k a v)).1

/-- Completely positive maps preserve self-adjoint elements. -/
theorem cpMap_map_isSelfAdjoint (Φ : A →CP (H →L[ℂ] H)) {a : A} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (Φ a) := by
  have h1 : 0 ≤ Φ 1 := map_nonneg Φ (by rw [show (1 : A) = star 1 * 1 by simp]; exact star_mul_self_nonneg 1)
  have hle : 0 ≤ ((‖a‖ : ℝ) : ℂ) • (1 : A) - a := by
    rw [sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact ha.le_algebraMap_norm_self
  have h2 : 0 ≤ Φ (((‖a‖ : ℝ) : ℂ) • (1 : A) - a) := map_nonneg Φ hle
  have hs1 : IsSelfAdjoint (Φ 1) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp h1).isSelfAdjoint
  have hs2 : IsSelfAdjoint (Φ (((‖a‖ : ℝ) : ℂ) • (1 : A) - a)) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp h2).isSelfAdjoint
  have heq : Φ a = ((‖a‖ : ℝ) : ℂ) • Φ 1 - Φ (((‖a‖ : ℝ) : ℂ) • (1 : A) - a) := by
    rw [map_sub, map_smul]; abel
  rw [heq]
  change star (((‖a‖ : ℝ) : ℂ) • Φ 1 - Φ (((‖a‖ : ℝ) : ℂ) • (1 : A) - a)) = _
  rw [star_sub, star_smul, hs1.star_eq, hs2.star_eq]
  simp

/-- Completely positive maps preserve the involution: `Φ (star a) = star (Φ a)`. -/
theorem cpMap_map_star (Φ : A →CP (H →L[ℂ] H)) (a : A) : Φ (star a) = star (Φ a) := by
  set x : A := (2⁻¹ : ℂ) • (a + star a)
  set y : A := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
  have hx : IsSelfAdjoint x := by
    change star x = x
    dsimp only [x]
    rw [star_smul, star_add, star_star, add_comm]
    have hc : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
    rw [hc]
  have hy : IsSelfAdjoint y := by
    change star y = y
    dsimp only [y]
    rw [star_smul, star_sub, star_star]
    have hc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      simp [Complex.conj_I]
    rw [hc, ← neg_sub a (star a), smul_neg, ← neg_smul, ← neg_mul]
  have hdecomp : a = x + Complex.I • y := by
    dsimp only [x, y]
    rw [smul_smul]
    have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      calc Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; norm_num
    rw [hI, smul_add, smul_sub]
    have hadd : (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • a = a := by rw [← add_smul]; norm_num
    calc a = (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • a := hadd.symm
      _ = ((2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • star a) + ((2⁻¹ : ℂ) • a - (2⁻¹ : ℂ) • star a) := by abel
  have hstar : star a = x - Complex.I • y := by
    calc star a = star (x + Complex.I • y) := by rw [← hdecomp]
      _ = star x + star (Complex.I • y) := by rw [star_add]
      _ = star x + star Complex.I • star y := by rw [star_smul Complex.I y]
      _ = x - Complex.I • y := by
        rw [hx.star_eq, hy.star_eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hfx := cpMap_map_isSelfAdjoint Φ hx
  have hfy := cpMap_map_isSelfAdjoint Φ hy
  calc Φ (star a) = Φ (x - Complex.I • y) := by rw [hstar]
    _ = Φ x - Φ (Complex.I • y) := by rw [map_sub]
    _ = Φ x - Complex.I • Φ y := by rw [map_smul Φ Complex.I y]
    _ = star (Φ x) + star Complex.I • star (Φ y) := by
      rw [hfx.star_eq, hfy.star_eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    _ = star (Φ x + Complex.I • Φ y) := by rw [star_add, star_smul]
    _ = star (Φ x + Φ (Complex.I • y)) := by rw [map_smul Φ Complex.I y]
    _ = star (Φ a) := by rw [← map_add, ← hdecomp]

/-- Every positive linear functional `f : A →ₚ[ℂ] ℂ` induces a completely positive map
`A →CP (ℂ →L[ℂ] ℂ)` given by scalar multiplication `a ↦ f a • 1`. -/
def cpOfPositiveLinearMap (f : A →ₚ[ℂ] ℂ) : A →CP (ℂ →L[ℂ] ℂ) :=
  let Φ : A →ₗ[ℂ] (ℂ →L[ℂ] ℂ) :=
    { toFun := fun a => f a • ContinuousLinearMap.id ℂ ℂ
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  have hcp : IsCompletelyPositive Φ := (isCompletelyPositive_iff_sum_inner_nonneg Φ).mpr <| by
    intro k a v
    have hsum : ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * a j) (v j)⟫_ℂ =
        f (star (∑ i : Fin k, v i • a i) * (∑ j : Fin k, v j • a j)) := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
        ContinuousLinearMap.id_apply, RCLike.inner_apply, Complex.star_def,
        star_sum, Finset.sum_mul, Finset.mul_sum, map_sum, star_smul, smul_mul_assoc,
        mul_smul_comm, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum]
    exact map_star_mul_self_nonneg f _
  { toLinearMap := Φ
    map_cstarMatrix_nonneg' := hcp }

@[simp]
theorem cpOfPositiveLinearMap_apply (f : A →ₚ[ℂ] ℂ) (a : A) (z : ℂ) :
    cpOfPositiveLinearMap f a z = f a * z := rfl

end CompletePositivity

end TruthMines.Core.OperatorTheory.OperatorAlgebras
