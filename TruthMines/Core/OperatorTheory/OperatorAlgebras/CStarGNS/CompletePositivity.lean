module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.Bicommutant
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.States

/-!
# Completely positive maps and the Stinespring positivity kernel

This module builds directly on Mathlib's `CStarMatrix`, `CompletelyPositiveMap` (`A →CP B`),
and `CompletelyPositiveMapClass` for linear maps `Φ : A →ₗ[ℂ] (H →L[ℂ] H)` from a unital
C*-algebra `A` into the bounded operators on a complex Hilbert space `H`:

- Unital `*`-algebra isomorphism `cstarMatrixCLMEquiv` identifying
  `CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)` with bounded operators on the `ℓ²`-direct sum
  `PiLp 2 (fun _ : Fin k => H)`, reusing `entry`, `entry_apply`, and `apply_eq_sum_entry` from
  `Bicommutant.lean`.
- Positivity characterization `cstarMatrix_clm_nonneg_iff`:
  `0 ≤ M ↔ ∀ v : Fin k → H, 0 ≤ ∑ i, ∑ j, ⟪v i, M i j (v j)⟫_ℂ`.
- `n`-positivity (`IsNPositive k Φ`) and complete positivity (`IsCompletelyPositive Φ`), bridged
  directly to Mathlib's `CompletelyPositiveMap` (`isCompletelyPositive_iff_exists_cpMap`).
- Equivalence theorem `isCompletelyPositive_iff_sum_inner_nonneg`:
  `Φ` is completely positive if and only if
  `∀ k (a : Fin k → A) (v : Fin k → H), 0 ≤ ∑ i, ∑ j, ⟪v i, Φ (star (a i) * a j) (v j)⟫_ℂ`.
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

variable [CompleteSpace H]

/-- Extract the matrix entries of a bounded operator on `PiLp 2 (fun _ : Fin k => H)`. -/
def clmToCStarMatrix (T : PiLp 2 (fun _ : Fin k => H) →L[ℂ] PiLp 2 (fun _ : Fin k => H)) :
    CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) :=
  CStarMatrix.ofMatrix (entry T)

omit [CompleteSpace H] in
@[simp]
theorem clmToCStarMatrix_apply (T : PiLp 2 (fun _ : Fin k => H) →L[ℂ] PiLp 2 (fun _ : Fin k => H))
    (i j : Fin k) (x : H) :
    clmToCStarMatrix T i j x = T (WithLp.toLp 2 (Pi.single j x)) i :=
  entry_apply T i j x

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
    simp only [clmToCStarMatrix_apply, cstarMatrixToCLM_apply]
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro h; exact absurd (Finset.mem_univ j) h
  right_inv T := by
    ext v i
    rw [cstarMatrixToCLM_apply]
    simp_rw [clmToCStarMatrix_apply, ← entry_apply]
    exact (apply_eq_sum_entry T v i).symm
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

/-- Positivity characterization for matrices of bounded Hilbert-space operators:
`0 ≤ M` if and only if the quadratic form `∑ i, ∑ j, ⟪v i, M i j (v j)⟫_ℂ` is nonnegative (in
`ComplexOrder`) for every `v : Fin k → H`. -/
theorem cstarMatrix_clm_nonneg_iff (M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    0 ≤ M ↔ ∀ v : Fin k → H, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ := by
  have hnonneg : 0 ≤ M ↔ 0 ≤ cstarMatrixCLMEquiv k H M := by
    simpa [map_zero] using (map_le_map_iff (cstarMatrixCLMEquiv k H) (a := 0) (b := M)).symm
  rw [hnonneg,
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
