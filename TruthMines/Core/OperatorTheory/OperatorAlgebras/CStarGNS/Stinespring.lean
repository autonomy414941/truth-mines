module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.CompletePositivity
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.GNS
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Unitary

/-!
# The Stinespring dilation theorem and Kadison–Schwarz inequality

Given a unital C*-algebra `A`, a complex Hilbert space `H`, and a completely positive map
`Φ : A →CP (H →L[ℂ] H)`, this module constructs the Stinespring Hilbert space `StinespringSpace Φ` via
`OsterwalderSchrader.FormDomain.PhysicalHilbert` applied to the positive semi-definite inner
product core `stinespringCore Φ` on the algebraic tensor product `A ⊗[ℂ] H`
(`⟪a ⊗ₜ v, b ⊗ₜ w⟫_ℂ = ⟪v, Φ (star a * b) w⟫_ℂ`), and proves:

- The unital contractive `*`-representation
  `stinespringRep Φ : A →⋆ₐ[ℂ] (StinespringSpace Φ →L[ℂ] StinespringSpace Φ)` and bounded linear
  map `stinespringMap Φ : H →L[ℂ] StinespringSpace Φ` satisfying the dilation identity
  `(stinespringMap Φ).adjoint.comp ((stinespringRep Φ a).comp (stinespringMap Φ)) = Φ a`
  (`stinespring_eq`).
- Norm formula `‖stinespringMap Φ‖ ^ 2 = ‖Φ 1‖` (`norm_stinespringMap_sq`), isometric dilation
  when `Φ 1 = 1` (`isometry_stinespringMap_of_map_one`), and automatic boundedness
  `‖Φ a‖ ≤ ‖Φ 1‖ * ‖a‖` (`cpMap_norm_apply_le_norm_one_mul`).
- Minimality (`stinespring_minimal`): the closed linear span of
  `{stinespringRep Φ a (stinespringMap Φ h) | a : A, h : H}` equals `⊤`.
- Converse (`cpMapOfDilation`) and complete characterization
  `isCompletelyPositive_iff_exists_stinespring_dilation`.
- Uniqueness up to unique unitary equivalence of minimal Stinespring dilations
  (`stinespring_unitary_equiv_of_minimal`), reusing
  `OsterwalderSchrader.EuclideanDilation.Total.unitary` and `Total.ext`.
- The Kadison–Schwarz inequality in both general form
  `(Φ a).adjoint * Φ a ≤ ‖Φ 1‖ • Φ (star a * a)` (`kadison_schwarz_general`) and unital form
  `(Φ a).adjoint * Φ a ≤ Φ (star a * a)` (`kadison_schwarz`, plus vector-norm forms).
- Bridge to GNS (`stinespring_of_positiveLinearMap_equiv_gns`): applying Stinespring to
  `cpOfPositiveLinearMap f` recovers the GNS representation up to unique unitary equivalence.

## References

* W. F. Stinespring, *Positive functions on C*-algebras*, Proc. AMS 6 (1955), 211–216.
* R. V. Kadison, *A generalized Schwarz inequality and algebraic invariants for operator
  algebras*, Ann. of Math. 56 (1952), 494–503.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Theorem 4.1.
* M. Takesaki, *Theory of Operator Algebras I*, Theorem IV.3.6.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap UniformSpace Completion TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators ComplexOrder InnerProductSpace TensorProduct CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras

section Helpers

/-- Every element of `A ⊗[ℂ] H` can be written as a finite sum of pure tensors indexed by `Fin k`. -/
private theorem exists_fin_sum_tmul {A H : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup H] [Module ℂ H] (u : A ⊗[ℂ] H) :
    ∃ (k : ℕ) (a : Fin k → A) (v : Fin k → H), u = ∑ i : Fin k, a i ⊗ₜ[ℂ] v i := by
  induction u using TensorProduct.inductionOn with
  | tmul a v => exact ⟨1, fun _ => a, fun _ => v, by simp⟩
  | add x y hx hy =>
    obtain ⟨k₁, a₁, v₁, rfl⟩ := hx
    obtain ⟨k₂, a₂, v₂, rfl⟩ := hy
    refine ⟨k₁ + k₂, Fin.append a₁ a₂, Fin.append v₁ v₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp

end Helpers

section StinespringConstruction

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]



/-- Right-hand linear functional `b ⊗ₜ w ↦ ⟪v, Φ (star a * b) w⟫_ℂ` on `A ⊗[ℂ] H`. -/
def stinespringInnerRight (Φ : A →CP (H →L[ℂ] H)) (a : A) (v : H) : (A ⊗[ℂ] H) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun b =>
        { toFun := fun w => ⟪v, Φ (star a * b) w⟫_ℂ
          map_add' := fun w₁ w₂ => by simp
          map_smul' := fun c w => by simp }
      map_add' := fun b₁ b₂ => by ext w; simp [mul_add, map_add]
      map_smul' := fun c b => by ext w; simp [map_smul] }

@[simp]
theorem stinespringInnerRight_tmul (Φ : A →CP (H →L[ℂ] H)) (a b : A) (v w : H) :
    stinespringInnerRight Φ a v (b ⊗ₜ[ℂ] w) = ⟪v, Φ (star a * b) w⟫_ℂ := rfl

/-- The sesquilinear form on `A ⊗[ℂ] H` defined on pure tensors by
`(a ⊗ₜ v, b ⊗ₜ w) ↦ ⟪v, Φ (star a * b) w⟫_ℂ` (conjugate-linear in the first argument, linear in
the second). -/
def stinespringInnerBilin (Φ : A →CP (H →L[ℂ] H)) :
    (A ⊗[ℂ] H) →ₛₗ[starRingEnd ℂ] ((A ⊗[ℂ] H) →ₗ[ℂ] ℂ) :=
  let innerLeft : A →ₗ[ℂ] (H →ₗ[ℂ] (A ⊗[ℂ] H) →ₛₗ[starRingEnd ℂ] ℂ) :=
    { toFun := fun a =>
        { toFun := fun v =>
            { toFun := fun u => starRingEnd ℂ (stinespringInnerRight Φ a v u)
              map_add' := fun u₁ u₂ => by simp [map_add]
              map_smul' := fun c u => by simp [map_smul] }
          map_add' := fun v₁ v₂ => by
            ext u
            have : ∀ w : A ⊗[ℂ] H,
                stinespringInnerRight Φ a (v₁ + v₂) w =
                  stinespringInnerRight Φ a v₁ w + stinespringInnerRight Φ a v₂ w := by
              intro w
              induction w using TensorProduct.inductionOn with
              | tmul b z => simp
              | add w₁ w₂ h1 h2 => simp [map_add, h1, h2]; abel
            simp [this u]
          map_smul' := fun c v => by
            ext u
            have : ∀ w : A ⊗[ℂ] H,
                stinespringInnerRight Φ a (c • v) w =
                  starRingEnd ℂ c * stinespringInnerRight Φ a v w := by
              intro w
              induction w using TensorProduct.inductionOn with
              | tmul b z => simp [mul_comm]
              | add w₁ w₂ h1 h2 => simp [map_add, h1, h2, mul_add]
            change starRingEnd ℂ (stinespringInnerRight Φ a (c • v) u) =
              c * starRingEnd ℂ (stinespringInnerRight Φ a v u)
            rw [this u, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] }
      map_add' := fun a₁ a₂ => by
        ext v u
        have : ∀ w : A ⊗[ℂ] H,
            stinespringInnerRight Φ (a₁ + a₂) v w =
              stinespringInnerRight Φ a₁ v w + stinespringInnerRight Φ a₂ v w := by
          intro w
          induction w using TensorProduct.inductionOn with
          | tmul b z => simp [star_add, add_mul, map_add]
          | add w₁ w₂ h1 h2 => simp [map_add, h1, h2]; abel
        simp [this u]
      map_smul' := fun c a => by
        ext v u
        have : ∀ w : A ⊗[ℂ] H,
            stinespringInnerRight Φ (c • a) v w =
              starRingEnd ℂ c * stinespringInnerRight Φ a v w := by
          intro w
          induction w using TensorProduct.inductionOn with
          | tmul b z =>
            simp [star_smul, map_smul]
          | add w₁ w₂ h1 h2 => simp [map_add, h1, h2, mul_add]
        change starRingEnd ℂ (stinespringInnerRight Φ (c • a) v u) =
          c * starRingEnd ℂ (stinespringInnerRight Φ a v u)
        rw [this u, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] }
  -- Use `swap` via the conjugate-linear inner product on the right, then conjugate.
  { toFun := fun u₁ =>
      { toFun := fun u₂ => starRingEnd ℂ (TensorProduct.lift innerLeft u₁ u₂)
        map_add' := fun u₂ u₂' => by simp [map_add]
        map_smul' := fun c u₂ => by simp [map_smulₛₗ] }
    map_add' := fun u₁ u₁' => by ext u₂; simp [map_add]
    map_smul' := fun c u₁ => by ext u₂; simp [map_smul] }

@[simp]
theorem stinespringInnerBilin_tmul (Φ : A →CP (H →L[ℂ] H)) (a b : A) (v w : H) :
    stinespringInnerBilin Φ (a ⊗ₜ[ℂ] v) (b ⊗ₜ[ℂ] w) = ⟪v, Φ (star a * b) w⟫_ℂ := by
  change starRingEnd ℂ (starRingEnd ℂ (stinespringInnerRight Φ a v (b ⊗ₜ[ℂ] w))) = _
  simp

/-- The positive semi-definite inner product core on `A ⊗[ℂ] H`. -/
@[instance_reducible]
def stinespringCore (Φ : A →CP (H →L[ℂ] H)) : PreInnerProductSpace.Core ℂ (A ⊗[ℂ] H) where
  inner u₁ u₂ := stinespringInnerBilin Φ u₁ u₂
  conj_inner_symm u₁ u₂ := by
    induction u₁ using TensorProduct.inductionOn with
    | tmul a v =>
      induction u₂ using TensorProduct.inductionOn with
      | tmul b w =>
        rw [stinespringInnerBilin_tmul, stinespringInnerBilin_tmul, inner_conj_symm,
          ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star Φ, star_mul, star_star]
      | add u₂ u₂' h1 h2 => simp [map_add, h1, h2]
    | add u₁ u₁' h1 h2 =>
      simp [map_add, h1, h2]
  re_inner_nonneg u := by
    obtain ⟨k, a, v, hu⟩ := exists_fin_sum_tmul u
    have hsum : stinespringInnerBilin Φ u u =
        ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * a j) (v j)⟫_ℂ := by
      rw [hu]
      simp [map_sum]
      exact Finset.sum_comm
    rw [hsum]
    exact cpMap_sum_inner_re_nonneg Φ k a v
  add_left u₁ u₂ u₃ := by
    simp [map_add]
  smul_left u₁ u₂ c := by
    simp [map_smulₛₗ]

/-- The pre-Hilbert space underlying the Stinespring dilation of `Φ : A →CP (H →L[ℂ] H)`, reusing
`OsterwalderSchrader.FormDomain`. -/
abbrev PreStinespring (Φ : A →CP (H →L[ℂ] H)) := FormDomain (stinespringCore Φ)

/-- The Hilbert space of the minimal Stinespring dilation of `Φ : A →CP (H →L[ℂ] H)`, reusing
`OsterwalderSchrader.FormDomain.PhysicalHilbert`. -/
abbrev StinespringSpace (Φ : A →CP (H →L[ℂ] H)) := FormDomain.PhysicalHilbert (stinespringCore Φ)

/-- Helper: for any `d ≥ 0` in `A`, the kernel `(a_i, v_i) ↦ ⟪v_i, Φ (star a_i * d * a_j) v_j⟫`
is positive semi-definite. -/
private theorem cpMap_sandwich_re_nonneg (Φ : A →CP (H →L[ℂ] H))
    {d : A} (hd : 0 ≤ d) {k : ℕ} (a : Fin k → A) (v : Fin k → H) :
    0 ≤ (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * d * a j) (v j)⟫_ℂ).re := by
  have hcl : d ∈ AddSubmonoid.closure (Set.range fun s : A => star s * s) :=
    StarOrderedRing.nonneg_iff.mp hd
  have hind : ∀ e : A, e ∈ AddSubmonoid.closure (Set.range fun s : A => star s * s) →
      0 ≤ (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * e * a j) (v j)⟫_ℂ).re := by
    intro e he
    induction he using AddSubmonoid.closure_induction with
    | mem _ hmem =>
      obtain ⟨c, rfl⟩ := hmem
      have hrew : ∀ i j : Fin k, star (a i) * (star c * c) * a j = star (c * a i) * (c * a j) := by
        intro i j
        rw [star_mul]
        noncomm_ring
      simp_rw [hrew]
      exact cpMap_sum_inner_re_nonneg Φ k (fun i => c * a i) v
    | zero => simp
    | add x y _ _ hx hy =>
      have hadd : ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * (x + y) * a j) (v j)⟫_ℂ =
          (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * x * a j) (v j)⟫_ℂ) +
          (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a i) * y * a j) (v j)⟫_ℂ) := by
        simp [mul_add, add_mul, map_add, Finset.sum_add_distrib]
      rw [hadd, Complex.add_re]
      exact add_nonneg hx hy
  exact hind d hcl

/-- Left multiplication by `a : A` on the first tensor factor of `PreStinespring Φ`. -/
def leftMulPreStinespring (Φ : A →CP (H →L[ℂ] H)) (a : A) :
    PreStinespring Φ →L[ℂ] PreStinespring Φ :=
  let L : A ⊗[ℂ] H →ₗ[ℂ] A ⊗[ℂ] H := TensorProduct.map (LinearMap.mulLeft ℂ a) LinearMap.id
  let L' : PreStinespring Φ →ₗ[ℂ] PreStinespring Φ := L
  L'.mkContinuous ‖a‖ fun x => by
    let u : A ⊗[ℂ] H := x
    obtain ⟨k, b, v, hu⟩ := exists_fin_sum_tmul u
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    have hx_inner : ‖x‖ ^ 2 =
        (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (b i) * b j) (v j)⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) x]
      change (stinespringInnerBilin Φ u u).re = _
      rw [hu]; simp [map_sum]; exact Finset.sum_comm
    have hax_eq : L u = ∑ i : Fin k, (a * b i) ⊗ₜ[ℂ] v i := by
      rw [hu, map_sum]
      refine Finset.sum_congr rfl fun i _ => rfl
    have hax_inner : ‖L' x‖ ^ 2 =
        (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a * b i) * (a * b j)) (v j)⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) (L' x)]
      change (stinespringInnerBilin Φ (L u) (L u)).re = _
      rw [hax_eq]; simp [map_sum]; exact Finset.sum_comm
    rw [hx_inner, hax_inner]
    set d : A := ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : A) - star a * a
    have hd : 0 ≤ d := by
      rw [sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
      exact CStarAlgebra.star_mul_le_algebraMap_norm_sq a
    have hdiff : ‖a‖ ^ 2 * (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (b i) * b j) (v j)⟫_ℂ).re -
        (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a * b i) * (a * b j)) (v j)⟫_ℂ).re =
        (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (b i) * d * b j) (v j)⟫_ℂ).re := by
      have hsum : ∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (b i) * d * b j) (v j)⟫_ℂ =
          ((‖a‖ ^ 2 : ℝ) : ℂ) * (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (b i) * b j) (v j)⟫_ℂ) -
          (∑ i : Fin k, ∑ j : Fin k, ⟪v i, Φ (star (a * b i) * (a * b j)) (v j)⟫_ℂ) := by
        simp only [d, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, map_sub, map_smul,
          sub_apply, smul_apply, inner_sub_right, inner_smul_right, Finset.sum_sub_distrib,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 3
        rw [star_mul]
        simp only [mul_assoc]
      rw [hsum, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    linarith [cpMap_sandwich_re_nonneg Φ hd b v]

/-- The unital `*`-representation `π : A →⋆ₐ[ℂ] (StinespringSpace Φ →L[ℂ] StinespringSpace Φ)`
of the Stinespring dilation. -/
def stinespringRep (Φ : A →CP (H →L[ℂ] H)) :
    A →⋆ₐ[ℂ] (StinespringSpace Φ →L[ℂ] StinespringSpace Φ) where
  toFun a := (leftMulPreStinespring Φ a).completion
  map_one' := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x =>
      rw [ContinuousLinearMap.completion_apply_coe, one_apply_eq_self]
      have hpre : ∀ u : A ⊗[ℂ] H,
          TensorProduct.map (LinearMap.mulLeft ℂ (1 : A)) LinearMap.id u = u := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul b v => simp
        | add u₁ u₂ h1 h2 => rw [map_add, h1, h2]
      exact congr_arg (FormDomain.quantize (stinespringCore Φ)) (hpre x)
  map_mul' a₁ a₂ := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x =>
      change (leftMulPreStinespring Φ (a₁ * a₂)).completion (x : StinespringSpace Φ) =
        (leftMulPreStinespring Φ a₁).completion
          ((leftMulPreStinespring Φ a₂).completion (x : StinespringSpace Φ))
      simp only [ContinuousLinearMap.completion_apply_coe]
      have hpre : ∀ u : A ⊗[ℂ] H,
          TensorProduct.map (LinearMap.mulLeft ℂ (a₁ * a₂)) LinearMap.id u =
            TensorProduct.map (LinearMap.mulLeft ℂ a₁) LinearMap.id
              (TensorProduct.map (LinearMap.mulLeft ℂ a₂) LinearMap.id u) := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul b v => simp
        | add u₁ u₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
      exact congr_arg (FormDomain.quantize (stinespringCore Φ)) (hpre x)
  map_zero' := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x =>
      rw [ContinuousLinearMap.completion_apply_coe, zero_apply]
      have hpre : ∀ u : A ⊗[ℂ] H,
          TensorProduct.map (LinearMap.mulLeft ℂ (0 : A)) LinearMap.id u = 0 := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul b v => simp
        | add u₁ u₂ _ _ => simp [map_add]
      exact (congr_arg (FormDomain.quantize (stinespringCore Φ)) (hpre x)).trans (map_zero _)
  map_add' a₁ a₂ := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x =>
      change (leftMulPreStinespring Φ (a₁ + a₂)).completion (x : StinespringSpace Φ) =
        (leftMulPreStinespring Φ a₁).completion (x : StinespringSpace Φ) +
        (leftMulPreStinespring Φ a₂).completion (x : StinespringSpace Φ)
      simp only [ContinuousLinearMap.completion_apply_coe]
      rw [← Completion.coe_add]
      have hpre : ∀ u : A ⊗[ℂ] H,
          TensorProduct.map (LinearMap.mulLeft ℂ (a₁ + a₂)) LinearMap.id u =
            TensorProduct.map (LinearMap.mulLeft ℂ a₁) LinearMap.id u +
            TensorProduct.map (LinearMap.mulLeft ℂ a₂) LinearMap.id u := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul b v => simp [add_mul, TensorProduct.add_tmul]
        | add u₁ u₂ h1 h2 => simp [map_add, h1, h2]; abel
      exact congr_arg (FormDomain.quantize (stinespringCore Φ)) (hpre x)
  commutes' c := by
    ext x
    induction x using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x =>
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_apply, one_apply_eq_self, ContinuousLinearMap.completion_apply_coe,
        ← Completion.coe_smul]
      have hpre : ∀ u : A ⊗[ℂ] H,
          TensorProduct.map (LinearMap.mulLeft ℂ (c • (1 : A))) LinearMap.id u = c • u := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul b v =>
          change ((c • (1 : A)) * b) ⊗ₜ[ℂ] v = c • (b ⊗ₜ[ℂ] v)
          rw [smul_mul_assoc, one_mul, TensorProduct.smul_tmul']
        | add u₁ u₂ h1 h2 => simp [map_add, h1, h2, smul_add]
      exact congr_arg (FormDomain.quantize (stinespringCore Φ)) (hpre x)
  map_star' a := by
    refine (ContinuousLinearMap.eq_adjoint_iff
      (leftMulPreStinespring Φ (star a)).completion
      (leftMulPreStinespring Φ a).completion).mpr fun x y => ?_
    induction x, y using Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
      simp only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      change stinespringInnerBilin Φ
          (TensorProduct.map (LinearMap.mulLeft ℂ (star a)) LinearMap.id x) y =
        stinespringInnerBilin Φ x
          (TensorProduct.map (LinearMap.mulLeft ℂ a) LinearMap.id y)
      have hpre : ∀ u₁ u₂ : A ⊗[ℂ] H,
          stinespringInnerBilin Φ
            (TensorProduct.map (LinearMap.mulLeft ℂ (star a)) LinearMap.id u₁) u₂ =
          stinespringInnerBilin Φ u₁
            (TensorProduct.map (LinearMap.mulLeft ℂ a) LinearMap.id u₂) := by
        intro u₁
        induction u₁ using TensorProduct.inductionOn with
        | tmul b v =>
          intro u₂
          induction u₂ using TensorProduct.inductionOn with
          | tmul c w =>
            change stinespringInnerBilin Φ ((star a * b) ⊗ₜ[ℂ] v) (c ⊗ₜ[ℂ] w) =
              stinespringInnerBilin Φ (b ⊗ₜ[ℂ] v) ((a * c) ⊗ₜ[ℂ] w)
            simp only [stinespringInnerBilin_tmul, star_mul, star_star, mul_assoc]
          | add u₂ u₂' h1 h2 => simp only [map_add, h1, h2]
        | add u₁ u₁' h1 h2 =>
          intro u₂; simp only [map_add, LinearMap.add_apply, h1, h2]
      exact hpre x y

@[simp]
theorem stinespringRep_apply_tmul (Φ : A →CP (H →L[ℂ] H)) (a b : A) (v : H) :
    stinespringRep Φ a (FormDomain.quantize (stinespringCore Φ) (b ⊗ₜ[ℂ] v)) =
      FormDomain.quantize (stinespringCore Φ) ((a * b) ⊗ₜ[ℂ] v) := by
  change (leftMulPreStinespring Φ a).completion _ = _
  exact ContinuousLinearMap.completion_apply_coe (leftMulPreStinespring Φ a) _

/-- Contractivity of the Stinespring representation: `‖stinespringRep Φ a‖ ≤ ‖a‖`. -/
theorem norm_stinespringRep_le (Φ : A →CP (H →L[ℂ] H)) (a : A) :
    ‖stinespringRep Φ a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le (stinespringRep Φ) a

/-- The algebraic linear map `H →ₗ[ℂ] PreStinespring Φ` sending `v ↦ 1 ⊗ₜ v`, bounded and
composed with completion in `stinespringMap`. -/
def stinespringMapPre (Φ : A →CP (H →L[ℂ] H)) : H →ₗ[ℂ] PreStinespring Φ where
  toFun v := ((1 : A) ⊗ₜ[ℂ] v : A ⊗[ℂ] H)
  map_add' v w := TensorProduct.tmul_add (1 : A) v w
  map_smul' c v := TensorProduct.tmul_smul c (1 : A) v

/-- The bounded linear map `V : H →L[ℂ] StinespringSpace Φ` lifting `v ↦ 1 ⊗ₜ v`. -/
def stinespringMap (Φ : A →CP (H →L[ℂ] H)) : H →L[ℂ] StinespringSpace Φ :=
  (Completion.toComplL : PreStinespring Φ →L[ℂ] StinespringSpace Φ).comp <|
    (stinespringMapPre Φ).mkContinuous (√‖Φ 1‖) fun v => by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ) (stinespringMapPre Φ v)]
      change (stinespringInnerBilin Φ ((1 : A) ⊗ₜ[ℂ] v) ((1 : A) ⊗ₜ[ℂ] v)).re ≤ ‖Φ 1‖ * ‖v‖ ^ 2
      rw [stinespringInnerBilin_tmul, star_one, mul_one]
      calc (⟪v, Φ 1 v⟫_ℂ).re ≤ ‖⟪v, Φ 1 v⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖Φ 1 v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖Φ 1‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((Φ 1).le_opNorm v) (norm_nonneg v)
        _ = ‖Φ 1‖ * ‖v‖ ^ 2 := by ring

@[simp]
theorem stinespringMap_apply (Φ : A →CP (H →L[ℂ] H)) (v : H) :
    stinespringMap Φ v = FormDomain.quantize (stinespringCore Φ) ((1 : A) ⊗ₜ[ℂ] v) := rfl

theorem stinespringRep_apply_stinespringMap (Φ : A →CP (H →L[ℂ] H)) (a : A) (v : H) :
    stinespringRep Φ a (stinespringMap Φ v) =
      FormDomain.quantize (stinespringCore Φ) (a ⊗ₜ[ℂ] v) := by
  simp

/-- **Stinespring dilation identity**: `V.adjoint ∘ π(a) ∘ V = Φ(a)` for every `a : A`. -/
theorem stinespring_eq (Φ : A →CP (H →L[ℂ] H)) (a : A) :
    (stinespringMap Φ).adjoint.comp ((stinespringRep Φ a).comp (stinespringMap Φ)) = Φ a := by
  ext w
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, stinespringRep_apply_stinespringMap,
    stinespringMap_apply, FormDomain.inner_quantize]
  change stinespringInnerBilin Φ ((1 : A) ⊗ₜ[ℂ] v) (a ⊗ₜ[ℂ] w) = _
  rw [stinespringInnerBilin_tmul, star_one, one_mul]

/-- Vector norm identity: `‖V v‖ ^ 2 = (⟪v, Φ 1 v⟫_ℂ).re`. -/
theorem norm_stinespringMap_apply_sq (Φ : A →CP (H →L[ℂ] H)) (v : H) :
    ‖stinespringMap Φ v‖ ^ 2 = (⟪v, Φ 1 v⟫_ℂ).re := by
  have hsq : ((‖stinespringMap Φ v‖ ^ 2 : ℝ) : ℂ) = ⟪v, Φ 1 v⟫_ℂ := by
    rw [show ((‖stinespringMap Φ v‖ ^ 2 : ℝ) : ℂ) = ⟪stinespringMap Φ v, stinespringMap Φ v⟫_ℂ by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast]
    rw [stinespringMap_apply, FormDomain.inner_quantize]
    change stinespringInnerBilin Φ ((1 : A) ⊗ₜ[ℂ] v) ((1 : A) ⊗ₜ[ℂ] v) = _
    rw [stinespringInnerBilin_tmul, star_one, mul_one]
  have h := congr_arg Complex.re hsq
  rw [Complex.ofReal_re] at h
  exact h

/-- Operator norm identity: `‖stinespringMap Φ‖ ^ 2 = ‖Φ 1‖`. -/
theorem norm_stinespringMap_sq (Φ : A →CP (H →L[ℂ] H)) :
    ‖stinespringMap Φ‖ ^ 2 = ‖Φ 1‖ := by
  rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self (stinespringMap Φ)]
  have h1 := stinespring_eq Φ 1
  rw [map_one] at h1
  change (stinespringMap Φ).adjoint.comp
    ((ContinuousLinearMap.id ℂ (StinespringSpace Φ)).comp (stinespringMap Φ)) = Φ 1 at h1
  rw [ContinuousLinearMap.id_comp] at h1
  rw [h1]

/-- When `Φ` is unital (`Φ 1 = 1`), `stinespringMap Φ` is an isometry. -/
theorem isometry_stinespringMap_of_map_one {Φ : A →CP (H →L[ℂ] H)} (h1 : Φ 1 = 1) :
    Isometry (stinespringMap Φ) := by
  refine AddMonoidHomClass.isometry_of_norm (stinespringMap Φ) fun v => ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_stinespringMap_apply_sq, h1,
    one_apply_eq_self]
  have h := congr_arg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v)
  norm_cast at h

/-- **Automatic boundedness** of completely positive maps on a unital C*-algebra:
`‖Φ a‖ ≤ ‖Φ 1‖ * ‖a‖`. -/
theorem cpMap_norm_apply_le_norm_one_mul (Φ : A →CP (H →L[ℂ] H)) (a : A) :
    ‖Φ a‖ ≤ ‖Φ 1‖ * ‖a‖ := by
  calc ‖Φ a‖ = ‖(stinespringMap Φ).adjoint.comp ((stinespringRep Φ a).comp (stinespringMap Φ))‖ := by
          rw [stinespring_eq]
    _ ≤ ‖(stinespringMap Φ).adjoint‖ * ‖(stinespringRep Φ a).comp (stinespringMap Φ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(stinespringMap Φ).adjoint‖ * (‖stinespringRep Φ a‖ * ‖stinespringMap Φ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖stinespringMap Φ‖ ^ 2 * ‖stinespringRep Φ a‖ := by
          rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]; ring
    _ = ‖Φ 1‖ * ‖stinespringRep Φ a‖ := by rw [norm_stinespringMap_sq]
    _ ≤ ‖Φ 1‖ * ‖a‖ :=
          mul_le_mul_of_nonneg_left (norm_stinespringRep_le Φ a) (norm_nonneg _)

private theorem norm_map_one_le_one {Φ : A →CP (H →L[ℂ] H)} (h1 : Φ 1 = 1) : ‖Φ 1‖ ≤ 1 := by
  rw [h1]
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [Subsingleton.elim (1 : H →L[ℂ] H) 0, norm_zero]; norm_num
  · exact ContinuousLinearMap.norm_id_le

/-- Every unital completely positive map is contractive: `‖Φ a‖ ≤ ‖a‖`. -/
theorem cpMap_norm_apply_le_of_map_one {Φ : A →CP (H →L[ℂ] H)} (h1 : Φ 1 = 1) (a : A) :
    ‖Φ a‖ ≤ ‖a‖ := by
  calc ‖Φ a‖ ≤ ‖Φ 1‖ * ‖a‖ := cpMap_norm_apply_le_norm_one_mul Φ a
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right (norm_map_one_le_one h1) (norm_nonneg a)
    _ = ‖a‖ := one_mul _

/-- A Stinespring dilation `(K, π, V)` of `Φ` is **minimal** if the closed linear span of
`{π a (V h) | a : A, h : H}` equals `K`. -/
def IsMinimalDilation {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : Prop :=
  (Submodule.span ℂ {x : K | ∃ (a : A) (h : H), x = π a (V h)}).topologicalClosure = ⊤

/-- The canonical Stinespring dilation is minimal. -/
theorem stinespring_minimal (Φ : A →CP (H →L[ℂ] H)) :
    IsMinimalDilation (stinespringRep Φ) (stinespringMap Φ) := by
  rw [IsMinimalDilation]
  let S : Submodule ℂ (StinespringSpace Φ) :=
    Submodule.span ℂ {x | ∃ (a : A) (h : H), x = stinespringRep Φ a (stinespringMap Φ h)}
  have hrange : Set.range (FormDomain.quantize (stinespringCore Φ)) ⊆ (S : Set _) := by
    rintro _ ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul a h =>
      exact Submodule.subset_span ⟨a, h, (stinespringRep_apply_stinespringMap Φ a h).symm⟩
    | add u₁ u₂ h1 h2 =>
      rw [map_add]
      exact S.add_mem h1 h2
  refine eq_top_iff.mpr fun z _ => ?_
  change z ∈ closure (S : Set (StinespringSpace Φ))
  exact (FormDomain.denseRange_quantize (stinespringCore Φ)).mono hrange z

/-- The underlying linear map `a ↦ V.adjoint ∘ π(a) ∘ V` of a Stinespring dilation. -/
def dilationLinearMap {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : A →ₗ[ℂ] (H →L[ℂ] H) where
  toFun a := V.adjoint.comp ((π a).comp V)
  map_add' a b := by
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, map_add, add_apply]
  map_smul' c a := by
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, map_smul, smul_apply, RingHom.id_apply]

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem dilationLinearMap_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) (a : A) :
    dilationLinearMap π V a = V.adjoint.comp ((π a).comp V) := rfl

theorem cpMapOfDilation_cp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) :
    IsCompletelyPositive (dilationLinearMap π V) := by
  refine (isCompletelyPositive_iff_sum_inner_nonneg (dilationLinearMap π V)).mpr ?_
  intro k a v
  have hsum : ∑ i : Fin k, ∑ j : Fin k, ⟪v i, dilationLinearMap π V (star (a i) * a j) (v j)⟫_ℂ =
      ⟪∑ i : Fin k, π (a i) (V (v i)), ∑ j : Fin k, π (a j) (V (v j))⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dilationLinearMap_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, map_mul, map_star,
      ContinuousLinearMap.star_eq_adjoint,
      show ((π (a i)).adjoint * π (a j)) (V (v j)) = (π (a i)).adjoint (π (a j) (V (v j))) from rfl,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hsum, inner_self_eq_norm_sq_to_K]
  rw [show ((RCLike.ofReal ‖∑ i : Fin k, π (a i) (V (v i))‖ : ℂ) ^ 2) =
    ((‖∑ i : Fin k, π (a i) (V (v i))‖ ^ 2 : ℝ) : ℂ) by
      rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- **Converse of Stinespring**: any map of the form `a ↦ V.adjoint ∘ π(a) ∘ V` is completely
positive. -/
def cpMapOfDilation {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : A →CP (H →L[ℂ] H) where
  toLinearMap := dilationLinearMap π V
  map_cstarMatrix_nonneg' := cpMapOfDilation_cp π V

/-- **Stinespring Dilation Theorem**: every completely positive map `Φ : A →CP (H →L[ℂ] H)`
admits a minimal Stinespring dilation `(StinespringSpace Φ, π, V)` with `‖V‖ ^ 2 = ‖Φ 1‖`,
`‖π a‖ ≤ ‖a‖`, and `V.adjoint ∘ π(a) ∘ V = Φ(a)` (with `V` an isometry when `Φ 1 = 1`). -/
theorem exists_stinespring_dilation (Φ : A →CP (H →L[ℂ] H)) :
    ∃ (π : A →⋆ₐ[ℂ] (StinespringSpace Φ →L[ℂ] StinespringSpace Φ))
      (V : H →L[ℂ] StinespringSpace Φ),
      IsMinimalDilation π V ∧
      (∀ a : A, V.adjoint.comp ((π a).comp V) = Φ a) ∧
      (∀ a : A, ‖π a‖ ≤ ‖a‖) ∧
      ‖V‖ ^ 2 = ‖Φ 1‖ :=
  ⟨stinespringRep Φ, stinespringMap Φ, stinespring_minimal Φ,
    stinespring_eq Φ, norm_stinespringRep_le Φ, norm_stinespringMap_sq Φ⟩

/-! ### Uniqueness of minimal Stinespring dilations -/

/-- **Uniqueness of minimal Stinespring dilations**: any two minimal Stinespring dilations
`(K₁, π₁, V₁)` and `(K₂, π₂, V₂)` of the same completely positive map `Φ : A →CP (H →L[ℂ] H)`
are uniquely unitarily equivalent via an intertwiner taking `V₁ h` to `V₂ h`. Proved directly from
`OsterwalderSchrader.EuclideanDilation.Total.unitary` and `Total.ext`. -/
theorem stinespring_unitary_equiv_of_minimal (Φ : A →CP (H →L[ℂ] H))
    {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (π₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (V₁ : H →L[ℂ] K₁)
    (hdil₁ : ∀ a : A, V₁.adjoint.comp ((π₁ a).comp V₁) = Φ a)
    (hmin₁ : IsMinimalDilation π₁ V₁)
    (π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) (V₂ : H →L[ℂ] K₂)
    (hdil₂ : ∀ a : A, V₂.adjoint.comp ((π₂ a).comp V₂) = Φ a)
    (hmin₂ : IsMinimalDilation π₂ V₂) :
    ∃! U : K₁ ≃ₗᵢ[ℂ] K₂,
      (∀ h : H, U (V₁ h) = V₂ h) ∧ ∀ (a : A) (x : K₁), U (π₁ a x) = π₂ a (U x) := by
  have hv : EuclideanDilation.Total (fun p : A × H => π₁ p.1 (V₁ p.2)) := by
    have hset : Set.range (fun p : A × H => π₁ p.1 (V₁ p.2)) =
        {x : K₁ | ∃ (a : A) (h : H), x = π₁ a (V₁ h)} := by
      ext x
      exact ⟨fun ⟨⟨a, h⟩, hx⟩ => ⟨a, h, hx.symm⟩, fun ⟨a, h, hx⟩ => ⟨(a, h), hx.symm⟩⟩
    unfold EuclideanDilation.Total
    rw [hset]
    exact hmin₁
  have hw : EuclideanDilation.Total (fun p : A × H => π₂ p.1 (V₂ p.2)) := by
    have hset : Set.range (fun p : A × H => π₂ p.1 (V₂ p.2)) =
        {x : K₂ | ∃ (a : A) (h : H), x = π₂ a (V₂ h)} := by
      ext x
      exact ⟨fun ⟨⟨a, h⟩, hx⟩ => ⟨a, h, hx.symm⟩, fun ⟨a, h, hx⟩ => ⟨(a, h), hx.symm⟩⟩
    unfold EuclideanDilation.Total
    rw [hset]
    exact hmin₂
  have hgram : ∀ p q : A × H, ⟪π₂ p.1 (V₂ p.2), π₂ q.1 (V₂ q.2)⟫_ℂ =
      ⟪π₁ p.1 (V₁ p.2), π₁ q.1 (V₁ q.2)⟫_ℂ := by
    intro p q
    have h2 : ⟪π₂ p.1 (V₂ p.2), π₂ q.1 (V₂ q.2)⟫_ℂ = ⟪p.2, Φ (star p.1 * q.1) q.2⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, show (π₂ (star p.1)) (π₂ q.1 (V₂ q.2)) =
          (π₂ (star p.1) * π₂ q.1) (V₂ q.2) from rfl,
        ← map_mul, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_assoc, hdil₂]
    have h1 : ⟪π₁ p.1 (V₁ p.2), π₁ q.1 (V₁ q.2)⟫_ℂ = ⟪p.2, Φ (star p.1 * q.1) q.2⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, show (π₁ (star p.1)) (π₁ q.1 (V₁ q.2)) =
          (π₁ (star p.1) * π₁ q.1) (V₁ q.2) from rfl,
        ← map_mul, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_assoc, hdil₁]
    rw [h2, h1]
  obtain ⟨U, hU⟩ := hv.unitary hw hgram
  have hUV : ∀ h : H, U (V₁ h) = V₂ h := fun h => by
    simpa [map_one] using hU (1, h)
  have hUint : ∀ (a : A) (x : K₁), U (π₁ a x) = π₂ a (U x) := by
    intro a x
    have he := hv.dense.equalizer (U.continuous.comp (π₁ a).continuous)
      ((π₂ a).continuous.comp U.continuous) (by
        funext p
        simp only [Function.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum,
          map_sum, map_smul]
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        have hm₁ : π₁ a (π₁ q.1 (V₁ q.2)) = π₁ (a * q.1) (V₁ q.2) := by rw [map_mul]; rfl
        have hm₂ : π₂ a (π₂ q.1 (V₂ q.2)) = π₂ (a * q.1) (V₂ q.2) := by rw [map_mul]; rfl
        rw [hm₁, hU (a * q.1, q.2), hU q, hm₂])
    exact congrFun he x
  refine ⟨U, ⟨hUV, hUint⟩, ?_⟩
  rintro W ⟨hWV, hWint⟩
  exact hv.ext W U fun p => by rw [hWint, hUint, hWV, hUV]

/-! ### Kadison–Schwarz inequality -/

/-- **General Kadison–Schwarz inequality** (vector norm form):
`‖Φ a x‖ ^ 2 ≤ ‖Φ 1‖ * (⟪x, Φ (star a * a) x⟫_ℂ).re`. -/
theorem kadison_schwarz_norm_sq_general (Φ : A →CP (H →L[ℂ] H)) (a : A) (x : H) :
    ‖Φ a x‖ ^ 2 ≤ ‖Φ 1‖ * (⟪x, Φ (star a * a) x⟫_ℂ).re := by
  let V := stinespringMap Φ
  let π := stinespringRep Φ
  have happly : Φ a x = V.adjoint (π a (V x)) := by
    have := congr_arg (fun T : H →L[ℂ] H => T x) (stinespring_eq Φ a)
    exact this.symm
  have hnorm_v : ‖V.adjoint‖ ^ 2 = ‖Φ 1‖ := by
    rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint, norm_stinespringMap_sq]
  have hpi_sq : ‖π a (V x)‖ ^ 2 = (⟪x, Φ (star a * a) x⟫_ℂ).re := by
    have hsq : ((‖π a (V x)‖ ^ 2 : ℝ) : ℂ) = ⟪x, Φ (star a * a) x⟫_ℂ := by
      rw [show ((‖π a (V x)‖ ^ 2 : ℝ) : ℂ) = ⟪π a (V x), π a (V x)⟫_ℂ by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast]
      rw [← stinespring_eq Φ (star a * a), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
        show ((π a).adjoint * π a) (V x) = (π a).adjoint (π a (V x)) from rfl,
        ContinuousLinearMap.adjoint_inner_right]
    have h := congr_arg Complex.re hsq
    rw [Complex.ofReal_re] at h
    exact h
  calc ‖Φ a x‖ ^ 2 = ‖V.adjoint (π a (V x))‖ ^ 2 := by rw [happly]
    _ ≤ (‖V.adjoint‖ * ‖π a (V x)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (V.adjoint.le_opNorm _) 2
    _ = ‖V.adjoint‖ ^ 2 * ‖π a (V x)‖ ^ 2 := mul_pow _ _ 2
    _ = ‖Φ 1‖ * (⟪x, Φ (star a * a) x⟫_ℂ).re := by rw [hnorm_v, hpi_sq]

/-- **General Kadison–Schwarz inequality** (Loewner operator order form):
`(Φ a).adjoint * Φ a ≤ ‖Φ 1‖ • Φ (star a * a)`. -/
theorem kadison_schwarz_general (Φ : A →CP (H →L[ℂ] H)) (a : A) :
    (Φ a).adjoint * Φ a ≤ ((‖Φ 1‖ : ℝ) : ℂ) • Φ (star a * a) := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hdiff : ⟪((((‖Φ 1‖ : ℝ) : ℂ) • Φ (star a * a) - (Φ a).adjoint * Φ a) x), x⟫_ℂ =
      ((‖Φ 1‖ * (⟪x, Φ (star a * a) x⟫_ℂ).re - ‖Φ a x‖ ^ 2 : ℝ) : ℂ) := by
    have hpos : 0 ≤ Φ (star a * a) := map_nonneg Φ (star_mul_self_nonneg a)
    have hval := (ContinuousLinearMap.isPositive_iff_complex (Φ (star a * a))).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos) x
    have hval' : ((⟪Φ (star a * a) x, x⟫_ℂ).re : ℂ) = ⟪Φ (star a * a) x, x⟫_ℂ := hval.1
    have h1 : ⟪Φ (star a * a) x, x⟫_ℂ = ((⟪x, Φ (star a * a) x⟫_ℂ).re : ℂ) := by
      have hc : ⟪x, Φ (star a * a) x⟫_ℂ = ⟪Φ (star a * a) x, x⟫_ℂ := by
        rw [← inner_conj_symm, ← hval', Complex.conj_ofReal]
      rw [hc, ← hval', Complex.ofReal_re]
    have h2 : ⟪((Φ a).adjoint * Φ a) x, x⟫_ℂ = ((‖Φ a x‖ ^ 2 : ℝ) : ℂ) := by
      rw [show ((Φ a).adjoint * Φ a) x = (Φ a).adjoint (Φ a x) from rfl,
        ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, h1, h2]
    simp [Complex.conj_ofReal]
  rw [hdiff]
  refine ⟨?_, ?_⟩
  · change (((‖Φ 1‖ * (⟪x, Φ (star a * a) x⟫_ℂ).re - ‖Φ a x‖ ^ 2 : ℝ) : ℂ).re : ℂ) = _
    rw [Complex.ofReal_re]
  · change 0 ≤ ((‖Φ 1‖ * (⟪x, Φ (star a * a) x⟫_ℂ).re - ‖Φ a x‖ ^ 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    linarith [kadison_schwarz_norm_sq_general Φ a x]

/-- **Kadison–Schwarz inequality** (vector norm form) for unital completely positive maps:
`‖Φ a x‖ ^ 2 ≤ (⟪x, Φ (star a * a) x⟫_ℂ).re`. -/
theorem kadison_schwarz_norm_sq {Φ : A →CP (H →L[ℂ] H)} (h1 : Φ 1 = 1) (a : A) (x : H) :
    ‖Φ a x‖ ^ 2 ≤ (⟪x, Φ (star a * a) x⟫_ℂ).re := by
  have h := kadison_schwarz_norm_sq_general Φ a x
  have hn : ‖Φ 1‖ ≤ 1 := norm_map_one_le_one h1
  have hnn : 0 ≤ (⟪x, Φ (star a * a) x⟫_ℂ).re := by
    have hpos : 0 ≤ Φ (star a * a) := map_nonneg Φ (star_mul_self_nonneg a)
    have hval := (ContinuousLinearMap.isPositive_iff_complex (Φ (star a * a))).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos) x
    have hval' : ((⟪Φ (star a * a) x, x⟫_ℂ).re : ℂ) = ⟪Φ (star a * a) x, x⟫_ℂ := hval.1
    have hc : ⟪x, Φ (star a * a) x⟫_ℂ = ⟪Φ (star a * a) x, x⟫_ℂ := by
      rw [← inner_conj_symm, ← hval', Complex.conj_ofReal]
    rw [hc]
    exact hval.2
  calc ‖Φ a x‖ ^ 2 ≤ ‖Φ 1‖ * (⟪x, Φ (star a * a) x⟫_ℂ).re := h
    _ ≤ 1 * (⟪x, Φ (star a * a) x⟫_ℂ).re := mul_le_mul_of_nonneg_right hn hnn
    _ = (⟪x, Φ (star a * a) x⟫_ℂ).re := one_mul _

/-- **Kadison–Schwarz inequality** (Loewner operator order form) for unital completely positive
maps: `(Φ a).adjoint * Φ a ≤ Φ (star a * a)`. -/
theorem kadison_schwarz {Φ : A →CP (H →L[ℂ] H)} (h1 : Φ 1 = 1) (a : A) :
    (Φ a).adjoint * Φ a ≤ Φ (star a * a) := by
  have hgen := kadison_schwarz_general Φ a
  have hpos : 0 ≤ Φ (star a * a) := map_nonneg Φ (star_mul_self_nonneg a)
  have hn : ‖Φ 1‖ ≤ 1 := norm_map_one_le_one h1
  have hle : ((‖Φ 1‖ : ℝ) : ℂ) • Φ (star a * a) ≤ Φ (star a * a) := by
    have hdiff : Φ (star a * a) - ((‖Φ 1‖ : ℝ) : ℂ) • Φ (star a * a) =
        ((1 - ‖Φ 1‖ : ℝ) : ℂ) • Φ (star a * a) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [ContinuousLinearMap.le_def, hdiff]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).smul_of_nonneg
      (Complex.zero_le_real.mpr (sub_nonneg.mpr hn))
  exact hgen.trans hle

/-! ### Recovering GNS as a special case of Stinespring -/

/-- Applying Stinespring dilation to `cpOfPositiveLinearMap f : A →CP (ℂ →L[ℂ] ℂ)` yields a
minimal dilation uniquely unitarily equivalent to `(f.GNS, f.gnsStarAlgHom, gnsCyclicVector f)`. -/
theorem stinespring_of_positiveLinearMap_equiv_gns (f : A →ₚ[ℂ] ℂ) :
    ∃! U : StinespringSpace (cpOfPositiveLinearMap f) ≃ₗᵢ[ℂ] f.GNS,
      U (stinespringMap (cpOfPositiveLinearMap f) 1) = gnsCyclicVector f ∧
      ∀ (a : A) (x : StinespringSpace (cpOfPositiveLinearMap f)),
        U (stinespringRep (cpOfPositiveLinearMap f) a x) = f.gnsStarAlgHom a (U x) := by
  let V_gns : ℂ →L[ℂ] f.GNS :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (gnsCyclicVector f)
  have hdil : ∀ a : A,
      V_gns.adjoint.comp ((f.gnsStarAlgHom a).comp V_gns) = cpOfPositiveLinearMap f a := by
    intro a
    apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, cpOfPositiveLinearMap_apply]
    simp only [V_gns, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [map_smul, inner_smul_left, inner_smul_right, inner_gnsStarAlgHom_cyclicVector]
    simp [RCLike.inner_apply, mul_comm]
  have hmin : IsMinimalDilation f.gnsStarAlgHom V_gns := by
    rw [IsMinimalDilation]
    have hsub : Set.range (fun a : A => f.gnsStarAlgHom a (gnsCyclicVector f)) ⊆
        (Submodule.span ℂ {x : f.GNS | ∃ (a : A) (h : ℂ), x = f.gnsStarAlgHom a (V_gns h)} :
          Set f.GNS) := by
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨a, 1, by simp [V_gns]⟩
    refine eq_top_iff.mpr fun x _ => ?_
    change x ∈ closure _
    exact (isCyclicRep_gns f).mono hsub x
  obtain ⟨U, ⟨hUV, hUint⟩, huniq⟩ := stinespring_unitary_equiv_of_minimal (cpOfPositiveLinearMap f)
    (stinespringRep (cpOfPositiveLinearMap f)) (stinespringMap (cpOfPositiveLinearMap f))
    (stinespring_eq (cpOfPositiveLinearMap f)) (stinespring_minimal (cpOfPositiveLinearMap f))
    f.gnsStarAlgHom V_gns hdil hmin
  refine ⟨U, ⟨by simpa [V_gns] using hUV 1, hUint⟩, ?_⟩
  rintro W ⟨hW1, hWint⟩
  refine huniq W ⟨fun z => ?_, hWint⟩
  have hz : stinespringMap (cpOfPositiveLinearMap f) z =
      z • stinespringMap (cpOfPositiveLinearMap f) 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hz, map_smul, hW1]
  simp [V_gns]

end StinespringConstruction

section Characterization

universe u v

/-- Exact characterization: a `ℂ`-linear map `Φ : A →ₗ[ℂ] (H →L[ℂ] H)` is completely positive if
and only if it admits a Stinespring dilation. -/
theorem isCompletelyPositive_iff_exists_stinespring_dilation
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : A →ₗ[ℂ] (H →L[ℂ] H)) :
    IsCompletelyPositive Φ ↔
      ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
        ∀ a : A, V.adjoint.comp ((π a).comp V) = Φ a := by
  constructor
  · intro hΦ
    let Ψ : A →CP (H →L[ℂ] H) := { toLinearMap := Φ, map_cstarMatrix_nonneg' := hΦ }
    exact ⟨StinespringSpace Ψ, inferInstance, inferInstance, inferInstance,
      stinespringRep Ψ, stinespringMap Ψ, stinespring_eq Ψ⟩
  · rintro ⟨K, _, _, _, π, V, hdil⟩
    refine (isCompletelyPositive_iff_exists_cpMap Φ).mpr ⟨cpMapOfDilation π V, ?_⟩
    apply LinearMap.ext; intro a
    exact hdil a

end Characterization

end TruthMines.Core.OperatorTheory.OperatorAlgebras
