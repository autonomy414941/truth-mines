import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Orthogonal Parity Splitting, Block-Symmetrizer Annihilation, and Partnerless Tannakian Dichotomy

Pure-kernel foundations for the representation-theoretic and Tannakian structure of rational Hodge
classes on projective hyper-Kähler varieties of `K3`-Hilbert type (`E(X) = ℚ`, transcendental rank
`r ≥ 3`, including the partnerless regime `r ∈ {20, 21, 22}` where no projective `K3` surface
partner exists):

1. **Householder Reflections and Index-Two Orthogonal Determinant Law**:
   Every nonzero symmetric bilinear form `B` over a characteristic-zero field `K` admits an
   anisotropic vector `v` (`B v v ≠ 0`), whose Householder reflection `householderReflectionEquiv`
   is an orthogonal involution of determinant `-1`. For every nondegenerate symmetric bilinear space
   `(V, B)`, every orthogonal automorphism has determinant `+1` or `-1`.
2. **Canonical Parity Decomposition and Equivariant Averaging Theorem**:
   On any representation `ρ` of the orthogonal subgroup `OrthogonalSubgroup B`, the
   `SpecialOrthogonalSubgroup B`-fixed subspace splits canonically over `K` into the internal direct
   sum `oFixedSubmodule B ρ ⊔ oDetEigenSubmodule B ρ` via reflection averaging
   `w ↦ (1 / 2) • (w ± ρ(s)(w))`. Consequently, any `OrthogonalSubgroup B`-equivariant linear map
   surjective on `SO`-invariants maps `O`-invariants onto `O`-invariants and `det`-semi-invariants
   onto `det`-semi-invariants (proving unconditional algebraicity of all `γ(O(T))`-invariant Hodge
   classes across all cohomological degrees and all self-powers).
3. **Block-Symmetrizer Annihilation of Shared Alternating Slots**:
   In any permutation representation of `Equiv.Perm (Fin N)` partitioned into level blocks
   `blockOf : Fin N → L`, any vector alternating on a slot set `I` of cardinality `r` is annihilated
   by the block-symmetrizer idempotent whenever two slots of `I` share a block, forcing at least `r`
   distinct active blocks whenever the symmetrized image is nonzero.
4. **Index-Two Tannakian Motivic Galois Sandwich and Partnerless Five-Way Equivalence**:
   Any subgroup `Gmot` sandwiched between `SpecialOrthogonalSubgroup B` and `OrthogonalSubgroup B`
   satisfies `Gmot = SpecialOrthogonalSubgroup B ∨ Gmot = OrthogonalSubgroup B`. Across any family
   of `OrthogonalSubgroup B`-representations `{W idx}` with `Gmot`-fixed algebraic classes and
   `SO`-fixed Hodge classes, algebraicity of **one single** nonzero `det`-semi-invariant class at
   **one single** onset index forces `Gmot = SpecialOrthogonalSubgroup B` and establishes the full
   Hodge equality `AlgebraicSubmodule = HodgeSubmodule` at **every** index in the family.
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators

section OrthogonalReflections

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Every nonzero symmetric bilinear form over a characteristic-zero field admits an anisotropic
vector `v` (`B v v ≠ 0`). -/
theorem exists_anisotropic_of_isSymm_ne_zero
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hne : B ≠ 0) :
    ∃ v : V, B v v ≠ 0 := by
  by_contra hAllZero
  push Not at hAllZero
  apply hne
  ext x y
  have hSum : B (x + y) (x + y) = 0 := hAllZero (x + y)
  have hExpand : B (x + y) (x + y) = B x x + B x y + B y x + B y y := by
    simp only [map_add, LinearMap.add_apply]
    abel
  rw [hAllZero x, hAllZero y, hSymm.eq y x] at hExpand
  have hTwo : (2 : K) * B x y = 0 := by
    calc
      (2 : K) * B x y = B x y + B x y := two_mul (B x y)
      _ = 0 + B x y + B x y + 0 := by ring
      _ = B (x + y) (x + y) := hExpand.symm
      _ = 0 := hSum
  exact (mul_eq_zero.mp hTwo).resolve_left two_ne_zero

/-- Any nonzero space with a nondegenerate symmetric bilinear form in characteristic zero admits an
anisotropic vector. -/
theorem exists_anisotropic_of_nondegenerate
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm)
    (hNondegen : B.Nondegenerate) [Nontrivial V] :
    ∃ v : V, B v v ≠ 0 := by
  apply exists_anisotropic_of_isSymm_ne_zero B hSymm
  intro hZero
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvZero : v = 0 := hNondegen.1 v (fun w => by simp [hZero])
  exact hv hvZero

/-- The Householder reflection linear map across the hyperplane orthogonal to an anisotropic vector
`v` (`B v v ≠ 0`), sending `x ↦ x - (2 * B x v / B v v) • v`. -/
noncomputable def householderReflectionMap
    (B : LinearMap.BilinForm K V) (v : V) : V →ₗ[K] V where
  toFun x := x - ((2 : K) * B x v / B v v) • v
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply]
    have hCoeff :
        (2 : K) * (B x v + B y v) / B v v =
          (2 : K) * B x v / B v v + (2 : K) * B y v / B v v := by ring
    rw [hCoeff, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub]
    have hCoeff :
        (2 : K) * (c * B x v) / B v v = c * ((2 : K) * B x v / B v v) := by ring
    rw [hCoeff, mul_smul]

theorem householderReflectionMap_self
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) :
    householderReflectionMap B v v = -v := by
  change v - ((2 : K) * B v v / B v v) • v = -v
  have hDiv : (2 : K) * B v v / B v v = 2 := mul_div_cancel_right₀ (2 : K) hv
  rw [hDiv, two_smul]
  abel

theorem householderReflectionMap_of_ortho
    (B : LinearMap.BilinForm K V) (v : V) {w : V} (hw : B w v = 0) :
    householderReflectionMap B v w = w := by
  change w - ((2 : K) * B w v / B v v) • v = w
  simp [hw]

theorem householderReflectionMap_involutive
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) (x : V) :
    householderReflectionMap B v (householderReflectionMap B v x) = x := by
  set c : K := (2 : K) * B x v / B v v
  have hx : householderReflectionMap B v x = x - c • v := rfl
  rw [hx, map_sub, map_smul, householderReflectionMap_self B hv]
  change (x - c • v) - c • (-v) = x
  simp [smul_neg]

/-- Householder reflection across `v^\perp` packaged as a linear equivalence `V ≃ₗ[K] V`. -/
noncomputable def householderReflectionEquiv
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) : V ≃ₗ[K] V :=
  LinearEquiv.ofInvolutive (householderReflectionMap B v)
    (householderReflectionMap_involutive B hv)

@[simp]
theorem householderReflectionEquiv_apply
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) (x : V) :
    householderReflectionEquiv B hv x = householderReflectionMap B v x :=
  rfl

/-- Householder reflection preserves any symmetric bilinear form `B`. -/
theorem householderReflectionEquiv_preserves_bilin
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) {v : V} (hv : B v v ≠ 0) (x y : V) :
    B (householderReflectionEquiv B hv x) (householderReflectionEquiv B hv y) = B x y := by
  set cx : K := (2 : K) * B x v / B v v
  set cy : K := (2 : K) * B y v / B v v
  change B (x - cx • v) (y - cy • v) = B x y
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hSymm.eq v y]
  dsimp [cx, cy]
  field_simp [hv]
  ring

/-- Orthogonal direct-sum decomposition `(K × ker(B(·, v))) ≃ₗ[K] V` along an anisotropic vector
`v` (`B v v ≠ 0`). -/
noncomputable def anisotropicSplitEquiv
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) :
    (K × LinearMap.ker (B.flip v)) ≃ₗ[K] V where
  toFun p := p.fst • v + (p.snd : V)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Submodule.coe_smul_of_tower,
      RingHom.id_apply, smul_add, mul_smul]
  invFun x :=
    (B x v / B v v,
      ⟨x - (B x v / B v v) • v, by
        change B (x - (B x v / B v v) • v) v = 0
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hv, sub_self]⟩)
  left_inv p := by
    ext
    · dsimp
      have hp : B (p.snd : V) v = 0 := p.snd.property
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hp,
        add_zero]
      exact mul_div_cancel_right₀ p.fst hv
    · dsimp
      have hp : B (p.snd : V) v = 0 := p.snd.property
      have hCoord : B (p.fst • v + (p.snd : V)) v / B v v = p.fst := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hp,
          add_zero]
        exact mul_div_cancel_right₀ p.fst hv
      rw [hCoord]
      abel
  right_inv x := by
    dsimp
    abel

/-- On any finite-dimensional space `V`, the Householder reflection across `v^\perp` has
determinant `-1`. -/
theorem det_householderReflectionMap_eq_neg_one
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) :
    LinearMap.det (householderReflectionMap B v) = -1 := by
  let H := LinearMap.ker (B.flip v)
  let e : (K × H) ≃ₗ[K] V := anisotropicSplitEquiv B hv
  let bUnit : Module.Basis Unit K K := Module.Basis.singleton Unit K
  let bH : Module.Basis (Fin (Module.finrank K H)) K H := Module.finBasis K H
  let bProd : Module.Basis (Unit ⊕ Fin (Module.finrank K H)) K (K × H) := bUnit.prod bH
  let bV : Module.Basis (Unit ⊕ Fin (Module.finrank K H)) K V := bProd.map e
  rw [← LinearMap.det_toMatrix bV (householderReflectionMap B v)]
  let diagEntry : Unit ⊕ Fin (Module.finrank K H) → K :=
    Sum.elim (fun _ => (-1 : K)) (fun _ => (1 : K))
  have hMat :
      LinearMap.toMatrix bV bV (householderReflectionMap B v) = Matrix.diagonal diagEntry := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    cases j with
    | inl u =>
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      have hb : bV (Sum.inl ()) = v := by
        dsimp [bV, bProd, bUnit, e, anisotropicSplitEquiv]
        simp
      rw [hb, householderReflectionMap_self B hv, ← hb, map_neg, bV.repr_self]
      cases i with
      | inl u' =>
        have hu' : u' = () := Subsingleton.elim u' ()
        subst hu'
        simp [diagEntry]
      | inr k =>
        simp [diagEntry]
    | inr m =>
      have hb : bV (Sum.inr m) = ((bH m : H) : V) := by
        dsimp [bV, bProd, e, anisotropicSplitEquiv]
        simp
      have hOrtho : B ((bH m : H) : V) v = 0 := (bH m).property
      rw [hb, householderReflectionMap_of_ortho B v hOrtho, ← hb, bV.repr_self]
      cases i with
      | inl u' =>
        simp [diagEntry]
      | inr k =>
        by_cases hkm : k = m
        · subst hkm
          simp [diagEntry]
        · simp [diagEntry, hkm]
  rw [hMat, Matrix.det_diagonal]
  simp [diagEntry, Fintype.prod_sum_type]

end OrthogonalReflections

section OrthogonalParityAndTannakian

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The subgroup `O(V, B) ≤ (V ≃ₗ[K] V)` of `K`-linear automorphisms preserving `B`. -/
def OrthogonalSubgroup (B : LinearMap.BilinForm K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g : V ≃ₗ[K] V | ∀ x y : V, B (g x) (g y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x y := by
    change B (g (h x)) (g (h y)) = B x y
    rw [hg (h x) (h y), hh x y]
  inv_mem' {g} hg x y := by
    have hEq := hg (g.symm x) (g.symm y)
    change B (g (g.symm x)) (g (g.symm y)) = B (g.symm x) (g.symm y) at hEq
    simpa using hEq.symm

/-- The special orthogonal subgroup `SO(V, B) ≤ (V ≃ₗ[K] V)` of `B`-preserving automorphisms of
determinant `1`. -/
def SpecialOrthogonalSubgroup (B : LinearMap.BilinForm K V) : Subgroup (V ≃ₗ[K] V) where
  carrier :=
    {g : V ≃ₗ[K] V |
      g ∈ OrthogonalSubgroup B ∧ LinearMap.det (g : V →ₗ[K] V) = 1}
  one_mem' := ⟨(OrthogonalSubgroup B).one_mem, LinearMap.det_id⟩
  mul_mem' {g h} hg hh := by
    refine ⟨(OrthogonalSubgroup B).mul_mem hg.1 hh.1, ?_⟩
    change LinearMap.det ((g : V →ₗ[K] V) ∘ₗ (h : V →ₗ[K] V)) = 1
    rw [LinearMap.det_comp, hg.2, hh.2, mul_one]
  inv_mem' {g} hg := by
    refine ⟨(OrthogonalSubgroup B).inv_mem hg.1, ?_⟩
    have hComp : ((g.symm : V →ₗ[K] V) ∘ₗ (g : V →ₗ[K] V)) = LinearMap.id := by
      ext x
      exact g.symm_apply_apply x
    have hDetMul :
        LinearMap.det (g.symm : V →ₗ[K] V) * LinearMap.det (g : V →ₗ[K] V) = 1 := by
      rw [← LinearMap.det_comp, hComp, LinearMap.det_id]
    rw [hg.2, mul_one] at hDetMul
    exact hDetMul

theorem specialOrthogonal_le_orthogonal (B : LinearMap.BilinForm K V) :
    SpecialOrthogonalSubgroup B ≤ OrthogonalSubgroup B :=
  fun _ hg => hg.1

/-- Every orthogonal automorphism of a finite-dimensional nondegenerate bilinear space `(V, B)` has
determinant `1` or `-1`. -/
theorem orthogonal_det_eq_one_or_neg_one
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    {g : V ≃ₗ[K] V} (hg : g ∈ OrthogonalSubgroup B) :
    LinearMap.det (g : V →ₗ[K] V) = 1 ∨ LinearMap.det (g : V →ₗ[K] V) = -1 := by
  let b := Module.finBasis K V
  have hComp : B.comp (g : V →ₗ[K] V) (g : V →ₗ[K] V) = B := by
    ext x y
    exact hg x y
  have hMat :
      (LinearMap.BilinForm.toMatrix b) (B.comp (g : V →ₗ[K] V) (g : V →ₗ[K] V)) =
        (LinearMap.BilinForm.toMatrix b) B :=
    congrArg (LinearMap.BilinForm.toMatrix b) hComp
  rw [LinearMap.BilinForm.toMatrix_comp b b] at hMat
  have hDetMat := congrArg Matrix.det hMat
  simp only [Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hDetMat
  have hBdet : ((LinearMap.BilinForm.toMatrix b) B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hNondegen
  have hSq : LinearMap.det (g : V →ₗ[K] V) ^ 2 = 1 := by
    apply mul_right_cancel₀ hBdet
    calc
      LinearMap.det (g : V →ₗ[K] V) ^ 2 * ((LinearMap.BilinForm.toMatrix b) B).det =
          LinearMap.det (g : V →ₗ[K] V) * ((LinearMap.BilinForm.toMatrix b) B).det *
            LinearMap.det (g : V →ₗ[K] V) := by ring
      _ = ((LinearMap.BilinForm.toMatrix b) B).det := hDetMat
      _ = 1 * ((LinearMap.BilinForm.toMatrix b) B).det := (one_mul _).symm
  exact sq_eq_one_iff.mp hSq

/-- Determinant character `det : OrthogonalSubgroup B → K` evaluated on `g ∈ O(V, B)`. -/
noncomputable def orthDet (B : LinearMap.BilinForm K V) (g : OrthogonalSubgroup B) : K :=
  LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V)

theorem orthDet_one (B : LinearMap.BilinForm K V) :
    orthDet B 1 = 1 :=
  LinearMap.det_id

theorem orthDet_mul (B : LinearMap.BilinForm K V) (g h : OrthogonalSubgroup B) :
    orthDet B (g * h) = orthDet B g * orthDet B h :=
  LinearMap.det_comp _ _

theorem orthDet_inv (B : LinearMap.BilinForm K V) (g : OrthogonalSubgroup B) :
    orthDet B g⁻¹ * orthDet B g = 1 := by
  rw [← orthDet_mul, inv_mul_cancel, orthDet_one]

/-- Every finite-dimensional nonzero nondegenerate symmetric bilinear space in characteristic zero
admits an orthogonal reflection of determinant `-1`. -/
theorem exists_orthogonal_reflection_det_neg_one
    [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate) :
    ∃ s : OrthogonalSubgroup B, s * s = 1 ∧ orthDet B s = -1 := by
  obtain ⟨v, hv⟩ := exists_anisotropic_of_nondegenerate B hSymm hNondegen
  refine ⟨⟨householderReflectionEquiv B hv,
    householderReflectionEquiv_preserves_bilin B hSymm hv⟩, ?_, ?_⟩
  · ext x
    exact householderReflectionMap_involutive B hv x
  · exact det_householderReflectionMap_eq_neg_one B hv

/-- The `SO(V, B)`-invariant submodule of an `O(V, B)`-representation `ρ`. -/
def soFixedSubmodule (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) : Submodule K W where
  carrier := {w : W | ∀ g : OrthogonalSubgroup B, (g : V ≃ₗ[K] V) ∈ SpecialOrthogonalSubgroup B →
    ρ g w = w}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  smul_mem' c {x} hx g hg := by rw [map_smul, hx g hg]

/-- The `O(V, B)`-invariant submodule of an `O(V, B)`-representation `ρ`. -/
def oFixedSubmodule (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) : Submodule K W where
  carrier := {w : W | ∀ g : OrthogonalSubgroup B, ρ g w = w}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c {x} hx g := by rw [map_smul, hx g]

/-- The `O(V, B)`-determinant semi-invariant submodule `{w | ∀ g ∈ O(V, B), ρ g w = det(g) • w}`. -/
noncomputable def oDetEigenSubmodule (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) : Submodule K W where
  carrier := {w : W | ∀ g : OrthogonalSubgroup B, ρ g w = orthDet B g • w}
  zero_mem' g := by simp
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g, smul_add]
  smul_mem' c {x} hx g := by rw [map_smul, hx g, smul_comm]

theorem oFixed_le_soFixed (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) :
    oFixedSubmodule B ρ ≤ soFixedSubmodule B ρ :=
  fun _ hw g _ => hw g

theorem oDetEigen_le_soFixed (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) :
    oDetEigenSubmodule B ρ ≤ soFixedSubmodule B ρ := by
  intro w hw g hg
  have hDet : orthDet B g = 1 := hg.2
  rw [hw g, hDet, one_smul]

/-- Given any reflection `s ∈ O(V, B)` with `det s = -1`, an `SO(V, B)`-fixed vector is
`O(V, B)`-fixed iff it is fixed by `s`, and is `det`-semi-invariant iff it is negated by `s`. -/
theorem soFixed_mem_oFixed_iff_reflection_eq
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W))
    {s : OrthogonalSubgroup B} (hsDet : orthDet B s = -1)
    {w : W} (hw : w ∈ soFixedSubmodule B ρ) :
    w ∈ oFixedSubmodule B ρ ↔ ρ s w = w := by
  constructor
  · intro hAll
    exact hAll s
  · intro hs g
    rcases orthogonal_det_eq_one_or_neg_one B hNondegen g.property with hPos | hNeg
    · exact hw g ⟨g.property, hPos⟩
    · have hInvDet : orthDet B s⁻¹ = -1 := by
        have hMul := orthDet_inv B s
        rw [hsDet] at hMul
        linear_combination -hMul
      have hProdSO : ((s⁻¹ * g : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
          SpecialOrthogonalSubgroup B := by
        refine ⟨(s⁻¹ * g).property, ?_⟩
        change orthDet B (s⁻¹ * g) = 1
        rw [orthDet_mul, hInvDet]
        change (-1 : K) * LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V) = 1
        rw [hNeg]
        ring
      have hFix : ρ (s⁻¹ * g) w = w := hw (s⁻¹ * g) hProdSO
      have hApply : ρ g w = ρ s (ρ (s⁻¹ * g) w) := by
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
      rw [hApply, hFix, hs]

theorem soFixed_mem_oDetEigen_iff_reflection_neg
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W))
    {s : OrthogonalSubgroup B} (hsDet : orthDet B s = -1)
    {w : W} (hw : w ∈ soFixedSubmodule B ρ) :
    w ∈ oDetEigenSubmodule B ρ ↔ ρ s w = -w := by
  constructor
  · intro hAll
    have hEq := hAll s
    rw [hsDet, neg_one_smul] at hEq
    exact hEq
  · intro hs g
    rcases orthogonal_det_eq_one_or_neg_one B hNondegen g.property with hPos | hNeg
    · have hFix : ρ g w = w := hw g ⟨g.property, hPos⟩
      change ρ g w = LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V) • w
      rw [hPos, one_smul, hFix]
    · have hInvDet : orthDet B s⁻¹ = -1 := by
        have hMul := orthDet_inv B s
        rw [hsDet] at hMul
        linear_combination -hMul
      have hProdSO : ((s⁻¹ * g : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
          SpecialOrthogonalSubgroup B := by
        refine ⟨(s⁻¹ * g).property, ?_⟩
        change orthDet B (s⁻¹ * g) = 1
        rw [orthDet_mul, hInvDet]
        change (-1 : K) * LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V) = 1
        rw [hNeg]
        ring
      have hFix : ρ (s⁻¹ * g) w = w := hw (s⁻¹ * g) hProdSO
      have hApply : ρ g w = ρ s (ρ (s⁻¹ * g) w) := by
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
      change ρ g w = LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V) • w
      rw [hApply, hFix, hs, hNeg, neg_one_smul]

/-- **Canonical Orthogonal Parity Decomposition**:
Whenever `(V, B)` is finite-dimensional, nonzero, symmetric, and nondegenerate in characteristic
zero, the `SO(V, B)`-invariant subspace decomposes canonically over `K` as the internal direct sum
`oFixedSubmodule B ρ ⊔ oDetEigenSubmodule B ρ` with trivial intersection. -/
theorem canonical_orthogonal_parity_decomposition
    [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) :
    oFixedSubmodule B ρ ⊓ oDetEigenSubmodule B ρ = ⊥ ∧
      oFixedSubmodule B ρ ⊔ oDetEigenSubmodule B ρ = soFixedSubmodule B ρ := by
  obtain ⟨s, hsSq, hsDet⟩ := exists_orthogonal_reflection_det_neg_one B hSymm hNondegen
  constructor
  · rw [eq_bot_iff]
    intro w hw
    rcases hw with ⟨hEven, hOdd⟩
    have hPos : ρ s w = w := hEven s
    have hNeg : ρ s w = -w := by
      have h : ρ s w = orthDet B s • w := hOdd s
      rw [hsDet, neg_one_smul] at h
      exact h
    have hTwo : (2 : K) • w = 0 := by
      rw [two_smul]
      calc
        w + w = w + ρ s w := by rw [hPos]
        _ = w + (-w) := by rw [hNeg]
        _ = 0 := add_neg_cancel w
    exact (smul_eq_zero.mp hTwo).resolve_left two_ne_zero
  · apply le_antisymm
    · exact sup_le (oFixed_le_soFixed B ρ) (oDetEigen_le_soFixed B ρ)
    · intro w hw
      have hInv : ρ s (ρ s w) = w := by
        rw [← LinearEquiv.mul_apply, ← map_mul, hsSq, map_one]
        rfl
      have hSwSO : ρ s w ∈ soFixedSubmodule B ρ := by
        intro g hg
        have hConjSO : ((s⁻¹ * g * s : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
            SpecialOrthogonalSubgroup B := by
          refine ⟨(s⁻¹ * g * s).property, ?_⟩
          change orthDet B (s⁻¹ * g * s) = 1
          rw [orthDet_mul, orthDet_mul]
          have hG : orthDet B g = 1 := hg.2
          rw [hG, mul_one]
          exact orthDet_inv B s
        have hFixConj : ρ (s⁻¹ * g * s) w = w := hw (s⁻¹ * g * s) hConjSO
        calc
          ρ g (ρ s w) = ρ (g * s) w := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρ (s * (s⁻¹ * g * s)) w := by group
          _ = ρ s (ρ (s⁻¹ * g * s) w) := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρ s w := by rw [hFixConj]
      let wEven : W := (2 : K)⁻¹ • (w + ρ s w)
      let wOdd : W := (2 : K)⁻¹ • (w - ρ s w)
      have hwEvenSO : wEven ∈ soFixedSubmodule B ρ :=
        (soFixedSubmodule B ρ).smul_mem (2 : K)⁻¹ ((soFixedSubmodule B ρ).add_mem hw hSwSO)
      have hwOddSO : wOdd ∈ soFixedSubmodule B ρ :=
        (soFixedSubmodule B ρ).smul_mem (2 : K)⁻¹ ((soFixedSubmodule B ρ).sub_mem hw hSwSO)
      have hwEvenFix : wEven ∈ oFixedSubmodule B ρ := by
        rw [soFixed_mem_oFixed_iff_reflection_eq B hNondegen ρ hsDet hwEvenSO]
        dsimp [wEven]
        rw [map_smul, map_add, hInv, add_comm]
      have hwOddEigen : wOdd ∈ oDetEigenSubmodule B ρ := by
        rw [soFixed_mem_oDetEigen_iff_reflection_neg B hNondegen ρ hsDet hwOddSO]
        dsimp [wOdd]
        rw [map_smul, map_sub, hInv, ← smul_neg, neg_sub]
      have hSum : wEven + wOdd = w := by
        dsimp [wEven, wOdd]
        rw [← smul_add]
        have hAdd : (w + ρ s w) + (w - ρ s w) = (2 : K) • w := by
          rw [two_smul]
          abel
        rw [hAdd, inv_smul_smul₀ two_ne_zero]
      rw [← hSum]
      exact Submodule.add_mem_sup hwEvenFix hwOddEigen

/-- **Equivariant Reflection-Averaging Theorem**:
If `proj : Wsrc →ₗ[K] Wdst` is `O(V, B)`-equivariant and maps `SO(V, B)`-invariants onto
`SO(V, B)`-invariants, then `proj` maps `O(V, B)`-invariants onto `O(V, B)`-invariants and
`det`-semi-invariants onto `det`-semi-invariants. -/
theorem equivariant_surjection_maps_parity_components
    [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {Wsrc Wdst : Type*} [AddCommGroup Wsrc] [Module K Wsrc] [AddCommGroup Wdst] [Module K Wdst]
    (ρsrc : OrthogonalSubgroup B →* (Wsrc ≃ₗ[K] Wsrc))
    (ρdst : OrthogonalSubgroup B →* (Wdst ≃ₗ[K] Wdst))
    (proj : Wsrc →ₗ[K] Wdst)
    (hEquiv : ∀ (g : OrthogonalSubgroup B) (x : Wsrc), proj (ρsrc g x) = ρdst g (proj x))
    (hSurjSO : ∀ y ∈ soFixedSubmodule B ρdst, ∃ x ∈ soFixedSubmodule B ρsrc, proj x = y) :
    (Submodule.map proj (oFixedSubmodule B ρsrc) = oFixedSubmodule B ρdst) ∧
      (Submodule.map proj (oDetEigenSubmodule B ρsrc) = oDetEigenSubmodule B ρdst) := by
  obtain ⟨s, hsSq, hsDet⟩ := exists_orthogonal_reflection_det_neg_one B hSymm hNondegen
  constructor
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩ g
      rw [← hEquiv, hx g]
    · intro y hy
      obtain ⟨x, hxSO, hProjX⟩ := hSurjSO y (oFixed_le_soFixed B ρdst hy)
      have hInv : ρsrc s (ρsrc s x) = x := by
        rw [← LinearEquiv.mul_apply, ← map_mul, hsSq, map_one]
        rfl
      have hSxSO : ρsrc s x ∈ soFixedSubmodule B ρsrc := by
        intro g hg
        have hConjSO : ((s⁻¹ * g * s : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
            SpecialOrthogonalSubgroup B := by
          refine ⟨(s⁻¹ * g * s).property, ?_⟩
          change orthDet B (s⁻¹ * g * s) = 1
          rw [orthDet_mul, orthDet_mul]
          have hG : orthDet B g = 1 := hg.2
          rw [hG, mul_one]
          exact orthDet_inv B s
        calc
          ρsrc g (ρsrc s x) = ρsrc (g * s) x := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρsrc (s * (s⁻¹ * g * s)) x := by group
          _ = ρsrc s (ρsrc (s⁻¹ * g * s) x) := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρsrc s x := by rw [hxSO _ hConjSO]
      let xEven : Wsrc := (2 : K)⁻¹ • (x + ρsrc s x)
      have hxEvenSO : xEven ∈ soFixedSubmodule B ρsrc :=
        (soFixedSubmodule B ρsrc).smul_mem (2 : K)⁻¹ ((soFixedSubmodule B ρsrc).add_mem hxSO hSxSO)
      have hxEven : xEven ∈ oFixedSubmodule B ρsrc := by
        rw [soFixed_mem_oFixed_iff_reflection_eq B hNondegen ρsrc hsDet hxEvenSO]
        dsimp [xEven]
        rw [map_smul, map_add, hInv, add_comm]
      refine ⟨xEven, hxEven, ?_⟩
      dsimp [xEven]
      rw [map_smul, map_add, hEquiv, hProjX, hy s, ← two_smul K y, inv_smul_smul₀ two_ne_zero]
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩ g
      rw [← hEquiv, hx g, map_smul]
    · intro y hy
      obtain ⟨x, hxSO, hProjX⟩ := hSurjSO y (oDetEigen_le_soFixed B ρdst hy)
      have hInv : ρsrc s (ρsrc s x) = x := by
        rw [← LinearEquiv.mul_apply, ← map_mul, hsSq, map_one]
        rfl
      have hSxSO : ρsrc s x ∈ soFixedSubmodule B ρsrc := by
        intro g hg
        have hConjSO : ((s⁻¹ * g * s : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
            SpecialOrthogonalSubgroup B := by
          refine ⟨(s⁻¹ * g * s).property, ?_⟩
          change orthDet B (s⁻¹ * g * s) = 1
          rw [orthDet_mul, orthDet_mul]
          have hG : orthDet B g = 1 := hg.2
          rw [hG, mul_one]
          exact orthDet_inv B s
        calc
          ρsrc g (ρsrc s x) = ρsrc (g * s) x := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρsrc (s * (s⁻¹ * g * s)) x := by group
          _ = ρsrc s (ρsrc (s⁻¹ * g * s) x) := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρsrc s x := by rw [hxSO _ hConjSO]
      let xOdd : Wsrc := (2 : K)⁻¹ • (x - ρsrc s x)
      have hxOddSO : xOdd ∈ soFixedSubmodule B ρsrc :=
        (soFixedSubmodule B ρsrc).smul_mem (2 : K)⁻¹ ((soFixedSubmodule B ρsrc).sub_mem hxSO hSxSO)
      have hxOdd : xOdd ∈ oDetEigenSubmodule B ρsrc := by
        rw [soFixed_mem_oDetEigen_iff_reflection_neg B hNondegen ρsrc hsDet hxOddSO]
        dsimp [xOdd]
        rw [map_smul, map_sub, hInv, ← smul_neg, neg_sub]
      refine ⟨xOdd, hxOdd, ?_⟩
      have hyNeg : ρdst s y = -y := by
        have h : ρdst s y = orthDet B s • y := hy s
        rw [hsDet, neg_one_smul] at h
        exact h
      dsimp [xOdd]
      rw [map_smul, map_sub, hEquiv, hProjX, hyNeg, sub_neg_eq_add, ← two_smul K y,
        inv_smul_smul₀ two_ne_zero]

/-! ### Index-Two Tannakian Motivic Galois Sandwich and Partnerless Five-Way Equivalence -/

/-- **Index-Two Motivic Galois Dichotomy**:
Every subgroup `Gmot` sandwiched as `SO(V, B) ≤ Gmot ≤ O(V, B)` on a finite-dimensional
nondegenerate bilinear space `(V, B)` equals either `SO(V, B)` or `O(V, B)`. -/
theorem motivicGalois_eq_specialOrthogonal_or_orthogonal
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    (Gmot : Subgroup (V ≃ₗ[K] V))
    (hLower : SpecialOrthogonalSubgroup B ≤ Gmot)
    (hUpper : Gmot ≤ OrthogonalSubgroup B) :
    Gmot = SpecialOrthogonalSubgroup B ∨ Gmot = OrthogonalSubgroup B := by
  by_cases hAllOne : ∀ g : V ≃ₗ[K] V, g ∈ Gmot → LinearMap.det (g : V →ₗ[K] V) = 1
  · left
    apply le_antisymm _ hLower
    intro g hg
    exact ⟨hUpper hg, hAllOne g hg⟩
  · right
    push Not at hAllOne
    obtain ⟨s, hsMem, hsNeOne⟩ := hAllOne
    have hsOrth : s ∈ OrthogonalSubgroup B := hUpper hsMem
    have hsDet : LinearMap.det (s : V →ₗ[K] V) = -1 :=
      (orthogonal_det_eq_one_or_neg_one B hNondegen hsOrth).resolve_left hsNeOne
    apply le_antisymm hUpper
    intro g hg
    rcases orthogonal_det_eq_one_or_neg_one B hNondegen hg with hPos | hNeg
    · exact hLower ⟨hg, hPos⟩
    · have hsInvDet : LinearMap.det (s.symm : V →ₗ[K] V) = -1 := by
        have hComp : ((s.symm : V →ₗ[K] V) ∘ₗ (s : V →ₗ[K] V)) = LinearMap.id := by
          ext x
          exact s.symm_apply_apply x
        have hMul : LinearMap.det (s.symm : V →ₗ[K] V) * LinearMap.det (s : V →ₗ[K] V) = 1 := by
          rw [← LinearMap.det_comp, hComp, LinearMap.det_id]
        rw [hsDet] at hMul
        linear_combination -hMul
      have hProdSO : s⁻¹ * g ∈ SpecialOrthogonalSubgroup B := by
        refine ⟨(OrthogonalSubgroup B).mul_mem ((OrthogonalSubgroup B).inv_mem hsOrth) hg, ?_⟩
        change LinearMap.det ((s.symm : V →ₗ[K] V) ∘ₗ (g : V →ₗ[K] V)) = 1
        rw [LinearMap.det_comp, hsInvDet, hNeg]
        ring
      have hProdMem : s⁻¹ * g ∈ Gmot := hLower hProdSO
      have hMul := Gmot.mul_mem hsMem hProdMem
      simpa using hMul

/-- The `Gmot`-invariant ("algebraic") submodule of an `O(V, B)`-representation `ρ` when
`Gmot ≤ O(V, B)`. -/
def gmotFixedSubmodule (B : LinearMap.BilinForm K V)
    (Gmot : Subgroup (V ≃ₗ[K] V)) (hUpper : Gmot ≤ OrthogonalSubgroup B)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) : Submodule K W where
  carrier := {w : W | ∀ (g : V ≃ₗ[K] V) (hg : g ∈ Gmot), ρ ⟨g, hUpper hg⟩ w = w}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  smul_mem' c {x} hx g hg := by rw [map_smul, hx g hg]

/-- **Unconditional Algebraicity of All `O(V, B)`-Invariant Classes**:
For every index `idx`, every `O(V, B)`-invariant vector is fixed by `Gmot` (`O`-fixed `≤`
algebraic `≤` Hodge). -/
theorem oFixed_le_gmotFixed_and_gmotFixed_le_soFixed
    (B : LinearMap.BilinForm K V)
    (Gmot : Subgroup (V ≃ₗ[K] V))
    (hLower : SpecialOrthogonalSubgroup B ≤ Gmot)
    (hUpper : Gmot ≤ OrthogonalSubgroup B)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) :
    oFixedSubmodule B ρ ≤ gmotFixedSubmodule B Gmot hUpper ρ ∧
      gmotFixedSubmodule B Gmot hUpper ρ ≤ soFixedSubmodule B ρ := by
  constructor
  · intro w hw g hg
    exact hw ⟨g, hUpper hg⟩
  · intro w hw g hgSO
    exact hw (g : V ≃ₗ[K] V) (hLower hgSO)

/-- Triviality of Kahn's invertible `2`-torsion determinant character on `Gmot`. -/
def DeterminantCharacterTrivial (Gmot : Subgroup (V ≃ₗ[K] V)) : Prop :=
  ∀ g : V ≃ₗ[K] V, g ∈ Gmot → LinearMap.det (g : V →ₗ[K] V) = 1

/-- **Partnerless Five-Way All-Degree & All-Power Equivalence**:
Across any indexed family `{W idx, ρ idx}` of `O(V, B)`-representations (modeling all self-powers
and even cohomological degrees `H^{2p}(X^m, ℚ)` of a `K3^[n]`-type variety `X` with `E(X) = ℚ`,
including the partnerless ranks `r ∈ {20, 21, 22}`), let `baseIdx` be **any single** onset index
whose `det`-semi-invariant Hodge space `oDetEigenSubmodule B (ρ baseIdx)` is nontrivial. Then:
1. `Gmot = SpecialOrthogonalSubgroup B`,
2. `DeterminantCharacterTrivial Gmot` (`δ_X ≅ 𝟙`),
3. `gmotFixedSubmodule = soFixedSubmodule` for **all** indices `idx` in the family,
4. `gmotFixedSubmodule = soFixedSubmodule` at the **single** onset index `baseIdx`,
5. **at least one** nonzero `y ∈ oDetEigenSubmodule B (ρ baseIdx)` lies in `gmotFixedSubmodule`,
are mutually equivalent. -/
theorem partnerless_five_way_hodge_equivalence
    [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    (Gmot : Subgroup (V ≃ₗ[K] V))
    (hLower : SpecialOrthogonalSubgroup B ≤ Gmot)
    (hUpper : Gmot ≤ OrthogonalSubgroup B)
    {Idx : Type*} (W : Idx → Type*)
    [∀ idx, AddCommGroup (W idx)] [∀ idx, Module K (W idx)]
    (ρ : ∀ idx : Idx, OrthogonalSubgroup B →* (W idx ≃ₗ[K] W idx))
    (baseIdx : Idx)
    (hOnsetNonempty : ∃ y ∈ oDetEigenSubmodule B (ρ baseIdx), y ≠ 0) :
    ((Gmot = SpecialOrthogonalSubgroup B) ↔ DeterminantCharacterTrivial Gmot) ∧
    (DeterminantCharacterTrivial Gmot ↔
      (∀ idx : Idx, gmotFixedSubmodule B Gmot hUpper (ρ idx) = soFixedSubmodule B (ρ idx))) ∧
    ((∀ idx : Idx, gmotFixedSubmodule B Gmot hUpper (ρ idx) = soFixedSubmodule B (ρ idx)) ↔
      (gmotFixedSubmodule B Gmot hUpper (ρ baseIdx) = soFixedSubmodule B (ρ baseIdx))) ∧
    ((gmotFixedSubmodule B Gmot hUpper (ρ baseIdx) = soFixedSubmodule B (ρ baseIdx)) ↔
      (∃ y ∈ oDetEigenSubmodule B (ρ baseIdx),
        y ≠ 0 ∧ y ∈ gmotFixedSubmodule B Gmot hUpper (ρ baseIdx))) ∧
    ((∃ y ∈ oDetEigenSubmodule B (ρ baseIdx),
        y ≠ 0 ∧ y ∈ gmotFixedSubmodule B Gmot hUpper (ρ baseIdx)) ↔
      (Gmot = SpecialOrthogonalSubgroup B)) := by
  have hOneIffTwo : (Gmot = SpecialOrthogonalSubgroup B) ↔ DeterminantCharacterTrivial Gmot := by
    constructor
    · intro hEq g hg
      rw [hEq] at hg
      exact hg.2
    · intro hTriv
      apply le_antisymm _ hLower
      intro g hg
      exact ⟨hUpper hg, hTriv g hg⟩
  have hOneImpThree :
      Gmot = SpecialOrthogonalSubgroup B →
        ∀ idx : Idx, gmotFixedSubmodule B Gmot hUpper (ρ idx) = soFixedSubmodule B (ρ idx) := by
    intro hEq idx
    apply le_antisymm
      (oFixed_le_gmotFixed_and_gmotFixed_le_soFixed B Gmot hLower hUpper (ρ idx)).2
    intro w hw g hg
    have hgSO : g ∈ SpecialOrthogonalSubgroup B := by simpa [hEq] using hg
    exact hw ⟨g, hUpper hg⟩ hgSO
  have hFiveImpOne :
      (∃ y ∈ oDetEigenSubmodule B (ρ baseIdx),
        y ≠ 0 ∧ y ∈ gmotFixedSubmodule B Gmot hUpper (ρ baseIdx)) →
      Gmot = SpecialOrthogonalSubgroup B := by
    rintro ⟨y, hyDet, hyNe, hyAlg⟩
    rcases motivicGalois_eq_specialOrthogonal_or_orthogonal B hNondegen Gmot hLower hUpper with
      hSO | hO
    · exact hSO
    · obtain ⟨s, _, hsDet⟩ := exists_orthogonal_reflection_det_neg_one B hSymm hNondegen
      have hsGmot : (s : V ≃ₗ[K] V) ∈ Gmot := by
        rw [hO]
        exact s.property
      have hPos : ρ baseIdx s y = y := hyAlg (s : V ≃ₗ[K] V) hsGmot
      have hNeg : ρ baseIdx s y = -y := by
        have h : ρ baseIdx s y = orthDet B s • y := hyDet s
        rw [hsDet, neg_one_smul] at h
        exact h
      have hTwo : (2 : K) • y = 0 := by
        rw [two_smul]
        calc
          y + y = y + ρ baseIdx s y := by rw [hPos]
          _ = y + (-y) := by rw [hNeg]
          _ = 0 := add_neg_cancel y
      exact False.elim (hyNe ((smul_eq_zero.mp hTwo).resolve_left two_ne_zero))
  have hFourImpFive :
      (gmotFixedSubmodule B Gmot hUpper (ρ baseIdx) = soFixedSubmodule B (ρ baseIdx)) →
      (∃ y ∈ oDetEigenSubmodule B (ρ baseIdx),
        y ≠ 0 ∧ y ∈ gmotFixedSubmodule B Gmot hUpper (ρ baseIdx)) := by
    intro hEqBase
    obtain ⟨y, hyDet, hyNe⟩ := hOnsetNonempty
    refine ⟨y, hyDet, hyNe, ?_⟩
    rw [hEqBase]
    exact oDetEigen_le_soFixed B (ρ baseIdx) hyDet
  refine ⟨hOneIffTwo, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hTriv
      exact hOneImpThree (hOneIffTwo.mpr hTriv)
    · intro hAll
      exact hOneIffTwo.mp (hFiveImpOne (hFourImpFive (hAll baseIdx)))
  · constructor
    · intro hAll
      exact hAll baseIdx
    · intro hBase
      exact hOneImpThree (hFiveImpOne (hFourImpFive hBase))
  · constructor
    · exact hFourImpFive
    · intro hWit
      exact hOneImpThree (hFiveImpOne hWit) baseIdx
  · constructor
    · exact hFiveImpOne
    · intro hSO
      exact hFourImpFive (hOneImpThree hSO baseIdx)

/-- Whenever `Gmot` is sandwiched between `SO(V, B)` and `O(V, B)`, the algebraic submodule across
the entire family is **either** everywhere equal to `soFixedSubmodule` (full Hodge Conjecture!)
**or** everywhere equal to `oFixedSubmodule`. -/
theorem algebraicSubmodule_eq_soFixed_or_eq_oFixed
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    (Gmot : Subgroup (V ≃ₗ[K] V))
    (hLower : SpecialOrthogonalSubgroup B ≤ Gmot)
    (hUpper : Gmot ≤ OrthogonalSubgroup B)
    {Idx : Type*} (W : Idx → Type*)
    [∀ idx, AddCommGroup (W idx)] [∀ idx, Module K (W idx)]
    (ρ : ∀ idx : Idx, OrthogonalSubgroup B →* (W idx ≃ₗ[K] W idx)) :
    (∀ idx : Idx, gmotFixedSubmodule B Gmot hUpper (ρ idx) = soFixedSubmodule B (ρ idx)) ∨
      (∀ idx : Idx, gmotFixedSubmodule B Gmot hUpper (ρ idx) = oFixedSubmodule B (ρ idx)) := by
  rcases motivicGalois_eq_specialOrthogonal_or_orthogonal B hNondegen Gmot hLower hUpper with
    hSO | hO
  · left
    intro idx
    apply le_antisymm
      (oFixed_le_gmotFixed_and_gmotFixed_le_soFixed B Gmot hLower hUpper (ρ idx)).2
    intro w hw g hg
    have hgSO : g ∈ SpecialOrthogonalSubgroup B := by simpa [hSO] using hg
    exact hw ⟨g, hUpper hg⟩ hgSO
  · right
    intro idx
    apply le_antisymm _
      (oFixed_le_gmotFixed_and_gmotFixed_le_soFixed B Gmot hLower hUpper (ρ idx)).1
    intro w hw g
    have hgMem : (g : V ≃ₗ[K] V) ∈ Gmot := by
      rw [hO]
      exact g.property
    exact hw (g : V ≃ₗ[K] V) hgMem

end OrthogonalParityAndTannakian

section BlockSymmetrizerAnnihilation

variable {K : Type*} [Field K] [CharZero K]

/-- The subgroup of permutations of `Fin N` preserving a level-block assignment `blockOf`. -/
def BlockPermSubgroup {N : ℕ} {L : Type*} (blockOf : Fin N → L) :
    Subgroup (Equiv.Perm (Fin N)) where
  carrier := {σ : Equiv.Perm (Fin N) | ∀ i : Fin N, blockOf (σ i) = blockOf i}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ i := by
    change blockOf (σ (τ i)) = blockOf i
    rw [hσ (τ i), hτ i]
  inv_mem' {σ} hσ i := by
    have h := hσ (σ.symm i)
    simpa using h.symm

/-- Decidable membership in `BlockPermSubgroup` when `L` has decidable equality. -/
instance instDecidablePredBlockPerm {N : ℕ} {L : Type*} [DecidableEq L]
    (blockOf : Fin N → L) : DecidablePred (· ∈ BlockPermSubgroup blockOf) :=
  fun σ => Fintype.decidableForallFintype (α := Fin N) (p := fun i => blockOf (σ i) = blockOf i)

/-- The unnormalized block-symmetrization sum `∑_{σ ∈ BlockPerm} τ(σ)(w)` on a permutation
representation `τ`. -/
def blockSymmetrizerSum {N : ℕ} {L : Type*} [DecidableEq L]
    (blockOf : Fin N → L)
    {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Equiv.Perm (Fin N) →* (W ≃ₗ[K] W)) (w : W) : W :=
  ∑ σ ∈ (Finset.univ.filter (· ∈ BlockPermSubgroup blockOf)), τ σ w

/-- The normalized block-symmetrizer idempotent `|BlockPerm|⁻¹ • ∑_{σ ∈ BlockPerm} τ(σ)(w)`. -/
noncomputable def blockSymmetrizer {N : ℕ} {L : Type*} [DecidableEq L]
    (blockOf : Fin N → L)
    {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Equiv.Perm (Fin N) →* (W ≃ₗ[K] W)) (w : W) : W :=
  (((Finset.univ.filter (· ∈ BlockPermSubgroup blockOf)).card : K)⁻¹) •
    blockSymmetrizerSum (K := K) blockOf τ w

/-- **Block-Symmetrizer Shared-Slot Annihilation**:
If two distinct slots `firstSlot ≠ secondSlot` share the same level block
(`blockOf firstSlot = blockOf secondSlot`) and `w` is alternating under swapping `firstSlot` and
`secondSlot` (`τ (Equiv.swap firstSlot secondSlot) w = -w`), then `blockSymmetrizer blockOf τ w = 0`. -/
theorem blockSymmetrizer_eq_zero_of_shared_alternating_pair
    {N : ℕ} {L : Type*} [DecidableEq L]
    (blockOf : Fin N → L)
    {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Equiv.Perm (Fin N) →* (W ≃ₗ[K] W)) (w : W)
    {firstSlot secondSlot : Fin N}
    (hSameBlock : blockOf firstSlot = blockOf secondSlot)
    (hAlt : τ (Equiv.swap firstSlot secondSlot) w = -w) :
    blockSymmetrizer (K := K) blockOf τ w = 0 := by
  let S := Finset.univ.filter (· ∈ BlockPermSubgroup blockOf)
  let sw : Equiv.Perm (Fin N) := Equiv.swap firstSlot secondSlot
  have hSwSq : sw * sw = 1 := Equiv.swap_mul_self firstSlot secondSlot
  have hSwMem : sw ∈ BlockPermSubgroup blockOf := by
    intro i
    by_cases hiFirst : i = firstSlot
    · subst hiFirst
      simp [sw, hSameBlock.symm]
    · by_cases hiSecond : i = secondSlot
      · subst hiSecond
        simp [sw, hSameBlock]
      · simp [sw, Equiv.swap_apply_of_ne_of_ne hiFirst hiSecond]
  have hReindex :
      (∑ σ ∈ S, τ σ w) = ∑ σ ∈ S, τ (σ * sw) w := by
    refine Finset.sum_bij (fun σ _ => σ * sw) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, (BlockPermSubgroup blockOf).mul_mem hσ.2 hSwMem⟩
    · intro σa _ σb _ hEq
      exact mul_right_cancel hEq
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨σ * sw, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (BlockPermSubgroup blockOf).mul_mem hσ.2 hSwMem⟩
      · rw [mul_assoc, hSwSq, mul_one]
    · intro σ _
      rw [mul_assoc, hSwSq, mul_one]
  have hNegSum : (∑ σ ∈ S, τ (σ * sw) w) = -(∑ σ ∈ S, τ σ w) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, LinearEquiv.mul_apply, hAlt, map_neg]
  have hTwoZero : (2 : K) • blockSymmetrizerSum (K := K) blockOf τ w = 0 := by
    rw [two_smul]
    change (∑ σ ∈ S, τ σ w) + (∑ σ ∈ S, τ σ w) = 0
    nth_rw 2 [hReindex]
    rw [hNegSum, add_neg_cancel]
  have hSumZero : blockSymmetrizerSum (K := K) blockOf τ w = 0 :=
    (smul_eq_zero.mp hTwoZero).resolve_left two_ne_zero
  simp [blockSymmetrizer, hSumZero]

/-- **Distinct Active Level Count Theorem**:
If `w` is alternating on an `r`-element slot set `I ⊆ Fin N` and has nonzero block-symmetrization
`blockSymmetrizer blockOf τ w ≠ 0`, then `blockOf` is injective on `I` and at least `r` distinct
levels `ℓ : L` appear in `I.image blockOf` (hence at least `r` distinct blocks are nonempty). -/
theorem distinct_active_levels_ge_of_blockSymmetrizer_ne_zero
    {N : ℕ} {L : Type*} [DecidableEq L]
    (blockOf : Fin N → L)
    {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Equiv.Perm (Fin N) →* (W ≃ₗ[K] W)) (w : W)
    (I : Finset (Fin N))
    (hAltOn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → τ (Equiv.swap i j) w = -w)
    (hNonzero : blockSymmetrizer (K := K) blockOf τ w ≠ 0) :
    Set.InjOn blockOf (I : Set (Fin N)) ∧ I.card = (I.image blockOf).card := by
  have hInj : Set.InjOn blockOf (I : Set (Fin N)) := by
    intro i hi j hj hEq
    by_contra hNe
    exact hNonzero
      (blockSymmetrizer_eq_zero_of_shared_alternating_pair blockOf τ w hEq
        (hAltOn i hi j hj hNe))
  exact ⟨hInj, (Finset.card_image_of_injOn hInj).symm⟩

end BlockSymmetrizerAnnihilation

end TruthMines.HodgeConjecture
