module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Connected.PathConnected

/-!
# Matrix algebras, block sums, rotations, and star-homomorphism continuity

Basic matrix infrastructure over complex (unital and non-unital) C*-algebras for `K₀` and `K₁`:

* `Mat n A := Matrix (Fin n) (Fin n) A`, together with the topological `⋆`-algebra equivalence
  `toCStarMatrix : Mat n A ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) A` so that Mathlib's
  `CStarMatrix` C*-algebra structure applies without carrying order typeclass parameters in
  K-theory definitions.
* Block-diagonal direct sum `diagSum`, stabilization embeddings `unitaryEmbed`, size casts
  `castMat`, entrywise functoriality `mapMat` / `mapMatNU`, and block flattening `matMulEquiv`.
* Rotation path `rotPath n t` in `unitary (Mat (n + n) A)` from `1` to `[[0, -1], [1, 0]]`,
  yielding Whitehead's lemma (`whitehead_joined`) and block-swap homotopies.
* Contractivity and continuity of unital `⋆`-homomorphisms between unital C*-algebras.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 2 and Ch. 8.
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. III–IV.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

/-- `n × n` matrices with entries in `A`. -/
abbrev Mat (n : ℕ) (A : Type*) := Matrix (Fin n) (Fin n) A

/-- Canonical `⋆`-algebra equivalence between `Mat n A` and Mathlib's `CStarMatrix`. -/
def toCStarMatrix {n : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] :
    Mat n A ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) A where
  toFun := CStarMatrix.ofMatrix
  invFun := CStarMatrix.ofMatrix.symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

/-- `toCStarMatrix` is continuous (both sides carry the product topology). -/
lemma continuous_toCStarMatrix {n : ℕ} {A : Type*} [CStarAlgebra A] :
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    Continuous (toCStarMatrix (n := n) (A := A)) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := A)).continuous

/-- Every unital `⋆`-algebra homomorphism between unital C*-algebras is contractive. -/
lemma starAlgHom_norm_map_le {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  by_cases hA : Subsingleton A
  · have h0 : a = 0 := Subsingleton.elim _ _
    simp [h0]
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  have hsq : ‖φ a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have hsa : IsSelfAdjoint (star a * a) := IsSelfAdjoint.star_mul_self a
    calc ‖φ a‖ ^ 2 = ‖star (φ a) * φ a‖ := by rw [sq, CStarRing.norm_star_mul_self]
      _ = ‖φ (star a * a)‖ := by rw [map_mul, map_star]
      _ = (spectralRadius ℝ (φ (star a * a))).toReal :=
          (hsa.map φ).toReal_spectralRadius_eq_norm.symm
      _ ≤ ‖star a * a‖ := by
          refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
          rw [spectralRadius_eq_of_unital]
          refine iSup₂_le fun x hx => ?_
          have hx' : x ∈ spectrum ℝ (star a * a) :=
            AlgHom.spectrum_apply_subset (φ.restrictScalars ℝ) (star a * a) hx
          have hle : ‖x‖ ≤ ‖star a * a‖ := spectrum.norm_le_norm_of_mem hx'
          exact (show (‖x‖₊ : ENNReal) ≤ (‖star a * a‖₊ : ENNReal) from ENNReal.coe_le_coe.mpr hle).trans
            (le_of_eq (by rw [← ENNReal.ofReal_coe_nnreal]; rfl))
      _ = ‖a‖ ^ 2 := by rw [sq, CStarRing.norm_star_mul_self]

  nlinarith [norm_nonneg (φ a), norm_nonneg a]

/-- Every unital `⋆`-algebra homomorphism between unital C*-algebras is continuous. -/
lemma starAlgHom_continuous {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun a => by simpa using starAlgHom_norm_map_le φ a

/-- Entrywise application of a unital `⋆`-homomorphism to matrices. -/
def mapMat {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B]
    (n : ℕ) (φ : A →⋆ₐ[ℂ] B) : Mat n A →⋆ₐ[ℂ] Mat n B where
  toFun M := M.map φ
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  map_mul' M N := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp [map_add]
  commutes' c := by
    ext i j
    by_cases h : i = j
    · subst h
      change φ ((Matrix.diagonal (algebraMap ℂ (Fin n → A) c)) i i) =
        (Matrix.diagonal (algebraMap ℂ (Fin n → B) c)) i i
      simp only [Matrix.diagonal_apply_eq, Pi.algebraMap_apply]
      exact φ.commutes c
    · simp [h, Matrix.algebraMap_eq_diagonal]
  map_star' M := by
    ext i j
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, map_star]

@[simp]
lemma mapMat_apply {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B]
    {n : ℕ} (φ : A →⋆ₐ[ℂ] B) (M : Mat n A) (i j : Fin n) :
    mapMat n φ M i j = φ (M i j) := rfl

lemma mapMat_comp {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [Ring C] [StarRing C] [Algebra ℂ C]
    (n : ℕ) (ψ : B →⋆ₐ[ℂ] C) (φ : A →⋆ₐ[ℂ] B) :
    mapMat n (ψ.comp φ) = (mapMat n ψ).comp (mapMat n φ) := by
  ext M i j; rfl

/-- Entrywise application of a non-unital `⋆`-homomorphism to matrices. -/
def mapMatNU {A B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (n : ℕ) (φ : A →⋆ₙₐ[ℂ] B) : Mat n A →⋆ₙₐ[ℂ] Mat n B where
  toFun M := M.map φ
  map_mul' M N := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp [map_add]
  map_smul' c M := by ext i j; simp [map_smul]
  map_star' M := by
    ext i j
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, map_star]

@[simp]
lemma mapMatNU_apply {A B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    {n : ℕ} (φ : A →⋆ₙₐ[ℂ] B) (M : Mat n A) (i j : Fin n) :
    mapMatNU n φ M i j = φ (M i j) := rfl

lemma continuous_mapMat_eval {X A B : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B]
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    {n : ℕ} (H : X → A →⋆ₐ[ℂ] B) (hH : ∀ a, Continuous fun x => H x a) (M : Mat n A) :
    Continuous fun x => mapMat n (H x) M := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simpa using hH (M i j)

/-- Reindex a square matrix along an equality of sizes. -/
def castMat {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {m n : ℕ} (h : m = n) :
    Mat m A ≃⋆ₐ[ℂ] Mat n A where
  toFun M := M.reindex (finCongr h) (finCongr h)
  invFun M := M.reindex (finCongr h.symm) (finCongr h.symm)
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' M N := by
    subst h; ext i j; simp [Matrix.reindex_apply]
  map_add' M N := by ext i j; simp
  map_star' M := by ext i j; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  map_smul' c M := by ext i j; simp

@[simp]
lemma castMat_apply {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {m n : ℕ} (h : m = n)
    (M : Mat m A) (i j : Fin n) :
    castMat h M i j = M (finCongr h.symm i) (finCongr h.symm j) := rfl

lemma continuous_castMat {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [TopologicalSpace A]
    {m n : ℕ} (h : m = n) : Continuous (castMat (A := A) h) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_apply (finCongr h.symm j)).comp (continuous_apply (finCongr h.symm i))

/-- Reindexing along `finSumFinEquiv` preserves matrix multiplication. -/
lemma reindex_finSumFinEquiv_mul {A : Type*} [NonUnitalNonAssocSemiring A] {m n : ℕ}
    (X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) A) :
    X.reindex finSumFinEquiv finSumFinEquiv * Y.reindex finSumFinEquiv finSumFinEquiv =
      (X * Y).reindex finSumFinEquiv finSumFinEquiv := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.mul_apply, ← finSumFinEquiv.symm.sum_comp]

/-- Reindexing along `finSumFinEquiv` preserves `1`. -/
lemma reindex_finSumFinEquiv_one {A : Type*} [Zero A] [One A] {m n : ℕ} :
    (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) A).reindex finSumFinEquiv finSumFinEquiv = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, finSumFinEquiv.symm.injective.eq_iff]

/-- Block-diagonal direct sum `a ⊕ b` in `Mat (m + n) A`. -/
def diagSum {A : Type*} [Zero A] {m n : ℕ} (a : Mat m A) (b : Mat n A) : Mat (m + n) A :=
  (Matrix.fromBlocks a 0 0 b).reindex finSumFinEquiv finSumFinEquiv

section DiagSumProps
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]

omit [StarRing A] [Algebra ℂ A] in
lemma diagSum_apply_castAdd {m n : ℕ} (a : Mat m A) (b : Mat n A) (i j : Fin m) :
    diagSum a b (Fin.castAdd n i) (Fin.castAdd n j) = a i j := by
  simp [diagSum, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd]

omit [StarRing A] [Algebra ℂ A] in
lemma diagSum_apply_natAdd {m n : ℕ} (a : Mat m A) (b : Mat n A) (i j : Fin n) :
    diagSum a b (Fin.natAdd m i) (Fin.natAdd m j) = b i j := by
  simp [diagSum, Matrix.reindex_apply, finSumFinEquiv_symm_apply_natAdd]

omit [StarRing A] [Algebra ℂ A] in
lemma diagSum_apply_castAdd_natAdd {m n : ℕ} (a : Mat m A) (b : Mat n A) (i : Fin m) (j : Fin n) :
    diagSum a b (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
  simp [diagSum, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

omit [StarRing A] [Algebra ℂ A] in
lemma diagSum_apply_natAdd_castAdd {m n : ℕ} (a : Mat m A) (b : Mat n A) (i : Fin n) (j : Fin m) :
    diagSum a b (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
  simp [diagSum, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

omit [StarRing A] [Algebra ℂ A] in
@[simp]
lemma diagSum_one {m n : ℕ} : diagSum (1 : Mat m A) (1 : Mat n A) = 1 := by
  rw [diagSum, Matrix.fromBlocks_one, reindex_finSumFinEquiv_one]

omit [StarRing A] [Algebra ℂ A] in
lemma diagSum_mul {m n : ℕ} (a₁ a₂ : Mat m A) (b₁ b₂ : Mat n A) :
    diagSum (a₁ * a₂) (b₁ * b₂) = diagSum a₁ b₁ * diagSum a₂ b₂ := by
  rw [diagSum, diagSum, diagSum, reindex_finSumFinEquiv_mul, Matrix.fromBlocks_multiply]
  simp

omit [Algebra ℂ A] in
lemma diagSum_star {m n : ℕ} (a : Mat m A) (b : Mat n A) :
    star (diagSum a b) = diagSum (star a) (star b) := by
  ext i j
  cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
    simp [diagSum, Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, h1, h2]

lemma diagSum_mapMat {m n : ℕ} (φ : A →⋆ₐ[ℂ] B) (a : Mat m A) (b : Mat n A) :
    mapMat (m + n) φ (diagSum a b) = diagSum (mapMat m φ a) (mapMat n φ b) := by
  ext i j
  cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
    simp [diagSum, Matrix.reindex_apply, h1, h2, map_zero]

lemma diagSum_mapMatNU {C D : Type*} [NonUnitalRing C] [StarRing C] [Module ℂ C]
    [NonUnitalRing D] [StarRing D] [Module ℂ D]
    {m n : ℕ} (φ : C →⋆ₙₐ[ℂ] D) (a : Mat m C) (b : Mat n C) :
    mapMatNU (m + n) φ (diagSum a b) = diagSum (mapMatNU m φ a) (mapMatNU n φ b) := by
  ext i j
  cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
    simp [diagSum, Matrix.reindex_apply, h1, h2, map_zero]

omit [Algebra ℂ A] in
lemma diagSum_mem_unitary {m n : ℕ} {u : Mat m A} {v : Mat n A}
    (hu : u ∈ unitary (Mat m A)) (hv : v ∈ unitary (Mat n A)) :
    diagSum u v ∈ unitary (Mat (m + n) A) := by
  rw [Unitary.mem_iff] at hu hv ⊢
  rw [diagSum_star, ← diagSum_mul, ← diagSum_mul, hu.1, hv.1, hu.2, hv.2, diagSum_one]
  exact ⟨rfl, rfl⟩

omit [StarRing A] [Algebra ℂ A] in
lemma continuous_diagSum [TopologicalSpace A] {m n : ℕ} :
    Continuous fun p : Mat m A × Mat n A => diagSum p.1 p.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  cases h1 : finSumFinEquiv.symm i with
  | inl i₁ =>
    cases h2 : finSumFinEquiv.symm j with
    | inl j₁ =>
      have : (fun p : Mat m A × Mat n A => diagSum p.1 p.2 i j) = fun p => p.1 i₁ j₁ := by
        funext p; simp [diagSum, Matrix.reindex_apply, h1, h2]
      rw [this]
      exact ((continuous_apply j₁).comp (continuous_apply i₁)).comp
        (continuous_fst : Continuous fun p : Mat m A × Mat n A => p.1)
    | inr j₂ =>
      have : (fun p : Mat m A × Mat n A => diagSum p.1 p.2 i j) = fun _ => 0 := by
        funext p; simp [diagSum, Matrix.reindex_apply, h1, h2]
      rw [this]; exact continuous_const
  | inr i₂ =>
    cases h2 : finSumFinEquiv.symm j with
    | inl j₁ =>
      have : (fun p : Mat m A × Mat n A => diagSum p.1 p.2 i j) = fun _ => 0 := by
        funext p; simp [diagSum, Matrix.reindex_apply, h1, h2]
      rw [this]; exact continuous_const
    | inr j₂ =>
      have : (fun p : Mat m A × Mat n A => diagSum p.1 p.2 i j) = fun p => p.2 i₂ j₂ := by
        funext p; simp [diagSum, Matrix.reindex_apply, h1, h2]
      rw [this]
      exact ((continuous_apply j₂).comp (continuous_apply i₂)).comp
        (continuous_snd : Continuous fun p : Mat m A × Mat n A => p.2)

/-- Unitary direct sum `u ⊕ v` in `unitary (Mat (m + n) A)`. -/
def unitaryDiagSum {m n : ℕ} (u : unitary (Mat m A)) (v : unitary (Mat n A)) :
    unitary (Mat (m + n) A) :=
  ⟨diagSum u.1 v.1, diagSum_mem_unitary u.2 v.2⟩

omit [Algebra ℂ A] in
@[simp]
lemma coe_unitaryDiagSum {m n : ℕ} (u : unitary (Mat m A)) (v : unitary (Mat n A)) :
    (unitaryDiagSum u v : Mat (m + n) A) = diagSum u.1 v.1 := rfl

omit [Algebra ℂ A] in
lemma unitaryDiagSum_mul {m n : ℕ} (u₁ u₂ : unitary (Mat m A)) (v₁ v₂ : unitary (Mat n A)) :
    unitaryDiagSum (u₁ * u₂) (v₁ * v₂) = unitaryDiagSum u₁ v₁ * unitaryDiagSum u₂ v₂ :=
  Subtype.ext (diagSum_mul u₁.1 u₂.1 v₁.1 v₂.1)

omit [Algebra ℂ A] in
lemma unitaryDiagSum_one {m n : ℕ} :
    unitaryDiagSum (1 : unitary (Mat m A)) (1 : unitary (Mat n A)) = 1 :=
  Subtype.ext diagSum_one

/-- Stabilization embedding `u ↦ u ⊕ 1_n` of unitary groups. -/
def unitaryEmbed (m n : ℕ) : unitary (Mat m A) →* unitary (Mat (m + n) A) where
  toFun u := unitaryDiagSum u (1 : unitary (Mat n A))
  map_one' := unitaryDiagSum_one
  map_mul' u v := by
    have := unitaryDiagSum_mul u v (1 : unitary (Mat n A)) (1 : unitary (Mat n A))
    simpa [mul_one] using this

omit [Algebra ℂ A] in
lemma continuous_unitaryDiagSum [TopologicalSpace A] {m n : ℕ} :
    Continuous fun p : unitary (Mat m A) × unitary (Mat n A) => unitaryDiagSum p.1 p.2 :=
  Continuous.subtype_mk
    (continuous_diagSum.comp (continuous_subtype_val.prodMap continuous_subtype_val)) _

omit [Algebra ℂ A] in
lemma continuous_unitaryEmbed [TopologicalSpace A] (m n : ℕ) :
    Continuous (unitaryEmbed (A := A) m n) :=
  continuous_unitaryDiagSum.comp (continuous_id.prodMk continuous_const)

/-- Unitary group isomorphism induced by a size equality `m = n`. -/
def unitaryCast {m n : ℕ} (h : m = n) : unitary (Mat m A) ≃* unitary (Mat n A) where
  toFun u := ⟨castMat h u.1, by
    have hu := Unitary.mem_iff.mp u.2
    rw [Unitary.mem_iff]
    exact ⟨by rw [← map_star, ← map_mul, hu.1, map_one],
           by rw [← map_star, ← map_mul, hu.2, map_one]⟩⟩
  invFun u := ⟨(castMat h).symm u.1, by
    have hu := Unitary.mem_iff.mp u.2
    rw [Unitary.mem_iff]
    exact ⟨by rw [← map_star, ← map_mul, hu.1, map_one],
           by rw [← map_star, ← map_mul, hu.2, map_one]⟩⟩
  left_inv u := Subtype.ext ((castMat h).left_inv u.1)
  right_inv u := Subtype.ext ((castMat h).right_inv u.1)
  map_mul' u v := Subtype.ext (map_mul (castMat h) u.1 v.1)

lemma continuous_unitaryCast [TopologicalSpace A] {m n : ℕ} (h : m = n) :
    Continuous (unitaryCast (A := A) h) :=
  Continuous.subtype_mk ((continuous_castMat h).comp continuous_subtype_val) _

/-- Unitary group homomorphism induced by a unital `⋆`-algebra homomorphism. -/
def unitaryMapMat {n : ℕ} (φ : A →⋆ₐ[ℂ] B) : unitary (Mat n A) →* unitary (Mat n B) where
  toFun u := ⟨mapMat n φ u.1, by
    have hu := Unitary.mem_iff.mp u.2
    rw [Unitary.mem_iff]
    exact ⟨by rw [← map_star, ← map_mul, hu.1, map_one],
           by rw [← map_star, ← map_mul, hu.2, map_one]⟩⟩
  map_one' := Subtype.ext (map_one (mapMat n φ))
  map_mul' u v := Subtype.ext (map_mul (mapMat n φ) u.1 v.1)

@[simp]
lemma coe_unitaryMapMat {n : ℕ} (φ : A →⋆ₐ[ℂ] B) (u : unitary (Mat n A)) :
    (unitaryMapMat φ u : Mat n B) = mapMat n φ u.1 := rfl

lemma unitaryMapMat_unitaryDiagSum {m n : ℕ} (φ : A →⋆ₐ[ℂ] B)
    (u : unitary (Mat m A)) (v : unitary (Mat n A)) :
    unitaryMapMat φ (unitaryDiagSum u v) =
      unitaryDiagSum (unitaryMapMat φ u) (unitaryMapMat φ v) :=
  Subtype.ext (diagSum_mapMat φ u.1 v.1)

/-- Block flattening equivalence `Mat m (Mat n A) ≃⋆ₐ[ℂ] Mat (m * n) A`.
Uses `finProdFinEquiv`, which preserves block-diagonal sums strictly on the nose. -/
def matMulEquiv (m n : ℕ) : Mat m (Mat n A) ≃⋆ₐ[ℂ] Mat (m * n) A where
  toFun M := fun i j =>
    M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
  invFun N := fun i₁ j₁ i₂ j₂ => N (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))
  left_inv M := by
    funext i₁ j₁ i₂ j₂
    simp only [Equiv.symm_apply_apply]
  right_inv N := by
    funext i j
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  map_mul' M N := by
    funext i j
    change (∑ k : Fin m, (M (finProdFinEquiv.symm i).1 k * N k (finProdFinEquiv.symm j).1))
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 =
      ∑ k : Fin (m * n),
        M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2 *
        N (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1
          (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm j).2
    conv_rhs =>
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply]
  map_add' _ _ := rfl
  map_star' M := by
    funext i j
    rfl
  map_smul' _ _ := rfl

@[simp]
lemma matMulEquiv_apply {m n : ℕ} (M : Mat m (Mat n A)) (i j : Fin (m * n)) :
    matMulEquiv m n M i j =
      M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

lemma continuous_matMulEquiv [TopologicalSpace A] (m n : ℕ) :
    Continuous (matMulEquiv (A := A) m n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  let p := finProdFinEquiv.symm i
  let q := finProdFinEquiv.symm j
  exact (continuous_apply q.2).comp <| (continuous_apply p.2).comp <|
    (continuous_apply q.1).comp (continuous_apply p.1)

lemma continuous_matMulEquiv_symm [TopologicalSpace A] (m n : ℕ) :
    Continuous (matMulEquiv (A := A) m n).symm := by
  refine continuous_pi fun i₁ => continuous_pi fun j₁ => continuous_pi fun i₂ =>
    continuous_pi fun j₂ => ?_
  exact (continuous_apply (finProdFinEquiv (j₁, j₂))).comp
    (continuous_apply (finProdFinEquiv (i₁, i₂)))

lemma finProdFinEquiv_symm_eq {m n : ℕ} (hn : 0 < n) (k : Fin (m * n)) :
    finProdFinEquiv.symm k =
      (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩,
       ⟨k.val % n, Nat.mod_lt _ hn⟩) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change k.val = (⟨k.val % n, _⟩ : Fin n).val + n * (⟨k.val / n, _⟩ : Fin m).val
  dsimp
  rw [Nat.add_comm]
  exact (Nat.div_add_mod k.val n).symm

lemma matMulEquiv_diagSum {m₁ m₂ n : ℕ} (a : Mat m₁ (Mat n A)) (b : Mat m₂ (Mat n A)) :
    matMulEquiv (m₁ + m₂) n (diagSum a b) =
      castMat (Nat.add_mul m₁ m₂ n).symm (diagSum (matMulEquiv m₁ n a) (matMulEquiv m₂ n b)) := by
  ext i j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 (by simpa using i)
  · simp only [matMulEquiv_apply, castMat_apply]
    rw [finProdFinEquiv_symm_eq hn i, finProdFinEquiv_symm_eq hn j]
    by_cases hi : i.val < m₁ * n <;> by_cases hj : j.val < m₁ * n
    · have hi' : i.val / n < m₁ := (Nat.div_lt_iff_lt_mul hn).mpr hi
      have hj' : j.val / n < m₁ := (Nat.div_lt_iff_lt_mul hn).mpr hj
      have h1 : (⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩ : Fin (m₁ + m₂)) =
          Fin.castAdd m₂ ⟨i.val / n, hi'⟩ := rfl
      have h2 : (⟨j.val / n, (Nat.div_lt_iff_lt_mul hn).mpr j.isLt⟩ : Fin (m₁ + m₂)) =
          Fin.castAdd m₂ ⟨j.val / n, hj'⟩ := rfl
      have h3 : finCongr (Nat.add_mul m₁ m₂ n).symm.symm i =
          Fin.castAdd (m₂ * n) ⟨i.val, hi⟩ := rfl
      have h4 : finCongr (Nat.add_mul m₁ m₂ n).symm.symm j =
          Fin.castAdd (m₂ * n) ⟨j.val, hj⟩ := rfl
      rw [h1, h2, h3, h4, diagSum_apply_castAdd, diagSum_apply_castAdd,
        matMulEquiv_apply, finProdFinEquiv_symm_eq hn, finProdFinEquiv_symm_eq hn]
    · have hi' : i.val / n < m₁ := (Nat.div_lt_iff_lt_mul hn).mpr hi
      have hj_ge : m₁ * n ≤ j.val := Nat.le_of_not_lt hj
      have hj' : m₁ ≤ j.val / n := (Nat.le_div_iff_mul_le hn).mpr hj_ge
      have h1 : (⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩ : Fin (m₁ + m₂)) =
          Fin.castAdd m₂ ⟨i.val / n, hi'⟩ := rfl
      have h2 : (⟨j.val / n, (Nat.div_lt_iff_lt_mul hn).mpr j.isLt⟩ : Fin (m₁ + m₂)) =
          Fin.natAdd m₁ ⟨j.val / n - m₁, by
            have := (Nat.div_lt_iff_lt_mul hn).mpr j.isLt; omega⟩ := by ext; simp; omega
      have h3 : finCongr (Nat.add_mul m₁ m₂ n).symm.symm i =
          Fin.castAdd (m₂ * n) ⟨i.val, hi⟩ := rfl
      have h4 : finCongr (Nat.add_mul m₁ m₂ n).symm.symm j =
          Fin.natAdd (m₁ * n) ⟨j.val - m₁ * n, Nat.sub_lt_left_of_lt_add hj_ge (by simpa only [Nat.add_mul] using j.isLt)⟩ := by
        ext; simp; omega
      rw [h1, h2, h3, h4, diagSum_apply_castAdd_natAdd, diagSum_apply_castAdd_natAdd]
      rfl
    · have hi_ge : m₁ * n ≤ i.val := Nat.le_of_not_lt hi
      have hi' : m₁ ≤ i.val / n := (Nat.le_div_iff_mul_le hn).mpr hi_ge
      have hj' : j.val / n < m₁ := (Nat.div_lt_iff_lt_mul hn).mpr hj
      have h1 : (⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩ : Fin (m₁ + m₂)) =
          Fin.natAdd m₁ ⟨i.val / n - m₁, by
            have := (Nat.div_lt_iff_lt_mul hn).mpr i.isLt; omega⟩ := by ext; simp; omega
      have h2 : (⟨j.val / n, (Nat.div_lt_iff_lt_mul hn).mpr j.isLt⟩ : Fin (m₁ + m₂)) =
          Fin.castAdd m₂ ⟨j.val / n, hj'⟩ := rfl
      have h3 : finCongr (Nat.add_mul m₁ m₂ n).symm.symm i =
          Fin.natAdd (m₁ * n) ⟨i.val - m₁ * n, Nat.sub_lt_left_of_lt_add hi_ge (by simpa only [Nat.add_mul] using i.isLt)⟩ := by
        ext; simp; omega
      have h4 : finCongr (Nat.add_mul m₁ m₂ n).symm.symm j =
          Fin.castAdd (m₂ * n) ⟨j.val, hj⟩ := rfl
      rw [h1, h2, h3, h4, diagSum_apply_natAdd_castAdd, diagSum_apply_natAdd_castAdd]
      rfl
    · have hi_ge : m₁ * n ≤ i.val := Nat.le_of_not_lt hi
      have hj_ge : m₁ * n ≤ j.val := Nat.le_of_not_lt hj
      have hi' : m₁ ≤ i.val / n := (Nat.le_div_iff_mul_le hn).mpr hi_ge
      have hj' : m₁ ≤ j.val / n := (Nat.le_div_iff_mul_le hn).mpr hj_ge
      have h1 : (⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩ : Fin (m₁ + m₂)) =
          Fin.natAdd m₁ ⟨i.val / n - m₁, by have := (Nat.div_lt_iff_lt_mul hn).mpr i.isLt; omega⟩ := by ext; simp; omega
      have h2 : (⟨j.val / n, (Nat.div_lt_iff_lt_mul hn).mpr j.isLt⟩ : Fin (m₁ + m₂)) =
          Fin.natAdd m₁ ⟨j.val / n - m₁, by
            have := (Nat.div_lt_iff_lt_mul hn).mpr j.isLt; omega⟩ := by ext; simp; omega
      have h3 : finCongr (Nat.add_mul m₁ m₂ n).symm.symm i =
          Fin.natAdd (m₁ * n) ⟨i.val - m₁ * n, Nat.sub_lt_left_of_lt_add hi_ge (by simpa only [Nat.add_mul] using i.isLt)⟩ := by
        ext; simp; omega
      have h4 : finCongr (Nat.add_mul m₁ m₂ n).symm.symm j =
          Fin.natAdd (m₁ * n) ⟨j.val - m₁ * n, Nat.sub_lt_left_of_lt_add hj_ge (by simpa only [Nat.add_mul] using j.isLt)⟩ := by
        ext; simp; omega
      rw [h1, h2, h3, h4, diagSum_apply_natAdd, diagSum_apply_natAdd,
        matMulEquiv_apply, finProdFinEquiv_symm_eq hn, finProdFinEquiv_symm_eq hn]
      congr 1
      · apply Fin.ext; dsimp
        have hd : i.val - m₁ * n = n * (i.val / n - m₁) + i.val % n := by
          have hdm := Nat.div_add_mod i.val n
          have hle : n * m₁ ≤ n * (i.val / n) := Nat.mul_le_mul_left n hi'
          rw [Nat.mul_sub, Nat.mul_comm m₁ n]; omega
        rw [hd, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), add_zero]
      · apply Fin.ext; dsimp
        have hd : j.val - m₁ * n = n * (j.val / n - m₁) + j.val % n := by
          have hdm := Nat.div_add_mod j.val n
          have hle : n * m₁ ≤ n * (j.val / n) := Nat.mul_le_mul_left n hj'
          rw [Nat.mul_sub, Nat.mul_comm m₁ n]; omega
        rw [hd, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), add_zero]
      · apply Fin.ext; dsimp
        have hd : i.val - m₁ * n = n * (i.val / n - m₁) + i.val % n := by
          have hdm := Nat.div_add_mod i.val n
          have hle : n * m₁ ≤ n * (i.val / n) := Nat.mul_le_mul_left n hi'
          rw [Nat.mul_sub, Nat.mul_comm m₁ n]; omega
        rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)]
      · apply Fin.ext; dsimp
        have hd : j.val - m₁ * n = n * (j.val / n - m₁) + j.val % n := by
          have hdm := Nat.div_add_mod j.val n
          have hle : n * m₁ ≤ n * (j.val / n) := Nat.mul_le_mul_left n hj'
          rw [Nat.mul_sub, Nat.mul_comm m₁ n]; omega
        rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)]

end DiagSumProps

section Rotation
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Standard rotation matrix `[[c·1, -s·1], [s·1, c·1]]` in `Mat (n + n) A`. -/
noncomputable def rotMat (n : ℕ) (θ : ℝ) : Mat (n + n) A :=
  (Matrix.fromBlocks
    (((Real.cos θ : ℝ) : ℂ) • (1 : Mat n A))
    (-(((Real.sin θ : ℝ) : ℂ) • (1 : Mat n A)))
    (((Real.sin θ : ℝ) : ℂ) • (1 : Mat n A))
    (((Real.cos θ : ℝ) : ℂ) • (1 : Mat n A))).reindex finSumFinEquiv finSumFinEquiv

lemma rotMat_mem_unitary (n : ℕ) (θ : ℝ) : rotMat (A := A) n θ ∈ unitary (Mat (n + n) A) := by
  have hcs : ((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) +
      ((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ) = 1 := by
    norm_cast
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  have hmul : ∀ (c s : ℂ), c * c + s * s = 1 →
      Matrix.fromBlocks (c • (1 : Mat n A)) (-(s • (1 : Mat n A)))
        (s • (1 : Mat n A)) (c • (1 : Mat n A)) *
      Matrix.fromBlocks (c • (1 : Mat n A)) (s • (1 : Mat n A))
        (-(s • (1 : Mat n A))) (c • (1 : Mat n A)) = 1 := by
    intro c s h
    rw [Matrix.fromBlocks_multiply]
    have h11 : c • (1 : Mat n A) * (c • 1) + -(s • 1) * -(s • 1) = 1 := by
      simp [smul_smul, ← add_smul, h]
    have h12 : c • (1 : Mat n A) * (s • 1) + -(s • 1) * (c • 1) = 0 := by
      simp [smul_smul, mul_comm c s]
    have h21 : s • (1 : Mat n A) * (c • 1) + c • 1 * -(s • 1) = 0 := by
      simp [smul_smul, mul_comm s c]
    have h22 : s • (1 : Mat n A) * (s • 1) + c • 1 * (c • 1) = 1 := by
      simp [smul_smul, ← add_smul, add_comm, h]
    rw [h11, h12, h21, h22, Matrix.fromBlocks_one]
  have hstar : star (rotMat (A := A) n θ) =
      (Matrix.fromBlocks
        (((Real.cos θ : ℝ) : ℂ) • (1 : Mat n A))
        (((Real.sin θ : ℝ) : ℂ) • (1 : Mat n A))
        (-(((Real.sin θ : ℝ) : ℂ) • (1 : Mat n A)))
        (((Real.cos θ : ℝ) : ℂ) • (1 : Mat n A))).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    have hsm : ∀ (r : ℝ) (p q : Fin n),
        star ((((r : ℝ) : ℂ) • (1 : Mat n A)) q p) = (((r : ℝ) : ℂ) • (1 : Mat n A)) p q := by
      intro r p q
      by_cases hpq : p = q
      · subst hpq
        rw [Matrix.smul_apply, Matrix.one_apply_eq, star_smul, star_one,
          Complex.star_def, Complex.conj_ofReal]
      · rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hpq), Matrix.smul_apply,
          Matrix.one_apply_ne hpq, smul_zero, star_zero]
    cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
      simp only [rotMat, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, h1, h2,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, star_neg, hsm]
  rw [Unitary.mem_iff, hstar, rotMat, reindex_finSumFinEquiv_mul, reindex_finSumFinEquiv_mul]
  constructor
  · have h' := hmul ((Real.cos θ : ℝ) : ℂ) (-((Real.sin θ : ℝ) : ℂ)) (by simpa using hcs)
    simp only [neg_smul, neg_neg] at h'
    rw [h', reindex_finSumFinEquiv_one]
  · rw [hmul _ _ hcs, reindex_finSumFinEquiv_one]

/-- Continuous rotation path `t ↦ rotMat n (πt/2)` in `unitary (Mat (n + n) A)`. -/
noncomputable def rotPath (n : ℕ) (t : unitInterval) : unitary (Mat (n + n) A) :=
  ⟨rotMat n (Real.pi / 2 * (t : ℝ)), rotMat_mem_unitary n _⟩

lemma rotPath_zero (n : ℕ) : rotPath (A := A) n 0 = 1 := by
  apply Subtype.ext
  change rotMat n (Real.pi / 2 * 0) = 1
  simp only [mul_zero, rotMat, Real.cos_zero, Real.sin_zero, Complex.ofReal_one,
    Complex.ofReal_zero, one_smul, zero_smul, neg_zero]
  rw [Matrix.fromBlocks_one, reindex_finSumFinEquiv_one]

omit [StarModule ℂ A] in
lemma rotMat_pi_div_two_conj_diagSum {n : ℕ} (a b : Mat n A) :
    rotMat n (Real.pi / 2) * diagSum a b * star (rotMat n (Real.pi / 2)) = diagSum b a := by
  have hstar : star (rotMat (A := A) n (Real.pi / 2)) =
      (Matrix.fromBlocks (0 : Mat n A) 1 (-1) 0).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
      simp only [rotMat, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
        Complex.ofReal_one, zero_smul, one_smul, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, h1, h2,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
        star_zero, star_neg, eq_comm] <;>
      split_ifs <;> simp
  have hrot : rotMat (A := A) n (Real.pi / 2) =
      (Matrix.fromBlocks (0 : Mat n A) (-1) 1 0).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
      simp [rotMat, Real.cos_pi_div_two, Real.sin_pi_div_two, Matrix.reindex_apply, h1, h2]
  rw [hstar, hrot, diagSum, diagSum, reindex_finSumFinEquiv_mul, reindex_finSumFinEquiv_mul]
  congr 1
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

lemma rotPath_one_conj_diagSum {n : ℕ} (a b : Mat n A) :
    (rotPath (A := A) n 1 : Mat (n + n) A) * diagSum a b *
      star (rotPath (A := A) n 1 : Mat (n + n) A) = diagSum b a := by
  change rotMat n (Real.pi / 2 * 1) * diagSum a b * star (rotMat n (Real.pi / 2 * 1)) = diagSum b a
  rw [mul_one]
  exact rotMat_pi_div_two_conj_diagSum a b

lemma continuous_rotPath [TopologicalSpace A] [ContinuousSMul ℂ A] [ContinuousNeg A] (n : ℕ) :
    Continuous (rotPath (A := A) n) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hc : Continuous fun t : unitInterval =>
      ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
  have hs : Continuous fun t : unitInterval =>
      ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
  cases h1 : finSumFinEquiv.symm i with
  | inl i₁ =>
    cases h2 : finSumFinEquiv.symm j with
    | inl j₁ =>
      exact (hc.smul (continuous_const (y := (1 : Mat n A) i₁ j₁))).congr fun t => by
        simp [rotMat, Matrix.reindex_apply, h1, h2]
    | inr j₂ =>
      exact ((hs.smul (continuous_const (y := (1 : Mat n A) i₁ j₂))).neg).congr fun t => by
        simp [rotMat, Matrix.reindex_apply, h1, h2]
  | inr i₂ =>
    cases h2 : finSumFinEquiv.symm j with
    | inl j₁ =>
      exact (hs.smul (continuous_const (y := (1 : Mat n A) i₂ j₁))).congr fun t => by
        simp [rotMat, Matrix.reindex_apply, h1, h2]
    | inr j₂ =>
      exact (hc.smul (continuous_const (y := (1 : Mat n A) i₂ j₂))).congr fun t => by
        simp [rotMat, Matrix.reindex_apply, h1, h2]

/-- Whitehead's lemma: `u ⊕ u⁻¹` lies in the path component of `1` in `unitary (Mat (n + n) A)`. -/
theorem whitehead_joined [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
    [ContinuousSMul ℂ A] {n : ℕ} (u : unitary (Mat n A)) :
    Joined (unitaryDiagSum u u⁻¹) (1 : unitary (Mat (n + n) A)) := by
  have hcont_inv : Continuous (fun t : unitInterval => (rotPath (A := A) n t)⁻¹) :=
    Continuous.subtype_mk
      (continuous_star.comp (continuous_subtype_val.comp (continuous_rotPath n))) _
  refine ⟨{
    toFun := fun t => unitaryDiagSum u 1 * rotPath n t * unitaryDiagSum 1 u⁻¹ * (rotPath n t)⁻¹
    continuous_toFun :=
      ((continuous_const.mul (continuous_rotPath n)).mul continuous_const).mul hcont_inv
    source' := by
      simp [rotPath_zero, ← unitaryDiagSum_mul]
    target' := by
      apply Subtype.ext
      simp only [Submonoid.coe_mul, coe_unitaryDiagSum, OneMemClass.coe_one]
      change diagSum u.1 (1 : Mat n A) * (rotPath (A := A) n 1 : Mat (n + n) A) *
            diagSum 1 (star u.1) * star (rotPath (A := A) n 1 : Mat (n + n) A) =
          (1 : Mat (n + n) A)
      rw [show diagSum u.1 (1 : Mat n A) * (rotPath (A := A) n 1 : Mat (n + n) A) *
            diagSum 1 (star u.1) * star (rotPath (A := A) n 1 : Mat (n + n) A) =
          diagSum u.1 1 * ((rotPath (A := A) n 1 : Mat (n + n) A) * diagSum 1 (star u.1) *
            star (rotPath (A := A) n 1 : Mat (n + n) A)) by simp only [mul_assoc]]
      rw [rotPath_one_conj_diagSum, ← diagSum_mul, (Unitary.mem_iff.mp u.2).2, one_mul, diagSum_one] }⟩

/-- Conjugating `u ⊕ v` to `v ⊕ u` in `unitary (Mat (n + n) A)` by the rotation path. -/
theorem unitaryDiagSum_comm_joined [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
    [ContinuousSMul ℂ A] {n : ℕ} (u v : unitary (Mat n A)) :
    Joined (unitaryDiagSum u v) (unitaryDiagSum v u) := by
  have hcont_inv : Continuous (fun t : unitInterval => (rotPath (A := A) n t)⁻¹) :=
    Continuous.subtype_mk
      (continuous_star.comp (continuous_subtype_val.comp (continuous_rotPath n))) _
  refine ⟨{
    toFun := fun t => rotPath n t * unitaryDiagSum u v * (rotPath n t)⁻¹
    continuous_toFun := ((continuous_rotPath n).mul continuous_const).mul hcont_inv
    source' := by simp [rotPath_zero]
    target' := by
      apply Subtype.ext
      change (rotPath (A := A) n 1 : Mat (n + n) A) * diagSum u.1 v.1 *
        star (rotPath (A := A) n 1 : Mat (n + n) A) =
        diagSum v.1 u.1
      exact rotPath_one_conj_diagSum u.1 v.1 }⟩

/-- `u * v ⊕ 1` is joined by a continuous path to `u ⊕ v` in `unitary (Mat (n + n) A)`. -/
theorem unitaryDiagSum_mul_one_joined [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
    [ContinuousSMul ℂ A] {n : ℕ} (u v : unitary (Mat n A)) :
    Joined (unitaryDiagSum (u * v) (1 : unitary (Mat n A))) (unitaryDiagSum u v) := by
  have h1 : unitaryDiagSum (u * v) (1 : unitary (Mat n A)) =
      unitaryDiagSum u 1 * unitaryDiagSum v 1 := by
    rw [← unitaryDiagSum_mul, mul_one]
  have h2 : unitaryDiagSum u v = unitaryDiagSum u 1 * unitaryDiagSum 1 v := by
    rw [← unitaryDiagSum_mul, mul_one, one_mul]
  rw [h1, h2]
  obtain ⟨γ⟩ := unitaryDiagSum_comm_joined v (1 : unitary (Mat n A))
  exact ⟨{
    toFun := fun t => unitaryDiagSum u 1 * γ t
    continuous_toFun := continuous_const.mul γ.continuous
    source' := by simp
    target' := by simp }⟩

end Rotation

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
