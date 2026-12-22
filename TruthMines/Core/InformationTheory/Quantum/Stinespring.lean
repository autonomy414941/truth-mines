module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TruthMines.Core.InformationTheory.Quantum.ChoiKraus

/-!
# Stinespring Dilation Theorem and Complementary Quantum Channels

Shared formalization of Stinespring's dilation theorem for finite-dimensional quantum channels
under the `quantum-many-body-info` Core track:
- `IsIsometryMatrix V` (`Vᴴ * V = 1`), direct Stinespring map `stinespringSuperop V`
  (`X ↦ Tr_E(V X Vᴴ)`), complementary map `complementarySuperop V` (`X ↦ Tr_B(V X Vᴴ)`), and exact
  correspondence with slice Kraus operators;
- **Stinespring Dilation of Completely Positive Maps (Stinespring 1955)**:
  `isCompletelyPositive_iff_exists_stinespring` characterizing completely positive linear maps
  `M_ι(ℂ) → M_κ(ℂ)` via `Φ X = Tr_E(V X Vᴴ)` for `V : Matrix (κ × Fin r) ι ℂ` (`r ≤ |ι| * |κ|`);
- **Isometric Stinespring Characterization of CPTP Maps**:
  `isCPTP_iff_exists_isometry_stinespring` showing that a linear map is completely positive and
  trace-preserving if and only if it admits an isometric dilation `V : Matrix (κ × Fin r) ι ℂ` with
  `Vᴴ * V = 1` (`r ≤ |ι| * |κ|`);
- **Square-Unitary Environment Dilation**: every square channel `Φ : QuantumChannel ι ι` dilates to
  `U ∈ Matrix.unitaryGroup (ι × Fin (r + 1)) ℂ` interacting with a pure environment state
  `|0⟩⟨0|` (`Φ X = Tr_E(U (X ⊗ |0⟩⟨0|) Uᴴ)`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder

namespace TruthMines.Core.InformationTheory.Quantum

section IsometricStinespring

variable {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]

/-- A complex rectangular matrix `V : Matrix α ι ℂ` is an isometry if `Vᴴ * V = 1`. -/
def IsIsometryMatrix {α : Type*} [Fintype α] [DecidableEq ι] (V : Matrix α ι ℂ) : Prop :=
  Vᴴ * V = 1

/-- Stinespring dilation superoperator `X ↦ Tr_E(V X Vᴴ)`. -/
def stinespringSuperop (V : Matrix (κ × ε) ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ :=
  partialTraceRightLin.comp (krausSuperop (fun _ : Unit => V))

/-- Complementary Stinespring superoperator `X ↦ Tr_B(V X Vᴴ)` into the environment `M_ε(ℂ)`. -/
def complementarySuperop (V : Matrix (κ × ε) ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ε ε ℂ :=
  partialTraceLeftLin.comp (krausSuperop (fun _ : Unit => V))

omit [Fintype κ] in
@[simp]
theorem stinespringSuperop_apply (V : Matrix (κ × ε) ι ℂ) (X : Matrix ι ι ℂ) :
    stinespringSuperop V X = partialTraceRight (V * X * Vᴴ) := by
  simp [stinespringSuperop]

omit [Fintype ε] in
@[simp]
theorem complementarySuperop_apply (V : Matrix (κ × ε) ι ℂ) (X : Matrix ι ι ℂ) :
    complementarySuperop V X = partialTraceLeft (V * X * Vᴴ) := by
  simp [complementarySuperop]

/-- Environment-slice Kraus operators `K_e(k, i) = V((k, e), i)` of a dilation matrix `V`. -/
def stinespringKraus (V : Matrix (κ × ε) ι ℂ) (e : ε) : Matrix κ ι ℂ :=
  Matrix.of fun k i => V (k, e) i

/-- Assemble an `ε`-indexed Kraus family `K : ε → Matrix κ ι ℂ` into a Stinespring matrix
`V((k, e), i) = K_e(k, i)`. -/
def krausToStinespringMatrix (K : ε → Matrix κ ι ℂ) : Matrix (κ × ε) ι ℂ :=
  Matrix.of fun p i => K p.2 p.1 i

omit [Fintype ι] [Fintype κ] [Fintype ε] in
@[simp]
theorem stinespringKraus_krausToStinespringMatrix (K : ε → Matrix κ ι ℂ) :
    stinespringKraus (krausToStinespringMatrix K) = K := by
  ext e k i
  rfl

omit [Fintype κ] in
theorem stinespringSuperop_eq_krausSuperop (V : Matrix (κ × ε) ι ℂ) :
    stinespringSuperop V = krausSuperop (stinespringKraus V) := by
  ext X k₁ k₂
  simp only [stinespringSuperop_apply, partialTraceRight_apply, krausSuperop_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringKraus,
    Matrix.of_apply]

omit [Fintype ι] in
theorem sum_conjTranspose_mul_stinespringKraus (V : Matrix (κ × ε) ι ℂ) :
    ∑ e : ε, (stinespringKraus V e)ᴴ * stinespringKraus V e = Vᴴ * V := by
  ext i₁ i₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringKraus,
    Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem isCompletelyPositive_stinespringSuperop (V : Matrix (κ × ε) ι ℂ) :
    IsCompletelyPositive (stinespringSuperop V) := by
  rw [stinespringSuperop_eq_krausSuperop]
  exact isCompletelyPositive_krausSuperop (stinespringKraus V)

theorem isCompletelyPositive_complementarySuperop (V : Matrix (κ × ε) ι ℂ) :
    IsCompletelyPositive (complementarySuperop V) := by
  let K : κ → Matrix ε ι ℂ := fun k => Matrix.of fun e i => V (k, e) i
  have hEq : complementarySuperop V = krausSuperop K := by
    ext X e₁ e₂
    simp [complementarySuperop_apply, partialTraceLeft_apply, krausSuperop_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K]
  rw [hEq]
  exact isCompletelyPositive_krausSuperop K

theorem isTracePreserving_stinespringSuperop_iff [DecidableEq ι] (V : Matrix (κ × ε) ι ℂ) :
    IsTracePreserving (stinespringSuperop V) ↔ IsIsometryMatrix V := by
  rw [stinespringSuperop_eq_krausSuperop, isTracePreserving_krausSuperop_iff,
    sum_conjTranspose_mul_stinespringKraus, IsIsometryMatrix]

/-- Direct CPTP quantum channel `X ↦ Tr_E(V X Vᴴ)` induced by a Stinespring isometry `V`. -/
def QuantumChannel.ofStinespring [DecidableEq ι] (V : Matrix (κ × ε) ι ℂ)
    (hV : IsIsometryMatrix V) : QuantumChannel ι κ where
  map := stinespringSuperop V
  cp := isCompletelyPositive_stinespringSuperop V
  tp := (isTracePreserving_stinespringSuperop_iff V).mpr hV

/-- Complementary CPTP quantum channel `X ↦ Tr_B(V X Vᴴ)` into the environment `M_ε(ℂ)`. -/
def QuantumChannel.complementaryOfStinespring [DecidableEq ι] (V : Matrix (κ × ε) ι ℂ)
    (hV : IsIsometryMatrix V) : QuantumChannel ι ε where
  map := complementarySuperop V
  cp := isCompletelyPositive_complementarySuperop V
  tp := fun X => by
    rw [complementarySuperop_apply, trace_partialTraceLeft, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, hV, one_mul]

/-- **Stinespring Representation for Completely Positive Maps (Stinespring 1955)**:
`Φ : M_ι(ℂ) → M_κ(ℂ)` is completely positive if and only if `Φ(X) = Tr_E(V X Vᴴ)` for some
environment `Fin r` with `r ≤ |ι| * |κ|` and linear operator `V : Matrix (κ × Fin r) ι ℂ`. -/
theorem isCompletelyPositive_iff_exists_stinespring
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    IsCompletelyPositive Φ ↔
      ∃ (r : ℕ) (V : Matrix (κ × Fin r) ι ℂ),
        r ≤ Fintype.card ι * Fintype.card κ ∧
          ∀ X, Φ X = partialTraceRight (V * X * Vᴴ) := by
  rw [isCompletelyPositive_iff_exists_kraus]
  constructor
  · rintro ⟨r, K, hr, hK⟩
    refine ⟨r, krausToStinespringMatrix K, hr, fun X => ?_⟩
    have hEq : stinespringSuperop (krausToStinespringMatrix K) = krausSuperop K := by
      rw [stinespringSuperop_eq_krausSuperop, stinespringKraus_krausToStinespringMatrix]
    rw [hK X, ← krausSuperop_apply, ← hEq, stinespringSuperop_apply]
  · rintro ⟨r, V, hr, hV⟩
    refine ⟨r, stinespringKraus V, hr, fun X => ?_⟩
    rw [hV X, ← stinespringSuperop_apply, stinespringSuperop_eq_krausSuperop, krausSuperop_apply]

/-- **Stinespring Dilation Theorem for CPTP Channels (Stinespring 1955)**:
`Φ : M_ι(ℂ) → M_κ(ℂ)` is completely positive and trace-preserving if and only if there exist an
environment `Fin r` (`r ≤ |ι| * |κ|`) and an isometry `V : Matrix (κ × Fin r) ι ℂ` (`Vᴴ * V = 1`)
such that `Φ(X) = Tr_E(V X Vᴴ)` for all `X`. -/
theorem isCPTP_iff_exists_isometry_stinespring [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    (IsCompletelyPositive Φ ∧ IsTracePreserving Φ) ↔
      ∃ (r : ℕ) (V : Matrix (κ × Fin r) ι ℂ),
        r ≤ Fintype.card ι * Fintype.card κ ∧
          IsIsometryMatrix V ∧
          ∀ X, Φ X = partialTraceRight (V * X * Vᴴ) := by
  constructor
  · rintro ⟨hCP, hTP⟩
    obtain ⟨r, V, hr, hV⟩ := (isCompletelyPositive_iff_exists_stinespring Φ).mp hCP
    have hEq : Φ = stinespringSuperop V := by
      ext X k₁ k₂
      rw [hV X, stinespringSuperop_apply]
    rw [hEq, isTracePreserving_stinespringSuperop_iff] at hTP
    exact ⟨r, V, hr, hTP, hV⟩
  · rintro ⟨r, V, _, hIso, hV⟩
    have hEq : Φ = stinespringSuperop V := by
      ext X k₁ k₂
      rw [hV X, stinespringSuperop_apply]
    rw [hEq]
    exact ⟨isCompletelyPositive_stinespringSuperop V,
      (isTracePreserving_stinespringSuperop_iff V).mpr hIso⟩

end IsometricStinespring

/-! ## Square-unitary environment dilation -/

section UnitaryStinespring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Square-Unitary Environment Stinespring Dilation**:
Every quantum channel `Φ : QuantumChannel ι ι` dilates to a square unitary interaction
`U ∈ Matrix.unitaryGroup (ι × Fin (r + 1)) ℂ` (`r ≤ |ι|²`) with a pure initial environment state
`|0⟩⟨0|`, satisfying `Φ(X) = Tr_E(U (X ⊗ |0⟩⟨0|) Uᴴ)` for every `X : Matrix ι ι ℂ`. -/
theorem QuantumChannel.exists_unitary_dilation (Φ : QuantumChannel ι ι) :
    ∃ (r : ℕ) (U : Matrix (ι × Fin (r + 1)) (ι × Fin (r + 1)) ℂ),
      r ≤ Fintype.card ι * Fintype.card ι ∧
      U ∈ Matrix.unitaryGroup (ι × Fin (r + 1)) ℂ ∧
      ∀ X : Matrix ι ι ℂ,
        Φ X =
          partialTraceRight
            (U * (X ⊗ₖ (DensityMatrix.pureBasis (0 : Fin (r + 1))).mat) * Uᴴ) := by
  obtain ⟨r, V₀, hr, hIso₀, hV₀⟩ :=
    (isCPTP_iff_exists_isometry_stinespring Φ.map).mp ⟨Φ.cp, Φ.tp⟩
  let V : Matrix (ι × Fin (r + 1)) ι ℂ :=
    Matrix.of fun p i => Fin.cases 0 (fun t => V₀ (p.1, t) i) p.2
  have hIso : Vᴴ * V = 1 := by
    ext i₁ i₂
    calc (Vᴴ * V) i₁ i₂
        = ∑ p : ι × Fin (r + 1), star (V p i₁) * V p i₂ := by simp [Matrix.mul_apply]
      _ = ∑ k : ι, ∑ t : Fin (r + 1), star (V (k, t) i₁) * V (k, t) i₂ := by
          rw [Fintype.sum_prod_type]
      _ = ∑ k : ι, ∑ s : Fin r, star (V₀ (k, s) i₁) * V₀ (k, s) i₂ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Fin.sum_univ_succ]
          simp [V]
      _ = (V₀ᴴ * V₀) i₁ i₂ := by
          symm
          simp [Matrix.mul_apply, Fintype.sum_prod_type]
      _ = (1 : Matrix ι ι ℂ) i₁ i₂ := by rw [hIso₀]
  let toE : (ι × Fin (r + 1) → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (ι × Fin (r + 1)) :=
    (EuclideanSpace.equiv (ι × Fin (r + 1)) ℂ).symm.toLinearEquiv
  let v : ι × Fin (r + 1) → EuclideanSpace ℂ (ι × Fin (r + 1)) := fun q => toE (fun p => V p q.1)
  let s : Set (ι × Fin (r + 1)) := {q | q.2 = 0}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro x y
    have hxy : (x = y) ↔ (x.1.1 = y.1.1) := by
      constructor
      · intro h; exact congrArg (fun z : s => z.1.1) h
      · intro h
        apply Subtype.ext
        apply Prod.ext h
        have hx2 : x.1.2 = 0 := x.2
        have hy2 : y.1.2 = 0 := y.2
        exact hx2.trans hy2.symm
    have hinner :
        inner ℂ (s.domRestrict v x) (s.domRestrict v y) = (Vᴴ * V) x.1.1 y.1.1 := by
      rw [PiLp.inner_apply]
      simp only [Set.domRestrict_apply, RCLike.inner_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hinner, hIso, Matrix.one_apply]
    by_cases h1 : x = y
    · have h2 : x.1.1 = y.1.1 := hxy.mp h1
      rw [ite_eq_left h2, ite_eq_left h1]
    · have h2 : x.1.1 ≠ y.1.1 := fun h => h1 (hxy.mpr h)
      rw [ite_eq_right h2, ite_eq_right h1]
  have hcard :
      Module.finrank ℂ (EuclideanSpace ℂ (ι × Fin (r + 1))) = Fintype.card (ι × Fin (r + 1)) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (ι × Fin (r + 1)) (ι × Fin (r + 1)) ℂ := Matrix.of fun p q => (b q) p
  have hU_left : Uᴴ * U = 1 := by
    ext q₁ q₂
    have ho : inner ℂ (b q₁) (b q₂) = if q₁ = q₂ then (1 : ℂ) else 0 :=
      orthonormal_iff_ite.mp b.orthonormal q₁ q₂
    rw [PiLp.inner_apply] at ho
    rw [Matrix.one_apply, ← ho]
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      RCLike.inner_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hU_mem : U ∈ Matrix.unitaryGroup (ι × Fin (r + 1)) ℂ :=
    (Matrix.mem_unitaryGroup_iff').mpr hU_left
  have hUV : ∀ (p : ι × Fin (r + 1)) (i : ι), U p (i, 0) = V p i := by
    intro p i
    have hbi : b (i, 0) = v (i, 0) := hb (i, 0) rfl
    change (b (i, 0)) p = V p i
    rw [hbi]
    rfl
  refine ⟨r, U, hr, hU_mem, fun X => ?_⟩
  have hconj :
      U * (X ⊗ₖ (DensityMatrix.pureBasis (0 : Fin (r + 1))).mat) * Uᴴ = V * X * Vᴴ := by
    ext p₁ p₂
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, DensityMatrix.pureBasis, DensityMatrix.pureVec,
      Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [↓reduceIte, star_one, mul_one, hUV p₂ i₂]
      congr 1
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · simp [hUV p₁ i₁]
      · intro t₁ _ ht₁; simp [ht₁]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    · intro t₂ _ ht₂; simp [ht₂]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hpt : partialTraceRight (V * X * Vᴴ) = partialTraceRight (V₀ * X * V₀ᴴ) := by
    ext i₁ i₂
    simp only [partialTraceRight_apply]
    rw [Fin.sum_univ_succ]
    have h0 : (V * X * Vᴴ) (i₁, 0) (i₂, 0) = 0 := by
      simp [Matrix.mul_apply, V]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Matrix.mul_apply, V]
  rw [hconj, hpt, ← hV₀ X, QuantumChannel.map_apply]

end UnitaryStinespring

end TruthMines.Core.InformationTheory.Quantum
