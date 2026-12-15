import TruthMines.AbsolutePPTSeparability.CubeRootGadget
import TruthMines.AbsolutePPTSeparability.CurvedBoundaryStates
import TruthMines.AbsolutePPTSeparability.SchmidtHadamard

/-!
# Constructive Separability Across Singular-PT and Bell Orbits of Curved APPT States

Proves explicit product-projector separability (`IsSeparableState`) in **every** bipartite dimension
`2 ≤ m ≤ n` (`0 < b`, `0 ≤ δ ≤ b`) across two continuous unitary orbit families of the curved
determinantal APPT boundary state `curvedDiagState hm hn b δ` (whose rational slice
`(b, δ) = (1, 1 / 4)` strictly escapes `conv(P_{m,n} ∪ BALL_{m,n})` by `ConvexHullEscape.lean`):

1. **`curvedSingularPTOrbit_isSeparableState`**: for all local unitaries `UA ∈ U(m)`, `UB ∈ U(n)`,
   the global unitary conjugate `singularPTUnitary hm hmn UA UB` mapping the minimal eigenvector to
   `u₀ ⊗ v₀` and maximal eigenvector to `(u₀ ⊗ v₁ - u₁ ⊗ v₀) / √2` (where the partial transpose has
   an exact zero eigenvalue) is constructively `IsSeparableState` with zero slack.
2. **`curvedBellOrbit_isSeparableState`**: for all local unitaries `UA ∈ U(m)`, `UB ∈ U(n)`, the
   global unitary conjugate `bellOrbitUnitary hm hn UA UB` mapping the extremal eigenvectors to the
   shared-Schmidt Bell pair `(u₀ ⊗ v₀ ∓ u₁ ⊗ v₁) / √2` is constructively `IsSeparableState` with
   positive slack `(√b - √δ)^2 / 2`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Tensor product of local matrices `UA ⊗ UB` on `Fin m × Fin n`. -/
def tensorMatrix {m n : ℕ} (UA : Matrix (Fin m) (Fin m) ℂ) (UB : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of fun p q => UA p.1 q.1 * UB p.2 q.2

theorem tensorMatrix_mem_unitaryGroup {m n : ℕ}
    {UA : Matrix (Fin m) (Fin m) ℂ} (hUA : UA ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {UB : Matrix (Fin n) (Fin n) ℂ} (hUB : UB ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    tensorMatrix UA UB ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hA : UAᴴ * UA = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUA)
  have hB : UBᴴ * UB = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUB)
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hAi := congrFun (congrFun hA i₁) i₂
  have hBj := congrFun (congrFun hB j₁) j₂
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    tensorMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, star_mul] at hAi hBj ⊢
  rw [Fintype.sum_prod_type]
  have hfact : (∑ i : Fin m, ∑ j : Fin n,
      (star (UB j j₁) * star (UA i i₁)) * (UA i i₂ * UB j j₂)) =
      (∑ i : Fin m, star (UA i i₁) * UA i i₂) * (∑ j : Fin n, star (UB j j₁) * UB j j₂) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfact, hAi, hBj]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

theorem one_eq_sum_local_productProj {m n : ℕ}
    {UA : Matrix (Fin m) (Fin m) ℂ} (hUA : UA ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {UB : Matrix (Fin n) (Fin n) ℂ} (hUB : UB ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) =
      ∑ p : Fin m × Fin n, productProj (fun i => UA i p.1) (fun j => UB j p.2) := by
  have hTU : tensorMatrix UA UB * (tensorMatrix UA UB)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp (tensorMatrix_mem_unitaryGroup hUA hUB))
  ext r s
  have hrs := congrFun (congrFun hTU r) s
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    tensorMatrix, productProj, projVec_apply, tensorVec_apply, star_mul, mul_comm,
    mul_left_comm, mul_assoc] using hrs.symm

theorem unitaryConj_isQuantumState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U ρ : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hρ : IsQuantumState ρ) :
    IsQuantumState (unitaryConj U ρ) := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · unfold unitaryConj
      simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc, hρ.1.1.eq]
    · have hquad : star x ⬝ᵥ (unitaryConj U ρ).mulVec x =
          star (Uᴴ *ᵥ x) ⬝ᵥ ρ.mulVec (Uᴴ *ᵥ x) := by
        simp [unitaryConj, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
          Matrix.mul_assoc]
      rw [hquad]
      exact hρ.1.dotProduct_mulVec_nonneg _
  · calc (unitaryConj U ρ).trace
        = ((U * ρ) * Uᴴ).trace := rfl
      _ = (Uᴴ * (U * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * ρ).trace := by rw [Matrix.mul_assoc]
      _ = ρ.trace := by rw [hUU, Matrix.one_mul]
      _ = 1 := hρ.2

theorem unitaryConj_curvedDiagState_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (b δ : ℝ) {U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) :
    let p00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let p11 : Fin m × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
    unitaryConj U (curvedDiagState hm hn b δ) =
      (((curvedTrace m n b δ)⁻¹ : ℝ) : ℂ) •
        ((b : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) +
          (2 * Real.sqrt (b * δ) : ℂ) • projVec (fun q => U q p00) -
          (b - δ : ℂ) • projVec (fun q => U q p11)) := by
  intro p00 p11
  have hp01 : p00 ≠ p11 := by
    intro h; have := congrArg (fun q : Fin m × Fin n => q.1.1) h; dsimp [p00, p11] at this; omega
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  ext r s
  have hUU_rs := congrFun (congrFun hUU r) s
  simp only [unitaryConj, curvedDiagState, curvedSpectrum, div_eq_inv_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    projVec_apply, smul_eq_mul] at hUU_rs ⊢
  have hpoint : ∀ p : Fin m × Fin n,
      (curvedRawSpectrum hm hn b δ p : ℂ) =
        (b : ℂ) + (if p = p00 then (2 : ℂ) * (Real.sqrt (b * δ) : ℂ) else 0) -
          (if p = p11 then (b : ℂ) - (δ : ℂ) else 0) := by
    intro p
    unfold curvedRawSpectrum
    change ((if p = p00 then b + 2 * Real.sqrt (b * δ) else if p = p11 then δ else b : ℝ) : ℂ) = _
    by_cases h0 : p = p00
    · subst h0; simp [hp01]
    · by_cases h1 : p = p11
      · subst h1; simp [h0]
      · simp [h0, h1]
  trans (((curvedTrace m n b δ)⁻¹ : ℝ) : ℂ) *
    ∑ p : Fin m × Fin n, U r p * (curvedRawSpectrum hm hn b δ p : ℂ) * star (U s p)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by
      simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      push_cast; ring
  · congr 1
    simp_rw [hpoint]
    have hexp_sum :
        (∑ p : Fin m × Fin n,
          U r p * ((b : ℂ) + (if p = p00 then (2 : ℂ) * (Real.sqrt (b * δ) : ℂ) else 0) -
            (if p = p11 then (b : ℂ) - (δ : ℂ) else 0)) * star (U s p)) =
        (b : ℂ) * (∑ p : Fin m × Fin n, U r p * star (U s p)) +
          (∑ p : Fin m × Fin n,
            if p = p00 then (2 : ℂ) * (Real.sqrt (b * δ) : ℂ) * (U r p * star (U s p)) else 0) -
          (∑ p : Fin m × Fin n,
            if p = p11 then ((b : ℂ) - (δ : ℂ)) * (U r p * star (U s p)) else 0) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hexp_sum, hUU_rs, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp

/-- Global unitary `singularPTUnitary hm hmn UA UB` (`2 ≤ m ≤ n`) mapping column `(0, 0)` to
`(u₀ ⊗ v₁ - u₁ ⊗ v₀) / √2` and column `(1, 1)` to `u₀ ⊗ v₀`. -/
noncomputable def singularPTUnitary {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (UA : Matrix (Fin m) (Fin m) ℂ) (UB : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  have hn : 2 ≤ n := le_trans hm hmn
  let p00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p10 : Fin m × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p11 : Fin m × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let τ : Equiv.Perm (Fin m × Fin n) := (Equiv.swap p00 p11).trans (Equiv.swap p11 p10)
  tensorMatrix UA UB * schmidtHadamard hmn * permMatrix τ.symm

theorem singularPTUnitary_mem_unitaryGroup {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {UA : Matrix (Fin m) (Fin m) ℂ} (hUA : UA ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {UB : Matrix (Fin n) (Fin n) ℂ} (hUB : UB ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    singularPTUnitary hm hmn UA UB ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (tensorMatrix_mem_unitaryGroup hUA hUB)
      (schmidtHadamard_mem_unitaryGroup hmn))
    (permMatrix_mem_unitaryGroup _)

/-- **Singular-Partial-Transpose Orbit Separability on the Curved APPT Boundary**:
for all `2 ≤ m ≤ n`, `0 < b`, `0 ≤ δ ≤ b`, and all local unitaries `UA ∈ U(m)`, `UB ∈ U(n)`,
`unitaryConj (singularPTUnitary hm hmn UA UB) (curvedDiagState hm (le_trans hm hmn) b δ)` is an
explicitly separable quantum state (`IsSeparableState`). -/
theorem curvedSingularPTOrbit_isSeparableState {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hδb : δ ≤ b)
    {UA : Matrix (Fin m) (Fin m) ℂ} (hUA : UA ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {UB : Matrix (Fin n) (Fin n) ℂ} (hUB : UB ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsSeparableState
      (unitaryConj (singularPTUnitary hm hmn UA UB)
        (curvedDiagState hm (le_trans hm hmn) b δ)) := by
  have hn : 2 ≤ n := le_trans hm hmn
  let U := singularPTUnitary hm hmn UA UB
  have hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
    singularPTUnitary_mem_unitaryGroup hm hmn hUA hUB
  refine ⟨unitaryConj_isQuantumState hU (curvedDiagState_isAbsolutelyPPT hm hn hb hδ hδb).1, ?_⟩
  rw [unitaryConj_curvedDiagState_eq hm hn b δ hU]
  have hZ : 0 < curvedTrace m n b δ := curvedTrace_pos hm hn hb hδ
  refine IsSeparableCone.smul ?_ (inv_nonneg.mpr hZ.le)
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  let p00 : Fin m × Fin n := (i0, j0)
  let p01 : Fin m × Fin n := (i0, j1)
  let p10 : Fin m × Fin n := (i1, j0)
  let p11 : Fin m × Fin n := (i1, j1)
  let u : Fin m → Fin m → ℂ := fun a i => UA i a
  let v : Fin n → Fin n → ℂ := fun c j => UB j c
  let τ : Equiv.Perm (Fin m × Fin n) := (Equiv.swap p00 p11).trans (Equiv.swap p11 p10)
  have hperm_mul : ∀ (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (q r : Fin m × Fin n),
      (A * permMatrix τ.symm) q r = A q (τ r) := by
    intro A q r
    simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (τ r)]
    · simp
    · intro x _ hx
      have hne : r ≠ τ.symm x := fun h => hx (by rw [h]; simp)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcol_p00 : (fun q : Fin m × Fin n => U q p00) =
      fun q => (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (tensorVec (u i0) (v j1) q - tensorVec (u i1) (v j0) q) := by
    have hτ00 : τ p00 = p10 := by simp [τ, Equiv.swap_apply_left]
    ext q
    change ((tensorMatrix UA UB * schmidtHadamard hmn) * permMatrix τ.symm) q p00 = _
    rw [hperm_mul _ q p00, hτ00, Matrix.mul_apply]
    have hH_p10 : ∀ x : Fin m × Fin n,
        schmidtHadamard hmn x p10 =
          (if x = p01 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0) -
          (if x = p10 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0) := by
      intro x
      have hj0_lt : j0.1 < m := by dsimp [j0]; omega
      have hne : i1.1 ≠ j0.1 := by dsimp [i1, j0]; omega
      have hnot_lt : ¬ (i1.1 < j0.1) := by dsimp [i1, j0]; omega
      have het : embeddedTranspose hmn p10 = p01 := by
        unfold embeddedTranspose
        dsimp [p10, p01]
        simp only [hj0_lt, ↓reduceDIte]
        rfl
      simp [schmidtHadamard, p10, hj0_lt, hne, hnot_lt, het]
    simp_rw [hH_p10]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, tensorMatrix, Matrix.of_apply, tensorVec, u, v, p01, p10]
    ring
  have hcol_p11 : (fun q : Fin m × Fin n => U q p11) = tensorVec (u i0) (v j0) := by
    have hp00_11 : p00 ≠ p11 := by
      intro h; have := congrArg (fun r : Fin m × Fin n => r.1.1) h; dsimp [p00, p11, i0, i1] at this; omega
    have hp00_10 : p00 ≠ p10 := by
      intro h; have := congrArg (fun r : Fin m × Fin n => r.1.1) h; dsimp [p00, p10, i0, i1] at this; omega
    have hτ11 : τ p11 = p00 := by
      dsimp [τ]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp00_11 hp00_10]
    ext q
    change ((tensorMatrix UA UB * schmidtHadamard hmn) * permMatrix τ.symm) q p11 = _
    rw [hperm_mul _ q p11, hτ11, Matrix.mul_apply]
    have hH_p00 : ∀ x : Fin m × Fin n,
        schmidtHadamard hmn x p00 = if x = p00 then 1 else 0 := by
      intro x
      have hj0_lt : j0.1 < m := by dsimp [j0]; omega
      have heq : i0.1 = j0.1 := rfl
      simp [schmidtHadamard, p00, hj0_lt, heq]
    simp_rw [hH_p00]
    simp [tensorMatrix, tensorVec, u, v, p00]
  let α₀ : ℝ := Real.sqrt (Real.sqrt δ)
  let α₁ : ℝ := Real.sqrt (Real.sqrt b)
  have hpair_cone := cubeRootPair_isSeparableCone (u i0) (u i1) (v j0) (v j1) α₀ α₁ α₀ α₁
  let S_rest : Finset (Fin m × Fin n) := (Finset.univ.erase p00).erase p11
  have hrest_cone : IsSeparableCone
      ((b : ℂ) • ∑ p ∈ S_rest, productProj (u p.1) (v p.2)) :=
    (IsSeparableCone.sum S_rest _ fun p _ => IsSeparableCone.productProj _ _).smul hb.le
  have hsum_cone := hpair_cone.add hrest_cone
  suffices hmatch :
      (projVec (fun p : Fin m × Fin n =>
          ((α₀ * α₁ : ℝ) : ℂ) * tensorVec (u i0) (v j1) p -
            ((α₁ * α₀ : ℝ) : ℂ) * tensorVec (u i1) (v j0) p) +
        (((α₀ * α₀) ^ 2 : ℝ) : ℂ) • productProj (u i0) (v j0) +
        (((α₁ * α₁) ^ 2 : ℝ) : ℂ) • productProj (u i1) (v j1)) +
      ((b : ℂ) • ∑ p ∈ S_rest, productProj (u p.1) (v p.2)) =
      (b : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) +
        (2 * Real.sqrt (b * δ) : ℂ) • projVec (fun q => U q p00) -
        (b - δ : ℂ) • projVec (fun q => U q p11) by
    rwa [← hmatch]
  have ha0_sq : (α₀ * α₀) ^ 2 = δ := by
    dsimp [α₀]; rw [Real.mul_self_sqrt (Real.sqrt_nonneg δ), Real.sq_sqrt hδ]
  have ha1_sq : (α₁ * α₁) ^ 2 = b := by
    dsimp [α₁]; rw [Real.mul_self_sqrt (Real.sqrt_nonneg b), Real.sq_sqrt hb.le]
  have ha01 : α₀ * α₁ = Real.sqrt (Real.sqrt (b * δ)) := by
    dsimp [α₀, α₁]; rw [← Real.sqrt_mul (Real.sqrt_nonneg δ), ← Real.sqrt_mul hδ, mul_comm]
  have ha10 : α₁ * α₀ = Real.sqrt (Real.sqrt (b * δ)) := by rw [mul_comm, ha01]
  have hp00_11 : p00 ≠ p11 := by
    intro h; have := congrArg (fun r : Fin m × Fin n => r.1.1) h; dsimp [p00, p11, i0, i1] at this; omega
  have hmem11 : p11 ∈ (Finset.univ : Finset (Fin m × Fin n)).erase p00 :=
    Finset.mem_erase.mpr ⟨hp00_11.symm, Finset.mem_univ _⟩
  have hone_split : (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) =
      productProj (u i0) (v j0) + productProj (u i1) (v j1) +
        ∑ p ∈ S_rest, productProj (u p.1) (v p.2) := by
    rw [one_eq_sum_local_productProj hUA hUB]
    have h1 := Finset.add_sum_erase ((Finset.univ : Finset (Fin m × Fin n)).erase p00)
      (fun p => productProj (u p.1) (v p.2)) hmem11
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m × Fin n))
      (fun p => productProj (u p.1) (v p.2)) (Finset.mem_univ p00)
    dsimp [S_rest, p00, p11] at h1 h2 ⊢
    rw [← h2, ← h1]; abel
  rw [hcol_p00, hcol_p11, ha0_sq, ha1_sq, ha01, ha10, hone_split]
  ext r s
  have hstar_s2 : star (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  have hstar_t : star ((Real.sqrt (Real.sqrt (b * δ)) : ℝ) : ℂ) =
      ((Real.sqrt (Real.sqrt (b * δ)) : ℝ) : ℂ) := by simp
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    productProj, projVec_apply, star_mul, star_sub, hstar_s2, hstar_t]
  have hs2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ :=
    inv_sqrt_two_sq
  have hts : (((Real.sqrt (Real.sqrt (b * δ)) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (b * δ)) : ℝ) : ℂ)) = (Real.sqrt (b * δ) : ℂ) := by
    have : Real.sqrt (Real.sqrt (b * δ)) * Real.sqrt (Real.sqrt (b * δ)) = Real.sqrt (b * δ) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    calc ((Real.sqrt (Real.sqrt (b * δ)) : ℝ) : ℂ) * ((Real.sqrt (Real.sqrt (b * δ)) : ℝ) : ℂ)
        = ((Real.sqrt (Real.sqrt (b * δ)) * Real.sqrt (Real.sqrt (b * δ)) : ℝ) : ℂ) := by
            push_cast; rfl
      _ = (Real.sqrt (b * δ) : ℂ) := by rw [this]
  linear_combination
    (2 * (Real.sqrt (b * δ) : ℂ) *
      (tensorVec (u i0) (v j1) r - tensorVec (u i1) (v j0) r) *
      (star (tensorVec (u i0) (v j1) s) - star (tensorVec (u i1) (v j0) s))) * (-hs2) +
    ((tensorVec (u i0) (v j1) r - tensorVec (u i1) (v j0) r) *
      (star (tensorVec (u i0) (v j1) s) - star (tensorVec (u i1) (v j0) s))) * hts

end TruthMines.AbsolutePPTSeparability
