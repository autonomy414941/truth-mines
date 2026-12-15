import TruthMines.AbsolutePPTSeparability.SingularPTOrbitSeparability

/-!
# Shared-Schmidt / Bell Orbit Separability on Curved Determinantal APPT Boundaries

Proves explicit product-projector separability (`IsSeparableState`) in every bipartite dimension
`2 ≤ m ≤ n` (`0 < b`, `0 ≤ δ ≤ b`) across all local unitary rotations `(UA ⊗ UB)` of the
shared-Schmidt Bell-basis conjugate `bellOrbitUnitary hm hmn UA UB` of `curvedDiagState`, leaving
positive diagonal slack `(√b - √δ)^2 / 2`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Global unitary `bellOrbitUnitary hm hmn UA UB` (`2 ≤ m ≤ n`) mapping column `(0, 0)` to the
shared-Schmidt Bell state `(u₀ ⊗ v₀ - u₁ ⊗ v₁) / √2` and column `(1, 1)` to
`(u₀ ⊗ v₀ + u₁ ⊗ v₁) / √2` (constructed via local swap `(1 ⊗ permMatrix (swap 0 1))` on
`schmidtHadamard`). -/
noncomputable def bellOrbitUnitary {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (UA : Matrix (Fin m) (Fin m) ℂ) (UB : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  have hn : 2 ≤ n := le_trans hm hmn
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  let p00 : Fin m × Fin n := (⟨0, by omega⟩, j0)
  let p01 : Fin m × Fin n := (⟨0, by omega⟩, j1)
  let p10 : Fin m × Fin n := (⟨1, by omega⟩, j0)
  let p11 : Fin m × Fin n := (⟨1, by omega⟩, j1)
  let τ : Equiv.Perm (Fin m × Fin n) := (Equiv.swap p00 p10).trans (Equiv.swap p11 p01)
  tensorMatrix UA (UB * permMatrix (Equiv.swap j0 j1)) * schmidtHadamard hmn * permMatrix τ.symm

theorem bellOrbitUnitary_mem_unitaryGroup {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {UA : Matrix (Fin m) (Fin m) ℂ} (hUA : UA ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {UB : Matrix (Fin n) (Fin n) ℂ} (hUB : UB ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    bellOrbitUnitary hm hmn UA UB ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (tensorMatrix_mem_unitaryGroup hUA
        (Submonoid.mul_mem _ hUB (permMatrix_mem_unitaryGroup _)))
      (schmidtHadamard_mem_unitaryGroup hmn))
    (permMatrix_mem_unitaryGroup _)

/-- **Shared-Schmidt / Bell Orbit Separability on the Curved APPT Boundary**:
for all `2 ≤ m ≤ n`, `0 < b`, `0 ≤ δ ≤ b`, and all local unitaries `UA ∈ U(m)`, `UB ∈ U(n)`,
`unitaryConj (bellOrbitUnitary hm hmn UA UB) (curvedDiagState hm (le_trans hm hmn) b δ)` is an
explicitly separable quantum state (`IsSeparableState`). -/
theorem curvedBellOrbit_isSeparableState {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hδb : δ ≤ b)
    {UA : Matrix (Fin m) (Fin m) ℂ} (hUA : UA ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {UB : Matrix (Fin n) (Fin n) ℂ} (hUB : UB ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsSeparableState
      (unitaryConj (bellOrbitUnitary hm hmn UA UB)
        (curvedDiagState hm (le_trans hm hmn) b δ)) := by
  have hn : 2 ≤ n := le_trans hm hmn
  let U := bellOrbitUnitary hm hmn UA UB
  have hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
    bellOrbitUnitary_mem_unitaryGroup hm hmn hUA hUB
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
  let UB' : Matrix (Fin n) (Fin n) ℂ := UB * permMatrix (Equiv.swap j0 j1)
  have hUB' : UB' ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Submonoid.mul_mem _ hUB (permMatrix_mem_unitaryGroup _)
  let u : Fin m → Fin m → ℂ := fun a i => UA i a
  let v' : Fin n → Fin n → ℂ := fun c j => UB' j c
  let τ : Equiv.Perm (Fin m × Fin n) := (Equiv.swap p00 p10).trans (Equiv.swap p11 p01)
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
        (tensorVec (u i0) (v' j1) q - tensorVec (u i1) (v' j0) q) := by
    have hp10_11 : p10 ≠ p11 := by
      intro h; have := congrArg (fun r : Fin m × Fin n => r.2.1) h; dsimp [p10, p11, j0, j1] at this; omega
    have hp10_01 : p10 ≠ p01 := by
      intro h; have := congrArg (fun r : Fin m × Fin n => r.1.1) h; dsimp [p10, p01, i0, i1] at this; omega
    have hτ00 : τ p00 = p10 := by
      dsimp [τ]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp10_11 hp10_01]
    ext q
    change ((tensorMatrix UA UB' * schmidtHadamard hmn) * permMatrix τ.symm) q p00 = _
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
        unfold embeddedTranspose; dsimp [p10, p01]
        simp only [hj0_lt, ↓reduceDIte]; rfl
      simp [schmidtHadamard, p10, hj0_lt, hne, hnot_lt, het]
    simp_rw [hH_p10]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, tensorMatrix, Matrix.of_apply, tensorVec, u, v', p01, p10]
    ring
  have hcol_p11 : (fun q : Fin m × Fin n => U q p11) =
      fun q => (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (tensorVec (u i0) (v' j1) q + tensorVec (u i1) (v' j0) q) := by
    have hp11_00 : p11 ≠ p00 := by
      intro h; have := congrArg (fun r : Fin m × Fin n => r.1.1) h; dsimp [p11, p00, i0, i1] at this; omega
    have hp11_10 : p11 ≠ p10 := by
      intro h; have := congrArg (fun r : Fin m × Fin n => r.2.1) h; dsimp [p11, p10, j0, j1] at this; omega
    have hτ11 : τ p11 = p01 := by
      dsimp [τ]; rw [Equiv.swap_apply_of_ne_of_ne hp11_00 hp11_10, Equiv.swap_apply_left]
    ext q
    change ((tensorMatrix UA UB' * schmidtHadamard hmn) * permMatrix τ.symm) q p11 = _
    rw [hperm_mul _ q p11, hτ11, Matrix.mul_apply]
    have hH_p01 : ∀ x : Fin m × Fin n,
        schmidtHadamard hmn x p01 =
          (if x = p01 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0) +
          (if x = p10 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0) := by
      intro x
      have hj1_lt : j1.1 < m := by dsimp [j1]; omega
      have hne : i0.1 ≠ j1.1 := by dsimp [i0, j1]; omega
      have hlt : i0.1 < j1.1 := by dsimp [i0, j1]; omega
      have het : embeddedTranspose hmn p01 = p10 := by
        unfold embeddedTranspose; dsimp [p10, p01]
        simp only [hj1_lt, ↓reduceDIte]; rfl
      simp [schmidtHadamard, p01, hj1_lt, hne, hlt, het]
    simp_rw [hH_p01]
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, tensorMatrix, Matrix.of_apply, tensorVec, u, v', p01, p10]
    ring
  -- Apply `cubeRootPair_isSeparableCone (u i0) (u i1) (v' j0) (v' j1) γ γ γ γ`
  let c : ℝ := (b + 2 * Real.sqrt (b * δ) - δ) / 2
  have hc_nn : 0 ≤ c := by
    have : 0 ≤ Real.sqrt (b * δ) := Real.sqrt_nonneg _
    dsimp [c]; linarith
  let γ : ℝ := Real.sqrt (Real.sqrt c)
  have hpair_cone := cubeRootPair_isSeparableCone (u i0) (u i1) (v' j0) (v' j1) γ γ γ γ
  let slack : ℝ := b - c
  have hslack_nn : 0 ≤ slack := by
    have hsq : 0 ≤ (Real.sqrt b - Real.sqrt δ) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt b - Real.sqrt δ) ^ 2 = b - 2 * Real.sqrt (b * δ) + δ := by
      rw [sub_sq, Real.sq_sqrt hb.le, Real.sq_sqrt hδ, mul_assoc, ← Real.sqrt_mul hb.le]
    dsimp [slack, c]; linarith
  have hdiag1_cone : IsSeparableCone
      ((slack : ℂ) • (productProj (u i0) (v' j0) + productProj (u i1) (v' j1))) :=
    ((IsSeparableCone.productProj _ _).add (IsSeparableCone.productProj _ _)).smul hslack_nn
  have hdiag2_cone : IsSeparableCone
      ((δ : ℂ) • (productProj (u i0) (v' j1) + productProj (u i1) (v' j0))) :=
    ((IsSeparableCone.productProj _ _).add (IsSeparableCone.productProj _ _)).smul hδ
  let S_box : Finset (Fin m × Fin n) := {p00, p01, p10, p11}
  let S_rest : Finset (Fin m × Fin n) := Finset.univ \ S_box
  have hrest_cone : IsSeparableCone
      ((b : ℂ) • ∑ p ∈ S_rest, productProj (u p.1) (v' p.2)) :=
    (IsSeparableCone.sum S_rest _ fun p _ => IsSeparableCone.productProj _ _).smul hb.le
  have htotal_cone := ((hpair_cone.add hdiag1_cone).add hdiag2_cone).add hrest_cone
  suffices hmatch :
      (((projVec (fun p : Fin m × Fin n =>
            ((γ * γ : ℝ) : ℂ) * tensorVec (u i0) (v' j1) p -
              ((γ * γ : ℝ) : ℂ) * tensorVec (u i1) (v' j0) p) +
          (((γ * γ) ^ 2 : ℝ) : ℂ) • productProj (u i0) (v' j0) +
          (((γ * γ) ^ 2 : ℝ) : ℂ) • productProj (u i1) (v' j1)) +
        ((slack : ℂ) • (productProj (u i0) (v' j0) + productProj (u i1) (v' j1)))) +
        ((δ : ℂ) • (productProj (u i0) (v' j1) + productProj (u i1) (v' j0)))) +
      ((b : ℂ) • ∑ p ∈ S_rest, productProj (u p.1) (v' p.2)) =
      (b : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) +
        (2 * Real.sqrt (b * δ) : ℂ) • projVec (fun q => U q p00) -
        (b - δ : ℂ) • projVec (fun q => U q p11) by
    rwa [← hmatch]
  have hγ2 : γ * γ = Real.sqrt c := Real.mul_self_sqrt (Real.sqrt_nonneg c)
  have hγ4 : (γ * γ) ^ 2 = c := by rw [hγ2, Real.sq_sqrt hc_nn]
  have hp00_01 : p00 ≠ p01 := by
    intro h; have := congrArg (fun r : Fin m × Fin n => r.2.1) h; dsimp [p00, p01, j0, j1] at this; omega
  have hp00_10 : p00 ≠ p10 := by
    intro h; have := congrArg (fun r : Fin m × Fin n => r.1.1) h; dsimp [p00, p10, i0, i1] at this; omega
  have hp00_11 : p00 ≠ p11 := by
    intro h; have := congrArg (fun r : Fin m × Fin n => r.1.1) h; dsimp [p00, p11, i0, i1] at this; omega
  have hp01_10 : p01 ≠ p10 := by
    intro h; have := congrArg (fun r : Fin m × Fin n => r.1.1) h; dsimp [p01, p10, i0, i1] at this; omega
  have hp01_11 : p01 ≠ p11 := by
    intro h; have := congrArg (fun r : Fin m × Fin n => r.1.1) h; dsimp [p01, p11, i0, i1] at this; omega
  have hp10_11 : p10 ≠ p11 := by
    intro h; have := congrArg (fun r : Fin m × Fin n => r.2.1) h; dsimp [p10, p11, j0, j1] at this; omega
  have hone_split : (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) =
      productProj (u i0) (v' j0) + productProj (u i0) (v' j1) +
        productProj (u i1) (v' j0) + productProj (u i1) (v' j1) +
        ∑ p ∈ S_rest, productProj (u p.1) (v' p.2) := by
    rw [one_eq_sum_local_productProj hUA hUB']
    rw [← Finset.sum_sdiff (Finset.subset_univ S_box)]
    have hbox : (∑ p ∈ S_box, productProj (u p.1) (v' p.2)) =
        productProj (u i0) (v' j0) + productProj (u i0) (v' j1) +
          productProj (u i1) (v' j0) + productProj (u i1) (v' j1) := by
      dsimp [S_box]
      simp only [Finset.mem_insert, Finset.mem_singleton, hp00_01, hp00_10, hp00_11,
        hp01_10, hp01_11, hp10_11, or_self, not_false_eq_true, Finset.sum_insert,
        Finset.sum_singleton]
      dsimp [p00, p01, p10, p11]
      abel
    rw [hbox]
    dsimp [S_rest]; abel
  rw [hcol_p00, hcol_p11, hγ4, hγ2, hone_split]
  ext r s
  have hstar_s2 : star (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  have hstar_sc : star ((Real.sqrt c : ℝ) : ℂ) = ((Real.sqrt c : ℝ) : ℂ) := by simp
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    productProj, projVec_apply, star_mul, star_sub, star_add, hstar_s2, hstar_sc]
  have hs2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ :=
    inv_sqrt_two_sq
  have hsc : (((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ)) = (c : ℂ) := by
    have : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_nn
    calc ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ)
        = ((Real.sqrt c * Real.sqrt c : ℝ) : ℂ) := by push_cast; rfl
      _ = (c : ℂ) := by rw [this]
  dsimp [slack, c] at hsc ⊢
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hsc ⊢
  linear_combination
    ((u i0 r.1 * v' j1 r.2 - u i1 r.1 * v' j0 r.2) *
      ((starRingEnd ℂ) (u i0 s.1 * v' j1 s.2) - (starRingEnd ℂ) (u i1 s.1 * v' j0 s.2))) * hsc +
    ((2 * (Real.sqrt (b * δ) : ℂ) * (u i0 r.1 * v' j1 r.2 - u i1 r.1 * v' j0 r.2) *
        ((starRingEnd ℂ) (u i0 s.1 * v' j1 s.2) - (starRingEnd ℂ) (u i1 s.1 * v' j0 s.2)) -
      ((b : ℂ) - (δ : ℂ)) * (u i0 r.1 * v' j1 r.2 + u i1 r.1 * v' j0 r.2) *
        ((starRingEnd ℂ) (u i0 s.1 * v' j1 s.2) + (starRingEnd ℂ) (u i1 s.1 * v' j0 s.2)))) *
      (-hs2)

end TruthMines.AbsolutePPTSeparability
