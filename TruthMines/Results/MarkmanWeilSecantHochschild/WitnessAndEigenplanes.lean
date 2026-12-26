module

public import TruthMines.Results.MarkmanWeilSecantHochschild.Statement
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Hermitian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional RM-`ℚ(√t)` Fourfold Witness and `R`-Orthonormal Eigenplane Basis

Internal proof module for `TruthMines.Results.MarkmanWeilSecantHochschild`:
1. Constructs for every integer `t ≥ 2` (`¬ IsSquare t`) an explicit `4`-dimensional principally
   polarized compact complex torus `(ComplexTorus L, R, M)` on `Fin 4 → ℂ` with an **integral**
   `R`-self-adjoint real-multiplication endomorphism `Φ` (`Φ² = t · id`).
2. Proves that on **every** `4`-dimensional principally polarized compact complex torus
   `(ComplexTorus L, R, M : PrincipalMarking R (Fin 4))` equipped with `Φ : V →L[ℂ] V` satisfying
   `IsPolarizedRealMult L R t Φ`, the `±√t` eigenspaces of `Φ` both have complex dimension `2`,
   are `R`-orthogonal, and admit an `R`-orthonormal complex eigenbasis `B : Module.Basis (Fin 4) ℂ V`
   with `TorusIntegration.cellVolume L B (markingIntBasis M) = 1`.
-/

@[expose] public section

namespace TruthMines.Results.MarkmanWeilSecantHochschild

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.Geometry.Hodge

noncomputable section

/-! ### 1. Elementary irrationality of `√t` for non-square `t : ℕ` -/

theorem rat_cast_ne_sqrt_of_not_isSquare {t : ℕ} (hnsq : ¬ IsSquare t) (q : ℚ) :
    (q : ℝ) ≠ Real.sqrt (t : ℝ) := by
  intro heq
  apply hnsq
  have hsqR : ((q ^ 2 : ℚ) : ℝ) = ((t : ℚ) : ℝ) := by
    push_cast
    rw [heq, Real.sq_sqrt (Nat.cast_nonneg t)]
  have hsqQ : q ^ 2 = (t : ℚ) := Rat.cast_injective hsqR
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnumQ : (q.num : ℚ) ^ 2 = (t : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hsqQ
    exact hsqQ
  have hnumZ : q.num ^ 2 = (t : ℤ) * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hnumQ
  have hnumN : q.num.natAbs ^ 2 = t * q.den ^ 2 := by
    have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = q.num ^ 2 := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    have h2 : ((t * q.den ^ 2 : ℕ) : ℤ) = (t : ℤ) * (q.den : ℤ) ^ 2 := by
      push_cast; rfl
    exact Int.ofNat.inj (h1.trans (hnumZ.trans h2.symm))
  have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨t, by rw [hnumN, mul_comm]⟩
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.pow 2 2).symm
  have hden1 : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl _) hdvd
  rw [hden1, mul_one, sq] at hnumN
  exact ⟨q.num.natAbs, hnumN.symm⟩

/-! ### 2. Unconditional RM-`ℚ(√t)` principally polarized `4`-torus witness -/

private def witnessWeight (t : ℕ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => (t : ℝ)
  | 2 => 1
  | 3 => (t : ℝ)

private def witnessPeriodMatrix (t : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if i = j then ((witnessWeight t i : ℂ) * Complex.I) else 0

private def witnessRMLinear (t : ℕ) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun z := ![z 1, (t : ℂ) * z 0, z 3, (t : ℂ) * z 2]
  map_add' z w := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c z := by
    ext i; fin_cases i <;> simp [mul_left_comm]

private def witnessRM (t : ℕ) : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap (witnessRMLinear t)

private theorem witnessRM_apply (t : ℕ) (z : Fin 4 → ℂ) :
    witnessRM t z = ![z 1, (t : ℂ) * z 0, z 3, (t : ℂ) * z 2] := rfl

/-- Unconditional existence of a `4`-dimensional principally polarized compact complex torus on
`Fin 4 → ℂ` with an integral `R`-self-adjoint real-multiplication endomorphism by `ℚ(√t)`. -/
theorem exists_polarized_real_mult_witness (t : ℕ) (ht : 2 ≤ t) (hnsq : ¬ IsSquare t) :
    ∃ (L : Submodule ℤ (Fin 4 → ℂ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (R : RiemannForm L) (_ : Nonempty (PrincipalMarking R (Fin 4)))
      (Φ : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)),
      (∀ x ∈ L, Φ x ∈ L) ∧ IsPolarizedRealMult L R t Φ := by
  let τ := witnessPeriodMatrix t
  have hw_pos : ∀ i : Fin 4, 0 < witnessWeight t i := by
    intro i; fin_cases i <;> simp [witnessWeight] <;> omega
  have hSymm : τ.IsSymm := by
    ext i j
    change τ j i = τ i j
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := Ne.symm h
      simp [τ, witnessPeriodMatrix, h, h']
  have hIm : ∀ i j : Fin 4, (τ.map Complex.im) i j = if i = j then witnessWeight t i else 0 := by
    intro i j
    change (τ i j).im = _
    by_cases h : i = j
    · subst h; simp [τ, witnessPeriodMatrix]
    · simp [τ, witnessPeriodMatrix, h]
  have hImHerm : (τ.map Complex.im).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hIm]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  have hPos : (τ.map Complex.im).PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.2
    refine ⟨hImHerm, fun x hx => ?_⟩
    have hex : ∃ i : Fin 4, x i ≠ 0 := by
      by_contra hall
      apply hx
      ext i
      by_contra hxi
      exact hall ⟨i, hxi⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hdot : dotProduct x ((τ.map Complex.im) *ᵥ x) =
        ∑ i : Fin 4, witnessWeight t i * (x i * x i) := by
      simp only [dotProduct, Matrix.mulVec, hIm, ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [star_trivial, hdot]
    exact Finset.sum_pos'
      (fun i _ => mul_nonneg (le_of_lt (hw_pos i)) (mul_self_nonneg (x i)))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hw_pos i₀) (mul_self_pos.mpr hi₀)⟩
  obtain ⟨hD, hL, R, M, hMa, hMb⟩ := riemannPeriodConverse (ι := Fin 4) τ hSymm hPos
  have : DiscreteTopology (periodLattice τ) := hD
  have : IsZLattice ℝ (periodLattice τ) := hL
  let Φ := witnessRM t
  have hΦ_sq : Φ.comp Φ = (t : ℂ) • ContinuousLinearMap.id ℂ (Fin 4 → ℂ) := by
    ext z i
    change Φ (Φ z) i = ((t : ℂ) • z) i
    fin_cases i <;> simp [Φ, witnessRM_apply]
  -- Verify `Φ` maps all 8 symplectic lattice basis vectors of `M.basis` into `periodLattice τ`,
  -- with explicit integral relations for `R`-self-adjointness!
  have ha_eq : ∀ i : Fin 4, (M.basis (.inl i)).val = Pi.single i (1 : ℂ) := hMa
  have hb_eq : ∀ j : Fin 4, (M.basis (.inr j)).val =
      ((witnessWeight t j : ℂ) * Complex.I) • Pi.single j (1 : ℂ) := by
    intro j; ext i
    change M.b j i = _
    rw [hMb j i]
    by_cases hij : i = j
    · subst hij; simp [τ, witnessPeriodMatrix]
    · simp [τ, witnessPeriodMatrix, hij]
  have hΦ_a0 : Φ (M.basis (.inl 0)).val = (t : ℝ) • (M.basis (.inl 1)).val := by
    rw [ha_eq 0, ha_eq 1]; ext i; fin_cases i <;> simp [Φ, witnessRM_apply, Complex.real_smul]
  have hΦ_a1 : Φ (M.basis (.inl 1)).val = (M.basis (.inl 0)).val := by
    rw [ha_eq 1, ha_eq 0]; ext i; fin_cases i <;> simp [Φ, witnessRM_apply]
  have hΦ_a2 : Φ (M.basis (.inl 2)).val = (t : ℝ) • (M.basis (.inl 3)).val := by
    rw [ha_eq 2, ha_eq 3]; ext i; fin_cases i <;> simp [Φ, witnessRM_apply, Complex.real_smul]
  have hΦ_a3 : Φ (M.basis (.inl 3)).val = (M.basis (.inl 2)).val := by
    rw [ha_eq 3, ha_eq 2]; ext i; fin_cases i <;> simp [Φ, witnessRM_apply]
  have hΦ_b0 : Φ (M.basis (.inr 0)).val = (M.basis (.inr 1)).val := by
    rw [hb_eq 0, hb_eq 1]; ext i
    fin_cases i
    · simp [Φ, witnessRM_apply, witnessWeight]
    · simp [Φ, witnessRM_apply, witnessWeight]; ring
    · simp [Φ, witnessRM_apply, witnessWeight]
    · simp [Φ, witnessRM_apply, witnessWeight]
  have hΦ_b1 : Φ (M.basis (.inr 1)).val = (t : ℝ) • (M.basis (.inr 0)).val := by
    rw [hb_eq 1, hb_eq 0]; ext i
    fin_cases i
    · simp [Φ, witnessRM_apply, witnessWeight, Complex.real_smul]
    · simp [Φ, witnessRM_apply, witnessWeight]
    · simp [Φ, witnessRM_apply, witnessWeight]
    · simp [Φ, witnessRM_apply, witnessWeight]
  have hΦ_b2 : Φ (M.basis (.inr 2)).val = (M.basis (.inr 3)).val := by
    rw [hb_eq 2, hb_eq 3]; ext i
    fin_cases i
    · simp [Φ, witnessRM_apply, witnessWeight]
    · simp [Φ, witnessRM_apply, witnessWeight]
    · simp [Φ, witnessRM_apply, witnessWeight]
    · simp [Φ, witnessRM_apply, witnessWeight]; ring
  have hΦ_b3 : Φ (M.basis (.inr 3)).val = (t : ℝ) • (M.basis (.inr 2)).val := by
    rw [hb_eq 3, hb_eq 2]; ext i
    fin_cases i
    · simp [Φ, witnessRM_apply, witnessWeight]
    · simp [Φ, witnessRM_apply, witnessWeight]
    · simp [Φ, witnessRM_apply, witnessWeight, Complex.real_smul]
    · simp [Φ, witnessRM_apply, witnessWeight]
  have hΦ_basis_mem : ∀ p : Fin 4 ⊕ Fin 4, Φ (M.basis p).val ∈ periodLattice τ := by
    intro p
    have hsmul_mem : ∀ q : Fin 4 ⊕ Fin 4, (t : ℝ) • (M.basis q).val ∈ periodLattice τ := by
      intro q
      have hcast : (t : ℝ) • (M.basis q).val = (t : ℤ) • (M.basis q).val := by
        ext i; simp [Complex.real_smul]
      rw [hcast]
      exact (periodLattice τ).smul_mem (t : ℤ) (M.basis q).property
    rcases p with i | j
    · fin_cases i
      · simpa [hΦ_a0] using hsmul_mem (.inl 1)
      · simp [hΦ_a1]
      · simpa [hΦ_a2] using hsmul_mem (.inl 3)
      · simp [hΦ_a3]
    · fin_cases j
      · simp [hΦ_b0]
      · simpa [hΦ_b1] using hsmul_mem (.inr 0)
      · simp [hΦ_b2]
      · simpa [hΦ_b3] using hsmul_mem (.inr 2)
  have hΦ_int : ∀ x ∈ periodLattice τ, Φ x ∈ periodLattice τ := by
    intro x hx
    let xL : periodLattice τ := ⟨x, hx⟩
    have hx_sum : xL = ∑ p : Fin 4 ⊕ Fin 4, (M.basis.repr xL p) • M.basis p :=
      (M.basis.sum_repr xL).symm
    have hx_val : x = ∑ p : Fin 4 ⊕ Fin 4, (M.basis.repr xL p) • (M.basis p).val := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val hx_sum
    rw [hx_val, map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [map_zsmul]
    exact (periodLattice τ).smul_mem (M.basis.repr xL p) (hΦ_basis_mem p)
  have hΦ_selfAdj_basis : ∀ p q : Fin 4 ⊕ Fin 4,
      R.bilin (Φ (M.basis p).val) (M.basis q).val =
        R.bilin (M.basis p).val (Φ (M.basis q).val) := by
    have haa := M.aa
    have hbb := M.bb
    have hab := M.ab
    have hba : ∀ i j : Fin 4,
        R.bilin (M.basis (.inr i)).val (M.basis (.inl j)).val = if j = i then -1 else 0 := by
      intro i j
      rw [← R.alternating.neg_eq (M.basis (.inl j)).val (M.basis (.inr i)).val, hab j i]
      split_ifs <;> ring
    intro p q
    rcases p with i | i <;> rcases q with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [hΦ_a0, hΦ_a1, hΦ_a2, hΦ_a3, hΦ_b0, hΦ_b1, hΦ_b2, hΦ_b3,
        haa, hbb, hab, hba]
  have hΦ_selfAdj : ∀ u v : Fin 4 → ℂ, R.bilin (Φ u) v = R.bilin u (Φ v) := by
    let bR : Module.Basis (Fin 4 ⊕ Fin 4) ℝ (Fin 4 → ℂ) :=
      M.basis.ofZLatticeBasis ℝ (periodLattice τ)
    have hbR : ∀ p, bR p = (M.basis p).val := fun p =>
      M.basis.ofZLatticeBasis_apply ℝ (periodLattice τ) p
    intro u v
    conv_lhs => rw [← bR.sum_repr u, ← bR.sum_repr v]
    conv_rhs => rw [← bR.sum_repr u, ← bR.sum_repr v]
    let ΦR : (Fin 4 → ℂ) →ₗ[ℝ] (Fin 4 → ℂ) := Φ.toLinearMap.restrictScalars ℝ
    change R.bilin (ΦR (∑ p, bR.repr u p • bR p)) (∑ q, bR.repr v q • bR q) =
      R.bilin (∑ p, bR.repr u p • bR p) (ΦR (∑ q, bR.repr v q • bR q))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbR,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    change (bR.repr v q) * ((bR.repr u p) * R.bilin (Φ (M.basis p).val) (M.basis q).val) =
      (bR.repr v q) * ((bR.repr u p) * R.bilin (M.basis p).val (Φ (M.basis q).val))
    rw [hΦ_selfAdj_basis p q]
  refine ⟨periodLattice τ, hD, hL, R, ⟨M⟩, Φ, hΦ_int, ht, hnsq, ?_, hΦ_sq, hΦ_selfAdj⟩
  exact ⟨1, Nat.one_pos, fun v hv => by simpa using hΦ_int v hv⟩

/-! ### 3. `R`-orthonormal eigenplane decomposition and unit cell volume on arbitrary RM fourfolds -/

private theorem exists_sesq_orthonormal_pair {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] {L : Submodule ℤ V} (R : RiemannForm L)
    (W : Submodule ℂ V) (hW : Module.finrank ℂ W = 2) :
    ∃ e₀ e₁ : V,
      e₀ ∈ W ∧ e₁ ∈ W ∧
      R.toSesq e₀ e₀ = 1 ∧ R.toSesq e₁ e₁ = 1 ∧
      R.toSesq e₀ e₁ = 0 ∧ R.toSesq e₁ e₀ = 0 := by
  have : FiniteDimensional ℂ W := FiniteDimensional.of_finrank_pos (by omega)
  let w : Module.Basis (Fin 2) ℂ W := Module.finBasisOfFinrankEq ℂ W hW
  let u₀ : V := (w 0).val
  have hw0_ne : w 0 ≠ 0 := w.ne_zero 0
  have hu0_ne : u₀ ≠ 0 := fun h => hw0_ne (Subtype.ext h)
  have hpos0 : 0 < R.bilin u₀ (Complex.I • u₀) := R.positive u₀ hu0_ne
  have hsesq_diag : ∀ x : V, R.toSesq x x = (R.bilin x (Complex.I • x) : ℂ) := fun x => by
    simp [RiemannForm.toSesq_apply, R.alternating.self_eq_zero]
  let a₀ : ℝ := (Real.sqrt (R.bilin u₀ (Complex.I • u₀)))⁻¹
  have ha0_sq : a₀ * a₀ * R.bilin u₀ (Complex.I • u₀) = 1 := by
    dsimp only [a₀]
    rw [← mul_inv, ← sq, Real.sq_sqrt (le_of_lt hpos0), inv_mul_cancel₀ (ne_of_gt hpos0)]
  let e₀ : V := (a₀ : ℂ) • u₀
  have he0_mem : e₀ ∈ W := W.smul_mem (a₀ : ℂ) (w 0).property
  have he00 : R.toSesq e₀ e₀ = 1 := by
    dsimp only [e₀]
    rw [map_smulₛₗ R.toSesq, LinearMap.smul_apply, (R.toSesq u₀).map_smul,
      Complex.conj_ofReal, hsesq_diag u₀, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact_mod_cast ha0_sq
  let c : ℂ := R.toSesq e₀ (w 1).val
  let u₁ : V := (w 1).val - c • e₀
  have hu1_mem : u₁ ∈ W := W.sub_mem (w 1).property (W.smul_mem c he0_mem)
  have hu1_ne : u₁ ≠ 0 := by
    intro h0
    have hrelW : w (1 : Fin 2) - (c * (a₀ : ℂ)) • w (0 : Fin 2) = 0 := by
      apply Subtype.ext
      change (w (1 : Fin 2)).val - (c * (a₀ : ℂ)) • u₀ = 0
      dsimp only [u₁, e₀] at h0
      rwa [smul_smul] at h0
    have hlin := Fintype.linearIndependent_iff.mp w.linearIndependent
      ![-(c * (a₀ : ℂ)), (1 : ℂ)] (by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
        rw [add_comm, ← sub_eq_add_neg]
        exact hrelW)
    have hlin1 : (![-(c * (a₀ : ℂ)), (1 : ℂ)] : Fin 2 → ℂ) (1 : Fin 2) = 0 := hlin (1 : Fin 2)
    exact one_ne_zero hlin1
  have he0u1 : R.toSesq e₀ u₁ = 0 := by
    change R.toSesq e₀ ((w 1).val - c • e₀) = 0
    rw [(R.toSesq e₀).map_sub, (R.toSesq e₀).map_smul, he00, smul_eq_mul, mul_one, sub_self]
  have hu1e0 : R.toSesq u₁ e₀ = 0 := by
    have hh := (R.toHermitianPolarization).hermitian.eq e₀ u₁
    dsimp only [RiemannForm.toHermitianPolarization_apply] at hh
    change starRingEnd ℂ (R.toSesq e₀ u₁) = R.toSesq u₁ e₀ at hh
    rw [← hh, he0u1, map_zero]
  have hpos1 : 0 < R.bilin u₁ (Complex.I • u₁) := R.positive u₁ hu1_ne
  let a₁ : ℝ := (Real.sqrt (R.bilin u₁ (Complex.I • u₁)))⁻¹
  have ha1_sq : a₁ * a₁ * R.bilin u₁ (Complex.I • u₁) = 1 := by
    dsimp only [a₁]
    rw [← mul_inv, ← sq, Real.sq_sqrt (le_of_lt hpos1), inv_mul_cancel₀ (ne_of_gt hpos1)]
  let e₁ : V := (a₁ : ℂ) • u₁
  have he1_mem : e₁ ∈ W := W.smul_mem (a₁ : ℂ) hu1_mem
  have he11 : R.toSesq e₁ e₁ = 1 := by
    dsimp only [e₁]
    rw [map_smulₛₗ R.toSesq, LinearMap.smul_apply, (R.toSesq u₁).map_smul,
      Complex.conj_ofReal, hsesq_diag u₁, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact_mod_cast ha1_sq
  have he01 : R.toSesq e₀ e₁ = 0 := by
    dsimp only [e₁]
    rw [(R.toSesq e₀).map_smul, he0u1, smul_zero]
  have he10 : R.toSesq e₁ e₀ = 0 := by
    dsimp only [e₁]
    rw [map_smulₛₗ R.toSesq, LinearMap.smul_apply, hu1e0, smul_zero]
  exact ⟨e₀, e₁, he0_mem, he1_mem, he00, he11, he01, he10⟩

/-- On a `4`-dimensional principally polarized compact complex torus `(ComplexTorus L, R, M)`,
every `R.toSesq`-orthonormal complex basis `B : Module.Basis (Fin 4) ℂ V` has unit fundamental cell
volume `TorusIntegration.cellVolume L B (markingIntBasis M) = 1`. -/
theorem cellVolume_eq_one_of_sesq_orthonormal {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (M : PrincipalMarking R (Fin 4))
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0) :
    TorusIntegration.cellVolume L B (markingIntBasis M) = 1 := by
  have hBB_zero : ∀ i j : Fin 4, R.bilin (B i) (B j) = 0 := by
    intro i j
    have h := congrArg Complex.im (hB i j)
    rw [RiemannForm.toSesq_apply] at h
    split_ifs at h <;> simpa using h
  have hBI : ∀ i j : Fin 4, R.bilin (B i) (Complex.I • B j) = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg Complex.re (hB i j)
    rw [RiemannForm.toSesq_apply] at h
    split_ifs at h with hij <;> simp [hij] at h ⊢ <;> exact h
  have hIB : ∀ i j : Fin 4, R.bilin (Complex.I • B i) (B j) = if i = j then -1 else 0 := by
    intro i j
    rw [← R.alternating.neg_eq (B j) (Complex.I • B i), hBI j i]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hII : ∀ i j : Fin 4, R.bilin (Complex.I • B i) (Complex.I • B j) = 0 := by
    intro i j
    rw [R.compatible, hBB_zero]
  let F : Module.Basis (Fin 8) ℝ V := TorusLefschetzFrame.realFrame B
  let LR : Module.Basis (Fin 8) ℝ V := (markingIntBasis M).ofZLatticeBasis ℝ L
  let ePair : (Fin 4 × Bool) ≃ Fin 8 := TorusLefschetzFrame.pairIndex 4
  have hF_eval : ∀ (i : Fin 4) (b : Bool),
      F (ePair (i, b)) = if b then Complex.I • B i else B i := by
    intro i b
    have he : finProdFinEquiv.symm (ePair (i, b)) = (i, TorusLefschetzFrame.boolToFin b) :=
      finProdFinEquiv.symm_apply_apply (i, TorusLefschetzFrame.boolToFin b)
    change (TorusLefschetzFrame.realFrame B) (ePair (i, b)) = _
    rw [TorusLefschetzFrame.realFrame, Module.Basis.reindex_apply, he,
      Module.Basis.smulTower'_apply]
    cases b <;> simp [TorusLefschetzFrame.boolToFin]
  let AF : Matrix (Fin 8) (Fin 8) ℝ := fun p q => R.bilin (F p) (F q)
  let AM : Matrix (Fin 8) (Fin 8) ℝ := fun p q => R.bilin (LR p) (LR q)
  have hAF_pair : ∀ (i j : Fin 4) (b₁ b₂ : Bool),
      AF (ePair (i, b₁)) (ePair (j, b₂)) =
        if i = j then (match b₁, b₂ with | false, true => 1 | true, false => -1 | _, _ => 0)
        else 0 := by
    intro i j b₁ b₂
    dsimp only [AF]
    rw [hF_eval i b₁, hF_eval j b₂]
    cases b₁ <;> cases b₂ <;> simp [hBB_zero, hBI, hIB, hII]
  have hAF_sq : AF * (-AF) = (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    ext p q
    obtain ⟨⟨i, b₁⟩, rfl⟩ := ePair.surjective p
    obtain ⟨⟨j, b₂⟩, rfl⟩ := ePair.surjective q
    rw [Matrix.mul_apply, ← ePair.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.neg_apply, hAF_pair, Matrix.one_apply, ePair.apply_eq_iff_eq, Prod.mk.injEq]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> cases b₁ <;> cases b₂ <;> simp [hij]
    · intro k _ hki
      have hik : i ≠ k := Ne.symm hki
      simp [hik]
    · simp
  let eSum : (Fin 4 ⊕ Fin 4) ≃ Fin 8 := finSumFinEquiv
  have hLR_eval : ∀ x : Fin 4 ⊕ Fin 4,
      LR (eSum x) = (M.basis x).val := by
    intro x
    dsimp only [LR, markingIntBasis, eSum]
    rw [Module.Basis.ofZLatticeBasis_apply, Module.Basis.reindex_apply,
      finSumFinEquiv.symm_apply_apply]
  have hAM_sum : ∀ x y : Fin 4 ⊕ Fin 4,
      AM (eSum x) (eSum y) =
        match x, y with
        | .inl i, .inr j => if i = j then 1 else 0
        | .inr i, .inl j => if i = j then -1 else 0
        | _, _ => 0 := by
    intro x y
    dsimp only [AM]
    rw [hLR_eval x, hLR_eval y]
    rcases x with i | i <;> rcases y with j | j
    · exact M.aa i j
    · exact M.ab i j
    · rw [← R.alternating.neg_eq (M.basis (.inl j)).val (M.basis (.inr i)).val, M.ab j i]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · exact M.bb i j
  have hAM_sq : AM * (-AM) = (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    ext p q
    obtain ⟨x, rfl⟩ := eSum.surjective p
    obtain ⟨y, rfl⟩ := eSum.surjective q
    rw [Matrix.mul_apply, ← eSum.sum_comp, Fintype.sum_sum_type]
    simp only [Matrix.neg_apply, Matrix.one_apply, eSum.apply_eq_iff_eq]
    rcases x with i | i <;> rcases y with j | j <;>
      by_cases hij : i = j <;> simp [hAM_sum, hij]
  let P : Matrix (Fin 8) (Fin 8) ℝ := F.toMatrix LR
  have hAM_eq : AM = P.transpose * AF * P := by
    ext i j
    have hL : AM i j = ∑ p : Fin 8, ∑ q : Fin 8, F.repr (LR i) p * AF p q * F.repr (LR j) q := by
      dsimp only [AM, AF]
      conv_lhs => rw [← F.sum_repr (LR i), ← F.sum_repr (LR j)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    have hR : (P.transpose * AF * P) i j =
        ∑ p : Fin 8, ∑ q : Fin 8, F.repr (LR i) p * AF p q * F.repr (LR j) q := by
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    exact hL.trans hR.symm
  have hAF_det_sq : AF.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hAF_sq
    rw [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, Matrix.det_one] at hd
    norm_num at hd
    linarith [show AF.det ^ 2 = AF.det * AF.det from sq AF.det]
  have hAM_det_sq : AM.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hAM_sq
    rw [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, Matrix.det_one] at hd
    norm_num at hd
    linarith [show AM.det ^ 2 = AM.det * AM.det from sq AM.det]
  have hP_det4 : (P.det ^ 2) ^ 2 = 1 := by
    have hd := congrArg Matrix.det hAM_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    have hsq : AM.det ^ 2 = AF.det ^ 2 * (P.det ^ 2) ^ 2 := by
      rw [hd]; ring
    nlinarith [hAF_det_sq, hAM_det_sq]
  have hP_det2 : P.det ^ 2 = 1 := by
    nlinarith [hP_det4, sq_nonneg P.det]
  have hvol_eq : TorusIntegration.cellVolume L B (markingIntBasis M) = |P.det| := by
    change |F.det LR| = |P.det|
    rw [Module.Basis.det_apply]
  rw [hvol_eq]
  have habs_sq : |P.det| ^ 2 = 1 := by rw [sq_abs, hP_det2]
  have habs_nonneg : 0 ≤ |P.det| := abs_nonneg P.det
  nlinarith [habs_sq, habs_nonneg]

/-- On every `4`-dimensional principally polarized compact complex torus
`(ComplexTorus L, R, M : PrincipalMarking R (Fin 4))` equipped with `Φ : V →L[ℂ] V` satisfying
`IsPolarizedRealMult L R t Φ`, there exists an `R.toSesq`-orthonormal complex eigenbasis
`B : Module.Basis (Fin 4) ℂ V` of `Φ` (`B 0, B 1 ∈ V_+`, `B 2, B 3 ∈ V_-`) with unit lattice cell
volume `TorusIntegration.cellVolume L B (markingIntBasis M) = 1`. -/
theorem exists_rm_orthonormal_eigenbasis {t : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (M : PrincipalMarking R (Fin 4)) (Φ : V →L[ℂ] V)
    (hRM : IsPolarizedRealMult L R t Φ) :
    ∃ B : Module.Basis (Fin 4) ℂ V,
      Φ (B 0) = ((Real.sqrt (t : ℝ) : ℝ) : ℂ) • B 0 ∧
      Φ (B 1) = ((Real.sqrt (t : ℝ) : ℝ) : ℂ) • B 1 ∧
      Φ (B 2) = -(((Real.sqrt (t : ℝ) : ℝ) : ℂ) • B 2) ∧
      Φ (B 3) = -(((Real.sqrt (t : ℝ) : ℝ) : ℂ) • B 3) ∧
      (∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 4, R.bilin (B i) (B j) = 0) ∧
      (∀ i j : Fin 4, R.bilin (B i) (Complex.I • B j) = if i = j then 1 else 0) ∧
      TorusIntegration.cellVolume L B (markingIntBasis M) = 1 := by
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hdimV : Module.finrank ℂ V = 4 := by
    simpa using Module.finrank_eq_card_basis (firstHalf_complexBasis M)
  rcases hRM with ⟨ht, hnsq, ⟨N, hN_pos, hN_int⟩, hΦ_sq, hΦ_selfAdj⟩
  let s : ℝ := Real.sqrt (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) ht)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  let sC : ℂ := (s : ℂ)
  have hsC_ne : sC ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  have h2sC_ne : (2 : ℂ) * sC ≠ 0 := mul_ne_zero two_ne_zero hsC_ne
  have hsC_sq : sC ^ 2 = (t : ℂ) := by
    dsimp only [sC]
    exact_mod_cast hs_sq
  have hΦ_apply_sq : ∀ x : V, Φ (Φ x) = (t : ℂ) • x := fun x => by
    simpa using ContinuousLinearMap.ext_iff.mp hΦ_sq x
  let ΦL : V →ₗ[ℂ] V := Φ.toLinearMap
  let Vplus : Submodule ℂ V := LinearMap.ker (ΦL - sC • LinearMap.id)
  let Vminus : Submodule ℂ V := LinearMap.ker (ΦL + sC • LinearMap.id)
  have hmem_plus : ∀ x : V, x ∈ Vplus ↔ Φ x = sC • x := by
    intro x
    change Φ x - sC • x = 0 ↔ Φ x = sC • x
    exact sub_eq_zero
  have hmem_minus : ∀ x : V, x ∈ Vminus ↔ Φ x = -(sC • x) := by
    intro x
    change Φ x + sC • x = 0 ↔ Φ x = -(sC • x)
    exact add_eq_zero_iff_eq_neg
  have hCompl : IsCompl Vplus Vminus := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext u
      simp only [Submodule.mem_inf, Submodule.mem_bot, hmem_plus, hmem_minus]
      constructor
      · rintro ⟨hp, hm⟩
        have hsum : ((2 : ℂ) * sC) • u = 0 := by
          calc ((2 : ℂ) * sC) • u = sC • u + sC • u := by rw [two_mul, add_smul]
            _ = Φ u - (-(sC • u)) := by rw [hp, sub_neg_eq_add]
            _ = Φ u - Φ u := by rw [hm]
            _ = 0 := sub_self _
        exact (smul_eq_zero.mp hsum).resolve_left h2sC_ne
      · rintro rfl
        simp
    · rw [eq_top_iff]
      intro x _
      let xp : V := ((2 * sC)⁻¹ : ℂ) • (sC • x + Φ x)
      let xm : V := ((2 * sC)⁻¹ : ℂ) • (sC • x - Φ x)
      have hxp : xp ∈ Vplus := by
        rw [hmem_plus]
        dsimp only [xp]
        rw [map_smul, map_add, map_smul, hΦ_apply_sq, ← hsC_sq, sq, mul_smul, ← smul_add,
          add_comm (Φ x), smul_comm ((2 * sC)⁻¹ : ℂ) sC]
      have hxm : xm ∈ Vminus := by
        rw [hmem_minus]
        dsimp only [xm]
        rw [map_smul, map_sub, map_smul, hΦ_apply_sq, ← hsC_sq, sq, mul_smul]
        have hsub : sC • Φ x - sC • (sC • x) = -(sC • (sC • x - Φ x)) := by
          rw [smul_sub, neg_sub]
        rw [hsub, smul_neg, smul_comm ((2 * sC)⁻¹ : ℂ) sC]
      have hsum : xp + xm = x := by
        dsimp only [xp, xm]
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ (sC • x), smul_smul, smul_smul,
          mul_assoc ((2 * sC)⁻¹ : ℂ) 2 sC, inv_mul_cancel₀ h2sC_ne, one_smul]
      rw [← hsum]
      exact Submodule.add_mem_sup hxp hxm
  let ePM : (Vplus × Vminus) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl Vplus Vminus hCompl
  let dP : ℕ := Module.finrank ℂ Vplus
  let dM : ℕ := Module.finrank ℂ Vminus
  have hdPdM : dP + dM = 4 := by
    have h1 := ePM.finrank_eq
    rw [Module.finrank_prod, hdimV] at h1
    exact h1
  -- Compute `ℝ`-trace of `Φ` in both the eigenbasis and the `ℤ`-lattice basis
  let ΦR : V →ₗ[ℝ] V := ΦL.restrictScalars ℝ
  let bP : Module.Basis (Fin dP) ℂ Vplus := Module.finBasis ℂ Vplus
  let bM : Module.Basis (Fin dM) ℂ Vminus := Module.finBasis ℂ Vminus
  let bAll : Module.Basis (Fin dP ⊕ Fin dM) ℂ V := (bP.prod bM).map ePM
  let bReig : Module.Basis ((Fin dP ⊕ Fin dM) × Fin 2) ℝ V :=
    Complex.basisOneI.smulTower' bAll
  have hbAll_inl : ∀ i : Fin dP, bAll (.inl i) = (bP i).val := by
    intro i
    simp [bAll, ePM]
  have hbAll_inr : ∀ j : Fin dM, bAll (.inr j) = (bM j).val := by
    intro j
    simp [bAll, ePM]
  have hΦR_eig : ∀ pk : (Fin dP ⊕ Fin dM) × Fin 2,
      ΦR (bReig pk) = (match pk.1 with | .inl _ => s | .inr _ => -s) • bReig pk := by
    rintro ⟨p, k⟩
    have hvec : bReig (p, k) = Complex.basisOneI k • bAll p := by
      simp [bReig, Module.Basis.smulTower'_apply]
    rw [hvec]
    rcases p with i | j
    · have hi : Φ (bP i).val = sC • (bP i).val := (hmem_plus _).mp (bP i).property
      change Φ (Complex.basisOneI k • bAll (.inl i)) = s • (Complex.basisOneI k • bAll (.inl i))
      rw [hbAll_inl, map_smul, hi, smul_smul, mul_comm, ← smul_smul,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    · have hj : Φ (bM j).val = -(sC • (bM j).val) := (hmem_minus _).mp (bM j).property
      change Φ (Complex.basisOneI k • bAll (.inr j)) = (-s) • (Complex.basisOneI k • bAll (.inr j))
      rw [hbAll_inr, map_smul, hj, smul_neg, neg_smul, smul_smul, mul_comm, ← smul_smul,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
  have htr_eig : LinearMap.trace ℝ V ΦR = (2 * (dP : ℝ) - 2 * (dM : ℝ)) * s := by
    rw [LinearMap.trace_eq_matrix_trace ℝ bReig ΦR]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    have hdiag : ∀ pk : (Fin dP ⊕ Fin dM) × Fin 2,
        bReig.repr (ΦR (bReig pk)) pk = (match pk.1 with | .inl _ => s | .inr _ => -s) := by
      intro pk
      rw [hΦR_eig pk, map_smul, bReig.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    simp_rw [hdiag]
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  let bL : Module.Basis (Fin 4 ⊕ Fin 4) ℝ V := M.basis.ofZLatticeBasis ℝ L
  have hN_ne_R : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
  have htr_rat : ∃ r : ℚ, LinearMap.trace ℝ V ΦR = (r : ℝ) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ bL ΦR]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    let y : (Fin 4 ⊕ Fin 4) → L := fun p =>
      ⟨(N : ℤ) • Φ (M.basis p).val, hN_int (M.basis p).val (M.basis p).property⟩
    refine ⟨∑ p : Fin 4 ⊕ Fin 4, (M.basis.repr (y p) p : ℚ) / (N : ℚ), ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    have hy_sum : (y p : V) = ∑ q : Fin 4 ⊕ Fin 4, (M.basis.repr (y p) q : ℝ) • bL q := by
      have h1 := (M.basis.sum_repr (y p)).symm
      have h2 := congrArg Subtype.val h1
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h2
      conv_lhs => rw [h2]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [M.basis.ofZLatticeBasis_apply ℝ L q, Int.cast_smul_eq_zsmul ℝ]
    have hy_val : (y p : V) = (N : ℝ) • ΦR (bL p) := by
      change ((N : ℤ) • Φ (M.basis p).val) = (N : ℝ) • Φ (bL p)
      rw [M.basis.ofZLatticeBasis_apply ℝ L p, ← Int.cast_smul_eq_zsmul ℝ]
      push_cast
      rfl
    have hrepr_y : bL.repr (y p : V) p = (M.basis.repr (y p) p : ℝ) := by
      rw [hy_sum, map_sum]
      simp only [map_smul, bL.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hrepr_N : bL.repr (y p : V) p = (N : ℝ) * bL.repr (ΦR (bL p)) p := by
      rw [hy_val, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [eq_div_iff hN_ne_R, mul_comm, ← hrepr_N, hrepr_y]
  obtain ⟨r, htr_r⟩ := htr_rat
  have hdP_eq_dM : dP = dM := by
    by_contra hne
    let cQ : ℚ := 2 * (dP : ℚ) - 2 * (dM : ℚ)
    have hcQ_ne : cQ ≠ 0 := by
      dsimp only [cQ]
      intro hc0
      have h1 : (dP : ℚ) = (dM : ℚ) := by linarith
      exact hne (Nat.cast_injective h1)
    have heqR : (cQ : ℝ) * s = (r : ℝ) := by
      have : (cQ : ℝ) = 2 * (dP : ℝ) - 2 * (dM : ℝ) := by
        dsimp only [cQ]; push_cast; rfl
      rw [this, ← htr_eig, htr_r]
    have hs_rat : ((r / cQ : ℚ) : ℝ) = Real.sqrt (t : ℝ) := by
      push_cast
      have hcR_ne : (cQ : ℝ) ≠ 0 := by exact_mod_cast hcQ_ne
      rw [div_eq_iff hcR_ne, mul_comm]
      exact heqR.symm
    exact rat_cast_ne_sqrt_of_not_isSquare hnsq (r / cQ) hs_rat
  have hdP2 : Module.finrank ℂ Vplus = 2 := by omega
  have hdM2 : Module.finrank ℂ Vminus = 2 := by omega
  -- Orthonormalize `Vplus` and `Vminus` under `R.toSesq`
  obtain ⟨e₀, e₁, he0_mem, he1_mem, he00, he11, he01, he10⟩ :=
    exists_sesq_orthonormal_pair R Vplus hdP2
  obtain ⟨e₂, e₃, he2_mem, he3_mem, he22, he33, he23, he32⟩ :=
    exists_sesq_orthonormal_pair R Vminus hdM2
  have hSesqAdj : ∀ x y : V, R.toSesq (Φ x) y = R.toSesq x (Φ y) := by
    intro x y
    simp only [RiemannForm.toSesq_apply]
    have hI : Φ (Complex.I • y) = Complex.I • Φ y := map_smul Φ Complex.I y
    rw [hΦ_selfAdj x (Complex.I • y), hΦ_selfAdj x y, hI]
  have hCross_pm : ∀ u v : V, u ∈ Vplus → v ∈ Vminus → R.toSesq u v = 0 := by
    intro u v hu hv
    have hΦu : Φ u = sC • u := (hmem_plus u).mp hu
    have hΦv : Φ v = -(sC • v) := (hmem_minus v).mp hv
    have h1 : R.toSesq (Φ u) v = sC * R.toSesq u v := by
      rw [hΦu, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      dsimp only [sC]
      rw [Complex.conj_ofReal]
    have h2 : R.toSesq u (Φ v) = -(sC * R.toSesq u v) := by
      rw [hΦv, map_neg, map_smul, smul_eq_mul]
    have h3 : ((2 : ℂ) * sC) * R.toSesq u v = 0 := by
      calc ((2 : ℂ) * sC) * R.toSesq u v = sC * R.toSesq u v + sC * R.toSesq u v := by ring
        _ = R.toSesq (Φ u) v - (-(sC * R.toSesq u v)) := by rw [h1, sub_neg_eq_add]
        _ = R.toSesq (Φ u) v - R.toSesq u (Φ v) := by rw [h2]
        _ = 0 := by rw [hSesqAdj u v, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left h2sC_ne
  have hCross_mp : ∀ u v : V, u ∈ Vminus → v ∈ Vplus → R.toSesq u v = 0 := by
    intro u v hu hv
    have hh := (R.toHermitianPolarization).hermitian.eq v u
    dsimp only [RiemannForm.toHermitianPolarization_apply] at hh
    change starRingEnd ℂ (R.toSesq v u) = R.toSesq u v at hh
    rw [← hh, hCross_pm v u hv hu, map_zero]
  let bVec : Fin 4 → V := ![e₀, e₁, e₂, e₃]
  have hb_sesq : ∀ i j : Fin 4, R.toSesq (bVec i) (bVec j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bVec, he00, he11, he22, he33, he01, he10, he23, he32,
        hCross_pm e₀ e₂ he0_mem he2_mem, hCross_pm e₀ e₃ he0_mem he3_mem,
        hCross_pm e₁ e₂ he1_mem he2_mem, hCross_pm e₁ e₃ he1_mem he3_mem,
        hCross_mp e₂ e₀ he2_mem he0_mem, hCross_mp e₂ e₁ he2_mem he1_mem,
        hCross_mp e₃ e₀ he3_mem he0_mem, hCross_mp e₃ e₁ he3_mem he1_mem]
  have hb_linInd : LinearIndependent ℂ bVec := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hpair : R.toSesq (bVec i) (∑ j : Fin 4, c j • bVec j) = 0 := by
      rw [hc, map_zero]
    rw [map_sum] at hpair
    simp only [map_smul, hb_sesq, smul_eq_mul, mul_ite, mul_one, mul_zero] at hpair
    rw [Finset.sum_ite_eq] at hpair
    simp only [Finset.mem_univ, ↓reduceIte] at hpair
    exact hpair
  let B : Module.Basis (Fin 4) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank' bVec hb_linInd (by simp [hdimV])
  have hB_apply : ∀ i : Fin 4, B i = bVec i := fun i => by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hB_sesq : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0 := by
    intro i j
    rw [hB_apply i, hB_apply j]
    exact hb_sesq i j
  have hB_bilin_zero : ∀ i j : Fin 4, R.bilin (B i) (B j) = 0 := by
    intro i j
    have h := congrArg Complex.im (hB_sesq i j)
    rw [RiemannForm.toSesq_apply] at h
    split_ifs at h <;> simpa using h
  have hB_bilin_I : ∀ i j : Fin 4, R.bilin (B i) (Complex.I • B j) = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg Complex.re (hB_sesq i j)
    rw [RiemannForm.toSesq_apply] at h
    split_ifs at h with hij <;> simp [hij] at h ⊢ <;> exact h
  refine ⟨B, ?_, ?_, ?_, ?_, hB_sesq, hB_bilin_zero, hB_bilin_I,
    cellVolume_eq_one_of_sesq_orthonormal L R M B hB_sesq⟩
  · rw [hB_apply 0]; exact (hmem_plus e₀).mp he0_mem
  · rw [hB_apply 1]; exact (hmem_plus e₁).mp he1_mem
  · rw [hB_apply 2]; exact (hmem_minus e₂).mp he2_mem
  · rw [hB_apply 3]; exact (hmem_minus e₃).mp he3_mem

end

end TruthMines.Results.MarkmanWeilSecantHochschild
