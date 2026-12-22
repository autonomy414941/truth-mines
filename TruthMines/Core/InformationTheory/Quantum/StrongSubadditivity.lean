module

public import Mathlib.Analysis.SpecificLimits.Basic
public import TruthMines.Core.InformationTheory.Quantum.RelativeEntropy
public import TruthMines.Core.InformationTheory.Quantum.SchmidtDecomposition
public import TruthMines.Core.InformationTheory.Quantum.UhlmannFidelity

/-!
# Strong Subadditivity of von Neumann Entropy

Lieb and Ruskai's tripartite entropy inequalities for the existing finite-dimensional
`DensityMatrix` (trace one, positive semidefinite) and product-index partial trace.

For faithful states, trace out the first subsystem in the comparison between the state and
its left marginal tensored with the identity. This comparison matrix need not have trace one.
The two relative entropies simplify to differences of two von Neumann entropies. To remove
faithfulness, mix with the uniform state: the eigenbasis is fixed along the mixture and every
marginal is the same convex mixture with its own uniform state. The scalar function
`Real.negMulLog` is continuous even at zero.

The second inequality follows by purifying the state, applying the first inequality to three
of the four subsystems, and using equality of complementary pure-state marginal entropies.
Both inequalities also hold for unnormalized positive semidefinite matrices: normalization
scales all four entropies by the same positive factor and adds a common term that cancels.

Reference: E. H. Lieb and M. B. Ruskai, *Proof of the strong subadditivity of quantum-mechanical
entropy*, J. Math. Phys. **14** (1973), 1938–1941, Theorem 2(i)–(ii).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open TruthMines.Core

namespace TruthMines.Core.InformationTheory.Quantum

variable {A B C ι κ : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype ι] [Fintype κ]

/-- Transport a density matrix to a new basis by pulling back both indices along a bijection
from the new indices `κ` to the original indices `ι`. -/
def DensityMatrix.reindex (ρ : DensityMatrix ι) (e : κ ≃ ι) : DensityMatrix κ where
  mat := ρ.mat.submatrix e e
  posSemidef := ρ.posSemidef.submatrix e
  trace_one := by
    change (∑ j, ρ.mat (e j) (e j)) = 1
    exact (Equiv.sum_comp e (fun i => ρ.mat i i)).trans ρ.trace_one

private theorem marginalB_compatible (ρ : DensityMatrix ((A × B) × C)) :
    ρ.marginalLeft.marginalRight =
      (ρ.reindex (Equiv.prodAssoc A B C).symm).marginalRight.marginalLeft := by
  apply DensityMatrix.ext
  ext i j
  change (∑ a : A, ∑ c : C, ρ.mat ((a,i),c) ((a,j),c)) =
    ∑ c : C, ∑ a : A, ρ.mat ((a,i),c) ((a,j),c)
  exact Finset.sum_comm

omit [Fintype B] [Fintype C] in
private theorem traceOutFirst_reference (X : Matrix (A × B) (A × B) ℂ) (Z : Matrix C C ℂ) :
    partialTraceLeft ((X ⊗ₖ Z).submatrix (Equiv.prodAssoc A B C).symm
      (Equiv.prodAssoc A B C).symm) = partialTraceLeft X ⊗ₖ Z := by
  ext ⟨i,k⟩ ⟨j,l⟩
  change (∑ a : A, X (a,i) (a,j) * Z k l) =
    (∑ a : A, X (a,i) (a,j)) * Z k l
  rw [Finset.sum_mul]

private theorem trace_tensor_reference [DecidableEq κ] (X : Matrix ι ι ℂ)
    (M : Matrix (ι × κ) (ι × κ) ℂ) (hX : X.IsHermitian) :
    (M * (X ⊗ₖ (1 : Matrix κ κ ℂ))).trace = (partialTraceRight M * X).trace := by
  have h := hsInner_partialTraceRight X M
  have hK : (X ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ = X ⊗ₖ (1 : Matrix κ κ ℂ) := by
    rw [Matrix.conjTranspose_kronecker, hX.eq, Matrix.conjTranspose_one]
  change (Xᴴ * partialTraceRight M).trace = ((X ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * M).trace at h
  rw [hX.eq, hK, Matrix.trace_mul_comm X, Matrix.trace_mul_comm (X ⊗ₖ (1 : Matrix κ κ ℂ))] at h
  exact h.symm

private theorem uniform_product [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] :
    DensityMatrix.uniform (ι × κ) = (DensityMatrix.uniform ι).kronecker (DensityMatrix.uniform κ) := by
  apply DensityMatrix.ext
  change ((Fintype.card (ι × κ) : ℂ)⁻¹) • (1 : Matrix (ι × κ) (ι × κ) ℂ) =
    (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) ⊗ₖ
    (((Fintype.card κ : ℂ)⁻¹) • (1 : Matrix κ κ ℂ))
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv]

private theorem state_has_basis (ρ : DensityMatrix ι) : Nonempty ι := by
  by_contra h
  have htr : ρ.mat.trace = 0 := by
    unfold Matrix.trace
    exact Finset.sum_eq_zero fun i _ => (h ⟨i⟩).elim
  exact zero_ne_one (htr.symm.trans ρ.trace_one)

private noncomputable def affineState (ρ σ : DensityMatrix ι) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    DensityMatrix ι where
  mat := (1 - t) • ρ.mat + t • σ.mat
  posSemidef := (ρ.posSemidef.smul (sub_nonneg.mpr h1)).add (σ.posSemidef.smul h0)
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_one, σ.trace_one]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, mul_one, sub_add_cancel]

private theorem uniform_faithful [DecidableEq ι] [Nonempty ι] :
    (DensityMatrix.uniform ι).mat.PosDef := by
  change (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)).PosDef
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  have h : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (inv_pos.mpr h))

private theorem affineUniform_faithful [DecidableEq ι] [Nonempty ι]
    (ρ : DensityMatrix ι) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    (affineState ρ (DensityMatrix.uniform ι) t ht.le h1).mat.PosDef := by
  change ((1 - t) • ρ.mat + t • (DensityMatrix.uniform ι).mat).PosDef
  rw [add_comm]
  exact (uniform_faithful.smul ht).add_posSemidef (ρ.posSemidef.smul (sub_nonneg.mpr h1))

private theorem marginalLeft_affine (ρ σ : DensityMatrix (ι × κ))
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (affineState ρ σ t h0 h1).marginalLeft =
      affineState ρ.marginalLeft σ.marginalLeft t h0 h1 := by
  apply DensityMatrix.ext
  change partialTraceRight (((1 - t : ℝ) : ℂ) • ρ.mat + (t : ℂ) • σ.mat) =
    (((1 - t : ℝ) : ℂ) • partialTraceRight ρ.mat + (t : ℂ) • partialTraceRight σ.mat)
  rw [partialTraceRight_add, partialTraceRight_smul, partialTraceRight_smul]

private theorem marginalRight_affine (ρ σ : DensityMatrix (ι × κ))
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (affineState ρ σ t h0 h1).marginalRight =
      affineState ρ.marginalRight σ.marginalRight t h0 h1 := by
  apply DensityMatrix.ext
  change partialTraceLeft (((1 - t : ℝ) : ℂ) • ρ.mat + (t : ℂ) • σ.mat) =
    (((1 - t : ℝ) : ℂ) • partialTraceLeft ρ.mat + (t : ℂ) • partialTraceLeft σ.mat)
  rw [partialTraceLeft_add, partialTraceLeft_smul, partialTraceLeft_smul]

private theorem marginalLeft_affineUniform [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (ρ : DensityMatrix (ι × κ)) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (affineState ρ (DensityMatrix.uniform (ι × κ)) t h0 h1).marginalLeft =
      affineState ρ.marginalLeft (DensityMatrix.uniform ι) t h0 h1 := by
  rw [marginalLeft_affine, uniform_product, DensityMatrix.marginalLeft_kronecker]

private theorem marginalRight_affineUniform [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (ρ : DensityMatrix (ι × κ)) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (affineState ρ (DensityMatrix.uniform (ι × κ)) t h0 h1).marginalRight =
      affineState ρ.marginalRight (DensityMatrix.uniform κ) t h0 h1 := by
  rw [marginalRight_affine, uniform_product, DensityMatrix.marginalRight_kronecker]

private theorem reindex_affine (ρ σ : DensityMatrix ι) (e : κ ≃ ι)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (affineState ρ σ t h0 h1).reindex e =
      affineState (ρ.reindex e) (σ.reindex e) t h0 h1 := by
  apply DensityMatrix.ext
  rfl

private theorem uniform_reindex [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (e : κ ≃ ι) : (DensityMatrix.uniform ι).reindex e = DensityMatrix.uniform κ := by
  apply DensityMatrix.ext
  change ((((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)).submatrix e e) =
    ((Fintype.card κ : ℂ)⁻¹) • (1 : Matrix κ κ ℂ)
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, ← Fintype.card_congr e]

private theorem reindex_affineUniform [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (ρ : DensityMatrix ι) (e : κ ≃ ι) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (affineState ρ (DensityMatrix.uniform ι) t h0 h1).reindex e =
      affineState (ρ.reindex e) (DensityMatrix.uniform κ) t h0 h1 := by
  rw [reindex_affine, uniform_reindex]

private theorem entropy_diagonal_form [DecidableEq ι] (ρ : DensityMatrix ι) (v : ι → ℝ)
    (h : ρ.mat = Matrix.diagonal (fun i => (v i : ℂ))) :
    ρ.vonNeumannEntropy = ∑ i, Real.negMulLog (v i) := by
  rw [DensityMatrix.vonNeumannEntropy_eq_roots_sum, h, Matrix.charpoly_diagonal]
  have hroots : (∏ i, (Polynomial.X - Polynomial.C (v i : ℂ))).roots =
      Finset.univ.val.map (fun i => (v i : ℂ)) := by
    have hr := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map (fun i : ι => (v i : ℂ)))
    simpa only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def] using hr
  rw [hroots, Multiset.map_map]
  simp only [Function.comp_apply, Complex.ofReal_re]
  rfl

private theorem continuous_scalar_entropy_path (v : ι → ℝ) (c : ℝ) :
    Continuous (fun t : ℝ => ∑ i, Real.negMulLog ((1 - t) * v i + t * c)) := by
  fun_prop

open Filter
open scoped Topology

private theorem entropy_affineUniform_spectrum [DecidableEq ι] [Nonempty ι]
    (ρ : DensityMatrix ι) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (affineState ρ (DensityMatrix.uniform ι) t h0 h1).vonNeumannEntropy =
      ∑ i, Real.negMulLog ((1 - t) * ρ.isHermitian.eigenvalues i +
        t * (Fintype.card ι : ℝ)⁻¹) := by
  let σ := affineState ρ (DensityMatrix.uniform ι) t h0 h1
  let v : ι → ℝ := fun i => (1 - t) * ρ.isHermitian.eigenvalues i + t * (Fintype.card ι : ℝ)⁻¹
  let U : Matrix ι ι ℂ := ↑ρ.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (ρ.isHermitian.eigenvalues i : ℂ))
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := ρ.isHermitian.eigenvectorUnitary.2
  have hUL : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU' : Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hUL)
  have he : ρ.mat = U * D * Uᴴ := ρ.isHermitian.spectral_theorem
  have hC : Uᴴ * ρ.mat * U = D := by
    calc
      _ = Uᴴ * (U * D * Uᴴ) * U := congrArg (fun X => Uᴴ * X * U) he
      _ = (Uᴴ * U) * D * (Uᴴ * U) := by noncomm_ring
      _ = _ := by rw [hUL, one_mul, mul_one]
  have hI : Uᴴ * (DensityMatrix.uniform ι).mat * U = (DensityMatrix.uniform ι).mat := by
    change Uᴴ * (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) * U =
      ((Fintype.card ι : ℂ)⁻¹) • 1
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hUL]
  have hD : (σ.conjUnitary Uᴴ hU').mat = Matrix.diagonal (fun i => (v i : ℂ)) := by
    change Uᴴ * ((1 - t) • ρ.mat + t • (DensityMatrix.uniform ι).mat) * (Uᴴ)ᴴ = _
    simp only [Matrix.conjTranspose_conjTranspose, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, hC, hI]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, DensityMatrix.uniform, v, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    · simp [D, DensityMatrix.uniform, Matrix.smul_apply, hij]
  exact (DensityMatrix.vonNeumannEntropy_conjUnitary σ Uᴴ hU').symm.trans
    (entropy_diagonal_form _ v hD)

open scoped Topology in
private theorem entropy_affineUniform_limit [DecidableEq ι] [Nonempty ι]
    (ρ : DensityMatrix ι) (t : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ t n) (h1 : ∀ n, t n ≤ 1)
    (ht : Filter.Tendsto t Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n => (affineState ρ (DensityMatrix.uniform ι) (t n) (h0 n) (h1 n)).vonNeumannEntropy)
      Filter.atTop (𝓝 ρ.vonNeumannEntropy) := by
  have hfun :
      (fun n => (affineState ρ (DensityMatrix.uniform ι) (t n) (h0 n) (h1 n)).vonNeumannEntropy) =
        fun n => ∑ i, Real.negMulLog ((1 - t n) * ρ.isHermitian.eigenvalues i +
          t n * (Fintype.card ι : ℝ)⁻¹) :=
    funext fun n => entropy_affineUniform_spectrum ρ (t n) (h0 n) (h1 n)
  rw [hfun, DensityMatrix.vonNeumannEntropy_eq_sum_negMulLog]
  let g : ℝ → ℝ := fun s => ∑ i, Real.negMulLog ((1 - s) * ρ.isHermitian.eigenvalues i +
    s * (Fintype.card ι : ℝ)⁻¹)
  have hg : Continuous g := continuous_scalar_entropy_path _ _
  have hlim : Filter.Tendsto g (𝓝 (0 : ℝ)) (𝓝 (g 0)) := hg.continuousAt
  simpa [g, Function.comp_def] using (hlim.comp ht)

private def tripartiteEntropyInequality [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : DensityMatrix ((A × B) × C)) : Prop :=
  ρ.vonNeumannEntropy + ρ.marginalLeft.marginalRight.vonNeumannEntropy ≤
    ρ.marginalLeft.vonNeumannEntropy +
      (ρ.reindex (Equiv.prodAssoc A B C).symm).marginalRight.vonNeumannEntropy

private theorem extendTripartiteEntropyFromFaithful [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (hfaith : ∀ ρ : DensityMatrix ((A × B) × C), ρ.mat.PosDef → tripartiteEntropyInequality ρ)
    (ρ : DensityMatrix ((A × B) × C)) : tripartiteEntropyInequality ρ := by
  obtain ⟨⟨⟨a,b⟩,c⟩⟩ := state_has_basis ρ
  have : Nonempty A := ⟨a⟩
  have : Nonempty B := ⟨b⟩
  have : Nonempty C := ⟨c⟩
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht0 (n : ℕ) : 0 < t n := div_pos zero_lt_one (by positivity)
  have ht1 (n : ℕ) : t n ≤ 1 := by
    change 1 / ((n : ℝ) + 1) ≤ 1
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : Filter.Tendsto t Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let σ (n : ℕ) := affineState ρ (DensityMatrix.uniform ((A × B) × C)) (t n) (ht0 n).le (ht1 n)
  have hABC :
      Filter.Tendsto (fun n => (σ n).vonNeumannEntropy) Filter.atTop (𝓝 ρ.vonNeumannEntropy) :=
    entropy_affineUniform_limit ρ t (fun n => (ht0 n).le) ht1 ht
  have hAB :
      Filter.Tendsto (fun n => (σ n).marginalLeft.vonNeumannEntropy) Filter.atTop
        (𝓝 ρ.marginalLeft.vonNeumannEntropy) := by
    simpa only [σ, marginalLeft_affineUniform] using
      entropy_affineUniform_limit ρ.marginalLeft t (fun n => (ht0 n).le) ht1 ht
  have hB :
      Filter.Tendsto (fun n => (σ n).marginalLeft.marginalRight.vonNeumannEntropy) Filter.atTop
        (𝓝 ρ.marginalLeft.marginalRight.vonNeumannEntropy) := by
    simpa only [σ, marginalLeft_affineUniform, marginalRight_affineUniform] using
      entropy_affineUniform_limit ρ.marginalLeft.marginalRight t (fun n => (ht0 n).le) ht1 ht
  have hBC :
      Filter.Tendsto
        (fun n => ((σ n).reindex (Equiv.prodAssoc A B C).symm).marginalRight.vonNeumannEntropy)
        Filter.atTop (𝓝 (ρ.reindex (Equiv.prodAssoc A B C).symm).marginalRight.vonNeumannEntropy) := by
    simpa only [σ, reindex_affineUniform, marginalRight_affineUniform] using
      entropy_affineUniform_limit (ρ.reindex (Equiv.prodAssoc A B C).symm).marginalRight
        t (fun n => (ht0 n).le) ht1 ht
  exact le_of_tendsto_of_tendsto (hABC.add hB) (hAB.add hBC) <|
    Filter.Eventually.of_forall fun n => hfaith (σ n) (affineUniform_faithful ρ (ht0 n) (ht1 n))

private theorem trace_realCfc_spectrum [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (g : ℝ → ℝ) :
    (cfc g M).trace.re = ∑ i, g (hM.eigenvalues i) := by
  rw [hM.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Matrix ι ι ℂ := ↑hM.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  have hstar : (star hM.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
  rw [hstar, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  simp [Function.comp_apply]

private theorem entropy_trace_using_mathlib [DecidableEq ι] (ρ : DensityMatrix ι) :
    (ρ.mat * CFC.log ρ.mat).trace.re = -ρ.vonNeumannEntropy := by
  have hlogCont : ContinuousOn Real.log (spectrum ℝ ρ.mat) :=
    ρ.mat.finite_real_spectrum.continuousOn _
  have hprod : cfc (fun x : ℝ => x * Real.log x) ρ.mat = ρ.mat * CFC.log ρ.mat := by
    rw [cfc_mul (f := fun x : ℝ => x) (g := Real.log) ρ.mat continuous_id.continuousOn hlogCont,
      cfc_id' ℝ ρ.mat ρ.isHermitian.isSelfAdjoint]
    rfl
  rw [← hprod, trace_realCfc_spectrum ρ.isHermitian, ρ.vonNeumannEntropy_eq_sum_negMulLog]
  simp [Real.negMulLog_def]

/-- Changing the index labels of a density matrix preserves its von Neumann entropy. -/
theorem DensityMatrix.vonNeumannEntropy_reindex [DecidableEq ι] [DecidableEq κ]
    (ρ : DensityMatrix ι) (e : κ ≃ ι) :
    (ρ.reindex e).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [DensityMatrix.vonNeumannEntropy_eq_roots_sum, DensityMatrix.vonNeumannEntropy_eq_roots_sum]
  have h : (ρ.reindex e).mat.charpoly = ρ.mat.charpoly :=
    Matrix.charpoly_reindex e.symm ρ.mat
  rw [h]

private theorem relativeEntropy_against_left_tensor_identity [DecidableEq ι] [DecidableEq κ]
    (ρ : DensityMatrix (ι × κ)) :
    posDefRelativeEntropy ρ.mat (ρ.marginalLeft.mat ⊗ₖ (1 : Matrix κ κ ℂ)) =
      ρ.marginalLeft.vonNeumannEntropy - ρ.vonNeumannEntropy := by
  have hlog : CFC.log (ρ.marginalLeft.mat ⊗ₖ (1 : Matrix κ κ ℂ)) =
      CFC.log ρ.marginalLeft.mat ⊗ₖ (1 : Matrix κ κ ℂ) :=
    cfc_kronecker_one_right ρ.marginalLeft.isHermitian Real.log
  have hmatching : (ρ.mat * (CFC.log ρ.marginalLeft.mat ⊗ₖ (1 : Matrix κ κ ℂ))).trace =
      (ρ.marginalLeft.mat * CFC.log ρ.marginalLeft.mat).trace :=
    trace_tensor_reference _ _ <| Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log
  rw [posDefRelativeEntropy, hlog, mul_sub, Matrix.trace_sub, Complex.sub_re, hmatching,
    entropy_trace_using_mathlib ρ, entropy_trace_using_mathlib ρ.marginalLeft]
  ring

/-- **Lieb–Ruskai strong subadditivity** (1973, Theorem 2(i)).
For every tripartite density matrix, `S(ABC) + S(B) ≤ S(AB) + S(BC)`, including singular states. -/
theorem DensityMatrix.vonNeumannEntropy_strongSubadditivity
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : DensityMatrix ((A × B) × C)) :
    ρ.vonNeumannEntropy + ρ.marginalLeft.marginalRight.vonNeumannEntropy ≤
      ρ.marginalLeft.vonNeumannEntropy +
        (ρ.reindex (Equiv.prodAssoc A B C).symm).marginalRight.vonNeumannEntropy := by
  change tripartiteEntropyInequality ρ
  apply extendTripartiteEntropyFromFaithful _ ρ
  intro v hv
  obtain ⟨⟨⟨a,b⟩,c⟩⟩ := state_has_basis v
  have : Nonempty C := ⟨c⟩
  let e := (Equiv.prodAssoc A B C).symm
  let τ := v.reindex e
  let Ω := v.marginalLeft.mat ⊗ₖ (1 : Matrix C C ℂ)
  have hΩ : Ω.PosDef := (posDef_partialTraceRight hv).kronecker Matrix.PosDef.one
  have hcompat : v.marginalLeft.marginalRight = τ.marginalRight.marginalLeft :=
    marginalB_compatible v
  have hΩpt : partialTraceLeft (Ω.submatrix e e) =
      τ.marginalRight.marginalLeft.mat ⊗ₖ (1 : Matrix C C ℂ) := by
    calc
      _ = v.marginalLeft.marginalRight.mat ⊗ₖ (1 : Matrix C C ℂ) :=
        traceOutFirst_reference v.marginalLeft.mat (1 : Matrix C C ℂ)
      _ = _ := by rw [hcompat]
  have hD := posDefRelativeEntropy_partialTraceLeft_le
    (hv.submatrix e.injective) (hΩ.submatrix e.injective)
  change posDefRelativeEntropy τ.marginalRight.mat (partialTraceLeft (Ω.submatrix e e)) ≤
    posDefRelativeEntropy (v.mat.submatrix e e) (Ω.submatrix e e) at hD
  rw [hΩpt, posDefRelativeEntropy_submatrix_equiv e hv.isHermitian hΩ.isHermitian] at hD
  have hbefore : posDefRelativeEntropy v.mat Ω =
      v.marginalLeft.vonNeumannEntropy - v.vonNeumannEntropy :=
    relativeEntropy_against_left_tensor_identity v
  have hafter : posDefRelativeEntropy τ.marginalRight.mat
      (τ.marginalRight.marginalLeft.mat ⊗ₖ (1 : Matrix C C ℂ)) =
        τ.marginalRight.marginalLeft.vonNeumannEntropy - τ.marginalRight.vonNeumannEntropy :=
    relativeEntropy_against_left_tensor_identity τ.marginalRight
  rw [hbefore, hafter, ← hcompat] at hD
  change v.vonNeumannEntropy + v.marginalLeft.marginalRight.vonNeumannEntropy ≤
    v.marginalLeft.vonNeumannEntropy + τ.marginalRight.vonNeumannEntropy
  linarith

private def reorderBADC (A B C D : Type*) : (((B × A) × D) × C) ≃ (((A × B) × C) × D) where
  toFun p := (((p.1.1.2, p.1.1.1), p.2), p.1.2)
  invFun p := (((p.1.1.2, p.1.1.1), p.2), p.1.2)
  left_inv := by rintro ⟨⟨⟨b,a⟩,d⟩,c⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,d⟩; rfl

private def reorderADBC (A B C D : Type*) : ((A × D) × (B × C)) ≃ (((A × B) × C) × D) where
  toFun p := (((p.1.1, p.2.1), p.2.2), p.1.2)
  invFun p := ((p.1.1.1, p.2), (p.1.1.2, p.1.2))
  left_inv := by rintro ⟨⟨a,d⟩,⟨b,c⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,d⟩; rfl

private theorem entropy_equal_reindexPureMarginals {T X Y : Type*} [Fintype T] [Fintype X]
    [Fintype Y] [DecidableEq X] [DecidableEq Y] {ψ : T → ℂ}
    (hψ : ∑ i : T, ‖ψ i‖ ^ 2 = 1) (e : X × Y ≃ T) :
    ((DensityMatrix.pureVec hψ).reindex e).marginalLeft.vonNeumannEntropy =
      ((DensityMatrix.pureVec hψ).reindex e).marginalRight.vonNeumannEntropy := by
  have hn : ∑ i : X × Y, ‖(ψ ∘ e) i‖ ^ 2 = 1 :=
    (Equiv.sum_comp e (fun j => ‖ψ j‖ ^ 2)).trans hψ
  have he : (DensityMatrix.pureVec hψ).reindex e = DensityMatrix.pureVec hn := by
    apply DensityMatrix.ext
    rfl
  rw [he]
  exact DensityMatrix.vonNeumannEntropy_marginalLeft_pureVec hn

private theorem weakTripartiteEntropy_from_SSA_and_pureAncilla [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq κ]
    (hSSA : ∀ τ : DensityMatrix ((B × A) × κ), tripartiteEntropyInequality τ)
    (ρ : DensityMatrix ((A × B) × C)) {ψ : (((A × B) × C) × κ) → ℂ}
    (hψ : ∑ i : ((A × B) × C) × κ, ‖ψ i‖ ^ 2 = 1)
    (hPur : (DensityMatrix.pureVec hψ).marginalLeft = ρ) :
    ρ.marginalLeft.marginalLeft.vonNeumannEntropy + ρ.marginalRight.vonNeumannEntropy ≤
      ρ.marginalLeft.vonNeumannEntropy +
        (ρ.reindex (Equiv.prodAssoc A B C).symm).marginalRight.vonNeumannEntropy := by
  let P := DensityMatrix.pureVec hψ
  let W := P.reindex (reorderBADC A B C κ)
  let V := P.reindex (reorderADBC A B C κ)
  let τ := W.marginalLeft
  let ad := (τ.reindex (Equiv.prodAssoc B A κ).symm).marginalRight
  let bc := (ρ.reindex (Equiv.prodAssoc A B C).symm).marginalRight
  have hBA : τ.marginalLeft = ρ.marginalLeft.reindex (Equiv.prodComm B A) := by
    rw [← hPur]
    apply DensityMatrix.ext
    ext ⟨b,a⟩ ⟨b',a'⟩
    change (∑ d : κ, ∑ c : C, P.mat (((a,b),c),d) (((a',b'),c),d)) =
      ∑ c : C, ∑ d : κ, P.mat (((a,b),c),d) (((a',b'),c),d)
    exact Finset.sum_comm
  have hA : τ.marginalLeft.marginalRight = ρ.marginalLeft.marginalLeft := by
    rw [hBA]
    apply DensityMatrix.ext
    rfl
  have hAD : ad = V.marginalLeft := by
    apply DensityMatrix.ext
    ext ⟨a,d⟩ ⟨a',d'⟩
    change (∑ b : B, ∑ c : C, P.mat (((a,b),c),d) (((a',b),c),d')) =
      ∑ p : B × C, P.mat (((a,p.1),p.2),d) (((a',p.1),p.2),d')
    rw [Fintype.sum_prod_type]
  have hBC : V.marginalRight = bc := by
    change V.marginalRight = (ρ.reindex (Equiv.prodAssoc A B C).symm).marginalRight
    rw [← hPur]
    apply DensityMatrix.ext
    ext ⟨b,c⟩ ⟨b',c'⟩
    change (∑ p : A × κ, P.mat (((p.1,b),c),p.2) (((p.1,b'),c'),p.2)) =
      ∑ a : A, ∑ d : κ, P.mat (((a,b),c),d) (((a,b'),c'),d)
    rw [Fintype.sum_prod_type]
  have hC : W.marginalRight = ρ.marginalRight := by
    rw [← hPur]
    apply DensityMatrix.ext
    ext c c'
    change (∑ p : (B × A) × κ, P.mat (((p.1.2,p.1.1),c),p.2) (((p.1.2,p.1.1),c'),p.2)) =
      ∑ p : A × B, ∑ d : κ, P.mat ((p,c),d) ((p,c'),d)
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hSW : τ.vonNeumannEntropy = W.marginalRight.vonNeumannEntropy :=
    entropy_equal_reindexPureMarginals hψ (reorderBADC A B C κ)
  have hSV : V.marginalLeft.vonNeumannEntropy = V.marginalRight.vonNeumannEntropy :=
    entropy_equal_reindexPureMarginals hψ (reorderADBC A B C κ)
  have h := hSSA τ
  change τ.vonNeumannEntropy + τ.marginalLeft.marginalRight.vonNeumannEntropy ≤
    τ.marginalLeft.vonNeumannEntropy + ad.vonNeumannEntropy at h
  rw [hSW, hC, hA, hBA, DensityMatrix.vonNeumannEntropy_reindex, hAD, hSV, hBC] at h
  exact (add_comm _ _).ge.trans h

/-- **Lieb–Ruskai weak monotonicity** (1973, Theorem 2(ii)).
For every tripartite density matrix, `S(A) + S(C) ≤ S(AB) + S(BC)`. -/
theorem DensityMatrix.vonNeumannEntropy_weakMonotonicity
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : DensityMatrix ((A × B) × C)) :
    ρ.marginalLeft.marginalLeft.vonNeumannEntropy + ρ.marginalRight.vonNeumannEntropy ≤
      ρ.marginalLeft.vonNeumannEntropy +
        (ρ.reindex (Equiv.prodAssoc A B C).symm).marginalRight.vonNeumannEntropy := by
  obtain ⟨ψ, _, hψ, _, hPur, _, _⟩ := exists_vector_purification_eq_rootFidelity ρ ρ
  exact weakTripartiteEntropy_from_SSA_and_pureAncilla
    (fun τ => DensityMatrix.vonNeumannEntropy_strongSubadditivity τ) ρ hψ hPur

section UnnormalizedPositive

variable [DecidableEq ι]

/-- Trace entropy `Tr(-M log M)` of a positive semidefinite matrix, without a trace-one
normalization. At zero eigenvalues the scalar entropy function has value zero. -/
noncomputable def matrixVonNeumannTraceEntropy (M : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.negMulLog M).trace.re

private theorem spectralEntropy_smul (M : Matrix ι ι ℂ) (hM : M.IsHermitian) {r : ℝ} (hr : 0 < r) :
    matrixVonNeumannTraceEntropy (r • M) = r * matrixVonNeumannTraceEntropy M - r * Real.log r * M.trace.re := by
  have hcont : Continuous Real.negMulLog := by fun_prop
  have hformula : (fun x : ℝ => Real.negMulLog (r * x)) =
      (fun x : ℝ => r • Real.negMulLog x - (r * Real.log r) • x) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, Real.negMulLog_zero]
    · simp only [Real.negMulLog_def, Real.log_mul hr.ne' hx, smul_eq_mul]
      ring
  have hfun : cfc Real.negMulLog (r • M) = r • cfc Real.negMulLog M - (r * Real.log r) • M := by
    rw [← cfc_comp_const_mul r Real.negMulLog M hcont.continuousOn hM.isSelfAdjoint, hformula,
      cfc_sub (fun x : ℝ => r • Real.negMulLog x) (fun x : ℝ => (r * Real.log r) • x) M,
      cfc_smul r Real.negMulLog M hcont.continuousOn,
      cfc_smul_id (p := IsSelfAdjoint) (R := ℝ) (r * Real.log r) M hM.isSelfAdjoint]
  unfold matrixVonNeumannTraceEntropy
  rw [hfun, Matrix.trace_sub, Complex.sub_re, Matrix.trace_smul, Matrix.trace_smul]
  simp [Complex.real_smul, Complex.mul_re]

omit [DecidableEq ι] in
private theorem normalized_positiveMatrix (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (hne : M ≠ 0) :
    ∃ (ρ : DensityMatrix ι), 0 < M.trace.re ∧ M = M.trace.re • ρ.mat := by
  have htr := RCLike.nonneg_iff.mp hM.trace_nonneg
  have hn : M.trace.re ≠ 0 := by
    intro hz
    exact hne ((hM.trace_eq_zero_iff).mp (Complex.ext hz htr.2))
  have hr : 0 < M.trace.re := lt_of_le_of_ne htr.1 (Ne.symm hn)
  have hreal : M.trace = (M.trace.re : ℂ) := Complex.ext rfl htr.2
  let ρ : DensityMatrix ι :=
    { mat := (M.trace.re)⁻¹ • M
      posSemidef := hM.smul (inv_nonneg.mpr hr.le)
      trace_one := by
        rw [Matrix.trace_smul, Complex.real_smul]
        conv_lhs => rhs; rw [hreal]
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one] }
  refine ⟨ρ, hr, ?_⟩
  change M = M.trace.re • ((M.trace.re)⁻¹ • M)
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- Matrix trace entropy agrees with the existing state entropy on trace-one matrices. -/
theorem DensityMatrix.matrixVonNeumannTraceEntropy_mat (ρ : DensityMatrix ι) :
    matrixVonNeumannTraceEntropy ρ.mat = ρ.vonNeumannEntropy := by
  rw [matrixVonNeumannTraceEntropy, trace_realCfc_spectrum ρ.isHermitian,
    ρ.vonNeumannEntropy_eq_sum_negMulLog]

private theorem spectralEntropy_scaled_density (ρ : DensityMatrix ι)
    {r : ℝ} (hr : 0 < r) :
    matrixVonNeumannTraceEntropy (r • ρ.mat) = r * ρ.vonNeumannEntropy - r * Real.log r := by
  rw [spectralEntropy_smul _ ρ.isHermitian hr, ρ.matrixVonNeumannTraceEntropy_mat,
    ρ.trace_one, Complex.one_re, mul_one]

/-- **Lieb–Ruskai inequalities for arbitrary positive semidefinite matrices** (1973,
Theorem 2(i)–(ii), finite-dimensional version). There is no trace-one assumption.
For a density matrix `ρ` and `r > 0`, trace entropy satisfies `S(rρ) = r S(ρ) - r log r`.
The common additive terms cancel and the positive factor `r` preserves both inequalities.
A separate zero-matrix case also covers empty register types. -/
theorem matrixVonNeumannTraceEntropy_liebRuskai
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (M : Matrix ((A × B) × C) ((A × B) × C) ℂ) (hM : M.PosSemidef) :
    let e := (Equiv.prodAssoc A B C).symm
    let bc := partialTraceLeft (M.submatrix e e)
    (matrixVonNeumannTraceEntropy M + matrixVonNeumannTraceEntropy (partialTraceLeft (partialTraceRight M)) ≤
      matrixVonNeumannTraceEntropy (partialTraceRight M) + matrixVonNeumannTraceEntropy bc) ∧
    (matrixVonNeumannTraceEntropy (partialTraceRight (partialTraceRight M)) +
      matrixVonNeumannTraceEntropy (partialTraceLeft M) ≤
        matrixVonNeumannTraceEntropy (partialTraceRight M) + matrixVonNeumannTraceEntropy bc) := by
  dsimp only
  by_cases hzero : M = 0
  · subst M
    simp [matrixVonNeumannTraceEntropy, Real.negMulLog_zero]
  obtain ⟨ρ,hr,hrep⟩ := normalized_positiveMatrix M hM hzero
  let r := M.trace.re
  change 0 < r at hr
  change M = r • ρ.mat at hrep
  let e := (Equiv.prodAssoc A B C).symm
  let τ := ρ.reindex e
  have hAB : partialTraceRight M = r • ρ.marginalLeft.mat := by
    rw [hrep]
    exact partialTraceRight_smul (r : ℂ) ρ.mat
  have hA : partialTraceRight (partialTraceRight M) =
      r • ρ.marginalLeft.marginalLeft.mat := by
    rw [hAB]
    exact partialTraceRight_smul (r : ℂ) ρ.marginalLeft.mat
  have hB : partialTraceLeft (partialTraceRight M) =
      r • ρ.marginalLeft.marginalRight.mat := by
    rw [hAB]
    exact partialTraceLeft_smul (r : ℂ) ρ.marginalLeft.mat
  have hC : partialTraceLeft M = r • ρ.marginalRight.mat := by
    rw [hrep]
    exact partialTraceLeft_smul (r : ℂ) ρ.mat
  have hBC : partialTraceLeft (M.submatrix e e) = r • τ.marginalRight.mat := by
    rw [hrep]
    exact partialTraceLeft_smul (r : ℂ) τ.mat
  have hstrong := ρ.vonNeumannEntropy_strongSubadditivity
  change ρ.vonNeumannEntropy + ρ.marginalLeft.marginalRight.vonNeumannEntropy ≤
    ρ.marginalLeft.vonNeumannEntropy + τ.marginalRight.vonNeumannEntropy at hstrong
  change _ ≤ _ + matrixVonNeumannTraceEntropy (partialTraceLeft (M.submatrix e e)) ∧
    _ ≤ _ + matrixVonNeumannTraceEntropy (partialTraceLeft (M.submatrix e e))
  constructor
  · rw [hB, hAB, hBC, hrep]
    simp only [spectralEntropy_scaled_density _ hr]
    nlinarith only [mul_le_mul_of_nonneg_left hstrong hr.le]
  · rw [hA, hC, hAB, hBC]
    simp only [spectralEntropy_scaled_density _ hr]
    nlinarith only [mul_le_mul_of_nonneg_left ρ.vonNeumannEntropy_weakMonotonicity hr.le]

end UnnormalizedPositive

end TruthMines.Core.InformationTheory.Quantum
