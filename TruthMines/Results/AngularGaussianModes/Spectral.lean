module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import TruthMines.Results.AngularGaussianModes.Defs

/-!
# Transverse Spectral Decomposition, Determinant Constraint, and Angular Arcs

This module establishes the linear-algebraic and spherical-coordinate foundations for an ESAG
covariance matrix `V` with `IsESAGParams α e V`:

* Symmetry and inverse identities for `V` and `V⁻¹` (`cov_transpose`, `cov_inv_mulVec_axis`,
  `cov_inv_transpose`, `cov_inv_pos`);
* Spectral decomposition of `V` restricted to `transverseSubspace e` (`e⊥`, of dimension `d - 1 ≥ 1`)
  yielding an orthonormal eigenbasis `{v_i}` of `e⊥` with positive eigenvalues `ρ_i > 0` satisfying
  `∏ i, ρ_i = V.det = 1`;
* Exact identification of `maxTransverseEigval V e` and `minTransverseEigval V e` as the greatest
  and least transverse eigenvalues, with `0 < ρ_min ≤ 1 ≤ ρ_max` and `ρ_max > 1 → ρ_min < 1`
  (the determinant constraint driving the supercritical saddle);
* Rayleigh–Ritz bounds and equality characterization for `u^T V⁻¹ u` on unit vectors `u ∈ e⊥`,
  latitude decomposition of `unitSphere d`, and explicit great-circle angular arcs on `S(e⊥)`
  strictly decreasing/increasing `u^T V⁻¹ u` away from the extremal eigenspaces.
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace
open Filter Set Topology

namespace TruthMines.Results.AngularGaussianModes

/-! ### Basic matrix and Euclidean inner-product bridges -/

lemma dotProduct_eq_inner {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dotProduct x.ofLp y.ofLp = ⟪x, y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp

lemma dotProduct_self_eq_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
  rw [dotProduct_eq_inner, real_inner_self_eq_norm_sq]

lemma posDef_dotProduct_mulVec_pos {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x (V.mulVec x) := by
  let f : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm x
  have hf_apply : ∀ i : Fin d, f i = x i := fun i ↦
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply x) i
  have hf : f ≠ 0 := by
    intro h
    apply hx
    funext i
    have hi : f i = 0 := by rw [h]; rfl
    rwa [hf_apply i] at hi
  have hpos := hV.2 hf
  have hsum : (f.sum fun i xi ↦ f.sum fun j xj ↦ star xi * V i j * xj) =
      dotProduct x (V.mulVec x) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    unfold dotProduct Matrix.mulVec
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    change ∑ j : Fin d, star (f i) * V i j * f j = x i * ∑ j : Fin d, V i j * x j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf_apply i, hf_apply j, star_trivial]
    ring
  rwa [hsum] at hpos

lemma IsESAGParams.cov_transpose {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) : Vᵀ = V := by
  have hH := hp.cov_posDef.1
  ext i j
  have hij := congrFun (congrFun hH i) j
  simpa [Matrix.conjTranspose] using hij

lemma IsESAGParams.cov_isUnit_det {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) : IsUnit V.det := by
  rw [hp.cov_det]
  exact isUnit_one

lemma IsESAGParams.cov_inv_mul {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) : V⁻¹ * V = 1 :=
  Matrix.nonsing_inv_mul V hp.cov_isUnit_det

lemma IsESAGParams.cov_mul_inv {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) : V * V⁻¹ = 1 :=
  Matrix.mul_nonsing_inv V hp.cov_isUnit_det

lemma IsESAGParams.cov_inv_transpose {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) : (V⁻¹)ᵀ = V⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hp.cov_transpose]

lemma IsESAGParams.cov_inv_mulVec_axis {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    V⁻¹.mulVec e.ofLp = e.ofLp := by
  calc V⁻¹.mulVec e.ofLp
      = V⁻¹.mulVec (V.mulVec e.ofLp) := by rw [hp.cov_axis]
    _ = (V⁻¹ * V).mulVec e.ofLp := by rw [Matrix.mulVec_mulVec]
    _ = e.ofLp := by rw [hp.cov_inv_mul, Matrix.one_mulVec]

lemma IsESAGParams.cov_inv_symm_dot {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) (x y : Fin d → ℝ) :
    dotProduct x (V⁻¹.mulVec y) = dotProduct y (V⁻¹.mulVec x) := by
  calc dotProduct x (V⁻¹.mulVec y)
      = dotProduct (Matrix.vecMul x V⁻¹) y := by rw [Matrix.dotProduct_mulVec]
    _ = dotProduct ((V⁻¹)ᵀ.mulVec x) y := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (V⁻¹.mulVec x) y := by rw [hp.cov_inv_transpose]
    _ = dotProduct y (V⁻¹.mulVec x) := dotProduct_comm _ _

lemma IsESAGParams.cov_inv_dot_pos {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x (V⁻¹.mulVec x) := by
  let z : Fin d → ℝ := V⁻¹.mulVec x
  have hz_ne : z ≠ 0 := by
    intro hz
    apply hx
    calc x = (V * V⁻¹).mulVec x := by rw [hp.cov_mul_inv, Matrix.one_mulVec]
      _ = V.mulVec z := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hz, Matrix.mulVec_zero]
  have heq : dotProduct x (V⁻¹.mulVec x) = dotProduct z (V.mulVec z) := by
    have hVz : V.mulVec z = x := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, hp.cov_mul_inv, Matrix.one_mulVec]
    calc dotProduct x (V⁻¹.mulVec x)
        = dotProduct (V.mulVec z) z := by rw [hVz]
      _ = dotProduct z (V.mulVec z) := dotProduct_comm _ _
  rw [heq]
  exact posDef_dotProduct_mulVec_pos hp.cov_posDef hz_ne

lemma IsESAGParams.cov_inv_mulVec_of_eigenvector {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {u : Fin d → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0) (hu : V.mulVec u = ρ • u) :
    V⁻¹.mulVec u = ρ⁻¹ • u := by
  have h1 : V⁻¹.mulVec (V.mulVec u) = V⁻¹.mulVec (ρ • u) := congrArg V⁻¹.mulVec hu
  rw [Matrix.mulVec_mulVec, hp.cov_inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
  calc V⁻¹.mulVec u = ρ⁻¹ • (ρ • V⁻¹.mulVec u) := by rw [smul_smul, inv_mul_cancel₀ hρ, one_smul]
    _ = ρ⁻¹ • u := by rw [← h1]

/-! ### Symmetric linear operator `covLin V` and transverse spectral decomposition -/

/-- Linear operator `y ↦ V y` on `EuclideanSpace ℝ (Fin d)`. -/
def covLin {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := WithLp.toLp 2 (V.mulVec y.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]

lemma covLin_isSymmetric {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hT : Vᵀ = V) :
    (covLin V).IsSymmetric := by
  intro x y
  rw [← dotProduct_eq_inner, ← dotProduct_eq_inner]
  change dotProduct (V.mulVec x.ofLp) y.ofLp = dotProduct x.ofLp (V.mulVec y.ofLp)
  rw [dotProduct_comm (V.mulVec x.ofLp) y.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hT, dotProduct_comm]

lemma covLin_mapsTo_transverse {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    ∀ u ∈ transverseSubspace e, covLin V u ∈ transverseSubspace e := by
  intro u hu
  rw [mem_transverseSubspace_iff] at hu ⊢
  have hsym := covLin_isSymmetric hp.cov_transpose
  have he_fix : covLin V e = e := by
    ext i
    change (V.mulVec e.ofLp) i = e.ofLp i
    rw [hp.cov_axis]
  calc ⟪e, covLin V u⟫ = ⟪covLin V e, u⟫ := (hsym e u).symm
    _ = ⟪e, u⟫ := by rw [he_fix]
    _ = 0 := hu

/-- Restriction of `covLin V` to the `(d - 1)`-dimensional transverse subspace `e⊥`. -/
noncomputable def covTransverse {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    transverseSubspace e →ₗ[ℝ] transverseSubspace e :=
  (covLin V).restrict (covLin_mapsTo_transverse hp)

lemma covTransverse_isSymmetric {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    (covTransverse hp).IsSymmetric := fun x y ↦
  covLin_isSymmetric hp.cov_transpose (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))

lemma finrank_transverseSubspace {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    Module.finrank ℝ (transverseSubspace e) = d - 1 := by
  have he_ne : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he; norm_num at he
  have hadd := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin d))))
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin d)))) = 1 :=
    finrank_span_singleton he_ne
  have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    simp
  unfold transverseSubspace
  omega

/-- Bundled transverse spectral data: an orthonormal eigenbasis `{v_i}` of `e⊥` with positive
eigenvalues `ρ_i > 0` whose product equals `1`. -/
structure TransverseSpectralData {d : ℕ} (e : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) where
  basis : OrthonormalBasis (Fin (d - 1)) ℝ (transverseSubspace e)
  eigval : Fin (d - 1) → ℝ
  eigval_pos : ∀ i, 0 < eigval i
  mulVec_basis : ∀ i, V.mulVec (basis i : EuclideanSpace ℝ (Fin d)).ofLp =
    eigval i • (basis i : EuclideanSpace ℝ (Fin d)).ofLp
  prod_eigval : ∏ i : Fin (d - 1), eigval i = 1

/-- Construct the transverse spectral decomposition of `V` on `e⊥` and prove `∏ i, ρ_i = det V = 1`. -/
noncomputable def transverseSpectralData {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    TransverseSpectralData e V := by
  have hsym := covTransverse_isSymmetric hp
  have hfin := finrank_transverseSubspace hp.axis_unit
  let b : OrthonormalBasis (Fin (d - 1)) ℝ (transverseSubspace e) :=
    hsym.eigenvectorBasis hfin
  let ρ : Fin (d - 1) → ℝ := hsym.eigenvalues hfin
  have hmul : ∀ i : Fin (d - 1),
      V.mulVec (b i : EuclideanSpace ℝ (Fin d)).ofLp =
        ρ i • (b i : EuclideanSpace ℝ (Fin d)).ofLp := by
    intro i
    have happ := hsym.apply_eigenvectorBasis hfin i
    have hval := congrArg (fun z : transverseSubspace e ↦ (z : EuclideanSpace ℝ (Fin d)).ofLp) happ
    exact hval
  have hρ_pos : ∀ i : Fin (d - 1), 0 < ρ i := by
    intro i
    let vi : EuclideanSpace ℝ (Fin d) := b i
    have hnorm : ‖vi‖ = 1 := b.orthonormal.1 i
    have hne : vi.ofLp ≠ 0 := by
      intro h0
      have : vi = 0 := by ext k; exact congrFun h0 k
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hpos := posDef_dotProduct_mulVec_pos hp.cov_posDef hne
    rw [hmul i, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq, hnorm] at hpos
    simpa using hpos
  -- Prove `∏ i, ρ i = V.det = 1` by adjoining `e` to form an orthonormal eigenbasis of `ℝ^d`.
  have hprod : ∏ i : Fin (d - 1), ρ i = 1 := by
    let Bvec : Option (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)
      | none => e
      | some i => (b i : EuclideanSpace ℝ (Fin d))
    have hB_ortho : Orthonormal ℝ Bvec := by
      refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
      · cases k with
        | none => exact hp.axis_unit
        | some i => exact b.orthonormal.1 i
      · cases k with
        | none =>
          cases l with
          | none => exact (hkl rfl).elim
          | some j => exact (mem_transverseSubspace_iff e (b j : EuclideanSpace ℝ (Fin d))).mp (b j).2
        | some i =>
          cases l with
          | none =>
            rw [real_inner_comm]
            exact (mem_transverseSubspace_iff e (b i : EuclideanSpace ℝ (Fin d))).mp (b i).2
          | some j =>
            have hij : i ≠ j := fun h ↦ hkl (congrArg some h)
            exact b.orthonormal.2 hij
    have hcard : Fintype.card (Option (Fin (d - 1))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      have hd := hp.dim_ge_two
      simp
      omega
    let B : Module.Basis (Option (Fin (d - 1))) ℝ (EuclideanSpace ℝ (Fin d)) :=
      basisOfLinearIndependentOfCardEqFinrank hB_ortho.linearIndependent hcard
    let lam : Option (Fin (d - 1)) → ℝ
      | none => 1
      | some i => ρ i
    have hT_B : ∀ k : Option (Fin (d - 1)), covLin V (B k) = lam k • B k := by
      intro k
      have hBk : B k = Bvec k := by simp [B]
      rw [hBk]
      cases k with
      | none =>
        dsimp only [Bvec, lam]
        rw [one_smul]
        ext j
        change (V.mulVec e.ofLp) j = e.ofLp j
        rw [hp.cov_axis]
      | some i =>
        dsimp only [Bvec, lam]
        ext j
        change (V.mulVec (b i : EuclideanSpace ℝ (Fin d)).ofLp) j =
          (ρ i • (b i : EuclideanSpace ℝ (Fin d))).ofLp j
        rw [hmul i]
        rfl
    have hmat_B : LinearMap.toMatrix B B (covLin V) = Matrix.diagonal lam := by
      ext k l
      rw [LinearMap.toMatrix_apply, hT_B l, map_smul, B.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl, Ne.symm hkl]
    let Estd : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    have hmat_std : LinearMap.toMatrix Estd Estd (covLin V) = V := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hrep : ∀ (v : EuclideanSpace ℝ (Fin d)) (k : Fin d), Estd.repr v k = v.ofLp k :=
        fun v k ↦ by simp [Estd]
      have hj : ∀ k : Fin d, (Estd j).ofLp k = if j = k then 1 else 0 := by
        intro k
        rw [← hrep (Estd j) k, Estd.repr_self, Finsupp.single_apply]
      rw [hrep (covLin V (Estd j)) i]
      change (V.mulVec (Estd j).ofLp) i = V i j
      unfold Matrix.mulVec dotProduct
      simp [hj]
    have hdet_eq : (Matrix.diagonal lam).det = V.det := by
      rw [← hmat_B, LinearMap.det_toMatrix B (covLin V),
        ← LinearMap.det_toMatrix Estd (covLin V), hmat_std]
    rw [Matrix.det_diagonal, Fintype.prod_option, hp.cov_det] at hdet_eq
    simpa [lam] using hdet_eq
  exact ⟨b, ρ, hρ_pos, hmul, hprod⟩

/-! ### Exact characterization of `ρ_min`, `ρ_max`, and Rayleigh–Ritz bounds -/

lemma TransverseSpectralData.transverseEigenvalues_eq_range {d : ℕ} {α : ℝ}
    {e : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ}
    (hp : IsESAGParams α e V) (S : TransverseSpectralData e V) :
    {μ : ℝ | IsTransverseEigenvalue V e μ} = Set.range S.eigval := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨u, hu_ne, hu_perp, hu_eig⟩
    let uW : transverseSubspace e := ⟨u, (mem_transverseSubspace_iff e u).mpr hu_perp⟩
    have huW_ne : uW ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
    have hex_coord : ∃ i : Fin (d - 1), S.basis.repr uW i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply huW_ne
      apply S.basis.repr.injective
      ext i
      simpa using hall i
    obtain ⟨i, hi⟩ := hex_coord
    refine ⟨i, ?_⟩
    have hinner1 : ⟪(S.basis i : EuclideanSpace ℝ (Fin d)), covLin V u⟫ =
        μ * ⟪(S.basis i : EuclideanSpace ℝ (Fin d)), u⟫ := by
      have hVu : covLin V u = μ • u := by ext k; exact congrFun hu_eig k
      rw [hVu, inner_smul_right]
    have hinner2 : ⟪(S.basis i : EuclideanSpace ℝ (Fin d)), covLin V u⟫ =
        S.eigval i * ⟪(S.basis i : EuclideanSpace ℝ (Fin d)), u⟫ := by
      rw [← covLin_isSymmetric hp.cov_transpose]
      have hVb : covLin V (S.basis i : EuclideanSpace ℝ (Fin d)) =
          S.eigval i • (S.basis i : EuclideanSpace ℝ (Fin d)) := by
        ext k; exact congrFun (S.mulVec_basis i) k
      rw [hVb, inner_smul_left]
      simp
    have hcoord_eq : S.basis.repr uW i = ⟪(S.basis i : EuclideanSpace ℝ (Fin d)), u⟫ := by
      rw [S.basis.repr_apply_apply]
      rfl
    rw [← hcoord_eq] at hinner1 hinner2
    exact mul_right_cancel₀ hi (hinner2.symm.trans hinner1)
  · rintro ⟨i, rfl⟩
    refine ⟨(S.basis i : EuclideanSpace ℝ (Fin d)), ?_, ?_, S.mulVec_basis i⟩
    · intro h0
      have hnorm : ‖(S.basis i : EuclideanSpace ℝ (Fin d))‖ = 1 := S.basis.orthonormal.1 i
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    · exact (mem_transverseSubspace_iff e (S.basis i : EuclideanSpace ℝ (Fin d))).mp (S.basis i).2

lemma finset_one_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

lemma finset_prod_le_one_real {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma maxTransverseEigval_isGreatest {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    IsGreatest {μ : ℝ | IsTransverseEigenvalue V e μ} (maxTransverseEigval V e) := by
  let S := transverseSpectralData hp
  rw [S.transverseEigenvalues_eq_range hp]
  have hd : 0 < d - 1 := by have := hp.dim_ge_two; omega
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ S.eigval hne
  have hmax : IsGreatest (Set.range S.eigval) (S.eigval i0) :=
    ⟨⟨i0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hi0 i (Finset.mem_univ i)⟩
  have hcs : maxTransverseEigval V e = S.eigval i0 := by
    unfold maxTransverseEigval
    rw [S.transverseEigenvalues_eq_range hp]
    exact hmax.csSup_eq
  rwa [hcs]

lemma minTransverseEigval_isLeast {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    IsLeast {μ : ℝ | IsTransverseEigenvalue V e μ} (minTransverseEigval V e) := by
  let S := transverseSpectralData hp
  rw [S.transverseEigenvalues_eq_range hp]
  have hd : 0 < d - 1 := by have := hp.dim_ge_two; omega
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ S.eigval hne
  have hmin : IsLeast (Set.range S.eigval) (S.eigval i0) :=
    ⟨⟨i0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hi0 i (Finset.mem_univ i)⟩
  have hcs : minTransverseEigval V e = S.eigval i0 := by
    unfold minTransverseEigval
    rw [S.transverseEigenvalues_eq_range hp]
    exact hmin.csInf_eq
  rwa [hcs]

lemma minTransverseEigval_pos {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    0 < minTransverseEigval V e := by
  let S := transverseSpectralData hp
  have hmem := (minTransverseEigval_isLeast hp).1
  rw [S.transverseEigenvalues_eq_range hp] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [← hi]
  exact S.eigval_pos i

lemma maxTransverseEigval_pos {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    0 < maxTransverseEigval V e := by
  let S := transverseSpectralData hp
  have hmem := (maxTransverseEigval_isGreatest hp).1
  rw [S.transverseEigenvalues_eq_range hp] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [← hi]
  exact S.eigval_pos i

lemma minTransverseEigval_le_one {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    minTransverseEigval V e ≤ 1 := by
  let S := transverseSpectralData hp
  have hmin := minTransverseEigval_isLeast hp
  rw [S.transverseEigenvalues_eq_range hp] at hmin
  by_contra hgt
  push Not at hgt
  have hd : 0 < d - 1 := by have := hp.dim_ge_two; omega
  let i0 : Fin (d - 1) := ⟨0, hd⟩
  have hall : ∀ i : Fin (d - 1), 1 < S.eigval i := fun i ↦ lt_of_lt_of_le hgt (hmin.2 ⟨i, rfl⟩)
  have hprod_gt : 1 < ∏ i : Fin (d - 1), S.eigval i := by
    rw [← Finset.mul_prod_erase Finset.univ S.eigval (Finset.mem_univ i0)]
    have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase i0, S.eigval i :=
      finset_one_le_prod_real _ fun i _ ↦ le_of_lt (hall i)
    nlinarith [hall i0]
  linarith [S.prod_eigval]

lemma one_le_maxTransverseEigval {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V) :
    1 ≤ maxTransverseEigval V e := by
  let S := transverseSpectralData hp
  have hmax := maxTransverseEigval_isGreatest hp
  rw [S.transverseEigenvalues_eq_range hp] at hmax
  by_contra hlt
  push Not at hlt
  have hd : 0 < d - 1 := by have := hp.dim_ge_two; omega
  let i0 : Fin (d - 1) := ⟨0, hd⟩
  have hall : ∀ i : Fin (d - 1), S.eigval i < 1 := fun i ↦ lt_of_le_of_lt (hmax.2 ⟨i, rfl⟩) hlt
  have hprod_lt : ∏ i : Fin (d - 1), S.eigval i < 1 := by
    rw [← Finset.mul_prod_erase Finset.univ S.eigval (Finset.mem_univ i0)]
    have hrest_pos : 0 ≤ ∏ i ∈ Finset.univ.erase i0, S.eigval i :=
      Finset.prod_nonneg fun i _ ↦ le_of_lt (S.eigval_pos i)
    have hrest_le : ∏ i ∈ Finset.univ.erase i0, S.eigval i ≤ 1 :=
      finset_prod_le_one_real _ (fun i _ ↦ le_of_lt (S.eigval_pos i)) (fun i _ ↦ le_of_lt (hall i))
    nlinarith [S.eigval_pos i0, hall i0]
  linarith [S.prod_eigval]

/-- Determinant forcing: if `ρ_max > 1` (and `det V = 1`), then `ρ_min < 1`. -/
lemma minTransverseEigval_lt_one_of_one_lt_max {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hgt : 1 < maxTransverseEigval V e) :
    minTransverseEigval V e < 1 := by
  let S := transverseSpectralData hp
  have hmax := maxTransverseEigval_isGreatest hp
  have hmin := minTransverseEigval_isLeast hp
  rw [S.transverseEigenvalues_eq_range hp] at hmax hmin
  obtain ⟨i0, hi0⟩ := hmax.1
  by_contra hge
  push Not at hge
  have hall_ge : ∀ i : Fin (d - 1), 1 ≤ S.eigval i := fun i ↦ le_trans hge (hmin.2 ⟨i, rfl⟩)
  have hi0_gt : 1 < S.eigval i0 := by rwa [hi0]
  have hprod_gt : 1 < ∏ i : Fin (d - 1), S.eigval i := by
    rw [← Finset.mul_prod_erase Finset.univ S.eigval (Finset.mem_univ i0)]
    have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase i0, S.eigval i :=
      finset_one_le_prod_real _ fun i _ ↦ hall_ge i
    nlinarith
  linarith [S.prod_eigval]

/-- Existence of a unit eigenvector in `transverseEigenspace V e ρ` for any transverse eigenvalue. -/
lemma exists_unit_transverseEigenvector {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    {e : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : IsTransverseEigenvalue V e ρ) :
    ∃ u : EuclideanSpace ℝ (Fin d), u ∈ transverseEigenspace V e ρ ∧ ‖u‖ = 1 := by
  obtain ⟨v, hv_ne, hv_perp, hv_eig⟩ := hρ
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ⟨?_, ?_⟩, ?_⟩
  · rw [inner_smul_right, hv_perp, mul_zero]
  · change V.mulVec (‖v‖⁻¹ • v.ofLp) = ρ • (‖v‖⁻¹ • v.ofLp)
    rw [Matrix.mulVec_smul, hv_eig, smul_comm]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ (ne_of_gt hnorm_pos)]

/-! ### Rayleigh–Ritz bounds and equality characterization on `S(e⊥)` -/

lemma transverse_quad_bounds {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {u : EuclideanSpace ℝ (Fin d)} (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1) :
    (maxTransverseEigval V e)⁻¹ ≤ dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) ∧
    dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) ≤ (minTransverseEigval V e)⁻¹ ∧
    (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) = (maxTransverseEigval V e)⁻¹ ↔
      u ∈ transverseEigenspace V e (maxTransverseEigval V e)) ∧
    (dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) = (minTransverseEigval V e)⁻¹ ↔
      u ∈ transverseEigenspace V e (minTransverseEigval V e)) := by
  let S := transverseSpectralData hp
  let uW : transverseSubspace e := ⟨u, (mem_transverseSubspace_iff e u).mpr hu_perp⟩
  let c : Fin (d - 1) → ℝ := fun i ↦ S.basis.repr uW i
  have hu_exp : u = ∑ i : Fin (d - 1), c i • (S.basis i : EuclideanSpace ℝ (Fin d)) := by
    have hsum := S.basis.sum_repr uW
    have hval := congrArg Subtype.val hsum
    simpa [uW, c] using hval.symm
  have hc_sq : ∑ i : Fin (d - 1), (c i) ^ 2 = 1 := by
    have hnorm_repr : ‖S.basis.repr uW‖ = 1 := by
      rw [S.basis.repr.norm_map uW]
      simpa [uW] using hu_norm
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm_repr
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [c, Real.norm_eq_abs, sq_abs] using hsq
  have hVinv_u : V⁻¹.mulVec u.ofLp =
      ∑ i : Fin (d - 1), (c i * (S.eigval i)⁻¹) • (S.basis i : EuclideanSpace ℝ (Fin d)).ofLp := by
    have hof : u.ofLp = ∑ i : Fin (d - 1), c i • (S.basis i : EuclideanSpace ℝ (Fin d)).ofLp := by
      rw [hu_exp]
      ext k
      simp
    rw [hof, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hp.cov_inv_mulVec_of_eigenvector (ne_of_gt (S.eigval_pos i))
      (S.mulVec_basis i), smul_smul]
  have hquad : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) =
      ∑ i : Fin (d - 1), (c i) ^ 2 * (S.eigval i)⁻¹ := by
    let w : EuclideanSpace ℝ (Fin d) :=
      ∑ i : Fin (d - 1), (c i * (S.eigval i)⁻¹) • (S.basis i : EuclideanSpace ℝ (Fin d))
    have hw : w.ofLp = V⁻¹.mulVec u.ofLp := by
      rw [hVinv_u]; ext k; simp [w]
    rw [← hw, dotProduct_eq_inner]
    conv_lhs => rw [hu_exp]
    dsimp only [w]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ j : Fin (d - 1),
        ⟪c i • (S.basis i : EuclideanSpace ℝ (Fin d)),
          (c j * (S.eigval j)⁻¹) • (S.basis j : EuclideanSpace ℝ (Fin d))⟫ =
        if j = i then (c i) ^ 2 * (S.eigval i)⁻¹ else 0 := by
      intro j
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      by_cases hji : j = i
      · subst hji
        have h1 : ⟪(S.basis j : EuclideanSpace ℝ (Fin d)), (S.basis j : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, show ‖(S.basis j : EuclideanSpace ℝ (Fin d))‖ = 1 from S.basis.orthonormal.1 j]
          ring
        rw [h1]
        simp; ring
      · have h0 : ⟪(S.basis i : EuclideanSpace ℝ (Fin d)), (S.basis j : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
          S.basis.orthonormal.2 (Ne.symm hji)
        simp [hji, h0]
    simp [hterm]
  have hmax := maxTransverseEigval_isGreatest hp
  have hmin := minTransverseEigval_isLeast hp
  rw [S.transverseEigenvalues_eq_range hp] at hmax hmin
  have hle_max : ∀ i : Fin (d - 1), (maxTransverseEigval V e)⁻¹ ≤ (S.eigval i)⁻¹ := fun i ↦
    inv_anti₀ (S.eigval_pos i) (hmax.2 ⟨i, rfl⟩)
  have hge_min : ∀ i : Fin (d - 1), (S.eigval i)⁻¹ ≤ (minTransverseEigval V e)⁻¹ := fun i ↦
    inv_anti₀ (minTransverseEigval_pos hp) (hmin.2 ⟨i, rfl⟩)
  have hlb : (maxTransverseEigval V e)⁻¹ ≤ dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) := by
    rw [hquad]
    calc (maxTransverseEigval V e)⁻¹
        = (∑ i : Fin (d - 1), (c i) ^ 2) * (maxTransverseEigval V e)⁻¹ := by rw [hc_sq, one_mul]
      _ = ∑ i : Fin (d - 1), (c i) ^ 2 * (maxTransverseEigval V e)⁻¹ := Finset.sum_mul ..
      _ ≤ ∑ i : Fin (d - 1), (c i) ^ 2 * (S.eigval i)⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle_max i) (sq_nonneg _)
  have hub : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) ≤ (minTransverseEigval V e)⁻¹ := by
    rw [hquad]
    calc ∑ i : Fin (d - 1), (c i) ^ 2 * (S.eigval i)⁻¹
        ≤ ∑ i : Fin (d - 1), (c i) ^ 2 * (minTransverseEigval V e)⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hge_min i) (sq_nonneg _)
      _ = (∑ i : Fin (d - 1), (c i) ^ 2) * (minTransverseEigval V e)⁻¹ := (Finset.sum_mul ..).symm
      _ = (minTransverseEigval V e)⁻¹ := by rw [hc_sq, one_mul]
  have heq_max : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) = (maxTransverseEigval V e)⁻¹ ↔
      u ∈ transverseEigenspace V e (maxTransverseEigval V e) := by
    constructor
    · intro heq
      have hdiff0 : ∑ i : Fin (d - 1), (c i) ^ 2 * ((S.eigval i)⁻¹ - (maxTransverseEigval V e)⁻¹) = 0 := by
        have h1 : (∑ i : Fin (d - 1), (c i) ^ 2 * ((S.eigval i)⁻¹ - (maxTransverseEigval V e)⁻¹)) =
            (∑ i : Fin (d - 1), (c i) ^ 2 * (S.eigval i)⁻¹) -
            (∑ i : Fin (d - 1), (c i) ^ 2) * (maxTransverseEigval V e)⁻¹ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1, ← hquad, hc_sq, one_mul, heq, sub_self]
      have hzero : ∀ i : Fin (d - 1),
          (c i) ^ 2 * ((S.eigval i)⁻¹ - (maxTransverseEigval V e)⁻¹) = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hle_max j))).mp hdiff0 i (Finset.mem_univ i)
      refine ⟨hu_perp, ?_⟩
      have hof : u.ofLp = ∑ i : Fin (d - 1), c i • (S.basis i : EuclideanSpace ℝ (Fin d)).ofLp := by
        rw [hu_exp]; ext k; simp
      rw [hof, Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, S.mulVec_basis i, smul_smul, smul_smul]
      rcases mul_eq_zero.mp (hzero i) with hci | hinv
      · have hci0 : c i = 0 := sq_eq_zero_iff.mp hci
        simp [hci0]
      · have heig : S.eigval i = maxTransverseEigval V e := inv_injective (sub_eq_zero.mp hinv)
        rw [heig, mul_comm]
    · rintro ⟨_, hu_eig⟩
      rw [hp.cov_inv_mulVec_of_eigenvector (ne_of_gt (maxTransverseEigval_pos hp)) hu_eig,
        dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq, hu_norm]
      ring
  have heq_min : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) = (minTransverseEigval V e)⁻¹ ↔
      u ∈ transverseEigenspace V e (minTransverseEigval V e) := by
    constructor
    · intro heq
      have hdiff0 : ∑ i : Fin (d - 1), (c i) ^ 2 * ((minTransverseEigval V e)⁻¹ - (S.eigval i)⁻¹) = 0 := by
        have h1 : (∑ i : Fin (d - 1), (c i) ^ 2 * ((minTransverseEigval V e)⁻¹ - (S.eigval i)⁻¹)) =
            (∑ i : Fin (d - 1), (c i) ^ 2) * (minTransverseEigval V e)⁻¹ -
            (∑ i : Fin (d - 1), (c i) ^ 2 * (S.eigval i)⁻¹) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1, ← hquad, hc_sq, one_mul, heq, sub_self]
      have hzero : ∀ i : Fin (d - 1),
          (c i) ^ 2 * ((minTransverseEigval V e)⁻¹ - (S.eigval i)⁻¹) = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hge_min j))).mp hdiff0 i (Finset.mem_univ i)
      refine ⟨hu_perp, ?_⟩
      have hof : u.ofLp = ∑ i : Fin (d - 1), c i • (S.basis i : EuclideanSpace ℝ (Fin d)).ofLp := by
        rw [hu_exp]; ext k; simp
      rw [hof, Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, S.mulVec_basis i, smul_smul, smul_smul]
      rcases mul_eq_zero.mp (hzero i) with hci | hinv
      · have hci0 : c i = 0 := sq_eq_zero_iff.mp hci
        simp [hci0]
      · have heig : S.eigval i = minTransverseEigval V e := (inv_injective (sub_eq_zero.mp hinv)).symm
        rw [heig, mul_comm]
    · rintro ⟨_, hu_eig⟩
      rw [hp.cov_inv_mulVec_of_eigenvector (ne_of_gt (minTransverseEigval_pos hp)) hu_eig,
        dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq, hu_norm]
      ring
  exact ⟨hlb, hub, heq_max, heq_min⟩

/-! ### Latitude coordinate decomposition on `unitSphere d` -/

lemma latitude_mem_unitSphere {d : ℕ} {e u : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (he : ‖e‖ = 1) (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    t • e + Real.sqrt (1 - t ^ 2) • u ∈ unitSphere d := by
  change ‖t • e + Real.sqrt (1 - t ^ 2) • u‖ = 1
  have h1mt2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsq : ‖t • e + Real.sqrt (1 - t ^ 2) • u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he, hu_norm, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt h1mt2,
      inner_smul_left, inner_smul_right, hu_perp]
    simp
  nlinarith [norm_nonneg (t • e + Real.sqrt (1 - t ^ 2) • u)]

lemma latitude_inner_axis {d : ℕ} {e u : EuclideanSpace ℝ (Fin d)} (t : ℝ)
    (he : ‖e‖ = 1) (hu_perp : ⟪e, u⟫ = 0) :
    ⟪e, t • e + Real.sqrt (1 - t ^ 2) • u⟫ = t := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, he, hu_perp]
  ring

lemma latitude_quad {d : ℕ} {α : ℝ} {e u : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    (hu_perp : ⟪e, u⟫ = 0) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    let y := t • e + Real.sqrt (1 - t ^ 2) • u
    dotProduct y.ofLp (V⁻¹.mulVec y.ofLp) =
      dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) + (1 - dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)) * t ^ 2 := by
  intro y
  have h1mt2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hy_of : y.ofLp = t • e.ofLp + Real.sqrt (1 - t ^ 2) • u.ofLp := rfl
  have hVinv_y : V⁻¹.mulVec y.ofLp = t • e.ofLp + Real.sqrt (1 - t ^ 2) • V⁻¹.mulVec u.ofLp := by
    rw [hy_of, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp.cov_inv_mulVec_axis]
  have hcross1 : dotProduct e.ofLp (V⁻¹.mulVec u.ofLp) = 0 := by
    rw [hp.cov_inv_symm_dot, hp.cov_inv_mulVec_axis, dotProduct_eq_inner, real_inner_comm, hu_perp]
  have hcross2 : dotProduct u.ofLp e.ofLp = 0 := by
    rw [dotProduct_eq_inner, real_inner_comm, hu_perp]
  have hee : dotProduct e.ofLp e.ofLp = 1 := by
    rw [dotProduct_self_eq_norm_sq, hp.axis_unit]; ring
  rw [hVinv_y, hy_of, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, hee, hcross1, hcross2, mul_zero, add_zero, zero_add, mul_one]
  have hsq : Real.sqrt (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2) * dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)) =
      (1 - t ^ 2) * dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) := by
    rw [← mul_assoc, Real.mul_self_sqrt h1mt2]
  rw [hsq]
  ring

lemma sphere_inner_mem_Icc {d : ℕ} {e y : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (hy : y ∈ unitSphere d) :
    ⟪e, y⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have habs : |⟪e, y⟫| ≤ 1 := by
    have hcs := abs_real_inner_le_norm e y
    rw [he, hy, mul_one] at hcs
    exact hcs
  exact abs_le.mp habs

lemma sphere_eq_axis_iff {d : ℕ} {e y : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (hy : y ∈ unitSphere d) :
    ⟪e, y⟫ = 1 ↔ y = e := by
  constructor
  · intro h
    have hsq : ‖y - e‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hy, he, real_inner_comm, h]
      ring
    have h0 : ‖y - e‖ = 0 := sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · rintro rfl
    rw [real_inner_self_eq_norm_sq, he]; ring

lemma sphere_eq_neg_axis_iff {d : ℕ} {e y : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (hy : y ∈ unitSphere d) :
    ⟪e, y⟫ = -1 ↔ y = -e := by
  constructor
  · intro h
    have hsq : ‖y + e‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hy, he, real_inner_comm, h]
      ring
    have h0 : ‖y + e‖ = 0 := sq_eq_zero_iff.mp hsq
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h0)
  · rintro rfl
    rw [inner_neg_right, real_inner_self_eq_norm_sq, he]; ring

lemma sphere_interior_decomp {d : ℕ} {e y : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (hy : y ∈ unitSphere d) (ht : ⟪e, y⟫ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ u : EuclideanSpace ℝ (Fin d),
      ⟪e, u⟫ = 0 ∧ ‖u‖ = 1 ∧ y = ⟪e, y⟫ • e + Real.sqrt (1 - ⟪e, y⟫ ^ 2) • u := by
  set t := ⟪e, y⟫
  let w : EuclideanSpace ℝ (Fin d) := y - t • e
  have hw_perp : ⟪e, w⟫ = 0 := by
    dsimp only [w]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have hw_sq : ‖w‖ ^ 2 = 1 - t ^ 2 := by
    dsimp only [w]
    rw [norm_sub_sq_real, hy, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right, real_inner_comm]
    ring
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hw_norm : ‖w‖ = Real.sqrt (1 - t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
  have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1mt2_pos
  let u : EuclideanSpace ℝ (Fin d) := (Real.sqrt (1 - t ^ 2))⁻¹ • w
  refine ⟨u, ?_, ?_, ?_⟩
  · dsimp only [u]
    rw [inner_smul_right, hw_perp, mul_zero]
  · dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), hw_norm,
      inv_mul_cancel₀ (ne_of_gt hsqrt_pos)]
  · dsimp only [u, w]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hsqrt_pos), one_smul]
    abel

/-! ### Great-circle angular arcs strictly decreasing or increasing `u^T V⁻¹ u` -/

/-- Whenever a unit vector `u ∈ e⊥` has `u^T V⁻¹ u > 1 / ρ_max`, there exists a continuous
great-circle arc `γ : ℝ → S(e⊥)` with `γ 0 = u` along which `γ(s)^T V⁻¹ γ(s) < u^T V⁻¹ u` for all
sufficiently small `s > 0`. -/
lemma exists_angular_quad_lt {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {u : EuclideanSpace ℝ (Fin d)} (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1)
    (hgt : (maxTransverseEigval V e)⁻¹ < dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      Continuous γ ∧ γ 0 = u ∧
      (∀ s : ℝ, ⟪e, γ s⟫ = 0 ∧ ‖γ s‖ = 1) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        dotProduct (γ s).ofLp (V⁻¹.mulVec (γ s).ofLp) < dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) := by
  obtain ⟨v0, ⟨hv0_perp, hv0_eig⟩, hv0_norm⟩ :=
    exists_unit_transverseEigenvector (maxTransverseEigval_isGreatest hp).1
  let v : EuclideanSpace ℝ (Fin d) := if 0 ≤ ⟪u, v0⟫ then v0 else -v0
  have hv_perp : ⟪e, v⟫ = 0 := by
    dsimp only [v]; split_ifs
    · exact hv0_perp
    · rw [inner_neg_right, hv0_perp, neg_zero]
  have hv_eig : V.mulVec v.ofLp = maxTransverseEigval V e • v.ofLp := by
    dsimp only [v]; split_ifs
    · exact hv0_eig
    · change V.mulVec (-v0.ofLp) = maxTransverseEigval V e • (-v0.ofLp)
      rw [Matrix.mulVec_neg, hv0_eig, smul_neg]
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; split_ifs
    · exact hv0_norm
    · rw [norm_neg]; exact hv0_norm
  have hinner_nn : 0 ≤ ⟪u, v⟫ := by
    dsimp only [v]; split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  have hVinv_v : V⁻¹.mulVec v.ofLp = (maxTransverseEigval V e)⁻¹ • v.ofLp :=
    hp.cov_inv_mulVec_of_eigenvector (ne_of_gt (maxTransverseEigval_pos hp)) hv_eig
  set c : ℝ := ⟪u, v⟫
  let w : EuclideanSpace ℝ (Fin d) := v - c • u
  have hw_perp_e : ⟪e, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, inner_smul_right, hv_perp, hu_perp]; ring
  have hw_perp_u : ⟪u, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv_eq : v = c • u := sub_eq_zero.mp hw0
    have hVinv_v' : dotProduct v.ofLp (V⁻¹.mulVec v.ofLp) = (maxTransverseEigval V e)⁻¹ := by
      rw [hVinv_v, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq, hv_norm]
      ring
    have hc_sq : c ^ 2 = 1 := by
      have h1 : ‖c • u‖ = 1 := by rw [← hv_eq]; exact hv_norm
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs] at h1
      nlinarith [sq_abs c]
    have h2 : dotProduct v.ofLp (V⁻¹.mulVec v.ofLp) = c ^ 2 * dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) := by
      rw [hv_eq]
      change dotProduct (c • u.ofLp) (V⁻¹.mulVec (c • u.ofLp)) = _
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hc_sq, one_mul] at h2
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let what : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hwhat_perp_e : ⟪e, what⟫ = 0 := by
    dsimp only [what]; rw [inner_smul_right, hw_perp_e, mul_zero]
  have hwhat_perp_u : ⟪u, what⟫ = 0 := by
    dsimp only [what]; rw [inner_smul_right, hw_perp_u, mul_zero]
  have hwhat_norm : ‖what‖ = 1 := by
    dsimp only [what]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ (ne_of_gt hw_pos)]
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Real.cos s • u + Real.sin s • what
  refine ⟨γ, by dsimp only [γ]; fun_prop, by simp [γ], fun s ↦ ⟨?_, ?_⟩, ?_⟩
  · dsimp only [γ]; rw [inner_add_right, inner_smul_right, inner_smul_right, hu_perp, hwhat_perp_e]; ring
  · dsimp only [γ]
    have hsq : ‖Real.cos s • u + Real.sin s • what‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu_norm, hwhat_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        hwhat_perp_u]
      simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos s • u + Real.sin s • what)]
  · set A : ℝ := dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)
    set B : ℝ := dotProduct u.ofLp (V⁻¹.mulVec what.ofLp)
    set C : ℝ := dotProduct what.ofLp (V⁻¹.mulVec what.ofLp)
    have hq_diff : ∀ s : ℝ, dotProduct (γ s).ofLp (V⁻¹.mulVec (γ s).ofLp) - A =
        Real.sin s * (2 * B * Real.cos s + (C - A) * Real.sin s) := by
      intro s
      have hγ_of : (γ s).ofLp = Real.cos s • u.ofLp + Real.sin s • what.ofLp := rfl
      rw [hγ_of, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul]
      rw [hp.cov_inv_symm_dot what.ofLp u.ofLp]
      have hcs : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.cos_sq_add_sin_sq s]
      calc Real.cos s * (Real.cos s * A) + Real.cos s * (Real.sin s * B) +
            (Real.sin s * (Real.cos s * B) + Real.sin s * (Real.sin s * C)) - A
          = Real.cos s ^ 2 * A + 2 * B * Real.cos s * Real.sin s + Real.sin s ^ 2 * C - A := by ring
        _ = (1 - Real.sin s ^ 2) * A + 2 * B * Real.cos s * Real.sin s + Real.sin s ^ 2 * C - A := by
            rw [hcs]
        _ = Real.sin s * (2 * B * Real.cos s + (C - A) * Real.sin s) := by ring
    have hB_eq : B = ‖w‖⁻¹ * (-c * (A - (maxTransverseEigval V e)⁻¹)) := by
      dsimp only [B, what, w]
      change dotProduct u.ofLp (V⁻¹.mulVec (‖w‖⁻¹ • (v.ofLp - c • u.ofLp))) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hVinv_v,
        dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_eq_inner]
      ring
    rcases eq_or_lt_of_le hinner_nn with hc0 | hc_pos
    · have hc_zero : c = 0 := hc0.symm
      have hw_eq_v : w = v := by dsimp only [w]; rw [hc_zero, zero_smul, sub_zero]
      have hwhat_eq : what = v := by dsimp only [what]; rw [hw_eq_v, hv_norm, inv_one, one_smul]
      have hB0 : B = 0 := by rw [hB_eq, hc_zero]; ring
      have hC_eq : C = (maxTransverseEigval V e)⁻¹ := by
        dsimp only [C]; rw [hwhat_eq, hVinv_v, dotProduct_smul, smul_eq_mul,
          dotProduct_self_eq_norm_sq, hv_norm]
        ring
      have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.pi ∧ 0 < s :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds Real.pi_pos)).and
          self_mem_nhdsWithin
      filter_upwards [hIoo] with s hs
      have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.2 hs.1
      have hd := hq_diff s
      rw [hB0, hC_eq] at hd
      nlinarith [sq_pos_of_pos hsin_pos]
    · have hB_neg : B < 0 := by
        rw [hB_eq]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hw_pos) (by nlinarith)
      have hcont : ContinuousAt (fun s : ℝ ↦ 2 * B * Real.cos s + (C - A) * Real.sin s) 0 := by
        fun_prop
      have hval0 : 2 * B * Real.cos 0 + (C - A) * Real.sin 0 = 2 * B := by simp
      have hneg_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * B * Real.cos s + (C - A) * Real.sin s < 0 := by
        have h : Tendsto (fun s : ℝ ↦ 2 * B * Real.cos s + (C - A) * Real.sin s) (𝓝[>] (0 : ℝ))
            (𝓝 (2 * B * Real.cos 0 + (C - A) * Real.sin 0)) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        rw [hval0] at h
        exact h.eventually (Iio_mem_nhds (by linarith))
      have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.pi ∧ 0 < s :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds Real.pi_pos)).and
          self_mem_nhdsWithin
      filter_upwards [hIoo, hneg_ev] with s hs hneg
      have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.2 hs.1
      have hd := hq_diff s
      nlinarith

/-- Dual great-circle arc: whenever `u^T V⁻¹ u < 1 / ρ_min` on `S(e⊥)`, there exists a continuous
arc `γ : ℝ → S(e⊥)` with `γ 0 = u` along which `γ(s)^T V⁻¹ γ(s) > u^T V⁻¹ u` for all sufficiently
small `s > 0`. -/
lemma exists_angular_quad_gt {d : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    {V : Matrix (Fin d) (Fin d) ℝ} (hp : IsESAGParams α e V)
    {u : EuclideanSpace ℝ (Fin d)} (hu_perp : ⟪e, u⟫ = 0) (hu_norm : ‖u‖ = 1)
    (hlt : dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) < (minTransverseEigval V e)⁻¹) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      Continuous γ ∧ γ 0 = u ∧
      (∀ s : ℝ, ⟪e, γ s⟫ = 0 ∧ ‖γ s‖ = 1) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) < dotProduct (γ s).ofLp (V⁻¹.mulVec (γ s).ofLp) := by
  obtain ⟨v0, ⟨hv0_perp, hv0_eig⟩, hv0_norm⟩ :=
    exists_unit_transverseEigenvector (minTransverseEigval_isLeast hp).1
  let v : EuclideanSpace ℝ (Fin d) := if 0 ≤ ⟪u, v0⟫ then v0 else -v0
  have hv_perp : ⟪e, v⟫ = 0 := by
    dsimp only [v]; split_ifs
    · exact hv0_perp
    · rw [inner_neg_right, hv0_perp, neg_zero]
  have hv_eig : V.mulVec v.ofLp = minTransverseEigval V e • v.ofLp := by
    dsimp only [v]; split_ifs
    · exact hv0_eig
    · change V.mulVec (-v0.ofLp) = minTransverseEigval V e • (-v0.ofLp)
      rw [Matrix.mulVec_neg, hv0_eig, smul_neg]
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; split_ifs
    · exact hv0_norm
    · rw [norm_neg]; exact hv0_norm
  have hinner_nn : 0 ≤ ⟪u, v⟫ := by
    dsimp only [v]; split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  have hVinv_v : V⁻¹.mulVec v.ofLp = (minTransverseEigval V e)⁻¹ • v.ofLp :=
    hp.cov_inv_mulVec_of_eigenvector (ne_of_gt (minTransverseEigval_pos hp)) hv_eig
  set c : ℝ := ⟪u, v⟫
  let w : EuclideanSpace ℝ (Fin d) := v - c • u
  have hw_perp_e : ⟪e, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, inner_smul_right, hv_perp, hu_perp]; ring
  have hw_perp_u : ⟪u, w⟫ = 0 := by
    dsimp only [w]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv_eq : v = c • u := sub_eq_zero.mp hw0
    have hVinv_v' : dotProduct v.ofLp (V⁻¹.mulVec v.ofLp) = (minTransverseEigval V e)⁻¹ := by
      rw [hVinv_v, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq, hv_norm]
      ring
    have hc_sq : c ^ 2 = 1 := by
      have h1 : ‖c • u‖ = 1 := by rw [← hv_eq]; exact hv_norm
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs] at h1
      nlinarith [sq_abs c]
    have h2 : dotProduct v.ofLp (V⁻¹.mulVec v.ofLp) = c ^ 2 * dotProduct u.ofLp (V⁻¹.mulVec u.ofLp) := by
      rw [hv_eq]
      change dotProduct (c • u.ofLp) (V⁻¹.mulVec (c • u.ofLp)) = _
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hc_sq, one_mul] at h2
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let what : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hwhat_perp_e : ⟪e, what⟫ = 0 := by
    dsimp only [what]; rw [inner_smul_right, hw_perp_e, mul_zero]
  have hwhat_perp_u : ⟪u, what⟫ = 0 := by
    dsimp only [what]; rw [inner_smul_right, hw_perp_u, mul_zero]
  have hwhat_norm : ‖what‖ = 1 := by
    dsimp only [what]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ (ne_of_gt hw_pos)]
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Real.cos s • u + Real.sin s • what
  refine ⟨γ, by dsimp only [γ]; fun_prop, by simp [γ], fun s ↦ ⟨?_, ?_⟩, ?_⟩
  · dsimp only [γ]; rw [inner_add_right, inner_smul_right, inner_smul_right, hu_perp, hwhat_perp_e]; ring
  · dsimp only [γ]
    have hsq : ‖Real.cos s • u + Real.sin s • what‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu_norm, hwhat_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        hwhat_perp_u]
      simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos s • u + Real.sin s • what)]
  · set A : ℝ := dotProduct u.ofLp (V⁻¹.mulVec u.ofLp)
    set B : ℝ := dotProduct u.ofLp (V⁻¹.mulVec what.ofLp)
    set C : ℝ := dotProduct what.ofLp (V⁻¹.mulVec what.ofLp)
    have hq_diff : ∀ s : ℝ, dotProduct (γ s).ofLp (V⁻¹.mulVec (γ s).ofLp) - A =
        Real.sin s * (2 * B * Real.cos s + (C - A) * Real.sin s) := by
      intro s
      have hγ_of : (γ s).ofLp = Real.cos s • u.ofLp + Real.sin s • what.ofLp := rfl
      rw [hγ_of, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul]
      rw [hp.cov_inv_symm_dot what.ofLp u.ofLp]
      have hcs : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.cos_sq_add_sin_sq s]
      calc Real.cos s * (Real.cos s * A) + Real.cos s * (Real.sin s * B) +
            (Real.sin s * (Real.cos s * B) + Real.sin s * (Real.sin s * C)) - A
          = Real.cos s ^ 2 * A + 2 * B * Real.cos s * Real.sin s + Real.sin s ^ 2 * C - A := by ring
        _ = (1 - Real.sin s ^ 2) * A + 2 * B * Real.cos s * Real.sin s + Real.sin s ^ 2 * C - A := by
            rw [hcs]
        _ = Real.sin s * (2 * B * Real.cos s + (C - A) * Real.sin s) := by ring
    have hB_eq : B = ‖w‖⁻¹ * (c * ((minTransverseEigval V e)⁻¹ - A)) := by
      dsimp only [B, what, w]
      change dotProduct u.ofLp (V⁻¹.mulVec (‖w‖⁻¹ • (v.ofLp - c • u.ofLp))) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hVinv_v,
        dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_eq_inner]
      ring
    rcases eq_or_lt_of_le hinner_nn with hc0 | hc_pos
    · have hc_zero : c = 0 := hc0.symm
      have hw_eq_v : w = v := by dsimp only [w]; rw [hc_zero, zero_smul, sub_zero]
      have hwhat_eq : what = v := by dsimp only [what]; rw [hw_eq_v, hv_norm, inv_one, one_smul]
      have hB0 : B = 0 := by rw [hB_eq, hc_zero]; ring
      have hC_eq : C = (minTransverseEigval V e)⁻¹ := by
        dsimp only [C]; rw [hwhat_eq, hVinv_v, dotProduct_smul, smul_eq_mul,
          dotProduct_self_eq_norm_sq, hv_norm]
        ring
      have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.pi ∧ 0 < s :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds Real.pi_pos)).and
          self_mem_nhdsWithin
      filter_upwards [hIoo] with s hs
      have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.2 hs.1
      have hd := hq_diff s
      rw [hB0, hC_eq] at hd
      nlinarith [sq_pos_of_pos hsin_pos]
    · have hB_pos : 0 < B := by
        rw [hB_eq]
        exact mul_pos (inv_pos.mpr hw_pos) (mul_pos hc_pos (by linarith))
      have hcont : ContinuousAt (fun s : ℝ ↦ 2 * B * Real.cos s + (C - A) * Real.sin s) 0 := by
        fun_prop
      have hval0 : 2 * B * Real.cos 0 + (C - A) * Real.sin 0 = 2 * B := by simp
      have hpos_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < 2 * B * Real.cos s + (C - A) * Real.sin s := by
        have h : Tendsto (fun s : ℝ ↦ 2 * B * Real.cos s + (C - A) * Real.sin s) (𝓝[>] (0 : ℝ))
            (𝓝 (2 * B * Real.cos 0 + (C - A) * Real.sin 0)) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        rw [hval0] at h
        exact h.eventually (Ioi_mem_nhds (by linarith))
      have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.pi ∧ 0 < s :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds Real.pi_pos)).and
          self_mem_nhdsWithin
      filter_upwards [hIoo, hpos_ev] with s hs hpos
      have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.2 hs.1
      have hd := hq_diff s
      nlinarith

end TruthMines.Results.AngularGaussianModes

end
