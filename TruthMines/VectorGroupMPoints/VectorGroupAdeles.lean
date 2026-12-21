module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Budget
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import TruthMines.Core.NumberTheory.Arith.Thesis.Poisson
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
public import TruthMines.VectorGroupMPoints.Defs

/-!
# Adelic Vector Groups, Self-Dual Tamagawa Normalization, Northcott Finiteness, and Additive Poisson Summation

This module constructs the additive adelic vector group
`AdelicVectorGroup V = ∏_{θ ∈ R / Gal(E/F)} (Adele E_θ)^{dim_θ}` equipped with its self-dual
product Haar measure `adelicVectorHaar V` (fundamental-domain covolume `1`), proves the exact
place-descent identities for `vectorAdelicHeight` and `IsVectorMPoint`, proves Northcott finiteness
`finite_vectorAdelicHeight_le` and uniform convergence / continuity of the periodized height zeta
series, establishes the self-dual discriminant volume identity
`∏_{u ∈ Ω_{E_θ}^{<∞}} dx(𝒪_{E_θ, u}) = |Δ_{E_θ}|^{-1/2}`, characterizes the dual different lattice
`DualVectorLattice V` outside which all Fourier transforms vanish identically, and proves the
global additive Poisson summation formula `vector_group_poisson_zeta`.
-/

open Filter Finset MeasureTheory Set Topology
open scoped Classical BigOperators ENNReal NNReal NumberField Pointwise
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.VectorGroupMPoints

/-! ## 1. Weil-Restriction Equivalence, Adelic Vector Group, and Place-Descent of Heights -/

/-- Canonical projection `R → R / Gal(E/F)` onto boundary hyperplane orbits. -/
def rayOrbMk {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (i : R) :
    BoundaryRayOrbit V :=
  letI : MulAction Gal(E/F) R := vectorRayMulAction V
  Quotient.mk (MulAction.orbitRel Gal(E/F) R) i

instance instFintypeBoundaryRayOrbit {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    Fintype (BoundaryRayOrbit V) := by
  letI : MulAction Gal(E/F) R := vectorRayMulAction V
  exact Fintype.ofSurjective (Quotient.mk (MulAction.orbitRel Gal(E/F) R)) Quotient.mk_surjective

lemma exists_rayAct_out_eq {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {θ : BoundaryRayOrbit V} {i : R} (hi : rayOrbMk V i = θ) :
    ∃ σ : Gal(E/F), V.rayAct σ θ.out = i := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  have hrel : MulAction.orbitRel Gal(E/F) R i θ.out :=
    Quotient.exact (hi.trans (Quotient.out_eq θ).symm)
  obtain ⟨τ, hτ⟩ := hrel
  exact ⟨τ, hτ⟩

private lemma rayOrbMk_rayAct {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (σ : Gal(E/F)) (i : R) :
    rayOrbMk V (V.rayAct σ i) = rayOrbMk V i := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  exact Quotient.sound ⟨σ, rfl⟩

private lemma coord_cast_eq_of_eq {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    (x : VectorGroupPoint V) {i₁ i₂ : R} (hi : i₁ = i₂) (j : Fin (V.dim i₁))
    (hdim : V.dim i₁ = V.dim i₂) :
    x.coord i₂ (j.cast hdim) = x.coord i₁ j := by
  subst hi
  rfl

lemma coord_mem_rayOrbitField {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    (x : VectorGroupPoint V) (i : R) (j : Fin (V.dim i)) :
    x.coord i j ∈ rayOrbitField V i := by
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hact : V.rayAct σ i = i := hσ
  have hge := x.galois_equivariant σ i j
  rw [← hge]
  exact coord_cast_eq_of_eq x hact.symm j (V.dim_gal σ i).symm

private lemma lift_rayOrbit_indep {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (f : ∀ θ : BoundaryRayOrbit V, Fin (V.dim θ.out) → rayOrbitField V θ.out)
    {θ₁ θ₂ : BoundaryRayOrbit V} (hθ : θ₁ = θ₂)
    {σ₁ σ₂ : Gal(E/F)} {i : R}
    (h₁ : V.rayAct σ₁ θ₁.out = i) (h₂ : V.rayAct σ₂ θ₂.out = i)
    (j : Fin (V.dim i)) :
    σ₁ (f θ₁ (j.cast (by rw [← h₁, V.dim_gal])) : E) =
      σ₂ (f θ₂ (j.cast (by rw [← h₂, V.dim_gal])) : E) := by
  subst hθ
  have hstab : σ₁⁻¹ * σ₂ ∈ rayStabilizer V θ₁.out := by
    change V.rayAct (σ₁⁻¹ * σ₂) θ₁.out = θ₁.out
    rw [map_mul, Equiv.Perm.mul_apply, h₂]
    have hinv : V.rayAct σ₁⁻¹ (V.rayAct σ₁ θ₁.out) = θ₁.out := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    rwa [h₁] at hinv
  let y := f θ₁ (j.cast (by rw [← h₁, V.dim_gal]))
  have hy_eq : f θ₁ (j.cast (by rw [← h₂, V.dim_gal])) = y := rfl
  rw [hy_eq]
  have hfix : (σ₁⁻¹ * σ₂) (y : E) = (y : E) :=
    (IntermediateField.mem_fixedField_iff _ _).mp y.2 (σ₁⁻¹ * σ₂) hstab
  calc
    σ₁ (y : E) = σ₁ ((σ₁⁻¹ * σ₂) (y : E)) := by rw [hfix]
    _ = (σ₁ * (σ₁⁻¹ * σ₂)) (y : E) := (AlgEquiv.mul_apply _ _ _).symm
    _ = σ₂ (y : E) := by rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- Canonical `F`-linear Weil-restriction isomorphism
`G(F) = (∏_{i ∈ R} E^{dim_i})^{Gal(E/F)} ≃ₗ[F] ∏_{θ ∈ R / Gal(E/F)} (E_θ)^{dim_θ}`. -/
def vectorGroupOrbitEquiv {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    VectorGroupPoint V ≃ₗ[F]
      (∀ θ : BoundaryRayOrbit V, Fin (V.dim θ.out) → rayOrbitField V θ.out) where
  toFun x θ j := ⟨x.coord θ.out j, coord_mem_rayOrbitField x θ.out j⟩
  map_add' _ _ := by
    ext θ j
    rfl
  map_smul' c x := by
    ext θ j
    exact (Algebra.smul_def c (x.coord θ.out j)).symm
  invFun f :=
    { coord := fun i j =>
        let θ := rayOrbMk V i
        let σ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
        have hσ : V.rayAct σ θ.out = i :=
          (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
        have hdim : V.dim i = V.dim θ.out :=
          (congrArg V.dim hσ).symm.trans (V.dim_gal σ θ.out)
        σ (f θ (j.cast hdim) : E)
      galois_equivariant := fun τ i j => by
        dsimp only
        let θ := rayOrbMk V i
        let θ' := rayOrbMk V (V.rayAct τ i)
        have hθ : θ' = θ := rayOrbMk_rayAct V τ i
        let σ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
        have hσ : V.rayAct σ θ.out = i :=
          (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
        let σ' := (exists_rayAct_out_eq V (θ := θ') (i := V.rayAct τ i) rfl).choose
        have hσ' : V.rayAct σ' θ'.out = V.rayAct τ i :=
          (exists_rayAct_out_eq V (θ := θ') (i := V.rayAct τ i) rfl).choose_spec
        have hτσ : V.rayAct (τ * σ) θ.out = V.rayAct τ i := by
          rw [map_mul, Equiv.Perm.mul_apply, hσ]
        have heq := lift_rayOrbit_indep V f hθ hσ' hτσ (j.cast (V.dim_gal τ i).symm)
        calc
          σ' (f θ' ((j.cast (V.dim_gal τ i).symm).cast
              ((congrArg V.dim hσ').symm.trans (V.dim_gal σ' θ'.out))) : E)
              = (τ * σ) (f θ ((j.cast (V.dim_gal τ i).symm).cast
                  ((congrArg V.dim hτσ).symm.trans (V.dim_gal (τ * σ) θ.out))) : E) := heq
          _ = τ (σ (f θ (j.cast ((congrArg V.dim hσ).symm.trans (V.dim_gal σ θ.out))) : E)) := by
            rw [AlgEquiv.mul_apply]
            rfl }
  left_inv x := by
    ext i j
    dsimp only
    let θ := rayOrbMk V i
    let σ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
    have hσ : V.rayAct σ θ.out = i :=
      (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
    have hdim : V.dim i = V.dim θ.out :=
      (congrArg V.dim hσ).symm.trans (V.dim_gal σ θ.out)
    have hge := x.galois_equivariant σ θ.out (j.cast hdim)
    rw [← hge]
    have hfin : (j.cast hdim).cast (V.dim_gal σ θ.out).symm = j.cast (congrArg V.dim hσ.symm) :=
      rfl
    rw [hfin]
    exact coord_cast_eq_of_eq x hσ.symm j (congrArg V.dim hσ.symm)
  right_inv f := by
    ext θ j
    dsimp only
    let θ' := rayOrbMk V θ.out
    have hθ : θ' = θ := by
      let _ : MulAction Gal(E/F) R := vectorRayMulAction V
      exact Quotient.out_eq θ
    let σ := (exists_rayAct_out_eq V (θ := θ') (i := θ.out) rfl).choose
    have hσ : V.rayAct σ θ'.out = θ.out :=
      (exists_rayAct_out_eq V (θ := θ') (i := θ.out) rfl).choose_spec
    have h1 : V.rayAct (1 : Gal(E/F)) θ.out = θ.out := by
      rw [map_one, Equiv.Perm.one_apply]
    simpa using lift_rayOrbit_indep V f hθ hσ h1 j

/-- Adelic vector group `G(𝔸_F) = ∏_{θ ∈ R / Gal(E/F)} (𝔸_{E_θ})^{dim_θ}`. -/
abbrev AdelicVectorGroup {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    Type _ :=
  ∀ θ : BoundaryRayOrbit V, Fin (V.dim θ.out) → Adele (rayOrbitField V θ.out)

/-- Diagonal embedding `G(F) →+ G(𝔸_F)` of principal rational vector-group points. -/
def principalToAdelic {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    VectorGroupPoint V →+ AdelicVectorGroup V where
  toFun x θ j := algebraMap (rayOrbitField V θ.out) (Adele (rayOrbitField V θ.out))
    (vectorGroupOrbitEquiv V x θ j)
  map_zero' := by
    ext θ j v
    simp
  map_add' x y := by
    ext θ j v
    simp [map_add]

lemma principalToAdelic_injective {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    Function.Injective (principalToAdelic V) := by
  intro x y h
  apply (vectorGroupOrbitEquiv V).injective
  funext θ j
  exact (algebraMap (rayOrbitField V θ.out) (Adele (rayOrbitField V θ.out))).injective
    (congrFun (congrFun h θ) j)

/-- Normalized local logarithmic Fubini–Study / projective Weil height of a completion tuple
`y : Fin n → u.Completion` at a place `u : Place L` of a number field `L`. -/
def localProjLogHeight {L : Type*} [Field L] [NumberField L] (u : Place L) {n : ℕ}
    (y : Fin n → u.Completion) : ℝ :=
  match u with
  | .inf z =>
    ((z.mult : ℝ) / 2) * Real.log (1 + ∑ j : Fin n, ‖y j‖ ^ 2)
  | .fin z =>
    (z.deg : ℝ) * Real.log (Finset.univ.fold max (1 : ℝ) (fun j : Fin n => ‖y j‖))

@[simp]
lemma localProjLogHeight_inf {L : Type*} [Field L] [NumberField L]
    (z : NumberField.InfinitePlace L) {n : ℕ} (y : Fin n → (Place.inf z).Completion) :
    localProjLogHeight (.inf z) y =
      ((z.mult : ℝ) / 2) * Real.log (1 + ∑ j : Fin n, ‖y j‖ ^ 2) := rfl

@[simp]
lemma localProjLogHeight_fin {L : Type*} [Field L] [NumberField L]
    (z : FinPlace L) {n : ℕ} (y : Fin n → (Place.fin z).Completion) :
    localProjLogHeight (.fin z) y =
      (z.deg : ℝ) * Real.log (Finset.univ.fold max (1 : ℝ) (fun j : Fin n => ‖y j‖)) := rfl

private lemma one_le_fold_max_norm {α : Type*} [NormedAddCommGroup α] {n : ℕ} (y : Fin n → α) :
    (1 : ℝ) ≤ Finset.univ.fold max (1 : ℝ) (fun j : Fin n => ‖y j‖) := by
  rw [Finset.le_fold_max]
  exact Or.inl le_rfl

private lemma fold_max_norm_eq_one_of_le_one {α : Type*} [NormedAddCommGroup α] {n : ℕ}
    {y : Fin n → α} (hy : ∀ j : Fin n, ‖y j‖ ≤ 1) :
    Finset.univ.fold max (1 : ℝ) (fun j : Fin n => ‖y j‖) = 1 := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    exact ⟨le_rfl, fun j _ => hy j⟩
  · exact one_le_fold_max_norm y

lemma localProjLogHeight_nonneg {L : Type*} [Field L] [NumberField L] (u : Place L) {n : ℕ}
    (y : Fin n → u.Completion) :
    0 ≤ localProjLogHeight u y := by
  cases u with
  | inf z =>
    unfold localProjLogHeight
    have h1 : (1 : ℝ) ≤ 1 + ∑ j : Fin n, ‖y j‖ ^ 2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  | fin z =>
    unfold localProjLogHeight
    exact mul_nonneg (by positivity) (Real.log_nonneg (one_le_fold_max_norm y))

private lemma hasFiniteSupport_localProjLogHeight {L : Type*} [Field L] [NumberField L] {n : ℕ}
    (y : Fin n → Adele L) :
    Function.HasFiniteSupport (fun u : Place L => localProjLogHeight u (fun j => y j u)) := by
  have hev : ∀ᶠ u : Place L in cofinite, ∀ j : Fin n, ‖y j u‖ ≤ 1 :=
    eventually_all.mpr fun j => (y j).eventually_norm_le
  have hzero : ∀ᶠ u : Place L in cofinite, localProjLogHeight u (fun j => y j u) = 0 := by
    filter_upwards [Place.eventually_not_isInf, hev] with u hu hy
    cases u with
    | inf z => exact False.elim (hu (Place.isInf_inf z))
    | fin z =>
      rw [localProjLogHeight_fin, fold_max_norm_eq_one_of_le_one hy, Real.log_one, mul_zero]
  exact eventually_cofinite.mp hzero

/-- Global adelic height `H_λ : G(𝔸_F) → ℝ` extending `vectorAdelicHeight V lam` continuously
from `G(F)` to `G(𝔸_F)`. -/
def adelicVectorHeight {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (lam : R → ℝ) (y : AdelicVectorGroup V) : ℝ :=
  Real.exp (∑ θ : BoundaryRayOrbit V, lam θ.out *
    ∑ᶠ u : Place (rayOrbitField V θ.out), localProjLogHeight u (fun j => y θ j u))

lemma one_le_adelicVectorHeight {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam : ∀ i : R, 0 ≤ lam i) (y : AdelicVectorGroup V) :
    1 ≤ adelicVectorHeight V lam y := by
  unfold adelicVectorHeight
  rw [Real.one_le_exp_iff]
  refine Finset.sum_nonneg fun θ _ => mul_nonneg (hlam θ.out) ?_
  rw [finsum_eq_sum _ (hasFiniteSupport_localProjLogHeight (y θ))]
  exact Finset.sum_nonneg fun u _ => localProjLogHeight_nonneg u _

private lemma continuous_fold_max_norm {α : Type*} [NormedAddCommGroup α] (n : ℕ) :
    Continuous (fun y : Fin n → α => Finset.univ.fold max (1 : ℝ) (fun j : Fin n => ‖y j‖)) := by
  suffices ∀ s : Finset (Fin n),
      Continuous (fun y : Fin n → α => s.fold max (1 : ℝ) (fun j : Fin n => ‖y j‖)) from
    this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j s hj ih =>
    simp_rw [Finset.fold_insert hj]
    exact (continuous_norm.comp (continuous_apply j)).max ih

lemma continuous_adelicVectorHeight {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ) :
    Continuous (adelicVectorHeight V lam) := by
  unfold adelicVectorHeight
  refine Real.continuous_exp.comp (continuous_finsetSum univ fun θ _ =>
    continuous_const.mul ?_)
  let L := rayOrbitField V θ.out
  let n := V.dim θ.out
  have hloc_cont : ∀ u : Place L,
      Continuous (fun z : Fin n → u.Completion => localProjLogHeight u z) := by
    intro u
    cases u with
    | inf z =>
      simp_rw [localProjLogHeight_inf]
      refine continuous_const.mul (Continuous.log ?_ fun y => ?_)
      · exact continuous_const.add (continuous_finsetSum univ fun j _ =>
          (continuous_norm.comp (continuous_apply j)).pow 2)
      · have : (0 : ℝ) < 1 + ∑ j : Fin n, ‖y j‖ ^ 2 :=
          lt_of_lt_of_le zero_lt_one
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        exact this.ne'
    | fin z =>
      simp_rw [localProjLogHeight_fin]
      refine continuous_const.mul (Continuous.log ?_ fun y => ?_)
      · exact continuous_fold_max_norm n
      · exact (lt_of_lt_of_le zero_lt_one (one_le_fold_max_norm y)).ne'
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hev_y : ∀ᶠ u : Place L in cofinite, ∀ j : Fin n, y θ j u ∈ u.subring :=
    eventually_all.mpr fun j => (y θ j).eventually_mem
  let S : Set (Place L) := {u : Place L | ¬ u.IsInf ∧ ∀ j : Fin n, y θ j u ∈ u.subring}
  have hSc : Sᶜ.Finite := Place.eventually_not_isInf.and hev_y
  have hnhds : {y' : AdelicVectorGroup V | ∀ u ∈ S, ∀ j : Fin n, y' θ j u ∈ u.subring} ∈ 𝓝 y := by
    have h_j : ∀ j : Fin n,
        {a : Adele L | ∀ u ∈ S, a u ∈ u.subring} ∈ 𝓝 (y θ j) := fun j =>
      (RestrictedProduct.isOpen_forall_imp_mem Place.isOpen_subring).mem_nhds
        fun u hu => hu.2 j
    have h_all : ∀ᶠ y' : AdelicVectorGroup V in 𝓝 y,
        ∀ j : Fin n, y' θ j ∈ {a : Adele L | ∀ u ∈ S, a u ∈ u.subring} :=
      eventually_all.mpr fun j =>
        ((continuous_apply j).comp (continuous_apply θ)).continuousAt (h_j j)
    filter_upwards [h_all] with y' hy' u hu j
    exact hy' j u hu
  have hfin_cont : Continuous (fun y' : AdelicVectorGroup V =>
      ∑ u ∈ hSc.toFinset, localProjLogHeight u (fun j => y' θ j u)) := by
    refine continuous_finsetSum hSc.toFinset fun u _ => ?_
    exact (hloc_cont u).comp (continuous_pi fun j =>
      (Adele.continuous_eval u).comp ((continuous_apply j).comp (continuous_apply θ)))
  refine hfin_cont.continuousAt.congr ?_
  filter_upwards [hnhds] with y' hy'
  symm
  refine finsum_eq_sum_of_support_subset _ ?_
  rw [hSc.coe_toFinset]
  intro u hu hS_u
  apply hu
  cases u with
  | inf z => exact False.elim (hS_u.1 (Place.isInf_inf z))
  | fin z =>
    have hnorm : ∀ j : Fin n, ‖y' θ j (.fin z)‖ ≤ 1 := fun j =>
      (Place.mem_subring_fin z _).mp (hy' (.fin z) hS_u j)
    dsimp only
    rw [localProjLogHeight_fin, fold_max_norm_eq_one_of_le_one hnorm, Real.log_one, mul_zero]

private lemma fold_max_abv_eq_one_of_le_one {K : Type*} [Field K] [NumberField K]
    (w : Place K) {n : ℕ} {a : Fin n → K} (ha : ∀ j : Fin n, w.abv (a j) ≤ 1) :
    Finset.univ.fold max (1 : ℝ) (fun j : Fin n => w.abv (a j)) = 1 := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    exact ⟨le_rfl, fun j _ => ha j⟩
  · rw [Finset.le_fold_max]
    exact Or.inl le_rfl

private lemma factorLocalLogHeight_inf {F E R : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    (x : VectorGroupPoint V) (i : R) (z : NumberField.InfinitePlace E) :
    factorLocalLogHeight x i (.inf z) =
      ((z.mult : ℝ) / 2) * Real.log (1 + ∑ j : Fin (V.dim i), (z.val (x.coord i j)) ^ 2) := rfl

private lemma factorLocalLogHeight_fin {F E R : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    (x : VectorGroupPoint V) (i : R) (z : FinPlace E) :
    factorLocalLogHeight x i (.fin z) =
      (z.deg : ℝ) *
        Real.log (Finset.univ.fold max (1 : ℝ) (fun j : Fin (V.dim i) => z.abv (x.coord i j))) := rfl

private lemma hasFiniteSupport_factorLocalLogHeight {F E R : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    (x : VectorGroupPoint V) (i : R) :
    Function.HasFiniteSupport (fun w : Place E => factorLocalLogHeight x i w) := by
  have hev : ∀ᶠ w : Place E in cofinite, ∀ j : Fin (V.dim i), w.abv (x.coord i j) ≤ 1 :=
    eventually_all.mpr fun j => Place.eventually_le_one (x.coord i j)
  have hzero : ∀ᶠ w : Place E in cofinite, factorLocalLogHeight x i w = 0 := by
    filter_upwards [Place.eventually_not_isInf, hev] with w hw hx
    cases w with
    | inf z => exact False.elim (hw (Place.isInf_inf z))
    | fin z =>
      rw [factorLocalLogHeight_fin]
      have h1 : Finset.univ.fold max (1 : ℝ) (fun j : Fin (V.dim i) => z.abv (x.coord i j)) = 1 :=
        fold_max_abv_eq_one_of_le_one (.fin z) hx
      rw [h1, Real.log_one, mul_zero]
  exact eventually_cofinite.mp hzero

private lemma factorLocalLogHeight_galois {F E R : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    (x : VectorGroupPoint V) (σ : Gal(E/F)) (i : R) (w : Place E) :
    factorLocalLogHeight x (V.rayAct σ i) (σ • w) = factorLocalLogHeight x i w := by
  have heq_sum_sq : ∀ (z₁ z₂ : NumberField.InfinitePlace E),
      (∀ a : E, z₁.val (σ a) = z₂.val a) →
      (∑ j : Fin (V.dim (V.rayAct σ i)), (z₁.val (x.coord (V.rayAct σ i) j)) ^ 2) =
        ∑ j : Fin (V.dim i), (z₂.val (x.coord i j)) ^ 2 := by
    intro z₁ z₂ hz
    let e : Fin (V.dim i) ≃ Fin (V.dim (V.rayAct σ i)) :=
      Fin.castOrderIso (V.dim_gal σ i).symm |>.toEquiv
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun j _ => ?_
    change (z₁.val (x.coord (V.rayAct σ i) (j.cast (V.dim_gal σ i).symm))) ^ 2 = _
    rw [x.galois_equivariant σ i j, hz]
  have heq_fold : ∀ (z₁ z₂ : FinPlace E),
      (∀ a : E, z₁.abv (σ a) = z₂.abv a) →
      Finset.univ.fold max (1 : ℝ)
          (fun j : Fin (V.dim (V.rayAct σ i)) => z₁.abv (x.coord (V.rayAct σ i) j)) =
        Finset.univ.fold max (1 : ℝ) (fun j : Fin (V.dim i) => z₂.abv (x.coord i j)) := by
    intro z₁ z₂ hz
    apply le_antisymm
    · rw [Finset.fold_max_le]
      refine ⟨by rw [Finset.le_fold_max]; exact Or.inl le_rfl, fun j _ => ?_⟩
      let j₀ : Fin (V.dim i) := j.cast (V.dim_gal σ i)
      have hj : j = j₀.cast (V.dim_gal σ i).symm := rfl
      rw [hj, x.galois_equivariant σ i j₀, hz]
      rw [Finset.le_fold_max]
      exact Or.inr ⟨j₀, Finset.mem_univ j₀, le_rfl⟩
    · rw [Finset.fold_max_le]
      refine ⟨by rw [Finset.le_fold_max]; exact Or.inl le_rfl, fun j _ => ?_⟩
      rw [← hz (x.coord i j), ← x.galois_equivariant σ i j]
      rw [Finset.le_fold_max]
      exact Or.inr ⟨j.cast (V.dim_gal σ i).symm, Finset.mem_univ _, le_rfl⟩
  cases w with
  | inf z =>
    rw [Place.smul_inf, factorLocalLogHeight_inf, factorLocalLogHeight_inf]
    have hdeg : (σ • z).mult = z.mult := by
      change (Place.inf (σ • z)).deg = (Place.inf z).deg
      rw [← Place.smul_inf, Place.deg_smul]
    have habv : ∀ a : E, (σ • z).val (σ a) = z.val a := fun a => by
      change (Place.inf (σ • z)).abv (σ a) = (Place.inf z).abv a
      rw [← Place.smul_inf, Place.abv_smul_apply]
    rw [hdeg, heq_sum_sq (σ • z) z habv]
  | fin z =>
    rw [Place.smul_fin, factorLocalLogHeight_fin, factorLocalLogHeight_fin]
    have hdeg : (σ • z).deg = z.deg := by
      change (Place.fin (σ • z)).deg = (Place.fin z).deg
      rw [← Place.smul_fin, Place.deg_smul]
    have habv : ∀ a : E, (σ • z).abv (σ a) = z.abv a := fun a => by
      change (Place.fin (σ • z)).abv (σ a) = (Place.fin z).abv a
      rw [← Place.smul_fin, Place.abv_smul_apply]
    rw [hdeg, heq_fold (σ • z) z habv]

private lemma factorLocalLogHeight_comap_orbit {F E R : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    (x : VectorGroupPoint V) (θ : BoundaryRayOrbit V) (w : Place E) :
    let u := w.comap (algebraMap (rayOrbitField V θ.out) E)
    factorLocalLogHeight x θ.out w =
      (w.relDeg (algebraMap (rayOrbitField V θ.out) E) : ℝ) *
        localProjLogHeight u (fun j => principalToAdelic V x θ j u) := by
  intro u
  let L := rayOrbitField V θ.out
  have hdeg : (w.deg : ℝ) = (u.deg : ℝ) * (w.relDeg (algebraMap L E) : ℝ) := by
    exact_mod_cast Place.deg_eq (i := algebraMap L E) (v := u) (w := w) rfl
  have hcoord : ∀ j : Fin (V.dim θ.out),
      w.abv (x.coord θ.out j) = ‖principalToAdelic V x θ j u‖ := by
    intro j
    have ha : x.coord θ.out j = algebraMap L E (vectorGroupOrbitEquiv V x θ j) := rfl
    rw [ha, ← Place.abv_comap (algebraMap L E) w]
    change u.abv (vectorGroupOrbitEquiv V x θ j) =
      ‖algebraMap L u.Completion (vectorGroupOrbitEquiv V x θ j)‖
    exact (Place.norm_algebraMap u (vectorGroupOrbitEquiv V x θ j)).symm
  cases w with
  | inf z =>
    cases hu : (Place.inf z).comap (algebraMap L E) with
    | fin uz =>
      have : ((Place.inf z).comap (algebraMap L E)).IsInf := by simp [Place.comap]
      rw [hu] at this
      exact False.elim (Place.not_isInf_fin uz this)
    | inf uz =>
      have hu' : u = .inf uz := hu
      rw [hu']
      rw [hu'] at hdeg hcoord
      rw [factorLocalLogHeight_inf, localProjLogHeight_inf]
      have hdeg' : (z.mult : ℝ) = (uz.mult : ℝ) *
          ((Place.inf z).relDeg (algebraMap L E) : ℝ) := hdeg
      have hsq : (∑ j : Fin (V.dim θ.out), (z.val (x.coord θ.out j)) ^ 2) =
          ∑ j : Fin (V.dim θ.out), ‖principalToAdelic V x θ j (.inf uz)‖ ^ 2 := by
        refine sum_congr rfl fun j _ => ?_
        rw [← hcoord j]
        rfl
      rw [hdeg', hsq]
      ring
  | fin z =>
    cases hu : (Place.fin z).comap (algebraMap L E) with
    | inf uz =>
      have : ¬ ((Place.fin z).comap (algebraMap L E)).IsInf := by simp [Place.comap]
      rw [hu] at this
      exact False.elim (this (Place.isInf_inf uz))
    | fin uz =>
      have hu' : u = .fin uz := hu
      rw [hu']
      rw [hu'] at hdeg hcoord
      rw [factorLocalLogHeight_fin, localProjLogHeight_fin]
      have hdeg' : (z.deg : ℝ) = (uz.deg : ℝ) *
          ((Place.fin z).relDeg (algebraMap L E) : ℝ) := hdeg
      have hfold : Finset.univ.fold max (1 : ℝ)
            (fun j : Fin (V.dim θ.out) => z.abv (x.coord θ.out j)) =
          Finset.univ.fold max (1 : ℝ)
            (fun j : Fin (V.dim θ.out) => ‖principalToAdelic V x θ j (.fin uz)‖) := by
        congr 1
        funext j
        exact hcoord j
      rw [hdeg', hfold]
      ring

/-- Exact place-descent identity `H_λ(principalToAdelic x) = vectorAdelicHeight V lam x`
for every `x ∈ G(F)`. -/
theorem adelicVectorHeight_principal {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_gal : ∀ (σ : Gal(E/F)) (i : R), lam (V.rayAct σ i) = lam i)
    (x : VectorGroupPoint V) :
    adelicVectorHeight V lam (principalToAdelic V x) = vectorAdelicHeight V lam x := by
  unfold adelicVectorHeight vectorAdelicHeight
  congr 1
  let S_E : Finset (Place E) :=
    univ.biUnion fun i : R => (hasFiniteSupport_factorLocalLogHeight x i).toFinset
  have hS_E : ∀ (i : R) (w : Place E), w ∉ S_E → factorLocalLogHeight x i w = 0 := by
    intro i w hw
    by_contra hnz
    apply hw
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, (hasFiniteSupport_factorLocalLogHeight x i).mem_toFinset.mpr hnz⟩
  have hswap : (∑ᶠ w : Place E, ∑ i : R, lam i * factorLocalLogHeight x i w) =
      ∑ i : R, lam i * ∑ᶠ w : Place E, factorLocalLogHeight x i w := by
    have hlhs : (∑ᶠ w : Place E, ∑ i : R, lam i * factorLocalLogHeight x i w) =
        ∑ w ∈ S_E, ∑ i : R, lam i * factorLocalLogHeight x i w := by
      refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
      by_contra hnot
      apply hw
      exact Finset.sum_eq_zero fun i _ => by rw [hS_E i w hnot, mul_zero]
    rw [hlhs, Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    symm
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    by_contra hnot
    exact hw (hS_E i w hnot)
  rw [hswap, ← Finset.sum_fiberwise univ (rayOrbMk V), Finset.mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  let L := rayOrbitField V θ.out
  have horb_term : ∀ i ∈ univ.filter (fun i : R => rayOrbMk V i = θ),
      lam i * (∑ᶠ w : Place E, factorLocalLogHeight x i w) =
        lam θ.out * ∑ᶠ w : Place E, factorLocalLogHeight x θ.out w := by
    intro i hi
    rw [mem_filter] at hi
    obtain ⟨σ, rfl⟩ := exists_rayAct_out_eq V hi.2
    rw [hlam_gal σ θ.out]
    congr 1
    let permW : Place E ≃ Place E := MulAction.toPerm σ
    rw [← finsum_comp_equiv permW]
    refine finsum_congr fun w => ?_
    exact factorLocalLogHeight_galois x σ θ.out w
  rw [Finset.sum_congr rfl horb_term, Finset.sum_const, nsmul_eq_mul]
  have htower_places : (∑ᶠ w : Place E, factorLocalLogHeight x θ.out w) =
      (Module.finrank L E : ℝ) *
        ∑ᶠ u : Place L, localProjLogHeight u (fun j => principalToAdelic V x θ j u) := by
    have hfin_u := hasFiniteSupport_localProjLogHeight (principalToAdelic V x θ)
    let S_L : Finset (Place L) := hfin_u.toFinset
    let S_w : Finset (Place E) :=
      S_L.biUnion fun u =>
        Finset.univ.map ⟨fun z : Place.Above (algebraMap L E) u => z.1, Subtype.val_injective⟩
    have hw_eq : (∑ᶠ w : Place E, factorLocalLogHeight x θ.out w) =
        ∑ w ∈ S_w, factorLocalLogHeight x θ.out w := by
      refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
      rw [Function.mem_support, factorLocalLogHeight_comap_orbit x θ w] at hw
      have hu_nz : localProjLogHeight (w.comap (algebraMap L E))
          (fun j => principalToAdelic V x θ j (w.comap (algebraMap L E))) ≠ 0 :=
        right_ne_zero_of_mul hw
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨w.comap (algebraMap L E), hfin_u.mem_toFinset.mpr hu_nz, ?_⟩
      rw [Finset.mem_map]
      exact ⟨⟨w, rfl⟩, Finset.mem_univ _, rfl⟩
    rw [hw_eq, Finset.sum_biUnion]
    · simp_rw [Finset.sum_map, Function.Embedding.coeFn_mk]
      have hfib : ∀ u ∈ S_L,
          (∑ z : Place.Above (algebraMap L E) u, factorLocalLogHeight x θ.out z.1) =
            (Module.finrank L E : ℝ) *
              localProjLogHeight u (fun j => principalToAdelic V x θ j u) := by
        intro u _
        have hz_eq : ∀ z : Place.Above (algebraMap L E) u,
            factorLocalLogHeight x θ.out z.1 =
              (z.1.relDeg (algebraMap L E) : ℝ) *
                localProjLogHeight u (fun j => principalToAdelic V x θ j u) := by
          intro z
          rw [factorLocalLogHeight_comap_orbit x θ z.1, z.2]
        simp_rw [hz_eq, ← Finset.sum_mul, ← Nat.cast_sum, Place.sum_relDeg L E u]
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, finsum_eq_sum _ hfin_u]
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rw [Finset.mem_map] at hw₁ hw₂
      obtain ⟨z₁, _, rfl⟩ := hw₁
      obtain ⟨z₂, _, heq⟩ := hw₂
      exact hne (z₂.2.symm.trans ((congrArg (Place.comap (algebraMap L E)) heq).trans z₁.2)).symm
  have hcard_orb :
      (univ.filter (fun i : R => rayOrbMk V i = θ)).card = Module.finrank F L := by
    let _ : MulAction Gal(E/F) R := vectorRayMulAction V
    have htower := Module.finrank_mul_finrank F L E
    rw [IntermediateField.finrank_fixedField_eq_card (rayStabilizer V θ.out)] at htower
    have hgal : Module.finrank F E = Nat.card Gal(E/F) :=
      (IsGalois.card_aut_eq_finrank F E).symm
    rw [hgal] at htower
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Gal(E/F) θ.out
    simp_rw [← Nat.card_eq_fintype_card] at hos
    have hstab_eq :
        Nat.card (MulAction.stabilizer Gal(E/F) θ.out) = Nat.card (rayStabilizer V θ.out) := rfl
    rw [hstab_eq] at hos
    have heq_card : Module.finrank F L = Nat.card (MulAction.orbit Gal(E/F) θ.out) :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos (htower.trans hos.symm)
    rw [heq_card]
    have hset : MulAction.orbit Gal(E/F) θ.out =
        (↑(univ.filter (fun i : R => rayOrbMk V i = θ)) : Set R) := by
      ext i
      simp only [MulAction.mem_orbit_iff, coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun ⟨σ, hσ⟩ => hσ ▸ (rayOrbMk_rayAct V σ θ.out).trans (Quotient.out_eq θ),
        exists_rayAct_out_eq V⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [htower_places, hcard_orb]
  have hdeg_tower : (Module.finrank F L : ℝ) * (Module.finrank L E : ℝ) =
      (Module.finrank F E : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank F L E
  have hEF_ne : (Module.finrank F E : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := E)).ne'
  symm
  calc
    (1 / (Module.finrank F E : ℝ)) *
        ((Module.finrank F L : ℝ) *
          (lam θ.out * ((Module.finrank L E : ℝ) *
            ∑ᶠ u : Place L, localProjLogHeight u (fun j => principalToAdelic V x θ j u))))
        = (((Module.finrank F L : ℝ) * (Module.finrank L E : ℝ)) / (Module.finrank F E : ℝ)) *
            (lam θ.out *
              ∑ᶠ u : Place L, localProjLogHeight u (fun j => principalToAdelic V x θ j u)) := by
          ring
    _ = lam θ.out *
          ∑ᶠ u : Place L, localProjLogHeight u (fun j => principalToAdelic V x θ j u) := by
          rw [hdeg_tower, div_self hEF_ne, one_mul]

/-! ### Adelic `𝓜`-Point Indicator and Integral-Subring Translation Invariance -/

/-- Canonical finite place of `E_θ = rayOrbitField V (rayOrbMk V i).out` induced by `z : FinPlace E`
and a boundary index `i ∈ R`, mapping `(z, i)` to `(σ⁻¹ • z) ∩ E_θ` where `V.rayAct σ θ.out = i`. -/
def rayFinPlace {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (z : FinPlace E) (i : R) : FinPlace (rayOrbitField V (rayOrbMk V i).out) :=
  let θ := rayOrbMk V i
  let σ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
  FinPlace.comap (algebraMap (rayOrbitField V θ.out) E) (σ⁻¹ • z)

/-- Local pole order `max(0, -ord_u(t)) ∈ ℕ` of a completion element `t : (Place.fin u).Completion`. -/
def localPoleOrder {L : Type*} [Field L] [NumberField L] (u : FinPlace L)
    (t : (Place.fin u).Completion) : ℕ :=
  if h : 1 < ‖t‖ then
    (-u.ord (Units.mk0 t (norm_pos_iff.mp (zero_lt_one.trans h)))).toNat
  else 0

lemma localPoleOrder_of_le_one {L : Type*} [Field L] [NumberField L] (u : FinPlace L)
    {t : (Place.fin u).Completion} (ht : ‖t‖ ≤ 1) :
    localPoleOrder u t = 0 := by
  unfold localPoleOrder
  exact dite_eq_right (not_lt_of_ge ht)

lemma localPoleOrder_add_of_mem_subring {L : Type*} [Field L] [NumberField L] (u : FinPlace L)
    (t : (Place.fin u).Completion) {δ : (Place.fin u).Completion}
    (hδ : δ ∈ (Place.fin u).subring) :
    localPoleOrder u (t + δ) = localPoleOrder u t := by
  have hδ_le : ‖δ‖ ≤ 1 := (Place.mem_subring_fin u δ).mp hδ
  by_cases ht : 1 < ‖t‖
  · have hlt : ‖δ‖ < ‖t‖ := lt_of_le_of_lt hδ_le ht
    have hnorm_eq : ‖t + δ‖ = ‖t‖ := by
      apply le_antisymm
      · exact (IsUltrametricDist.norm_add_le_max t δ).trans (max_eq_left hlt.le).le
      · have hrev : ‖t‖ ≤ max ‖t + δ‖ ‖δ‖ := by
          have := IsUltrametricDist.norm_add_le_max (t + δ) (-δ)
          rwa [add_neg_cancel_right, norm_neg] at this
        rcases le_total ‖t + δ‖ ‖δ‖ with hle | hge
        · rw [max_eq_right hle] at hrev
          exact absurd (lt_of_le_of_lt hrev hlt) (lt_irrefl _)
        · rwa [max_eq_left hge] at hrev
    have htd : 1 < ‖t + δ‖ := hnorm_eq.symm ▸ ht
    unfold localPoleOrder
    rw [dite_eq_left htd, dite_eq_left ht]
    have hord_eq :
        u.ord (Units.mk0 (t + δ) (norm_pos_iff.mp (zero_lt_one.trans htd))) =
          u.ord (Units.mk0 t (norm_pos_iff.mp (zero_lt_one.trans ht))) := by
      rw [u.ord_eq_iff]
      change ‖t + δ‖ = u.step ^ (-u.ord (Units.mk0 t (norm_pos_iff.mp (zero_lt_one.trans ht))))
      rw [hnorm_eq]
      exact u.norm_eq (Units.mk0 t (norm_pos_iff.mp (zero_lt_one.trans ht)))
    rw [hord_eq]
  · have ht_le : ‖t‖ ≤ 1 := not_lt.mp ht
    have htd_le : ‖t + δ‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max t δ).trans (max_le ht_le hδ_le)
    rw [localPoleOrder_of_le_one u htd_le, localPoleOrder_of_le_one u ht_le]

/-- Adelic boundary multiplicity vector `adelicBoundaryMult V z y ∈ ℕ^R` at `z : FinPlace E`. -/
def adelicBoundaryMult {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (z : FinPlace E) (y : AdelicVectorGroup V) (i : R) : ℕ :=
  let θ := rayOrbMk V i
  let σ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
  have hσ : V.rayAct σ θ.out = i := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
  have hdim : V.dim i = V.dim θ.out := (congrArg V.dim hσ).symm.trans (V.dim_gal σ θ.out)
  let u := rayFinPlace V z i
  Finset.univ.fold max 0 fun j : Fin (V.dim i) =>
    localPoleOrder u (y θ (j.cast hdim) (.fin u))

/-- Adelic `𝓜`-point indicator `G(𝔸_F) → ℝ` (`1` if `adelicBoundaryMult V z y ∈ M_mult` at all
`z : FinPlace E` above places outside `S`, else `0`). -/
def adelicMIndicator {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (y : AdelicVectorGroup V) : ℝ :=
  if ∀ z : FinPlace E, Place.comap (algebraMap F E) (.fin z) ∉ S →
      adelicBoundaryMult V z y ∈ M_mult then 1 else 0

lemma adelicBoundaryMult_add_of_finSubring {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (z : FinPlace E)
    (y δ : AdelicVectorGroup V)
    (hδ : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (u : FinPlace (rayOrbitField V θ.out)), δ θ j (.fin u) ∈ (Place.fin u).subring) :
    adelicBoundaryMult V z (y + δ) = adelicBoundaryMult V z y := by
  ext i
  unfold adelicBoundaryMult
  dsimp only
  congr 1
  funext j
  exact localPoleOrder_add_of_mem_subring _ _ (hδ _ _ _)

lemma adelicMIndicator_add_of_finSubring {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (M_mult : Set (R → ℕ)) (S : Set (Place F))
    (y δ : AdelicVectorGroup V)
    (hδ : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (u : FinPlace (rayOrbitField V θ.out)), δ θ j (.fin u) ∈ (Place.fin u).subring) :
    adelicMIndicator V M_mult S (y + δ) = adelicMIndicator V M_mult S y := by
  unfold adelicMIndicator
  simp_rw [adelicBoundaryMult_add_of_finSubring V _ y δ hδ]

lemma continuous_adelicMIndicator {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (M_mult : Set (R → ℕ)) (S : Set (Place F)) :
    Continuous (adelicMIndicator V M_mult S) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  -- The open neighborhood `{y' | ∀ θ j u_fin, y' θ j (.fin u) - y θ j (.fin u) ∈ subring}`
  have hnhds_θ : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)),
      {a : Adele (rayOrbitField V θ.out) |
        ∀ u : FinPlace (rayOrbitField V θ.out),
          (a - y θ j) (.fin u) ∈ (Place.fin u).subring} ∈ 𝓝 (y θ j) := by
    intro θ j
    let L := rayOrbitField V θ.out
    let U : ∀ v : Place L, Set v.Completion := fun v =>
      match v with
      | .inf _ => Set.univ
      | .fin u => (Place.fin u).subring
    have hU_open : IsOpen (Adele.pi U) := by
      refine Adele.isOpen_pi (fun v => ?_) ?_
      · cases v with
        | inf _ => exact isOpen_univ
        | fin u => exact (Place.fin u).isOpen_subring
      · exact Place.eventually_not_isInf.mono fun v hv => by
          cases v with
          | inf z => exact False.elim (hv (Place.isInf_inf z))
          | fin _ => exact Subset.rfl
    have h0 : (0 : Adele L) ∈ Adele.pi U := by
      intro v
      cases v with
      | inf _ => trivial
      | fin u => exact (Place.fin u).subring.zero_mem
    have hsub_cont : Continuous (fun a : Adele L => a - y θ j) :=
      continuous_id.sub continuous_const
    have hpre : (fun a : Adele L => a - y θ j) ⁻¹' Adele.pi U ∈ 𝓝 (y θ j) :=
      hsub_cont.continuousAt (hU_open.mem_nhds (by simpa using h0))
    filter_upwards [hpre] with a ha u
    exact ha (.fin u)
  have hall : ∀ᶠ y' : AdelicVectorGroup V in 𝓝 y,
      ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
        (u : FinPlace (rayOrbitField V θ.out)),
        (y' - y) θ j (.fin u) ∈ (Place.fin u).subring := by
    have h1 : ∀ᶠ y' : AdelicVectorGroup V in 𝓝 y,
        ∀ θ : BoundaryRayOrbit V, ∀ j : Fin (V.dim θ.out),
          y' θ j ∈ {a : Adele (rayOrbitField V θ.out) |
            ∀ u : FinPlace (rayOrbitField V θ.out),
              (a - y θ j) (.fin u) ∈ (Place.fin u).subring} :=
      eventually_all.mpr fun θ => eventually_all.mpr fun j =>
        ((continuous_apply j).comp (continuous_apply θ)).continuousAt (hnhds_θ θ j)
    filter_upwards [h1] with y' hy' θ j u
    exact hy' θ j u
  refine @ContinuousAt.congr _ _ _ _ (fun _ => adelicMIndicator V M_mult S y) y
    (adelicMIndicator V M_mult S) continuousAt_const ?_
  filter_upwards [hall] with y' hy'
  calc
    adelicMIndicator V M_mult S y = adelicMIndicator V M_mult S (y + (y' - y)) :=
      (adelicMIndicator_add_of_finSubring V M_mult S y (y' - y) hy').symm
    _ = adelicMIndicator V M_mult S y' := by rw [add_sub_cancel]

lemma adelicBoundaryMult_principal_of_unramified {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {z : FinPlace E}
    (hz_unr : z.relE (algebraMap F E) = 1) (x : VectorGroupPoint V) :
    adelicBoundaryMult V z (principalToAdelic V x) = boundaryMult V z x := by
  ext i
  unfold adelicBoundaryMult boundaryMult
  dsimp only
  let θ := rayOrbMk V i
  let L := rayOrbitField V θ.out
  let σ := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose
  have hσ : V.rayAct σ θ.out = i := (exists_rayAct_out_eq V (θ := θ) (i := i) rfl).choose_spec
  have hdim : V.dim i = V.dim θ.out := (congrArg V.dim hσ).symm.trans (V.dim_gal σ θ.out)
  let u := rayFinPlace V z i
  congr 1
  funext j
  let a : L := vectorGroupOrbitEquiv V x θ (j.cast hdim)
  have hcoord : x.coord i j = σ (algebraMap L E a) := by
    have hge := x.galois_equivariant σ θ.out (j.cast hdim)
    have hfin : (j.cast hdim).cast (V.dim_gal σ θ.out).symm = j.cast (congrArg V.dim hσ.symm) :=
      rfl
    rw [hfin] at hge
    have hcast := coord_cast_eq_of_eq x hσ.symm j (congrArg V.dim hσ.symm)
    exact hcast.symm.trans hge
  -- Relate `z.step` and `u.step` using `z.relE (algebraMap F E) = 1`
  have hu_comap : (σ⁻¹ • z).comap (algebraMap L E) = u := rfl
  have hrelE_smul : (σ⁻¹ • z).relE (algebraMap F E) = 1 := by
    rw [FinPlace.relE_smul, hz_unr]
  have hcomp_FE : (algebraMap L E).comp (algebraMap F L) = algebraMap F E :=
    IsScalarTower.algebraMap_eq F L E
  have hrelE_LE : (σ⁻¹ • z).relE (algebraMap L E) = 1 := by
    have hmul := FinPlace.relE_comp (algebraMap F L) (algebraMap L E) (σ⁻¹ • z)
    rw [hcomp_FE, hrelE_smul] at hmul
    exact Nat.eq_one_of_mul_eq_one_left hmul.symm
  have hstep_u : (σ⁻¹ • z).step = u.step := by
    have hpow := FinPlace.step_pow_relE hu_comap
    rwa [hrelE_LE, pow_one] at hpow
  have hstep_z : (σ⁻¹ • z).step = z.step := by
    unfold FinPlace.step
    rw [FinPlace.resPrime_smul, FinPlace.e_smul]
  have hstep_eq : z.step = u.step := hstep_z.symm.trans hstep_u
  -- Compare `localPoleOrder u (algebraMap L _ a)` with `(WithZero.log (z.valuation E (x.coord i j))).toNat`
  by_cases hx0 : x.coord i j = 0
  · rw [ite_eq_left hx0]
    have ha0 : a = 0 := by
      apply (algebraMap L E).injective
      apply σ.injective
      rw [← hcoord, hx0, map_zero, map_zero]
    have hpa0 : principalToAdelic V x θ (j.cast hdim) (.fin u) = 0 := by
      change algebraMap L (Place.fin u).Completion a = 0
      rw [ha0, map_zero]
    rw [hpa0]
    exact localPoleOrder_of_le_one u (by simp)
  · rw [ite_eq_right hx0]
    have habv_eq : ‖principalToAdelic V x θ (j.cast hdim) (.fin u)‖ = z.abv (x.coord i j) := by
      change ‖algebraMap L (Place.fin u).Completion a‖ = z.abv (x.coord i j)
      rw [Place.norm_algebraMap (.fin u) a]
      change u.abv a = z.abv (x.coord i j)
      rw [← hu_comap, FinPlace.abv_comap, hcoord, FinPlace.abv_smul]
      congr 1
    have hz_step : z.abv (x.coord i j) =
        u.step ^ WithZero.log (z.valuation E (x.coord i j)) := by
      rw [FinPlace.abv_eq_step z hx0, hstep_eq]
    by_cases hgt : 1 < ‖principalToAdelic V x θ (j.cast hdim) (.fin u)‖
    · unfold localPoleOrder
      rw [dite_eq_left hgt]
      let uUnit := Units.mk0 (principalToAdelic V x θ (j.cast hdim) (.fin u))
        (norm_pos_iff.mp (zero_lt_one.trans hgt))
      have hu_step : ‖principalToAdelic V x θ (j.cast hdim) (.fin u)‖ =
          u.step ^ (-u.ord uUnit) := u.norm_eq uUnit
      have hzpow_eq : u.step ^ (-u.ord uUnit) =
          u.step ^ WithZero.log (z.valuation E (x.coord i j)) :=
        hu_step.symm.trans (habv_eq.trans hz_step)
      have hlog_eq : -u.ord uUnit = WithZero.log (z.valuation E (x.coord i j)) :=
        (zpow_right_strictMono₀ u.one_lt_step).injective hzpow_eq
      rw [hlog_eq]
    · have hle : ‖principalToAdelic V x θ (j.cast hdim) (.fin u)‖ ≤ 1 := not_lt.mp hgt
      rw [localPoleOrder_of_le_one u hle]
      have hz_le : u.step ^ WithZero.log (z.valuation E (x.coord i j)) ≤ u.step ^ (0 : ℤ) := by
        rw [zpow_zero, ← hz_step, ← habv_eq]
        exact hle
      have hlog_nonpos : WithZero.log (z.valuation E (x.coord i j)) ≤ 0 :=
        (zpow_right_strictMono₀ u.one_lt_step).le_iff_le.mp hz_le
      exact (Int.toNat_of_nonpos hlog_nonpos).symm

/-- For every `x ∈ G(F)` and `S ≥ vectorBadPlaces F E`, `adelicMIndicator` restricts to the
characteristic function of `IsVectorMPoint V M_mult S x`. -/
theorem adelicMIndicator_principal {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (M_mult : Set (R → ℕ))
    {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S) (x : VectorGroupPoint V) :
    adelicMIndicator V M_mult S (principalToAdelic V x) =
      if IsVectorMPoint V M_mult S x then 1 else 0 := by
  unfold adelicMIndicator IsVectorMPoint
  have heq : (∀ z : FinPlace E, Place.comap (algebraMap F E) (.fin z) ∉ S →
        adelicBoundaryMult V z (principalToAdelic V x) ∈ M_mult) ↔
      (∀ z : FinPlace E, Place.comap (algebraMap F E) (.fin z) ∉ S →
        boundaryMult V z x ∈ M_mult) := by
    refine forall_congr' fun z => imp_congr_right fun hzS => ?_
    have hz_unr : z.relE (algebraMap F E) = 1 := by
      by_contra hne
      apply hzS
      exact hS_bad (Or.inr ⟨z, rfl, hne⟩)
    rw [adelicBoundaryMult_principal_of_unramified V hz_unr x]
  by_cases h : ∀ z : FinPlace E, Place.comap (algebraMap F E) (.fin z) ∉ S →
      boundaryMult V z x ∈ M_mult
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]


/-- For any number-field extension `E / F`, the canonical bad-place set `vectorBadPlaces F E`
(consisting of all archimedean places of `F` and all finite places of `F` ramified in `E / F`)
is finite. -/
theorem finite_vectorBadPlaces (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] :
    (vectorBadPlaces F E).Finite := by
  unfold vectorBadPlaces
  refine Set.Finite.union ?_ ?_
  · refine (Set.finite_range (Place.inf (K := F))).subset fun v hv => ?_
    cases v with
    | inf w => exact ⟨w, rfl⟩
    | fin w => exact False.elim (Place.not_isInf_fin w hv)
  · have hram : {z : FinPlace E | z.relE (algebraMap F E) ≠ 1}.Finite :=
      FinPlace.eventually_relE (algebraMap F E)
    refine (hram.image (fun z : FinPlace E => Place.comap (algebraMap F E) (.fin z))).subset ?_
    rintro v ⟨z, rfl, hz⟩
    exact ⟨z, hz, rfl⟩

/-! ## 2. Self-Dual Product Haar Measure, Covolume-`1` Fundamental Domain, and Northcott Finiteness -/

private def unitGaussianTest (L : Type*) [Field L] [NumberField L] : Thesis.Tests L
  | .inf _ => fun y => (Real.exp (-‖y‖ ^ 2) : ℂ)
  | .fin w => (Place.fin w).basic

private lemma test_unitGaussianTest (L : Type*) [Field L] [NumberField L] :
    Thesis.Test (unitGaussianTest L) where
  each v := by
    cases v with
    | inf w =>
      rcases w.isReal_or_isComplex with hw | hw
      · rw [Place.Infinity.test_iff_real hw]
        refine ⟨TruthMines.Core.NumberTheory.Transcendence.Wave.schwartz ℝ zero_lt_one, ?_⟩
        funext x
        change (Real.exp (-‖x‖ ^ 2) : ℂ) =
          (Real.exp (-1 * ‖Place.Infinity.equivReal hw x‖ ^ 2) : ℂ)
        rw [Place.Infinity.norm_equivReal, neg_one_mul]
      · rw [Place.Infinity.test_iff_complex hw]
        refine ⟨TruthMines.Core.NumberTheory.Transcendence.Wave.schwartz ℂ zero_lt_one, ?_⟩
        funext x
        change (Real.exp (-‖x‖ ^ 2) : ℂ) =
          (Real.exp (-1 * ‖Place.Infinity.equivComplex hw x‖ ^ 2) : ℂ)
        rw [Place.Infinity.norm_equivComplex, neg_one_mul]
    | fin w => exact Place.test_basic w
  basic := Place.eventually_iff_fin.mpr (Eventually.of_forall fun _ => rfl)

private def unitGaussianTestReal (L : Type*) [Field L] [NumberField L]
    (v : Place L) (y : v.Completion) : ℝ :=
  match v with
  | .inf _ => Real.exp (-‖y‖ ^ 2)
  | .fin _ => if ‖y‖ ≤ 1 then 1 else 0

private lemma unitGaussianTest_eq_ofReal (L : Type*) [Field L] [NumberField L]
    (v : Place L) (y : v.Completion) :
    unitGaussianTest L v y = (unitGaussianTestReal L v y : ℂ) := by
  cases v with
  | inf _ => rfl
  | fin w =>
    change (Place.fin w).basic y = _
    by_cases hy : ‖y‖ ≤ 1
    · rw [Place.basic_eq_one y hy, unitGaussianTestReal, ite_eq_left hy, Complex.ofReal_one]
    · simp [Place.basic, unitGaussianTestReal, hy]

private lemma unitGaussianTestReal_nonneg (L : Type*) [Field L] [NumberField L]
    (v : Place L) (y : v.Completion) :
    0 ≤ unitGaussianTestReal L v y := by
  cases v with
  | inf _ => exact (Real.exp_pos _).le
  | fin _ =>
    dsimp only [unitGaussianTestReal]
    split <;> positivity

/-- Every fundamental domain `s` of `Adele.principal L` in `Adele L` with finite Haar measure has
self-dual covolume `(Adele.dx L).real s = 1`. -/
theorem adele_dx_real_fundamentalDomain_eq_one {L : Type*} [Field L] [NumberField L]
    {s : Set (Adele L)} (hs : IsAddFundamentalDomain (Adele.principal L) s (Adele.dx L))
    (hv : Adele.dx L s ≠ ⊤) :
    (Adele.dx L).real s = 1 := by
  let f := unitGaussianTest L
  have hf : Thesis.Test f := test_unitGaussianTest L
  have hhat := Thesis.traceSum_hat hs hv hf
  have hpoiss := Thesis.poisson hf
  rw [← hpoiss] at hhat
  have htr_ne : Thesis.traceSum f ≠ 0 := by
    have htensor_eq : ∀ x : L,
        Thesis.tensor f (algebraMap L (Adele L) x) =
          ((∏ᶠ v : Place L, unitGaussianTestReal L v (algebraMap L (Adele L) x v) : ℝ) : ℂ) := by
      intro x
      unfold Thesis.tensor
      have hfin_c := hf.finite (algebraMap L (Adele L) x)
      have hfin_r : Function.HasFiniteMulSupport
          (fun v : Place L => unitGaussianTestReal L v (algebraMap L (Adele L) x v)) := by
        refine hfin_c.subset fun v hv => ?_
        rw [Function.mem_mulSupport] at hv ⊢
        intro h1
        apply hv
        have heq := unitGaussianTest_eq_ofReal L v (algebraMap L (Adele L) x v)
        change f v (algebraMap L (Adele L) x v) = _ at heq
        rw [h1] at heq
        exact_mod_cast heq.symm
      rw [show (((∏ᶠ v : Place L,
            unitGaussianTestReal L v (algebraMap L (Adele L) x v)) : ℝ) : ℂ) =
          ∏ᶠ v : Place L, (unitGaussianTestReal L v (algebraMap L (Adele L) x v) : ℂ) from
        map_finprod Complex.ofRealHom hfin_r]
      exact finprod_congr fun v => unitGaussianTest_eq_ofReal L v _
    let g : L → ℝ := fun x =>
      ∏ᶠ v : Place L, unitGaussianTestReal L v (algebraMap L (Adele L) x v)
    have hg_nonneg : ∀ x : L, 0 ≤ g x := fun x =>
      finprod_nonneg fun v => unitGaussianTestReal_nonneg L v _
    have hg0 : g 0 = 1 := by
      refine finprod_eq_one_of_forall_eq_one fun v => ?_
      have hz : (algebraMap L (Adele L) 0) v = 0 := by simp
      rw [hz]
      cases v with
      | inf _ => simp [unitGaussianTestReal]
      | fin _ => simp [unitGaussianTestReal]
    have hsum_c : Summable (fun x : L => (g x : ℂ)) := by
      have hs := hf.summable
      have hfun : (fun x : L => Thesis.tensor f (algebraMap L (Adele L) x)) =
          fun x : L => (g x : ℂ) := funext htensor_eq
      rwa [hfun] at hs
    have hsum_r : Summable g := Complex.summable_ofReal.mp hsum_c
    have hge : 1 ≤ ∑' x : L, g x := by
      rw [← hg0]
      exact hsum_r.le_tsum 0 fun x _ => hg_nonneg x
    intro hzero
    have htsum : Thesis.traceSum f = ((∑' x : L, g x : ℝ) : ℂ) := by
      unfold Thesis.traceSum
      simp_rw [htensor_eq]
      exact Complex.ofReal_tsum g |>.symm
    rw [htsum, Complex.ofReal_eq_zero] at hzero
    linarith
  have h1 : ((Adele.dx L).real s : ℂ) = 1 :=
    mul_right_cancel₀ htr_ne (hhat.symm.trans (one_mul _).symm)
  exact_mod_cast h1

/-- Self-dual product additive Haar measure `∏_{θ ∈ R / Γ} (Adele.dx E_θ)^{dim_θ}` on
`AdelicVectorGroup V`. -/
def adelicVectorHaar {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) : Measure (AdelicVectorGroup V) :=
  Measure.pi fun θ : BoundaryRayOrbit V =>
    Measure.pi fun _ : Fin (V.dim θ.out) => Adele.dx (rayOrbitField V θ.out)

instance instBorelSpaceAdelicVectorGroup {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    BorelSpace (AdelicVectorGroup V) :=
  inferInstance

instance instIsAddHaarMeasureAdelicVectorHaar {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    (adelicVectorHaar V).IsAddHaarMeasure := by
  unfold adelicVectorHaar
  have : ∀ θ : BoundaryRayOrbit V,
      (Measure.pi fun _ : Fin (V.dim θ.out) =>
        Adele.dx (rayOrbitField V θ.out)).IsAddHaarMeasure :=
    fun _ => Measure.pi.isAddHaarMeasure _
  exact Measure.pi.isAddHaarMeasure _

/-- Discrete additive subgroup `G(F) ↪ G(𝔸_F)` of principal rational vector-group points. -/
def principalSubgroup {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    AddSubgroup (AdelicVectorGroup V) :=
  (principalToAdelic V).range

instance (priority := 10000) instVAddPrincipalSubgroup {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    VAdd (principalSubgroup V) (AdelicVectorGroup V) :=
  ⟨fun g y => g.1 + y⟩

instance (priority := 10000) instAddActionPrincipalSubgroup {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    AddAction (principalSubgroup V) (AdelicVectorGroup V) where
  toVAdd := instVAddPrincipalSubgroup V
  zero_vadd := zero_add
  add_vadd g₁ g₂ y := add_assoc g₁.1 g₂.1 y

instance instMeasurableConstVAddPrincipalSubgroup {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    MeasurableConstVAdd (principalSubgroup V) (AdelicVectorGroup V) :=
  ⟨fun _g => (continuous_const.add continuous_id).measurable⟩

instance instVAddInvariantMeasurePrincipalSubgroup {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    VAddInvariantMeasure (principalSubgroup V) (AdelicVectorGroup V) (adelicVectorHaar V) :=
  ⟨fun g s _ => measure_preimage_add (adelicVectorHaar V) g.1 s⟩

lemma mem_principalSubgroup_iff {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (y : AdelicVectorGroup V) :
    y ∈ principalSubgroup V ↔
      ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)),
        y θ j ∈ Adele.principal (rayOrbitField V θ.out) := by
  constructor
  · rintro ⟨x, rfl⟩ θ j
    exact ⟨vectorGroupOrbitEquiv V x θ j, rfl⟩
  · intro hy
    choose a ha using hy
    refine ⟨(vectorGroupOrbitEquiv V).symm a, ?_⟩
    ext θ j v
    have heq : vectorGroupOrbitEquiv V ((vectorGroupOrbitEquiv V).symm a) = a :=
      (vectorGroupOrbitEquiv V).apply_symm_apply a
    change algebraMap _ (Adele (rayOrbitField V θ.out))
        (vectorGroupOrbitEquiv V ((vectorGroupOrbitEquiv V).symm a) θ j) v = y θ j v
    rw [heq, ha θ j]

/-- Equivalence between `VectorGroupPoint V` and `principalSubgroup V`. -/
def principalVectorEquiv {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    VectorGroupPoint V ≃ principalSubgroup V :=
  Equiv.ofInjective (principalToAdelic V) (principalToAdelic_injective V)

instance instDiscreteTopologyPrincipalSubgroup {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    DiscreteTopology (principalSubgroup V) := by
  apply discreteTopology_of_isOpen_singleton_zero
  have hopen_θ : ∀ θ : BoundaryRayOrbit V,
      ∃ U : Set (Adele (rayOrbitField V θ.out)),
        IsOpen U ∧ U ∩ (Adele.principal (rayOrbitField V θ.out) : Set _) = {0} := by
    intro θ
    let L := rayOrbitField V θ.out
    have h0_open : IsOpen ({(0 : Adele.principal L)} : Set (Adele.principal L)) :=
      isOpen_discrete _
    rw [isOpen_induced_iff] at h0_open
    obtain ⟨U, hU_open, hU_pre⟩ := h0_open
    refine ⟨U, hU_open, Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hyU, hyP⟩
      have hmem : (⟨y, hyP⟩ : Adele.principal L) ∈ Subtype.val ⁻¹' U := hyU
      rw [hU_pre, mem_singleton_iff] at hmem
      exact congrArg Subtype.val hmem
    · rintro _ rfl
      have h0mem : (0 : Adele.principal L) ∈ ({0} : Set (Adele.principal L)) := rfl
      rw [← hU_pre] at h0mem
      exact ⟨h0mem, (Adele.principal L).zero_mem⟩
  choose U hU_open hU_inter using hopen_θ
  let W : Set (AdelicVectorGroup V) :=
    Set.univ.pi fun θ : BoundaryRayOrbit V =>
      Set.univ.pi fun _ : Fin (V.dim θ.out) => U θ
  have hW_open : IsOpen W :=
    isOpen_set_pi Set.finite_univ fun θ _ =>
      isOpen_set_pi Set.finite_univ fun _ _ => hU_open θ
  rw [isOpen_induced_iff]
  refine ⟨W, hW_open, Subset.antisymm ?_ ?_⟩
  · rintro ⟨y, hy⟩ hyW
    apply Subtype.ext
    ext θ j v
    have hyθj : y θ j ∈ U θ ∩ (Adele.principal (rayOrbitField V θ.out) : Set _) :=
      ⟨hyW θ trivial j trivial, (mem_principalSubgroup_iff V y).mp hy θ j⟩
    rw [hU_inter θ, mem_singleton_iff] at hyθj
    change y θ j v = 0
    rw [hyθj]; rfl
  · rintro _ rfl θ _ j _
    have h0 : (0 : Adele (rayOrbitField V θ.out)) ∈
        U θ ∩ (Adele.principal (rayOrbitField V θ.out) : Set _) := by
      rw [hU_inter θ]; rfl
    exact h0.1

instance instCountablePrincipalSubgroup {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    Countable (principalSubgroup V) :=
  countable_of_Lindelof_of_discrete

instance instCompactSpaceAdelicVectorQuotient {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    CompactSpace (AdelicVectorGroup V ⧸ principalSubgroup V) := by
  choose S hS_comp hS_rep using fun θ : BoundaryRayOrbit V =>
    Adele.compact_reps (rayOrbitField V θ.out)
  let K_box : Set (AdelicVectorGroup V) :=
    Set.univ.pi fun θ : BoundaryRayOrbit V =>
      Set.univ.pi fun _ : Fin (V.dim θ.out) => S θ
  have hK_comp : IsCompact K_box :=
    isCompact_univ_pi fun θ => isCompact_univ_pi fun _ => hS_comp θ
  let q := QuotientAddGroup.mk' (principalSubgroup V)
  have hsurj : q '' K_box = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨y⟩
    choose a ha using fun (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)) => hS_rep θ (y θ j)
    let x : VectorGroupPoint V := (vectorGroupOrbitEquiv V).symm a
    have hx_mem : y - principalToAdelic V x ∈ K_box := by
      intro θ _ j _
      have heq : vectorGroupOrbitEquiv V x = a := (vectorGroupOrbitEquiv V).apply_symm_apply a
      change y θ j - algebraMap _ _ (vectorGroupOrbitEquiv V x θ j) ∈ S θ
      rw [heq]
      exact ha θ j
    have hqx : q (principalToAdelic V x) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
    refine ⟨y - principalToAdelic V x, hx_mem, ?_⟩
    rw [map_sub, hqx, sub_zero]
    rfl
  exact ⟨hsurj ▸ hK_comp.image QuotientAddGroup.continuous_mk⟩

/-- Existence of a measurable fundamental domain `s_V` for `principalSubgroup V` in
`AdelicVectorGroup V` with finite measure and exact self-dual covolume
`(adelicVectorHaar V).real s_V = 1`. -/
theorem exists_adelicVector_fundamentalDomain {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    ∃ s : Set (AdelicVectorGroup V),
      MeasurableSet s ∧
      IsAddFundamentalDomain (principalSubgroup V) s (adelicVectorHaar V) ∧
      adelicVectorHaar V s ≠ ⊤ ∧
      (adelicVectorHaar V).real s = 1 := by
  have hex_L : ∀ θ : BoundaryRayOrbit V,
      ∃ s_θ : Set (Adele (rayOrbitField V θ.out)),
        MeasurableSet s_θ ∧
        (∀ z : Adele (rayOrbitField V θ.out),
          ∃! g : Adele.principal (rayOrbitField V θ.out), g +ᵥ z ∈ s_θ) ∧
        Adele.dx (rayOrbitField V θ.out) s_θ ≠ ⊤ ∧
        (Adele.dx (rayOrbitField V θ.out)).real s_θ = 1 := by
    intro θ
    let L := rayOrbitField V θ.out
    obtain ⟨S, hc, hS⟩ := Adele.compact_reps L
    obtain ⟨s_θ, hs_sub, hm, hu⟩ := Thesis.tile_add (Adele.principal L) S hc.measurableSet fun z => by
      obtain ⟨a, ha⟩ := hS z
      refine ⟨-(Adele.principalEquiv L a), ?_⟩
      change -(algebraMap L (Adele L) a) + z ∈ S
      rwa [add_comm, ← sub_eq_add_neg]
    have hfd : IsAddFundamentalDomain (Adele.principal L) s_θ (Adele.dx L) :=
      .mk' hm.nullMeasurableSet hu
    have hne_top : Adele.dx L s_θ ≠ ⊤ :=
      ((measure_mono hs_sub).trans_lt hc.measure_lt_top).ne
    exact ⟨s_θ, hm, hu, hne_top, adele_dx_real_fundamentalDomain_eq_one hfd hne_top⟩
  choose s_θ hm_θ hu_θ htop_θ hvol_θ using hex_L
  let s : Set (AdelicVectorGroup V) :=
    Set.univ.pi fun θ : BoundaryRayOrbit V =>
      Set.univ.pi fun _ : Fin (V.dim θ.out) => s_θ θ
  have hms : MeasurableSet s :=
    MeasurableSet.univ_pi fun θ => MeasurableSet.univ_pi fun _ => hm_θ θ
  have hus : ∀ y : AdelicVectorGroup V, ∃! g : principalSubgroup V, g +ᵥ y ∈ s := by
    intro y
    choose g_θ hg_mem hg_uniq using fun (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)) =>
      hu_θ θ (y θ j)
    let g_val : AdelicVectorGroup V := fun θ j => (g_θ θ j).1
    have hg_sub : g_val ∈ principalSubgroup V :=
      (mem_principalSubgroup_iff V g_val).mpr fun θ j => (g_θ θ j).2
    refine ⟨⟨g_val, hg_sub⟩, fun θ _ j _ => hg_mem θ j, ?_⟩
    rintro ⟨g', hg'⟩ hmem'
    apply Subtype.ext
    ext θ j v
    have h1 := hg_uniq θ j ⟨g' θ j, (mem_principalSubgroup_iff V g').mp hg' θ j⟩
      (hmem' θ trivial j trivial)
    exact congrArg (fun z : Adele.principal (rayOrbitField V θ.out) => z.1 v) h1
  have hmeas_eq : adelicVectorHaar V s =
      ∏ θ : BoundaryRayOrbit V, ∏ _ : Fin (V.dim θ.out),
        Adele.dx (rayOrbitField V θ.out) (s_θ θ) := by
    unfold adelicVectorHaar s
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun θ _ => ?_
    rw [Measure.pi_pi]
  have hne_top : adelicVectorHaar V s ≠ ⊤ := by
    rw [hmeas_eq]
    exact ENNReal.prod_ne_top fun θ _ => ENNReal.prod_ne_top fun _ _ => htop_θ θ
  have hreal_one : (adelicVectorHaar V).real s = 1 := by
    rw [measureReal_def, hmeas_eq, ENNReal.toReal_prod]
    refine Finset.prod_eq_one fun θ _ => ?_
    rw [ENNReal.toReal_prod]
    refine Finset.prod_eq_one fun _ _ => ?_
    exact hvol_θ θ
  exact ⟨s, hms, .mk' hms.nullMeasurableSet hus, hne_top, hreal_one⟩

/-! ### Northcott Finiteness for `vectorAdelicHeight` -/

/-- **Northcott Finiteness (`finite_vectorAdelicHeight_le`)**:
For any polarization `lam : R → ℝ` with `∀ i : R, 0 < lam i` and any bound `B : ℝ`, the set of
rational vector-group points `{x : VectorGroupPoint V | vectorAdelicHeight V lam x ≤ B}` is
finite. -/
theorem finite_vectorAdelicHeight_le {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_pos : ∀ i : R, 0 < lam i) (B : ℝ) :
    {x : VectorGroupPoint V | vectorAdelicHeight V lam x ≤ B}.Finite := by
  by_cases hB : B < 1
  · convert Set.finite_empty
    ext x
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_le]
    have hnonneg : 0 ≤ (1 / (Module.finrank F E : ℝ)) *
        ∑ᶠ w : Place E, ∑ i : R, lam i * factorLocalLogHeight x i w := by
      refine mul_nonneg (by positivity) ?_
      have hfin : Function.HasFiniteSupport
          (fun w : Place E => ∑ i : R, lam i * factorLocalLogHeight x i w) := by
        refine (Set.Finite.biUnion (Set.finite_univ (α := R))
          (fun i _ => hasFiniteSupport_factorLocalLogHeight x i)).subset fun w hw => ?_
        rw [Function.mem_support] at hw
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
        exact Set.mem_iUnion₂.mpr ⟨i, trivial, right_ne_zero_of_mul hi⟩
      rw [finsum_eq_sum _ hfin]
      refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (hlam_pos i).le ?_
      cases w with
      | inf z =>
        rw [factorLocalLogHeight_inf]
        have hsq_nn : 0 ≤ ∑ j : Fin (V.dim i), (z.val (x.coord i j)) ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg (z.val (x.coord i j))
        exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
      | fin z =>
        rw [factorLocalLogHeight_fin]
        refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
        rw [Finset.le_fold_max]
        exact Or.inl le_rfl
    unfold vectorAdelicHeight
    exact lt_of_lt_of_le hB (Real.one_le_exp hnonneg)
  · have hB1 : 1 ≤ B := not_lt.mp hB
    have hB_pos : 0 < B := zero_lt_one.trans_le hB1
    -- Bound `Height.logHeight₁ (x.coord i j)` in terms of `Real.log B`
    let h_bound : R → ℝ := fun i =>
      (2 * (Module.finrank F E : ℝ) * Real.log B) / lam i
    have hcoord_le : ∀ (x : VectorGroupPoint V),
        vectorAdelicHeight V lam x ≤ B →
        ∀ (i : R) (j : Fin (V.dim i)), Height.logHeight₁ (x.coord i j) ≤ h_bound i := by
      intro x hx i j
      let tup : Option Unit → E := fun o => o.elim 1 (fun _ => x.coord i j)
      have htup_fin : (Set.range tup).Finite := Set.toFinite _
      have hlog1 : Height.logHeight₁ (x.coord i j) =
          ∑ᶠ w : Place E, (w.deg : ℝ) * Real.log (w.abvMax tup) := by
        rw [Height.logHeight₁_eq_logHeight]
        let e : Option Unit ≃ Fin 2 :=
          ⟨fun o => o.elim 1 (fun _ => 0), ![some (), none],
            by rintro (_ | _) <;> rfl, by intro k; fin_cases k <;> rfl⟩
        have heq_tup : (![x.coord i j, 1] : Fin 2 → E) ∘ e = tup := by
          funext o; rcases o with (_ | _) <;> rfl
        rw [← Height.logHeight_comp_equiv e, heq_tup, Place.logHeight_eq_finsum htup_fin]
      have hloc_le : ∀ w : Place E,
          (w.deg : ℝ) * Real.log (w.abvMax tup) ≤ 2 * factorLocalLogHeight x i w := by
        intro w
        have habv_max : w.abvMax tup = max 1 (w.abv (x.coord i j)) := by
          apply le_antisymm
          · refine w.abvMax_le (by positivity) fun o => ?_
            rcases o with (_ | _)
            · simp [tup]
            · exact le_max_right _ _
          · refine max_le ?_ ?_
            · simpa [tup] using w.le_abvMax htup_fin none
            · simpa [tup] using w.le_abvMax htup_fin (some ())
        rw [habv_max]
        cases w with
        | inf z =>
          rw [factorLocalLogHeight_inf]
          have hdeg_inf : ((Place.inf z).deg : ℝ) = (z.mult : ℝ) := rfl
          rw [hdeg_inf]
          have hmax_sq : (max 1 ((Place.inf z).abv (x.coord i j))) ^ 2 ≤
              1 + ∑ j' : Fin (V.dim i), (z.val (x.coord i j')) ^ 2 := by
            have habv_z : (Place.inf z).abv (x.coord i j) = z.val (x.coord i j) := rfl
            rw [habv_z]
            rcases max_choice 1 (z.val (x.coord i j)) with h1 | hz
            · rw [h1, one_pow]
              have hsq_nn : 0 ≤ ∑ j' : Fin (V.dim i), (z.val (x.coord i j')) ^ 2 :=
                Finset.sum_nonneg fun j' _ => sq_nonneg (z.val (x.coord i j'))
              linarith
            · rw [hz]
              have hle_sum : (z.val (x.coord i j)) ^ 2 ≤
                  ∑ j' : Fin (V.dim i), (z.val (x.coord i j')) ^ 2 :=
                Finset.single_le_sum (fun j' _ => sq_nonneg (z.val (x.coord i j')))
                  (Finset.mem_univ j)
              linarith
          have hmax_pos : 0 < max 1 ((Place.inf z).abv (x.coord i j)) :=
            lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hlog_sq := Real.log_le_log (pow_pos hmax_pos 2) hmax_sq
          rw [Real.log_pow, Nat.cast_ofNat] at hlog_sq
          have hm_nonneg : (0 : ℝ) ≤ (z.mult : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hlog_sq hm_nonneg
          have hlog_nn : 0 ≤ (z.mult : ℝ) * Real.log (max 1 ((Place.inf z).abv (x.coord i j))) :=
            mul_nonneg hm_nonneg (Real.log_nonneg (le_max_left _ _))
          linarith
        | fin z =>
          rw [factorLocalLogHeight_fin]
          have hdeg_fin : ((Place.fin z).deg : ℝ) = (z.deg : ℝ) := rfl
          rw [hdeg_fin]
          have hmax_fold : max 1 ((Place.fin z).abv (x.coord i j)) ≤
              Finset.univ.fold max (1 : ℝ) (fun j' : Fin (V.dim i) => z.abv (x.coord i j')) := by
            refine max_le ?_ ?_
            · rw [Finset.le_fold_max]; exact Or.inl le_rfl
            · rw [Finset.le_fold_max]; exact Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩
          have hlog_le : Real.log (max 1 ((Place.fin z).abv (x.coord i j))) ≤
              Real.log (Finset.univ.fold max (1 : ℝ)
                (fun j' : Fin (V.dim i) => z.abv (x.coord i j'))) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_fold
          have hlog_nonneg : 0 ≤ Real.log (Finset.univ.fold max (1 : ℝ)
              (fun j' : Fin (V.dim i) => z.abv (x.coord i j'))) :=
            Real.log_nonneg (by rw [Finset.le_fold_max]; exact Or.inl le_rfl)
          have hd_nonneg : (0 : ℝ) ≤ (z.deg : ℝ) := Nat.cast_nonneg _
          nlinarith
      -- Sum `hloc_le` over all places `w : Place E`
      have hfin_rhs := hasFiniteSupport_factorLocalLogHeight x i
      let S_all : Finset (Place E) :=
        univ.biUnion fun i' : R => (hasFiniteSupport_factorLocalLogHeight x i').toFinset
      have hsub_lhs : Function.support
          (fun w : Place E => (w.deg : ℝ) * Real.log (w.abvMax tup)) ⊆ ↑S_all := by
        intro w hw
        rw [Function.mem_support] at hw
        have hpos_lhs : 0 < (w.deg : ℝ) * Real.log (w.abvMax tup) := by
          have hnn : 0 ≤ (w.deg : ℝ) * Real.log (w.abvMax tup) := by
            refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
            simpa [tup] using w.le_abvMax htup_fin none
          exact lt_of_le_of_ne hnn (Ne.symm hw)
        have hpos_rhs : factorLocalLogHeight x i w ≠ 0 := by
          linarith [hloc_le w]
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ i, hfin_rhs.mem_toFinset.mpr hpos_rhs⟩
      have hlhs_sum : Height.logHeight₁ (x.coord i j) ≤
          2 * ∑ w ∈ S_all, factorLocalLogHeight x i w := by
        rw [hlog1, finsum_eq_sum_of_support_subset _ hsub_lhs, Finset.mul_sum]
        exact Finset.sum_le_sum fun w _ => hloc_le w
      have hfac_nonneg : ∀ (i' : R) (w : Place E), 0 ≤ factorLocalLogHeight x i' w := by
        intro i' w
        cases w with
        | inf z =>
          rw [factorLocalLogHeight_inf]
          have hsq_nn : 0 ≤ ∑ j' : Fin (V.dim i'), (z.val (x.coord i' j')) ^ 2 :=
            Finset.sum_nonneg fun j' _ => sq_nonneg (z.val (x.coord i' j'))
          exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
        | fin z =>
          rw [factorLocalLogHeight_fin]
          exact mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by rw [Finset.le_fold_max]; exact Or.inl le_rfl))
      have hlam_sum_le :
          lam i * (∑ w ∈ S_all, factorLocalLogHeight x i w) ≤
            (Module.finrank F E : ℝ) * Real.log B := by
        have hexp_le : vectorAdelicHeight V lam x ≤ B := hx
        unfold vectorAdelicHeight at hexp_le
        have hlog_le := (Real.le_log_iff_exp_le hB_pos).mpr hexp_le
        have hFE_pos : (0 : ℝ) < (Module.finrank F E : ℝ) := by
          exact_mod_cast (Module.finrank_pos (R := F) (M := E))
        have htot_eq :
            (∑ᶠ w : Place E, ∑ i' : R, lam i' * factorLocalLogHeight x i' w) =
              ∑ w ∈ S_all, ∑ i' : R, lam i' * factorLocalLogHeight x i' w := by
          refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
          rw [Function.mem_support] at hw
          obtain ⟨i', _, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨i', Finset.mem_univ i', (hasFiniteSupport_factorLocalLogHeight x i').mem_toFinset.mpr
            (right_ne_zero_of_mul hi')⟩
        rw [htot_eq, one_div, inv_mul_le_iff₀ hFE_pos] at hlog_le
        refine le_trans ?_ hlog_le
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        exact Finset.single_le_sum (fun i' _ => mul_nonneg (hlam_pos i').le (hfac_nonneg i' w))
          (Finset.mem_univ i)
      rw [le_div_iff₀ (hlam_pos i)]
      nlinarith [hlam_pos i]
    -- Conclude finiteness from `NumberField.finite_setOfPred_logHeight₁_le` across all `(i, j)`
    have hfin_box :
        {f : ∀ i : R, Fin (V.dim i) → E |
          ∀ (i : R) (j : Fin (V.dim i)), Height.logHeight₁ (f i j) ≤ h_bound i}.Finite := by
      have h_each : ∀ i : R,
          {g : Fin (V.dim i) → E | ∀ j, Height.logHeight₁ (g j) ≤ h_bound i}.Finite := fun i =>
        (Set.Finite.pi fun _ : Fin (V.dim i) =>
          NumberField.finite_setOfPred_logHeight₁_le (K := E) (h_bound i)).subset
          fun g hg j _ => hg j
      exact (Set.Finite.pi h_each).subset fun f hf i _ j => hf i j
    have hinj : Function.Injective (fun x : VectorGroupPoint V => x.coord) := by
      intro x₁ x₂ h
      cases x₁; cases x₂
      congr
    exact (hfin_box.preimage hinj.injOn).subset fun x hx i j => hcoord_le x hx i j

/-! ### Finite-Subring Height Stability and Uniform Periodized Zeta Continuity -/

private lemma fold_max_one_eq_fold_max_one_max {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    s.fold max (1 : ℝ) f = s.fold max (1 : ℝ) (fun j => max 1 (f j)) := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨by rw [Finset.le_fold_max]; exact Or.inl le_rfl, fun j hj => ?_⟩
    rw [Finset.le_fold_max]
    exact Or.inr ⟨j, hj, le_max_right 1 (f j)⟩
  · rw [Finset.fold_max_le]
    refine ⟨by rw [Finset.le_fold_max]; exact Or.inl le_rfl, fun j hj => ?_⟩
    refine max_le ?_ ?_
    · rw [Finset.le_fold_max]; exact Or.inl le_rfl
    · rw [Finset.le_fold_max]; exact Or.inr ⟨j, hj, le_rfl⟩

/-- At every finite place `u : FinPlace L`, `localProjLogHeight (.fin u)` is identically invariant
under coordinatewise translation by `(Place.fin u).subring`. -/
lemma localProjLogHeight_fin_add_of_mem_subring {L : Type*} [Field L] [NumberField L]
    {n : ℕ} (u : FinPlace L) (y δ : Fin n → (Place.fin u).Completion)
    (hδ : ∀ j : Fin n, δ j ∈ (Place.fin u).subring) :
    localProjLogHeight (.fin u) (y + δ) = localProjLogHeight (.fin u) y := by
  rw [localProjLogHeight_fin, localProjLogHeight_fin]
  congr 2
  rw [fold_max_one_eq_fold_max_one_max Finset.univ (fun j => ‖(y + δ) j‖),
    fold_max_one_eq_fold_max_one_max Finset.univ (fun j => ‖y j‖)]
  congr 1
  funext j
  have hδj : ‖δ j‖ ≤ 1 := (Place.mem_subring_fin u (δ j)).mp (hδ j)
  change max 1 ‖y j + δ j‖ = max 1 ‖y j‖
  by_cases hy : 1 < ‖y j‖
  · have hlt : ‖δ j‖ < ‖y j‖ := lt_of_le_of_lt hδj hy
    have hnorm_eq : ‖y j + δ j‖ = ‖y j‖ := by
      apply le_antisymm
      · exact (IsUltrametricDist.norm_add_le_max (y j) (δ j)).trans (max_eq_left hlt.le).le
      · have hrev : ‖y j‖ ≤ max ‖y j + δ j‖ ‖δ j‖ := by
          have := IsUltrametricDist.norm_add_le_max (y j + δ j) (-δ j)
          rwa [add_neg_cancel_right, norm_neg] at this
        rcases le_total ‖y j + δ j‖ ‖δ j‖ with hle | hge
        · rw [max_eq_right hle] at hrev
          exact absurd (lt_of_le_of_lt hrev hlt) (lt_irrefl _)
        · rwa [max_eq_left hge] at hrev
    rw [hnorm_eq]
  · have hy_le : ‖y j‖ ≤ 1 := not_lt.mp hy
    have hyd_le : ‖y j + δ j‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max (y j) (δ j)).trans (max_le hy_le hδj)
    rw [max_eq_left hyd_le, max_eq_left hy_le]

/-- At every infinite place `w : InfinitePlace L`, translating by `δ` with `∀ j, ‖δ j‖ ≤ R`
perturbs `localProjLogHeight (.inf w)` by at most `((w.mult : ℝ) / 2) * Real.log (2 + 2 * n * R ^ 2)`. -/
lemma localProjLogHeight_inf_add_le {L : Type*} [Field L] [NumberField L]
    {n : ℕ} (w : NumberField.InfinitePlace L) (y δ : Fin n → (Place.inf w).Completion)
    {R : ℝ} (_hR : 0 ≤ R) (hδ : ∀ j : Fin n, ‖δ j‖ ≤ R) :
    localProjLogHeight (.inf w) (y + δ) ≤
      localProjLogHeight (.inf w) y +
        ((w.mult : ℝ) / 2) * Real.log (2 + 2 * (n : ℝ) * R ^ 2) := by
  rw [localProjLogHeight_inf, localProjLogHeight_inf]
  have h1_pos : 0 < 1 + ∑ j : Fin n, ‖y j‖ ^ 2 := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖y j‖]
  have h2_pos : 0 < 2 + 2 * (n : ℝ) * R ^ 2 := by positivity
  have hsum_le :
      1 + ∑ j : Fin n, ‖(y + δ) j‖ ^ 2 ≤
        (2 + 2 * (n : ℝ) * R ^ 2) * (1 + ∑ j : Fin n, ‖y j‖ ^ 2) := by
    have hterm : ∀ j : Fin n, ‖(y + δ) j‖ ^ 2 ≤ 2 * ‖y j‖ ^ 2 + 2 * R ^ 2 := fun j => by
      have htri : ‖(y + δ) j‖ ≤ ‖y j‖ + R :=
        (norm_add_le (y j) (δ j)).trans (add_le_add_right (hδ j) ‖y j‖)
      have hsq : ‖(y + δ) j‖ ^ 2 ≤ (‖y j‖ + R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖y j‖ - R)]
    have hsum1 : (∑ j : Fin n, ‖(y + δ) j‖ ^ 2) ≤
        2 * (∑ j : Fin n, ‖y j‖ ^ 2) + 2 * (n : ℝ) * R ^ 2 := by
      calc
        (∑ j : Fin n, ‖(y + δ) j‖ ^ 2) ≤ ∑ j : Fin n, (2 * ‖y j‖ ^ 2 + 2 * R ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm j
        _ = 2 * (∑ j : Fin n, ‖y j‖ ^ 2) + 2 * (n : ℝ) * R ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin]
          ring
    have hnn_sum : 0 ≤ ∑ j : Fin n, ‖y j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg ‖y j‖
    have hnn_nR : 0 ≤ (n : ℝ) * R ^ 2 := by positivity
    nlinarith [mul_nonneg hnn_nR hnn_sum]
  have hyd_pos : 0 < 1 + ∑ j : Fin n, ‖(y + δ) j‖ ^ 2 := by
    have hsq_nn : 0 ≤ ∑ j : Fin n, ‖(y + δ) j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg ‖(y + δ) j‖
    linarith
  have hlog := Real.log_le_log hyd_pos hsum_le
  rw [Real.log_mul h2_pos.ne' h1_pos.ne'] at hlog
  have hmult_nn : (0 : ℝ) ≤ (w.mult : ℝ) / 2 := by positivity
  nlinarith

/-- Global two-sided ratio bound on `adelicVectorHeight V lam (y + δ)` whenever `δ` is integral at
all finite places and bounded by `R ≥ 0` at all infinite places. -/
lemma adelicVectorHeight_add_le_of_finSubring {F E R_idx : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R_idx] [DecidableEq R_idx]
    (V : EquivariantVectorCompactification F E R_idx) {lam : R_idx → ℝ}
    (hlam_nn : ∀ i : R_idx, 0 ≤ lam i) {R_arch : ℝ} (hR : 0 ≤ R_arch) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (y δ : AdelicVectorGroup V),
      (∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
        (u : FinPlace (rayOrbitField V θ.out)), δ θ j (.fin u) ∈ (Place.fin u).subring) →
      (∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
        (w : NumberField.InfinitePlace (rayOrbitField V θ.out)),
        ‖δ θ j (.inf w)‖ ≤ R_arch) →
      adelicVectorHeight V lam (y + δ) ≤ C * adelicVectorHeight V lam y ∧
      adelicVectorHeight V lam y ≤ C * adelicVectorHeight V lam (y + δ) := by
  let C_log : ℝ :=
    ∑ θ : BoundaryRayOrbit V,
      lam θ.out * ∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out),
        ((w.mult : ℝ) / 2) * Real.log (2 + 2 * (V.dim θ.out : ℝ) * R_arch ^ 2)
  have hC_log_nn : 0 ≤ C_log := by
    refine Finset.sum_nonneg fun θ _ => mul_nonneg (hlam_nn θ.out) ?_
    refine Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) ?_
    have h2_nn : (0 : ℝ) ≤ 2 * (V.dim θ.out : ℝ) * R_arch ^ 2 := by positivity
    exact Real.log_nonneg (by linarith)
  have h_one_side : ∀ (y δ : AdelicVectorGroup V),
      (∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
        (u : FinPlace (rayOrbitField V θ.out)), δ θ j (.fin u) ∈ (Place.fin u).subring) →
      (∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
        (w : NumberField.InfinitePlace (rayOrbitField V θ.out)),
        ‖δ θ j (.inf w)‖ ≤ R_arch) →
      adelicVectorHeight V lam (y + δ) ≤ Real.exp C_log * adelicVectorHeight V lam y := by
    intro y δ hδ_fin hδ_inf
    unfold adelicVectorHeight
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hθ_le : ∀ θ : BoundaryRayOrbit V,
        (∑ᶠ u : Place (rayOrbitField V θ.out),
          localProjLogHeight u (fun j => (y + δ) θ j u)) ≤
        (∑ᶠ u : Place (rayOrbitField V θ.out),
          localProjLogHeight u (fun j => y θ j u)) +
          ∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out),
            ((w.mult : ℝ) / 2) * Real.log (2 + 2 * (V.dim θ.out : ℝ) * R_arch ^ 2) := by
      intro θ
      let L := rayOrbitField V θ.out
      rw [Place.finsum_split (hasFiniteSupport_localProjLogHeight ((y + δ) θ)),
        Place.finsum_split (hasFiniteSupport_localProjLogHeight (y θ))]
      have hfin_eq :
          (∑ᶠ u : FinPlace L, localProjLogHeight (.fin u) (fun j => (y + δ) θ j (.fin u))) =
            ∑ᶠ u : FinPlace L, localProjLogHeight (.fin u) (fun j => y θ j (.fin u)) := by
        refine finsum_congr fun u => ?_
        exact localProjLogHeight_fin_add_of_mem_subring u
          (fun j => y θ j (.fin u)) (fun j => δ θ j (.fin u)) (fun j => hδ_fin θ j u)
      rw [hfin_eq]
      have hinf_le :
          (∑ w : NumberField.InfinitePlace L,
            localProjLogHeight (.inf w) (fun j => (y + δ) θ j (.inf w))) ≤
          (∑ w : NumberField.InfinitePlace L,
            localProjLogHeight (.inf w) (fun j => y θ j (.inf w))) +
            ∑ w : NumberField.InfinitePlace L,
              ((w.mult : ℝ) / 2) * Real.log (2 + 2 * (V.dim θ.out : ℝ) * R_arch ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        exact localProjLogHeight_inf_add_le w (fun j => y θ j (.inf w))
          (fun j => δ θ j (.inf w)) hR (fun j => hδ_inf θ j w)
      linarith
    calc
      ∑ θ : BoundaryRayOrbit V,
          lam θ.out * ∑ᶠ u : Place (rayOrbitField V θ.out),
            localProjLogHeight u (fun j => (y + δ) θ j u)
        ≤ ∑ θ : BoundaryRayOrbit V,
            lam θ.out * ((∑ᶠ u : Place (rayOrbitField V θ.out),
              localProjLogHeight u (fun j => y θ j u)) +
              ∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out),
                ((w.mult : ℝ) / 2) * Real.log (2 + 2 * (V.dim θ.out : ℝ) * R_arch ^ 2)) :=
          Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hθ_le θ) (hlam_nn θ.out)
      _ = C_log + ∑ θ : BoundaryRayOrbit V,
            lam θ.out * ∑ᶠ u : Place (rayOrbitField V θ.out),
              localProjLogHeight u (fun j => y θ j u) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, add_comm]
  refine ⟨Real.exp C_log, Real.one_le_exp hC_log_nn, fun y δ hδ_fin hδ_inf => ?_⟩
  refine ⟨h_one_side y δ hδ_fin hδ_inf, ?_⟩
  have hrev := h_one_side (y + δ) (-δ)
    (fun θ j u => by
      change -(δ θ j (.fin u)) ∈ (Place.fin u).subring
      exact (Place.fin u).subring.neg_mem (hδ_fin θ j u))
    (fun θ j w => by
      change ‖-(δ θ j (.inf w))‖ ≤ R_arch
      rw [norm_neg]; exact hδ_inf θ j w)
  rwa [add_neg_cancel_right] at hrev

/-- Exact invariance of `adelicVectorHeight V lam` under translations `δ ∈ AdelicVectorGroup V`
that vanish at all infinite places and lie in `(Place.fin u).subring` at all finite places. -/
lemma adelicVectorHeight_add_of_finSubring_archZero {F E R_idx : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R_idx] [DecidableEq R_idx]
    (V : EquivariantVectorCompactification F E R_idx) (lam : R_idx → ℝ)
    (y δ : AdelicVectorGroup V)
    (hδ_fin : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (u : FinPlace (rayOrbitField V θ.out)), δ θ j (.fin u) ∈ (Place.fin u).subring)
    (hδ_inf : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (w : NumberField.InfinitePlace (rayOrbitField V θ.out)), δ θ j (.inf w) = 0) :
    adelicVectorHeight V lam (y + δ) = adelicVectorHeight V lam y := by
  unfold adelicVectorHeight
  congr 1
  refine Finset.sum_congr rfl fun θ _ => ?_
  congr 1
  refine finsum_congr fun u => ?_
  cases u with
  | inf w =>
    congr 1
    funext j
    change y θ j (.inf w) + δ θ j (.inf w) = y θ j (.inf w)
    rw [hδ_inf θ j w, add_zero]
  | fin u =>
    exact localProjLogHeight_fin_add_of_mem_subring u
      (fun j => y θ j (.fin u)) (fun j => δ θ j (.fin u)) (fun j => hδ_fin θ j u)

/-- Complex-valued adelic `𝓜`-point height kernel
`f_s(y) = adelicMIndicator(y) · H_λ(y)^{-s}` on `AdelicVectorGroup V`. -/
def adelicMHeightKernel {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (s : ℂ) (y : AdelicVectorGroup V) : ℂ :=
  (adelicMIndicator V M_mult S y : ℂ) * (adelicVectorHeight V lam y : ℂ) ^ (-s)

lemma continuous_adelicMHeightKernel {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_nn : ∀ i : R, 0 ≤ lam i) (M_mult : Set (R → ℕ)) (S : Set (Place F)) (s : ℂ) :
    Continuous (adelicMHeightKernel V lam M_mult S s) := by
  refine (Complex.continuous_ofReal.comp (continuous_adelicMIndicator V M_mult S)).mul ?_
  have hpos : ∀ y : AdelicVectorGroup V,
      (adelicVectorHeight V lam y : ℂ) ∈ Complex.slitPlane := fun y =>
    Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le zero_lt_one (one_le_adelicVectorHeight V hlam_nn y))
  exact Continuous.cpow
    (Complex.continuous_ofReal.comp (continuous_adelicVectorHeight V lam))
    continuous_const hpos

lemma norm_adelicMHeightKernel {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_nn : ∀ i : R, 0 ≤ lam i) (M_mult : Set (R → ℕ)) (S : Set (Place F))
    (s : ℂ) (y : AdelicVectorGroup V) :
    ‖adelicMHeightKernel V lam M_mult S s y‖ =
      adelicMIndicator V M_mult S y * (adelicVectorHeight V lam y) ^ (-s.re) := by
  unfold adelicMHeightKernel
  rw [norm_mul]
  have hind_nn : 0 ≤ adelicMIndicator V M_mult S y := by
    unfold adelicMIndicator; split <;> positivity
  have hht_pos : 0 < adelicVectorHeight V lam y :=
    lt_of_lt_of_le zero_lt_one (one_le_adelicVectorHeight V hlam_nn y)
  rw [Complex.norm_of_nonneg hind_nn, Complex.norm_cpow_eq_rpow_re_of_pos hht_pos, Complex.neg_re]

lemma adelicMHeightKernel_principal {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_gal : ∀ (σ : Gal(E/F)) (i : R), lam (V.rayAct σ i) = lam i)
    (M_mult : Set (R → ℕ)) {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S)
    (s : ℂ) (x : VectorGroupPoint V) :
    adelicMHeightKernel V lam M_mult S s (principalToAdelic V x) =
      if IsVectorMPoint V M_mult S x then (vectorAdelicHeight V lam x : ℂ) ^ (-s) else 0 := by
  unfold adelicMHeightKernel
  rw [adelicMIndicator_principal V M_mult hS_bad x,
    adelicVectorHeight_principal V hlam_gal x]
  by_cases hx : IsVectorMPoint V M_mult S x
  · rw [ite_eq_left hx, ite_eq_left hx, Complex.ofReal_one, one_mul]
  · rw [ite_eq_right hx, ite_eq_right hx, Complex.ofReal_zero, zero_mul]

/-- Open compact-integral neighborhood `K₁` of `0 ∈ AdelicVectorGroup V` consisting of adeles in
`(Place.fin u).subring` at all finite places and with `‖·‖ < 1` at all infinite places. -/
private def openIntegralUnitBox {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) : Set (AdelicVectorGroup V) :=
  Set.univ.pi fun θ : BoundaryRayOrbit V =>
    Set.univ.pi fun _ : Fin (V.dim θ.out) =>
      Adele.pi fun v : Place (rayOrbitField V θ.out) =>
        match v with
        | .inf _ => Metric.ball 0 1
        | .fin u => (Place.fin u).subring

private lemma isOpen_openIntegralUnitBox {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    IsOpen (openIntegralUnitBox V) := by
  refine isOpen_set_pi Set.finite_univ fun θ _ =>
    isOpen_set_pi Set.finite_univ fun _ _ => ?_
  refine Adele.isOpen_pi (fun v => ?_) ?_
  · cases v with
    | inf _ => exact Metric.isOpen_ball
    | fin u => exact (Place.fin u).isOpen_subring
  · exact Place.eventually_not_isInf.mono fun v hv => by
      cases v with
      | inf z => exact False.elim (hv (Place.isInf_inf z))
      | fin _ => exact Subset.rfl

private lemma zero_mem_openIntegralUnitBox {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    (0 : AdelicVectorGroup V) ∈ openIntegralUnitBox V := by
  intro θ _ j _ v
  cases v with
  | inf _ => exact Metric.mem_ball_self zero_lt_one
  | fin u => exact (Place.fin u).subring.zero_mem

/-- Whenever `adelicMHeightKernel V lam M_mult S s` is `adelicVectorHaar`-integrable (with
`0 ≤ s.re` and `∀ i, 0 ≤ lam i`), every `y₀ ∈ AdelicVectorGroup V` admits an open neighborhood `U`
and a summable dominating function `B_dom : VectorGroupPoint V → ℝ` such that
`‖adelicMHeightKernel V lam M_mult S s (principalToAdelic V x + y)‖ ≤ B_dom x` for all `y ∈ U`
and `x ∈ VectorGroupPoint V`. -/
lemma exists_local_summable_bound_of_integrable {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_nn : ∀ i : R, 0 ≤ lam i) (M_mult : Set (R → ℕ)) (S : Set (Place F))
    {s : ℂ} (hs_re : 0 ≤ s.re)
    (hint : Integrable (adelicMHeightKernel V lam M_mult S s) (adelicVectorHaar V))
    (y₀ : AdelicVectorGroup V) :
    ∃ (U : Set (AdelicVectorGroup V)) (B_dom : VectorGroupPoint V → ℝ),
      IsOpen U ∧ y₀ ∈ U ∧ Summable B_dom ∧
      ∀ y ∈ U, ∀ x : VectorGroupPoint V,
        ‖adelicMHeightKernel V lam M_mult S s (principalToAdelic V x + y)‖ ≤ B_dom x := by
  obtain ⟨s_fd, _, hfd, _, _⟩ := exists_adelicVector_fundamentalDomain V
  have hper_ae :=
    (Thesis.unfold_periodize_add hfd (principalVectorEquiv V) hint).2.2.2
  -- Lift a.e. summability from `s_fd` to all of `AdelicVectorGroup V` by periodicity
  let SummableAt : AdelicVectorGroup V → Prop := fun y =>
    Summable (fun x : VectorGroupPoint V =>
      ‖adelicMHeightKernel V lam M_mult S s (principalToAdelic V x + y)‖)
  have hper_inv : ∀ (g : principalSubgroup V) (y : AdelicVectorGroup V),
      SummableAt (g +ᵥ y) ↔ SummableAt y := by
    rintro ⟨_, x₀, rfl⟩ y
    dsimp only [SummableAt]
    change Summable (fun x =>
      ‖adelicMHeightKernel V lam M_mult S s (principalToAdelic V x + (principalToAdelic V x₀ + y))‖) ↔ _
    simp_rw [← add_assoc, ← map_add]
    exact (Equiv.addRight x₀).summable_iff (f := fun t =>
      ‖adelicMHeightKernel V lam M_mult S s (principalToAdelic V t + y)‖)
  -- Check that the open neighborhood `U := (· - y₀) ⁻¹' openIntegralUnitBox V` has positive measure,
  -- and pick a point `y₁ ∈ U` whose fundamental-domain translate satisfies `SummableAt`!
  let U : Set (AdelicVectorGroup V) :=
    (fun y : AdelicVectorGroup V => y - y₀) ⁻¹' openIntegralUnitBox V
  have hU_open : IsOpen U :=
    (isOpen_openIntegralUnitBox V).preimage (continuous_id.sub continuous_const)
  have hy₀U : y₀ ∈ U := by
    change y₀ - y₀ ∈ openIntegralUnitBox V
    rw [sub_self]
    exact zero_mem_openIntegralUnitBox V
  -- Extract `y₁ ∈ U` with `SummableAt y₁` using `hfd` and `hper_ae`
  have hae_global : ∀ᵐ y ∂(adelicVectorHaar V), SummableAt y := by
    have hcompl_zero : adelicVectorHaar V {y | ¬ SummableAt y} = 0 := by
      have hfd_zero : ((adelicVectorHaar V).restrict s_fd) {y | ¬ SummableAt y} = 0 := by
        rw [ae_iff] at hper_ae
        exact hper_ae
      have hinter_zero : adelicVectorHaar V ({y | ¬ SummableAt y} ∩ s_fd) = 0 := by
        rwa [Measure.restrict_apply₀' hfd.nullMeasurableSet] at hfd_zero
      refine hfd.measure_zero_of_invariant _ (fun g => ?_) hinter_zero
      ext y
      rw [mem_vadd_set_iff_neg_vadd_mem]
      exact not_congr (hper_inv (-g) y)
    exact hcompl_zero
  have hU_pos : 0 < adelicVectorHaar V U := hU_open.measure_pos (adelicVectorHaar V) ⟨y₀, hy₀U⟩
  have hU_inter_nonempty : (U ∩ {y | SummableAt y}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : U ⊆ {y | ¬ SummableAt y} := fun y hyU hS =>
      Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hyU, hS⟩
    exact hU_pos.ne' (measure_mono_null hsub hae_global)
  obtain ⟨y₁, hy₁U, hy₁S⟩ := hU_inter_nonempty
  obtain ⟨C, hC1, hC_bound⟩ :=
    adelicVectorHeight_add_le_of_finSubring V hlam_nn (R_arch := 2) (by norm_num)
  let B_dom : VectorGroupPoint V → ℝ := fun x =>
    (C ^ s.re) * ‖adelicMHeightKernel V lam M_mult S s (principalToAdelic V x + y₁)‖
  refine ⟨U, B_dom, hU_open, hy₀U, hy₁S.mul_left (C ^ s.re), fun y hyU x => ?_⟩
  -- Compare `y` and `y₁` via `δ = y - y₁ = (y - y₀) - (y₁ - y₀)`
  let δ := y - y₁
  have hδ_fin : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (u : FinPlace (rayOrbitField V θ.out)), δ θ j (.fin u) ∈ (Place.fin u).subring := by
    intro θ j u
    have h1 : (y - y₀) θ j (.fin u) ∈ (Place.fin u).subring := hyU θ trivial j trivial (.fin u)
    have h2 : (y₁ - y₀) θ j (.fin u) ∈ (Place.fin u).subring := hy₁U θ trivial j trivial (.fin u)
    have heq : δ θ j (.fin u) = (y - y₀) θ j (.fin u) - (y₁ - y₀) θ j (.fin u) := by
      change y θ j (.fin u) - y₁ θ j (.fin u) =
        (y θ j (.fin u) - y₀ θ j (.fin u)) - (y₁ θ j (.fin u) - y₀ θ j (.fin u))
      abel
    rw [heq]
    exact (Place.fin u).subring.sub_mem h1 h2
  have hδ_inf : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (w : NumberField.InfinitePlace (rayOrbitField V θ.out)),
      ‖δ θ j (.inf w)‖ ≤ 2 := by
    intro θ j w
    have h1 : ‖(y - y₀) θ j (.inf w)‖ < 1 := by
      simpa using hyU θ trivial j trivial (.inf w)
    have h2 : ‖(y₁ - y₀) θ j (.inf w)‖ < 1 := by
      simpa using hy₁U θ trivial j trivial (.inf w)
    have heq : δ θ j (.inf w) = (y - y₀) θ j (.inf w) - (y₁ - y₀) θ j (.inf w) := by
      change y θ j (.inf w) - y₁ θ j (.inf w) =
        (y θ j (.inf w) - y₀ θ j (.inf w)) - (y₁ θ j (.inf w) - y₀ θ j (.inf w))
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  have hdecomp : principalToAdelic V x + y = (principalToAdelic V x + y₁) + δ := by
    dsimp only [δ]; abel
  rw [norm_adelicMHeightKernel V hlam_nn, hdecomp,
    adelicMIndicator_add_of_finSubring V M_mult S _ δ hδ_fin]
  dsimp only [B_dom]
  rw [norm_adelicMHeightKernel V hlam_nn]
  have hind_nn : 0 ≤ adelicMIndicator V M_mult S (principalToAdelic V x + y₁) := by
    unfold adelicMIndicator; split <;> positivity
  have hht_le := (hC_bound (principalToAdelic V x + y₁) δ hδ_fin hδ_inf).2
  have hht1_pos : 0 < adelicVectorHeight V lam (principalToAdelic V x + y₁) :=
    lt_of_lt_of_le zero_lt_one (one_le_adelicVectorHeight V hlam_nn _)
  have hht2_pos : 0 < adelicVectorHeight V lam ((principalToAdelic V x + y₁) + δ) :=
    lt_of_lt_of_le zero_lt_one (one_le_adelicVectorHeight V hlam_nn _)
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have hrpow_le :
      (adelicVectorHeight V lam ((principalToAdelic V x + y₁) + δ)) ^ (-s.re) ≤
        (C ^ s.re) * (adelicVectorHeight V lam (principalToAdelic V x + y₁)) ^ (-s.re) := by
    have hA_pos : 0 < adelicVectorHeight V lam (principalToAdelic V x + y₁) ^ s.re :=
      Real.rpow_pos_of_pos hht1_pos s.re
    have hB_pos : 0 < adelicVectorHeight V lam ((principalToAdelic V x + y₁) + δ) ^ s.re :=
      Real.rpow_pos_of_pos hht2_pos s.re
    have hpow := Real.rpow_le_rpow hht1_pos.le hht_le hs_re
    rw [Real.mul_rpow hC_pos.le hht2_pos.le] at hpow
    rw [Real.rpow_neg hht2_pos.le, Real.rpow_neg hht1_pos.le]
    calc
      (adelicVectorHeight V lam ((principalToAdelic V x + y₁) + δ) ^ s.re)⁻¹
        = 1 / (adelicVectorHeight V lam ((principalToAdelic V x + y₁) + δ) ^ s.re) :=
          (one_div _).symm
      _ ≤ (C ^ s.re * (adelicVectorHeight V lam (principalToAdelic V x + y₁) ^ s.re)⁻¹ *
            adelicVectorHeight V lam ((principalToAdelic V x + y₁) + δ) ^ s.re) /
          (adelicVectorHeight V lam ((principalToAdelic V x + y₁) + δ) ^ s.re) := by
        refine div_le_div_of_nonneg_right ?_ hB_pos.le
        rw [mul_right_comm, ← div_eq_mul_inv, one_le_div hA_pos]
        exact hpow
      _ = C ^ s.re * (adelicVectorHeight V lam (principalToAdelic V x + y₁) ^ s.re)⁻¹ :=
        mul_div_cancel_right₀ _ hB_pos.ne'
  calc
    adelicMIndicator V M_mult S (principalToAdelic V x + y₁) *
        (adelicVectorHeight V lam ((principalToAdelic V x + y₁) + δ)) ^ (-s.re)
      ≤ adelicMIndicator V M_mult S (principalToAdelic V x + y₁) *
          ((C ^ s.re) * (adelicVectorHeight V lam (principalToAdelic V x + y₁)) ^ (-s.re)) :=
        mul_le_mul_of_nonneg_left hrpow_le hind_nn
    _ = (C ^ s.re) * (adelicMIndicator V M_mult S (principalToAdelic V x + y₁) *
          (adelicVectorHeight V lam (principalToAdelic V x + y₁)) ^ (-s.re)) := by ring

/-- Pointwise absolute convergence of the rational `𝓜`-point Dirichlet height zeta series at
`y₀ = 0` whenever `adelicMHeightKernel V lam M_mult S s` is `adelicVectorHaar`-integrable. -/
theorem summable_principal_of_integrable {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_nn : ∀ i : R, 0 ≤ lam i) (M_mult : Set (R → ℕ)) (S : Set (Place F))
    {s : ℂ} (hs_re : 0 ≤ s.re)
    (hint : Integrable (adelicMHeightKernel V lam M_mult S s) (adelicVectorHaar V)) :
    Summable (fun x : VectorGroupPoint V =>
      ‖adelicMHeightKernel V lam M_mult S s (principalToAdelic V x)‖) := by
  obtain ⟨U, B_dom, _, h0U, hsumB, hbound⟩ :=
    exists_local_summable_bound_of_integrable V hlam_nn M_mult S hs_re hint 0
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) hsumB
  simpa only [add_zero] using hbound 0 h0U x

/-- Everywhere continuity of the periodized `𝓜`-point height zeta series
`y ↦ ∑' x : G(F), f_s(ι(x) + y)` on `AdelicVectorGroup V` whenever `f_s` is
`adelicVectorHaar`-integrable. -/
theorem continuous_periodizedMHeightKernel {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_nn : ∀ i : R, 0 ≤ lam i) (M_mult : Set (R → ℕ)) (S : Set (Place F))
    {s : ℂ} (hs_re : 0 ≤ s.re)
    (hint : Integrable (adelicMHeightKernel V lam M_mult S s) (adelicVectorHaar V)) :
    Continuous (fun y : AdelicVectorGroup V =>
      ∑' x : VectorGroupPoint V,
        adelicMHeightKernel V lam M_mult S s (principalToAdelic V x + y)) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  obtain ⟨U, B_dom, hU_open, hy₀U, hsumB, hbound⟩ :=
    exists_local_summable_bound_of_integrable V hlam_nn M_mult S hs_re hint y₀
  have hcont_each : ∀ x : VectorGroupPoint V,
      ContinuousOn (fun y : AdelicVectorGroup V =>
        adelicMHeightKernel V lam M_mult S s (principalToAdelic V x + y)) U := fun x =>
    ((continuous_adelicMHeightKernel V hlam_nn M_mult S s).comp
      (continuous_const.add continuous_id)).continuousOn
  exact (continuousOn_tsum hcont_each hsumB (fun x y hyU => hbound y hyU x)).continuousAt
    (hU_open.mem_nhds hy₀U)


/-! ## 3. Self-Dual Discriminant Volume Identity and Dual Different Lattice -/

/-- Continuous `ℝ`-linear equivalence `Thesis.ArchPart L ≃L[ℝ] NumberField.mixedEmbedding.mixedSpace L`
identifying the product of archimedean completions with Mathlib's mixed space `ℝ^{r₁} × ℂ^{r₂}`. -/
private def archToMixed (L : Type*) [Field L] [NumberField L] :
    Thesis.ArchPart L ≃L[ℝ] NumberField.mixedEmbedding.mixedSpace L :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x =>
        (fun w => Place.Infinity.equivReal w.2 (x w.1),
         fun w => Place.Infinity.equivComplex w.2 (x w.1))
      invFun := fun p w =>
        if hw : w.IsReal then
          (Place.Infinity.equivReal hw).symm (p.1 ⟨w, hw⟩)
        else
          let hc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw
          (Place.Infinity.equivComplex hc).symm (p.2 ⟨w, hc⟩)
      map_add' := fun x y => by
        ext w <;> simp [map_add]
      map_smul' := fun r x => by
        ext w
        · change Place.Infinity.equivReal w.2 (r • x w.1) = r • Place.Infinity.equivReal w.2 (x w.1)
          rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]
        · change Place.Infinity.equivComplex w.2 (r • x w.1) =
            r • Place.Infinity.equivComplex w.2 (x w.1)
          rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]
      left_inv := fun x => by
        funext w
        by_cases hw : w.IsReal
        · simp [hw]
        · simp [hw]
      right_inv := fun p => by
        ext w
        · simp [w.2]
        · have hnot : ¬ w.1.IsReal :=
            NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2
          simp [hnot] }

private lemma archToMixed_diag {L : Type*} [Field L] [NumberField L] (q : L) :
    archToMixed L (Adele.archPart (algebraMap L (Adele L) q)) =
      NumberField.mixedEmbedding L q := by
  apply Prod.ext
  · funext w
    change Place.Infinity.equivReal w.2 (algebraMap L (Place.inf w.1).Completion q) =
      (NumberField.mixedEmbedding L q).1 w
    rw [Place.Infinity.equivReal_algebraMap, NumberField.mixedEmbedding.mixedEmbedding_apply_isReal]
  · funext w
    change Place.Infinity.equivComplex w.2 (algebraMap L (Place.inf w.1).Completion q) =
      (NumberField.mixedEmbedding L q).2 w
    rw [Place.Infinity.equivComplex_algebraMap, NumberField.mixedEmbedding.mixedEmbedding_apply_isComplex]

private lemma map_archToMixed_pi_dx (L : Type*) [Field L] [NumberField L] :
    Measure.map (archToMixed L)
      (Measure.pi fun w : NumberField.InfinitePlace L => (Place.inf w).dx) =
    ((2 : ℝ≥0∞) ^ NumberField.InfinitePlace.nrComplexPlaces L) •
      (volume : Measure (NumberField.mixedEmbedding.mixedSpace L)) := by
  let μ_arch : Measure (Thesis.ArchPart L) :=
    Measure.pi fun w : NumberField.InfinitePlace L => (Place.inf w).dx
  let e := archToMixed L
  have : μ_arch.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (Measure.map e μ_arch).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map μ_arch e.toLinearMap.toAddMonoidHom
      e.continuous e.surjective e.toHomeomorph.map_cocompact.le
  let c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ NumberField.InfinitePlace.nrComplexPlaces L
  have hc_ne_zero : c ≠ 0 := pow_ne_zero _ two_ne_zero
  have hc_ne_top : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have : (c • (volume : Measure (NumberField.mixedEmbedding.mixedSpace L))).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume hc_ne_zero hc_ne_top
  let B_R : Set ({w : NumberField.InfinitePlace L // w.IsReal} → ℝ) :=
    Set.univ.pi fun _ => Metric.closedBall (0 : ℝ) 1
  let B_C : Set ({w : NumberField.InfinitePlace L // w.IsComplex} → ℂ) :=
    Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  let B : Set (NumberField.mixedEmbedding.mixedSpace L) := B_R ×ˢ B_C
  have hB_comp : IsCompact B :=
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) 1).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1)
  have hB_nhds : B ∈ 𝓝 (0 : NumberField.mixedEmbedding.mixedSpace L) :=
    prod_mem_nhds
      (set_pi_mem_nhds Set.finite_univ fun _ _ => Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
      (set_pi_mem_nhds Set.finite_univ fun _ _ => Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)
  refine RProd.invariant_eq_addHaar (Measure.map e μ_arch) (c • volume) B hB_comp hB_nhds ?_
  rw [Measure.map_apply e.continuous.measurable hB_comp.measurableSet]
  let S_w : ∀ w : NumberField.InfinitePlace L, Set (Place.inf w).Completion := fun w =>
    if hw : w.IsReal then
      (Place.Infinity.equivReal hw) ⁻¹' Metric.closedBall (0 : ℝ) 1
    else
      (Place.Infinity.equivComplex
        (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw)) ⁻¹'
        Metric.closedBall (0 : ℂ) 1
  have hpre : e ⁻¹' B = Set.univ.pi S_w := by
    ext x
    simp only [B, B_R, B_C, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, S_w]
    constructor
    · rintro ⟨h1, h2⟩ w
      by_cases hw : w.IsReal
      · rw [dite_eq_left hw]; exact h1 ⟨w, hw⟩
      · rw [dite_eq_right hw]
        exact h2 ⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
    · intro hx
      refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hc⟩ => ?_⟩
      · have h := hx w; rwa [dite_eq_left hw] at h
      · have h := hx w
        have hnot : ¬ w.IsReal := NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hc
        rwa [dite_eq_right hnot] at h
  rw [hpre, Measure.pi_pi]
  have hloc : ∀ w : NumberField.InfinitePlace L,
      (Place.inf w).dx (S_w w) =
        if w.IsReal then volume (Metric.closedBall (0 : ℝ) 1)
        else (2 : ℝ≥0∞) * volume (Metric.closedBall (0 : ℂ) 1) := by
    intro w
    by_cases hw : w.IsReal
    · dsimp only [S_w]
      rw [dite_eq_left hw, ite_eq_left hw, Place.dx_real hw]
      have hm : Measurable (Place.Infinity.equivReal hw).symm :=
        (Place.Infinity.equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.continuous.measurable
      have hms : MeasurableSet
          ((Place.Infinity.equivReal hw) ⁻¹' Metric.closedBall (0 : ℝ) 1) :=
        measurableSet_closedBall.preimage (Place.Infinity.isometry_equivReal hw).continuous.measurable
      rw [Measure.map_apply hm hms]
      congr 1
      ext r
      simp
    · have hc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw
      dsimp only [S_w]
      rw [dite_eq_right hw, ite_eq_right hw, Place.dx_complex hc]
      have hm : Measurable (Place.Infinity.equivComplex hc).symm :=
        (Place.Infinity.equivComplex hc).symm.toLinearEquiv.toContinuousLinearEquiv.continuous.measurable
      have hms : MeasurableSet
          ((Place.Infinity.equivComplex hc) ⁻¹' Metric.closedBall (0 : ℂ) 1) :=
        measurableSet_closedBall.preimage (Place.Infinity.isometry_equivComplex hc).continuous.measurable
      rw [Measure.map_apply hm hms, Measure.smul_apply, smul_eq_mul]
      congr 2
      ext z
      simp
  simp_rw [hloc]
  rw [Measure.smul_apply, smul_eq_mul]
  change (∏ w : NumberField.InfinitePlace L,
      if w.IsReal then volume (Metric.closedBall (0 : ℝ) 1)
      else 2 * volume (Metric.closedBall (0 : ℂ) 1)) =
    c * (volume : Measure (NumberField.mixedEmbedding.mixedSpace L)) (B_R ×ˢ B_C)
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi, Finset.prod_ite]
  simp only [Finset.prod_const, Finset.card_univ]
  have hcard_R : (Finset.univ.filter (fun w : NumberField.InfinitePlace L => w.IsReal)).card =
      Fintype.card {w : NumberField.InfinitePlace L // w.IsReal} :=
    (Fintype.card_subtype _).symm
  have hcard_C : (Finset.univ.filter (fun w : NumberField.InfinitePlace L => ¬ w.IsReal)).card =
      Fintype.card {w : NumberField.InfinitePlace L // w.IsComplex} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight fun _ => NumberField.InfinitePlace.not_isReal_iff_isComplex)
  have hnr_C : NumberField.InfinitePlace.nrComplexPlaces L =
      Fintype.card {w : NumberField.InfinitePlace L // w.IsComplex} := rfl
  rw [hcard_R, hcard_C, mul_pow]
  dsimp only [c]
  rw [hnr_C, mul_left_comm]


/-- **Self-Dual Discriminant Volume Identity (`prod_finPlace_dx_subring`)**:
For every number field `L`, the product over all finite places `u : FinPlace L` of the self-dual
local Haar volume `(Place.fin u).dx.real ((Place.fin u).subring)` of `𝒪_{L, u}` equals
`|(NumberField.discr L : ℝ)| ^ (-(1 : ℝ) / 2)`. -/
theorem prod_finPlace_dx_subring (L : Type*) [Field L] [NumberField L] :
    (∏ᶠ u : FinPlace L, (Place.fin u).dx.real ((Place.fin u).subring : Set _)) =
      |(NumberField.discr L : ℝ)| ^ (-(1 : ℝ) / 2) := by
  let b_L := NumberField.mixedEmbedding.latticeBasis L
  let F_mixed : Set (NumberField.mixedEmbedding.mixedSpace L) := ZSpan.fundamentalDomain b_L
  have hF_mixed_meas : MeasurableSet F_mixed := ZSpan.fundamentalDomain_measurableSet b_L
  let μ_arch : Measure (Thesis.ArchPart L) :=
    Measure.pi fun w : NumberField.InfinitePlace L => (Place.inf w).dx
  have hvol_arch :
      μ_arch ((archToMixed L) ⁻¹' F_mixed) =
        ENNReal.ofReal (Real.sqrt |(NumberField.discr L : ℝ)|) := by
    rw [← Measure.map_apply (archToMixed L).continuous.measurable hF_mixed_meas,
      map_archToMixed_pi_dx L, Measure.smul_apply, smul_eq_mul,
      NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis,
      ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  let F_adele : Set (Adele L) :=
    {x : Adele L | archToMixed L (Adele.archPart x) ∈ F_mixed ∧
      ∀ u : FinPlace L, x (.fin u) ∈ (Place.fin u).subring}
  have hF_adele_meas : MeasurableSet F_adele := by
    have hcont_arch : Continuous (Adele.archPart (K := L)) :=
      continuous_pi fun w => RestrictedProduct.continuous_eval (Place.inf w)
    have hm1 : MeasurableSet {x : Adele L | archToMixed L (Adele.archPart x) ∈ F_mixed} :=
      hF_mixed_meas.preimage ((archToMixed L).continuous.comp hcont_arch).measurable
    let U_fin : ∀ v : Place L, Set v.Completion := fun v =>
      match v with
      | .inf _ => Set.univ
      | .fin u => (Place.fin u).subring
    have ho2 : IsOpen (Adele.pi U_fin) := by
      refine Adele.isOpen_pi (fun v => ?_) ?_
      · cases v with
        | inf _ => exact isOpen_univ
        | fin u => exact (Place.fin u).isOpen_subring
      · exact Place.eventually_not_isInf.mono fun v hv => by
          cases v with
          | inf z => exact False.elim (hv (Place.isInf_inf z))
          | fin _ => exact Subset.rfl
    have heq2 : {x : Adele L | ∀ u : FinPlace L, x (.fin u) ∈ (Place.fin u).subring} =
        Adele.pi U_fin := by
      ext x
      simp only [mem_ofPred, Adele.pi, RProd.pi]
      constructor
      · intro hx v
        cases v with
        | inf _ => trivial
        | fin u => exact hx u
      · intro hx u
        exact hx (.fin u)
    change MeasurableSet ({x : Adele L | archToMixed L (Adele.archPart x) ∈ F_mixed} ∩
      {x : Adele L | ∀ u : FinPlace L, x (.fin u) ∈ (Place.fin u).subring})
    rw [heq2]
    exact hm1.inter ho2.measurableSet
  -- Prove `IsAddFundamentalDomain (Adele.principal L) F_adele (Adele.dx L)`
  have hF_fd : IsAddFundamentalDomain (Adele.principal L) F_adele (Adele.dx L) := by
    refine IsAddFundamentalDomain.mk' hF_adele_meas.nullMeasurableSet fun x => ?_
    obtain ⟨a, ha⟩ := Adele.exists_finIntegral (-x)
    have ha_sub : ∀ u : FinPlace L,
        (algebraMap L (Adele L) a + x) (.fin u) ∈ (Place.fin u).subring := by
      intro u
      rw [Place.mem_subring_fin]
      have h1 : ‖(-x - algebraMap L (Adele L) a) (.fin u)‖ ≤ 1 := ha u
      have hneg : (-x - algebraMap L (Adele L) a) (.fin u) =
          -((algebraMap L (Adele L) a + x) (.fin u)) := by
        change -x (.fin u) - (algebraMap L (Adele L) a) (.fin u) =
          -((algebraMap L (Adele L) a) (.fin u) + x (.fin u))
        abel
      rwa [hneg, norm_neg] at h1
    let z₀ := archToMixed L (Adele.archPart (algebraMap L (Adele L) a + x))
    obtain ⟨v₀, hv₀_mem, hv₀_uniq⟩ :=
      ZSpan.exist_unique_vadd_mem_fundamentalDomain b_L z₀
    have hv₀_lat : v₀.1 ∈ NumberField.mixedEmbedding.integerLattice L :=
      (NumberField.mixedEmbedding.mem_span_latticeBasis L).mp v₀.2
    obtain ⟨b, hb⟩ : ∃ b : 𝓞 L, NumberField.mixedEmbedding L (b : L) = v₀.1 := by
      rcases hv₀_lat with ⟨b, hb⟩
      exact ⟨b, hb⟩
    let q : L := (b : L) + a
    refine ⟨Adele.principalEquiv L q, ?_, ?_⟩
    · refine ⟨?_, fun u => ?_⟩
      · have harch :
            archToMixed L (Adele.archPart ((Adele.principalEquiv L q).1 + x)) = v₀ +ᵥ z₀ := by
          change archToMixed L (Adele.archPart (algebraMap L (Adele L) ((b : L) + a) + x)) =
            v₀.1 + z₀
          rw [map_add (algebraMap L (Adele L)), add_assoc, map_add Adele.archPart,
            map_add (archToMixed L), archToMixed_diag (b : L), hb]
        change archToMixed L (Adele.archPart ((Adele.principalEquiv L q).1 + x)) ∈ F_mixed
        rw [harch]
        exact hv₀_mem
      · change (algebraMap L (Adele L) ((b : L) + a) + x) (.fin u) ∈ (Place.fin u).subring
        rw [map_add, add_assoc]
        exact (Place.fin u).subring.add_mem
          ((Place.mem_subring_fin u _).mpr (Adele.finIntegral_diag b u)) (ha_sub u)
    · rintro ⟨_, q', rfl⟩ ⟨hq'_arch, hq'_fin⟩
      have hdiff_int : IsIntegral ℤ (q' - q) := by
        refine (FinPlace.isIntegral_iff (q' - q)).mpr fun u => ?_
        have hq_fin : (algebraMap L (Adele L) q + x) (.fin u) ∈ (Place.fin u).subring := by
          rw [show q = (b : L) + a from rfl, map_add, add_assoc]
          exact (Place.fin u).subring.add_mem
            ((Place.mem_subring_fin u _).mpr (Adele.finIntegral_diag b u)) (ha_sub u)
        have hsub_mem :
            (algebraMap L (Adele L) q' + x) (.fin u) -
              (algebraMap L (Adele L) q + x) (.fin u) ∈ (Place.fin u).subring :=
          (Place.fin u).subring.sub_mem (hq'_fin u) hq_fin
        have heq_sub :
            (algebraMap L (Adele L) q' + x) (.fin u) -
              (algebraMap L (Adele L) q + x) (.fin u) =
            algebraMap L (Place.fin u).Completion (q' - q) := by
          change (algebraMap L (Place.fin u).Completion q' + x (.fin u)) -
            (algebraMap L (Place.fin u).Completion q + x (.fin u)) = _
          rw [add_sub_add_right_eq_sub, map_sub]
        rw [heq_sub, Place.mem_subring_fin, Place.norm_algebraMap] at hsub_mem
        exact hsub_mem
      let d : 𝓞 L := ⟨q' - q, hdiff_int⟩
      have hd_span : NumberField.mixedEmbedding L (d : L) ∈
          Submodule.span ℤ (Set.range b_L) := by
        rw [NumberField.mixedEmbedding.mem_span_latticeBasis]
        exact ⟨d, rfl⟩
      let v₁ : Submodule.span ℤ (Set.range b_L) :=
        ⟨NumberField.mixedEmbedding L (d : L) + v₀.1, Submodule.add_mem _ hd_span v₀.2⟩
      have hv₁_mem : v₁ +ᵥ z₀ ∈ F_mixed := by
        have had_decomp :
            algebraMap L (Adele L) q' + x =
              algebraMap L (Adele L) (q' - q) +
                (algebraMap L (Adele L) (b : L) + (algebraMap L (Adele L) a + x)) := by
          have hq'_eq : q' = (q' - q) + ((b : L) + a) := by dsimp only [q]; ring
          conv_lhs => rw [hq'_eq]
          rw [map_add, map_add, add_assoc, add_assoc]
        have heq_arch :
            v₁ +ᵥ z₀ = archToMixed L (Adele.archPart (algebraMap L (Adele L) q' + x)) := by
          change (NumberField.mixedEmbedding L (q' - q) + v₀.1) + z₀ = _
          rw [had_decomp, map_add Adele.archPart, map_add Adele.archPart,
            map_add (archToMixed L), map_add (archToMixed L),
            archToMixed_diag (q' - q), archToMixed_diag (b : L), hb, add_assoc]
        rw [heq_arch]
        exact hq'_arch
      have hv_eq : v₁ = v₀ := hv₀_uniq v₁ hv₁_mem
      have hme_zero : NumberField.mixedEmbedding L (q' - q) = 0 := by
        have h1 : NumberField.mixedEmbedding L (q' - q) + v₀.1 = v₀.1 :=
          congrArg Subtype.val hv_eq
        exact add_right_cancel (h1.trans (zero_add v₀.1).symm)
      have hqq' : q' = q := sub_eq_zero.mp
        (NumberField.mixedEmbedding_injective L
          (hme_zero.trans (map_zero (NumberField.mixedEmbedding L)).symm))
      apply Subtype.ext
      change algebraMap L (Adele L) q' = algebraMap L (Adele L) q
      rw [hqq']
  -- Project `F_adele` onto a large finite block `S : Finset (Place L)` via `Adele.projective L`
  let S_inf_finset : Finset (Place L) := Finset.univ.image (Place.inf (K := L))
  obtain ⟨S, hm_block, hinf_S, hdx_out⟩ :=
    ((Adele.projective L).eventually.and
      ((eventually_ge_atTop S_inf_finset).and
        (RProd.eventually_outside (Place.eventually_dx_subring (K := L))))).exists
  have hw_in_S : ∀ w : NumberField.InfinitePlace L, (Place.inf w : Place L) ∈ S := fun w =>
    hinf_S (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  let p : S → Prop := fun v => v.1.IsInf
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun v : S => v.1.Completion) p
  let e_inf : NumberField.InfinitePlace L ≃ {v : S // p v} :=
    { toFun := fun w => ⟨⟨.inf w, hw_in_S w⟩, Place.isInf_inf w⟩
      invFun := fun v =>
        match hv : v.1.1, v.2 with
        | .inf w, _ => w
        | .fin u, h => False.elim (Place.not_isInf_fin u (hv ▸ h))
      left_inv := fun w => rfl
      right_inv := fun ⟨⟨v, hvS⟩, hpv⟩ => by
        cases v with
        | inf w => rfl
        | fin u => exact False.elim (Place.not_isInf_fin u hpv) }
  let e_arch_S :
      Thesis.ArchPart L ≃ᵐ (∀ v : {v : S // p v}, v.1.1.Completion) :=
    MeasurableEquiv.piCongrLeft (fun v : {v : S // p v} => v.1.1.Completion) e_inf
  have hmp_arch :
      MeasurePreserving e_arch_S μ_arch (Measure.pi fun v : {v : S // p v} => v.1.1.dx) :=
    measurePreserving_piCongrLeft (α := fun v : {v : S // p v} => v.1.1.Completion)
      (μ := fun v => v.1.1.dx) e_inf
  have hmp_split :
      MeasurePreserving e_split (Measure.pi fun v : S => v.1.dx)
        ((Measure.pi fun v : {v : S // p v} => v.1.1.dx).prod
          (Measure.pi fun v : {v : S // ¬ p v} => v.1.1.dx)) :=
    measurePreserving_piEquivPiSubtypeProd (fun v : S => v.1.dx) p
  let T_inf : Set (∀ v : {v : S // p v}, v.1.1.Completion) :=
    e_arch_S.symm ⁻¹' ((archToMixed L) ⁻¹' F_mixed)
  let T_fin : Set (∀ v : {v : S // ¬ p v}, v.1.1.Completion) :=
    Set.univ.pi fun v => (v.1.1.subring : Set v.1.1.Completion)
  let T_S : Set (∀ v : S, v.1.Completion) := e_split ⁻¹' (T_inf ×ˢ T_fin)
  have hT_inf_meas : MeasurableSet T_inf :=
    (hF_mixed_meas.preimage (archToMixed L).continuous.measurable).preimage
      e_arch_S.symm.measurable
  have hT_fin_meas : MeasurableSet T_fin :=
    MeasurableSet.univ_pi fun v => v.1.1.isOpen_subring.measurableSet
  have hT_S_meas : MeasurableSet T_S :=
    (hT_inf_meas.prod hT_fin_meas).preimage e_split.measurable
  have hpre_F : (RProd.block (A := fun v : Place L => (v.subring : Set v.Completion)) S) ⁻¹' T_S ∩
      RProd.slice (A := fun v : Place L => (v.subring : Set v.Completion)) S = F_adele := by
    ext x
    have hmem_TS :
        RProd.block S x ∈ T_S ↔
          archToMixed L (Adele.archPart x) ∈ F_mixed ∧
            ∀ v : {v : S // ¬ p v}, x v.1.1 ∈ v.1.1.subring := by
      have harch_eq : e_arch_S.symm (e_split (RProd.block S x)).1 = Adele.archPart x := by
        funext w; rfl
      dsimp only [T_S, T_inf, T_fin]
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, harch_eq]
      rfl
    simp only [Set.mem_inter_iff, Set.mem_preimage, hmem_TS, RProd.slice, Set.mem_ofPred, F_adele]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun u => ?_⟩
      by_cases huS : (Place.fin u : Place L) ∈ S
      · exact h2 ⟨⟨.fin u, huS⟩, Place.not_isInf_fin u⟩
      · exact h3 (.fin u) huS
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun ⟨⟨v, hvS⟩, hnot⟩ => ?_⟩, fun v hvS => ?_⟩
      · cases v with
        | inf w => exact False.elim (hnot (Place.isInf_inf w))
        | fin u => exact h2 u
      · cases v with
        | inf w => exact False.elim (hvS (hw_in_S w))
        | fin u => exact h2 u
  have hvol_F :
      Adele.dx L F_adele =
        ENNReal.ofReal (Real.sqrt |(NumberField.discr L : ℝ)|) *
          ∏ v : {v : S // ¬ p v}, v.1.1.dx (v.1.1.subring : Set _) := by
    rw [← hpre_F, ← Measure.restrict_apply (hm_block.measurable hT_S_meas),
      ← Measure.map_apply hm_block.measurable hT_S_meas, hm_block.map_eq]
    change (Measure.pi fun v : S => v.1.dx) (e_split ⁻¹' (T_inf ×ˢ T_fin)) = _
    rw [← Measure.map_apply e_split.measurable (hT_inf_meas.prod hT_fin_meas),
      hmp_split.map_eq, Measure.prod_prod, Measure.pi_pi]
    congr 1
    rw [← hmp_arch.map_eq, Measure.map_apply e_arch_S.measurable hT_inf_meas]
    have hpre_arch : e_arch_S ⁻¹' T_inf = (archToMixed L) ⁻¹' F_mixed := by
      ext y
      change archToMixed L (e_arch_S.symm (e_arch_S y)) ∈ F_mixed ↔
        archToMixed L y ∈ F_mixed
      rw [e_arch_S.symm_apply_apply]
    rw [hpre_arch, hvol_arch]
  have heach_ne_top : ∀ v : {v : S // ¬ p v}, v.1.1.dx (v.1.1.subring : Set _) ≠ ⊤ :=
    fun v => (v.1.1.isCompact_subring v.2).measure_lt_top.ne
  have hF_ne_top : Adele.dx L F_adele ≠ ⊤ := by
    rw [hvol_F]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun v _ => heach_ne_top v)
  have hreal_one : (Adele.dx L).real F_adele = 1 :=
    adele_dx_real_fundamentalDomain_eq_one hF_fd hF_ne_top
  have hdiscr_pos : 0 < |(NumberField.discr L : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero L)
  have hsqrt_pos : 0 < Real.sqrt |(NumberField.discr L : ℝ)| := Real.sqrt_pos.mpr hdiscr_pos
  have hreal_prod :
      Real.sqrt |(NumberField.discr L : ℝ)| *
        (∏ v : {v : S // ¬ p v}, v.1.1.dx.real (v.1.1.subring : Set _)) = 1 := by
    rw [measureReal_def, hvol_F, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hsqrt_pos.le, ENNReal.toReal_prod] at hreal_one
    exact hreal_one
  let g_fin : Place L → ℝ := fun v =>
    if v.IsInf then 1 else v.dx.real (v.subring : Set _)
  have hg_fin_supp : Function.HasFiniteMulSupport g_fin := by
    have hev : ∀ᶠ v : Place L in cofinite, g_fin v = 1 := by
      filter_upwards [Place.eventually_dx_subring (K := L)] with v hv
      dsimp only [g_fin]
      split
      · rfl
      · rw [measureReal_def, hv, ENNReal.toReal_one]
    exact eventually_cofinite.mp hev
  have hfinprod_eq :
      (∏ᶠ u : FinPlace L, (Place.fin u).dx.real ((Place.fin u).subring : Set _)) =
        ∏ v : {v : S // ¬ p v}, v.1.1.dx.real (v.1.1.subring : Set _) := by
    have hsplit := Place.finprod_split hg_fin_supp
    have hinf_one : (∏ w : NumberField.InfinitePlace L, g_fin (.inf w)) = 1 :=
      Finset.prod_eq_one fun w _ => ite_eq_left (Place.isInf_inf w)
    have hfin_id : (∏ᶠ u : FinPlace L, g_fin (.fin u)) =
        ∏ᶠ u : FinPlace L, (Place.fin u).dx.real ((Place.fin u).subring : Set _) :=
      finprod_congr fun u => ite_eq_right (Place.not_isInf_fin u)
    rw [hinf_one, one_mul, hfin_id] at hsplit
    rw [← hsplit]
    have hS_prod : (∏ᶠ v : Place L, g_fin v) = ∏ v ∈ S, g_fin v := by
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      rw [Function.mem_mulSupport] at hv
      by_contra hnotS
      apply hv
      dsimp only [g_fin]
      split
      · rfl
      · rw [measureReal_def, hdx_out v hnotS, ENNReal.toReal_one]
    rw [hS_prod, ← S.prod_attach g_fin]
    have hsub_prod :
        (∏ v : S, g_fin v.1) = ∏ v : {v : S // ¬ p v}, v.1.1.dx.real (v.1.1.subring : Set _) := by
      have hg_eq : ∀ v : S, g_fin v.1 = if ¬ p v then v.1.dx.real (v.1.subring : Set _) else 1 := by
        intro v
        dsimp only [g_fin, p]
        by_cases hpv : v.1.IsInf <;> simp [hpv]
      simp_rw [hg_eq]
      rw [← Finset.prod_filter]
      exact Finset.prod_subtype (p := fun v : S => ¬ p v)
        (Finset.univ.filter (fun v : S => ¬ p v))
        (fun _ => by simp) (fun v : S => v.1.dx.real (v.1.subring : Set _))
    exact hsub_prod
  rw [hfinprod_eq]
  have hrpow_half :
      Real.sqrt |(NumberField.discr L : ℝ)| *
        |(NumberField.discr L : ℝ)| ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hdiscr_pos]
    norm_num
  exact mul_left_cancel₀ hsqrt_pos.ne' (hreal_prod.trans hrpow_half.symm)

/-- Product of `prod_finPlace_dx_subring` across all `Gal(E/F)`-orbits `θ ∈ BoundaryRayOrbit V`,
recovering `tamagawaDiscrFactor V = ∏_θ |Δ_{E_θ}|^{-dim_θ / 2}`. -/
theorem prod_orbit_finPlace_dx_subring_eq_tamagawaDiscrFactor
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    (∏ θ : BoundaryRayOrbit V,
      (∏ᶠ u : FinPlace (rayOrbitField V θ.out),
        (Place.fin u).dx.real ((Place.fin u).subring : Set _)) ^ (V.dim θ.out)) =
      tamagawaDiscrFactor V := by
  unfold tamagawaDiscrFactor
  rw [finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun θ _ => ?_
  let L := rayOrbitField V θ.out
  have hdiscr_pos : 0 < |(NumberField.discr L : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero L)
  rw [prod_finPlace_dx_subring L, ← Real.rpow_natCast,
    ← Real.rpow_mul hdiscr_pos.le]
  congr 1
  ring

/-! ### Additive Pairing `adelicVectorPsi`, Dual Different Lattice, and Vanishing Outside `DualVectorLattice` -/

lemma vectorGroupOrbitEquiv_zero {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)) :
    vectorGroupOrbitEquiv V 0 θ j = 0 := rfl

lemma vectorGroupOrbitEquiv_add {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    (x₁ x₂ : VectorGroupPoint V) (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)) :
    vectorGroupOrbitEquiv V (x₁ + x₂) θ j =
      vectorGroupOrbitEquiv V x₁ θ j + vectorGroupOrbitEquiv V x₂ θ j := rfl

lemma vectorGroupOrbitEquiv_neg {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    (x : VectorGroupPoint V) (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)) :
    vectorGroupOrbitEquiv V (-x) θ j = -vectorGroupOrbitEquiv V x θ j := rfl

/-- Global additive character `y ↦ ψ(⟨ξ, y⟩) = ∏_{θ, j} Adele.psi (ξ_{θ, j} · y_{θ, j})` on
`AdelicVectorGroup V` parameterized by `ξ : VectorGroupPoint V`. -/
def adelicVectorPsi {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (ξ : VectorGroupPoint V) :
    AddChar (AdelicVectorGroup V) ℂ where
  toFun y :=
    ∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out),
      Adele.psi (algebraMap (rayOrbitField V θ.out) (Adele (rayOrbitField V θ.out))
        (vectorGroupOrbitEquiv V ξ θ j) * y θ j)
  map_zero_eq_one' := by
    refine Finset.prod_eq_one fun θ _ => Finset.prod_eq_one fun j _ => ?_
    change Adele.psi (_ * 0) = 1
    rw [mul_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' y₁ y₂ := by
    simp_rw [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

lemma continuous_adelicVectorPsi {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (ξ : VectorGroupPoint V) :
    Continuous (adelicVectorPsi V ξ) := by
  change Continuous (fun y : AdelicVectorGroup V =>
    ∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out),
      Adele.psi (algebraMap _ _ (vectorGroupOrbitEquiv V ξ θ j) * y θ j))
  exact continuous_finsetProd _ fun θ _ => continuous_finsetProd _ fun j _ =>
    Adele.continuous_psi.comp
      (continuous_const.mul ((continuous_apply j).comp (continuous_apply θ)))

lemma norm_adelicVectorPsi {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (ξ : VectorGroupPoint V)
    (y : AdelicVectorGroup V) :
    ‖adelicVectorPsi V ξ y‖ = 1 := by
  change ‖∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out), _‖ = 1
  simp_rw [norm_prod, Adele.norm_psi, Finset.prod_const_one]

lemma adelicVectorPsi_zero_left {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (y : AdelicVectorGroup V) :
    adelicVectorPsi V 0 y = 1 := by
  change (∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out), _) = 1
  refine Finset.prod_eq_one fun θ _ => Finset.prod_eq_one fun j _ => ?_
  rw [vectorGroupOrbitEquiv_zero, map_zero, zero_mul, AddChar.map_zero_eq_one]

lemma adelicVectorPsi_add_left {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    (ξ₁ ξ₂ : VectorGroupPoint V) (y : AdelicVectorGroup V) :
    adelicVectorPsi V (ξ₁ + ξ₂) y = adelicVectorPsi V ξ₁ y * adelicVectorPsi V ξ₂ y := by
  change (∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out), _) = _
  simp_rw [vectorGroupOrbitEquiv_add, map_add, add_mul, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]
  rfl

lemma adelicVectorPsi_principal {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    (ξ : VectorGroupPoint V) (g : principalSubgroup V) :
    adelicVectorPsi V ξ g.1 = 1 := by
  obtain ⟨x, hx⟩ := g.2
  rw [← hx]
  change (∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out), _) = 1
  refine Finset.prod_eq_one fun θ _ => Finset.prod_eq_one fun j _ => ?_
  change Adele.psi (algebraMap _ _ (vectorGroupOrbitEquiv V ξ θ j) *
    algebraMap _ _ (vectorGroupOrbitEquiv V x θ j)) = 1
  rw [← map_mul]
  exact Adele.psi_diag _

lemma adelicVectorPsi_separates {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (y : AdelicVectorGroup V)
    (hy : ∀ ξ : VectorGroupPoint V, adelicVectorPsi V ξ y = 1) :
    y ∈ principalSubgroup V := by
  rw [mem_principalSubgroup_iff]
  intro θ₀ j₀
  refine Adele.psi_separates (y θ₀ j₀) fun a => ?_
  let t : ∀ θ : BoundaryRayOrbit V, Fin (V.dim θ.out) → rayOrbitField V θ.out :=
    Pi.single θ₀ (Pi.single j₀ a)
  let ξ := (vectorGroupOrbitEquiv V).symm t
  have h1 := hy ξ
  change (∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out),
    Adele.psi (algebraMap _ _ (vectorGroupOrbitEquiv V ξ θ j) * y θ j)) = 1 at h1
  have heq_ξ : vectorGroupOrbitEquiv V ξ = t := (vectorGroupOrbitEquiv V).apply_symm_apply t
  rw [heq_ξ] at h1
  rw [Finset.prod_eq_single θ₀] at h1
  · rw [Finset.prod_eq_single j₀] at h1
    · simpa [t, mul_comm] using h1
    · intro j _ hne
      have ht0 : t θ₀ j = 0 := by simp [t, hne]
      rw [ht0, map_zero, zero_mul, AddChar.map_zero_eq_one]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
  · intro θ _ hne
    refine Finset.prod_eq_one fun j _ => ?_
    have ht0 : t θ j = 0 := by simp [t, hne]
    rw [ht0, map_zero, zero_mul, AddChar.map_zero_eq_one]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ θ₀))

lemma adelicVectorPsi_nondegenerate {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {ξ : VectorGroupPoint V} (hξ : ξ ≠ 0) :
    ∃ y : AdelicVectorGroup V, adelicVectorPsi V ξ y ≠ 1 := by
  have hne_fn : vectorGroupOrbitEquiv V ξ ≠ 0 := fun h0 =>
    hξ ((vectorGroupOrbitEquiv V).injective (h0.trans (funext fun θ => funext fun j =>
      (vectorGroupOrbitEquiv_zero V θ j).symm)))
  obtain ⟨θ₀, hθ₀⟩ := Function.ne_iff.mp hne_fn
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hθ₀
  obtain ⟨z, hz⟩ := Thesis.psi_nondegenerate (vectorGroupOrbitEquiv V ξ θ₀ j₀) hj₀
  let y : AdelicVectorGroup V := Pi.single θ₀ (Pi.single j₀ z)
  refine ⟨y, ?_⟩
  change (∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out),
    Adele.psi (algebraMap _ _ (vectorGroupOrbitEquiv V ξ θ j) * y θ j)) ≠ 1
  rw [Finset.prod_eq_single θ₀]
  · rw [Finset.prod_eq_single j₀]
    · simpa [y] using hz
    · intro j _ hne
      have hy0 : y θ₀ j = 0 := by simp [y, hne]
      rw [hy0, mul_zero, AddChar.map_zero_eq_one]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
  · intro θ _ hne
    refine Finset.prod_eq_one fun j _ => ?_
    have hy0 : y θ j = 0 := by simp [y, hne]
    rw [hy0, mul_zero, AddChar.map_zero_eq_one]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ θ₀))

/-- Dual different lattice `DualVectorLattice V ≤ VectorGroupPoint V` consisting of rational
frequencies `ξ ∈ G(F)` whose orbit coordinates lie in the inverse local different
`(Place.fin u).dualBall` at every finite place `u : FinPlace E_θ`. -/
def DualVectorLattice {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) : AddSubgroup (VectorGroupPoint V) where
  carrier := {ξ : VectorGroupPoint V |
    ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (u : FinPlace (rayOrbitField V θ.out)),
      algebraMap (rayOrbitField V θ.out) (Place.fin u).Completion
        (vectorGroupOrbitEquiv V ξ θ j) ∈ (Place.fin u).dualBall}
  zero_mem' := by
    intro θ j u
    rw [vectorGroupOrbitEquiv_zero, map_zero]
    exact Place.closedBall_subset_dualBall u (Metric.mem_closedBall_self zero_le_one)
  add_mem' := by
    intro ξ₁ ξ₂ h₁ h₂ θ j u
    rw [vectorGroupOrbitEquiv_add, map_add]
    intro y hy
    rw [add_mul, AddChar.map_add_eq_mul, h₁ θ j u y hy, h₂ θ j u y hy, one_mul]
  neg_mem' := by
    intro ξ hξ θ j u
    rw [vectorGroupOrbitEquiv_neg, map_neg]
    intro y hy
    rw [neg_mul, AddChar.map_neg_eq_inv, hξ θ j u y hy, inv_one]

/-- Existence of a uniform positive integer denominator `D₀ ≥ 1` clearing every element
`ξ ∈ DualVectorLattice V` into `∏_{θ ∈ R / Γ} (𝓞 E_θ)^{dim_θ}`. -/
theorem exists_dualVectorLattice_denom {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ ξ ∈ DualVectorLattice V,
        ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out)),
          IsIntegral ℤ
            ((D₀ : rayOrbitField V θ.out) * vectorGroupOrbitEquiv V ξ θ j) := by
  have hex_θ : ∀ θ : BoundaryRayOrbit V,
      ∃ D_θ : ℕ, 0 < D_θ ∧
        ∀ u : FinPlace (rayOrbitField V θ.out),
          u.abv (D_θ : rayOrbitField V θ.out) * Thesis.ArchPart.denomBound u ≤ 1 := by
    intro θ
    let L := rayOrbitField V θ.out
    have hfin : Function.HasFiniteMulSupport (Thesis.ArchPart.denomBound (K := L)) :=
      eventually_cofinite.mp Thesis.ArchPart.eventually_denomBound
    have hattain : ∀ u : FinPlace L, ∃ x : L, u.abv x = Thesis.ArchPart.denomBound u := by
      intro u
      unfold Thesis.ArchPart.denomBound
      by_cases hle : (⨆ i, u.abv ((NumberField.integralBasis L).traceDual i)) ≤ 1
      · rw [max_eq_left hle]
        exact ⟨1, map_one u.abv⟩
      · have hgt : 1 < ⨆ i, u.abv ((NumberField.integralBasis L).traceDual i) := not_le.mp hle
        rw [max_eq_right hgt.le]
        have : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) :=
          (Module.Free.chooseBasis ℤ (𝓞 L)).index_nonempty
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
          (f := fun i => u.abv ((NumberField.integralBasis L).traceDual i))
        exact ⟨(NumberField.integralBasis L).traceDual i, hi⟩
    obtain ⟨D_θ, hD_pos, _, hD_bound⟩ :=
      FinPlace.exists_nat_denom_all hfin Thesis.ArchPart.one_le_denomBound hattain
    exact ⟨D_θ, hD_pos, hD_bound⟩
  choose D_θ hD_pos hD_bound using hex_θ
  let D₀ : ℕ := ∏ θ : BoundaryRayOrbit V, D_θ θ
  have hD₀_pos : 0 < D₀ := Finset.prod_pos fun θ _ => hD_pos θ
  refine ⟨D₀, hD₀_pos, fun ξ hξ θ j => ?_⟩
  let L := rayOrbitField V θ.out
  refine (FinPlace.isIntegral_iff _).mpr fun u => ?_
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem D_θ (Finset.mem_univ θ)
  have hD₀_eq : (D₀ : L) = (D_θ θ : L) * (k : L) := by
    dsimp only [D₀]
    exact_mod_cast hk
  rw [hD₀_eq, mul_assoc, mul_left_comm (D_θ θ : L), map_mul, map_mul]
  have hk_le : u.abv (k : L) ≤ 1 :=
    u.isNonarchimedean.apply_natCast_le_one (map_zero_le u.abv 1) (map_one u.abv)
  have hξ_le : u.abv (vectorGroupOrbitEquiv V ξ θ j) ≤ Thesis.ArchPart.denomBound u := by
    have hnorm := Place.norm_le_of_mem_dualBall u _ (hξ θ j u)
    rwa [Place.norm_algebraMap] at hnorm
  have h1 : u.abv (D_θ θ : L) * u.abv (vectorGroupOrbitEquiv V ξ θ j) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hξ_le (u.abv.nonneg _)).trans (hD_bound θ u)
  calc
    u.abv (k : L) * (u.abv (D_θ θ : L) * u.abv (vectorGroupOrbitEquiv V ξ θ j))
      ≤ 1 * 1 := mul_le_mul hk_le h1 (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- Global adelic Fourier transform
`f̂_s(ξ) = ∫_{G(𝔸_F)} f_s(y) · ψ(-⟨ξ, y⟩) d y` of `adelicMHeightKernel`. -/
def globalVectorFourier {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (s : ℂ) (ξ : VectorGroupPoint V) : ℂ :=
  ∫ y, adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V (-ξ) y ∂(adelicVectorHaar V)

lemma integrable_adelicMHeightKernel_mul_psi {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_nn : ∀ i : R, 0 ≤ lam i) (M_mult : Set (R → ℕ)) (S : Set (Place F))
    {s : ℂ} (hint : Integrable (adelicMHeightKernel V lam M_mult S s) (adelicVectorHaar V))
    (ξ : VectorGroupPoint V) :
    Integrable
      (fun y => adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V ξ y)
      (adelicVectorHaar V) := by
  refine hint.mono ?_ ?_
  · exact ((continuous_adelicMHeightKernel V hlam_nn M_mult S s).mul
      (continuous_adelicVectorPsi V ξ)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul, norm_adelicVectorPsi, mul_one]

/-- Identical vanishing of `globalVectorFourier V lam M_mult S s ξ` for every rational frequency
`ξ ∉ DualVectorLattice V`, by exact invariance of `adelicMHeightKernel` under finite-subring
translations. -/
theorem globalVectorFourier_eq_zero_of_notMem_dualVectorLattice
    {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (s : ℂ)
    {ξ : VectorGroupPoint V} (hξ : ξ ∉ DualVectorLattice V) :
    globalVectorFourier V lam M_mult S s ξ = 0 := by
  change ¬ (∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (u : FinPlace (rayOrbitField V θ.out)),
      algebraMap (rayOrbitField V θ.out) (Place.fin u).Completion
        (vectorGroupOrbitEquiv V ξ θ j) ∈ (Place.fin u).dualBall) at hξ
  push Not at hξ
  obtain ⟨θ₀, j₀, u₀, hnot_dual⟩ := hξ
  unfold Place.dualBall at hnot_dual
  rw [mem_ofPred] at hnot_dual
  push Not at hnot_dual
  obtain ⟨b, hb_norm, hb_psi⟩ := hnot_dual
  let δ : AdelicVectorGroup V :=
    Pi.single θ₀ (Pi.single j₀ (Adele.single (.fin u₀) (-b)))
  have hδ_fin : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (u : FinPlace (rayOrbitField V θ.out)), δ θ j (.fin u) ∈ (Place.fin u).subring := by
    intro θ j u
    by_cases hθ : θ = θ₀
    · subst hθ
      by_cases hj : j = j₀
      · subst hj
        dsimp only [δ]
        rw [Pi.single_eq_same, Pi.single_eq_same]
        by_cases hu : u = u₀
        · subst hu
          rw [Adele.single_same, Place.mem_subring_fin, norm_neg]
          exact hb_norm
        · rw [Adele.single_ne (by simp [hu])]
          exact (Place.fin u).subring.zero_mem
      · dsimp only [δ]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hj]
        exact (Place.fin u).subring.zero_mem
    · dsimp only [δ]
      rw [Pi.single_eq_of_ne hθ]
      exact (Place.fin u).subring.zero_mem
  have hδ_inf : ∀ (θ : BoundaryRayOrbit V) (j : Fin (V.dim θ.out))
      (w : NumberField.InfinitePlace (rayOrbitField V θ.out)), δ θ j (.inf w) = 0 := by
    intro θ j w
    by_cases hθ : θ = θ₀
    · subst hθ
      by_cases hj : j = j₀
      · subst hj
        dsimp only [δ]
        rw [Pi.single_eq_same, Pi.single_eq_same]
        exact Adele.single_ne (by simp) (-b)
      · dsimp only [δ]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hj]; rfl
    · dsimp only [δ]
      rw [Pi.single_eq_of_ne hθ]; rfl
  have hkern_inv : ∀ y : AdelicVectorGroup V,
      adelicMHeightKernel V lam M_mult S s (y + δ) =
        adelicMHeightKernel V lam M_mult S s y := by
    intro y
    unfold adelicMHeightKernel
    rw [adelicMIndicator_add_of_finSubring V M_mult S y δ hδ_fin,
      adelicVectorHeight_add_of_finSubring_archZero V lam y δ hδ_fin hδ_inf]
  have hpsi_δ :
      adelicVectorPsi V (-ξ) δ =
        (Place.fin u₀).psi
          (algebraMap (rayOrbitField V θ₀.out) (Place.fin u₀).Completion
            (vectorGroupOrbitEquiv V ξ θ₀ j₀) * b) := by
    change (∏ θ : BoundaryRayOrbit V, ∏ j : Fin (V.dim θ.out),
      Adele.psi (algebraMap _ _ (vectorGroupOrbitEquiv V (-ξ) θ j) * δ θ j)) = _
    rw [Finset.prod_eq_single θ₀]
    · rw [Finset.prod_eq_single j₀]
      · dsimp only [δ]
        rw [Pi.single_eq_same, Pi.single_eq_same, vectorGroupOrbitEquiv_neg, map_neg,
          Adele.mul_single, Adele.psi_single]
        congr 1
        change -(algebraMap _ (Place.fin u₀).Completion (vectorGroupOrbitEquiv V ξ θ₀ j₀)) * (-b) = _
        ring
      · intro j _ hne
        dsimp only [δ]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero, AddChar.map_zero_eq_one]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
    · intro θ _ hne
      refine Finset.prod_eq_one fun j _ => ?_
      dsimp only [δ]
      rw [Pi.single_eq_of_ne hne, Pi.zero_apply, mul_zero, AddChar.map_zero_eq_one]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ θ₀))
  let c := (Place.fin u₀).psi
    (algebraMap (rayOrbitField V θ₀.out) (Place.fin u₀).Completion
      (vectorGroupOrbitEquiv V ξ θ₀ j₀) * b)
  have htr :
      globalVectorFourier V lam M_mult S s ξ =
        globalVectorFourier V lam M_mult S s ξ * c := by
    unfold globalVectorFourier
    conv_lhs =>
      rw [← integral_add_right_eq_self
        (fun y => adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V (-ξ) y) δ]
    have hfun :
        (fun y => adelicMHeightKernel V lam M_mult S s (y + δ) *
          adelicVectorPsi V (-ξ) (y + δ)) =
        fun y => (adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V (-ξ) y) * c := by
      funext y
      rw [hkern_inv y, AddChar.map_add_eq_mul, hpsi_δ, mul_assoc]
    rw [hfun, integral_mul_const]
  by_contra hnz
  exact hb_psi ((mul_eq_left₀ hnz).mp htr.symm)

/-! ## 4. Global Additive Poisson Summation for the `𝓜`-Point Height Zeta Function -/

/-- **Global Additive Poisson Summation for `𝓜`-Point Height Zeta Functions
(`vector_group_poisson_zeta`)**:
Whenever the adelic `𝓜`-point height kernel `adelicMHeightKernel V lam M_mult S s` is
`adelicVectorHaar`-integrable (with `0 ≤ s.re`, `∀ i, 0 ≤ lam i`, Galois-invariant `lam`, and
`vectorBadPlaces F E ≤ S`) and its dual-lattice Fourier series
`ξ ∈ DualVectorLattice V ↦ globalVectorFourier V lam M_mult S s ξ` is summable, the rational
`𝓜`-point Dirichlet height zeta series converges absolutely and satisfies
`∑'_{x ∈ G(F)} 𝟏_𝓜(x) H_λ(x)^{-s} = ∑'_{ξ ∈ DualVectorLattice V} f̂_s(ξ)`. -/
theorem vector_group_poisson_zeta {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_nn : ∀ i : R, 0 ≤ lam i)
    (hlam_gal : ∀ (σ : Gal(E/F)) (i : R), lam (V.rayAct σ i) = lam i)
    (M_mult : Set (R → ℕ)) {S : Set (Place F)} (hS_bad : vectorBadPlaces F E ≤ S)
    {s : ℂ} (hs_re : 0 ≤ s.re)
    (hint : Integrable (adelicMHeightKernel V lam M_mult S s) (adelicVectorHaar V))
    (hsum_hat : Summable (fun ξ : DualVectorLattice V =>
      globalVectorFourier V lam M_mult S s ξ.1)) :
    Summable (fun x : VectorGroupPoint V =>
      if IsVectorMPoint V M_mult S x then (vectorAdelicHeight V lam x : ℂ) ^ (-s) else 0) ∧
    (∑' x : VectorGroupPoint V,
      if IsVectorMPoint V M_mult S x then (vectorAdelicHeight V lam x : ℂ) ^ (-s) else 0) =
      ∑' ξ : DualVectorLattice V, globalVectorFourier V lam M_mult S s ξ.1 := by
  have hsum_dir :
      Summable (fun x : VectorGroupPoint V =>
        if IsVectorMPoint V M_mult S x then (vectorAdelicHeight V lam x : ℂ) ^ (-s) else 0) := by
    have hnorm := summable_principal_of_integrable V hlam_nn M_mult S hs_re hint
    simp_rw [adelicMHeightKernel_principal V hlam_gal M_mult hS_bad s] at hnorm
    exact hnorm.of_norm
  refine ⟨hsum_dir, ?_⟩
  obtain ⟨s_fd, _, hfd, hfd_top, hfd_one⟩ := exists_adelicVector_fundamentalDomain V
  let P : AdelicVectorGroup V → ℂ := fun y =>
    ∑' x : VectorGroupPoint V,
      adelicMHeightKernel V lam M_mult S s (principalToAdelic V x + y)
  have hP0 : P 0 =
      ∑' x : VectorGroupPoint V,
        if IsVectorMPoint V M_mult S x then (vectorAdelicHeight V lam x : ℂ) ^ (-s) else 0 := by
    dsimp only [P]
    simp_rw [add_zero, adelicMHeightKernel_principal V hlam_gal M_mult hS_bad s]
  have hP_cont : Continuous P :=
    continuous_periodizedMHeightKernel V hlam_nn M_mult S hs_re hint
  have hP_per : ∀ (g : principalSubgroup V) (y : AdelicVectorGroup V), P (g +ᵥ y) = P y := by
    rintro ⟨_, x₀, rfl⟩ y
    change (∑' x : VectorGroupPoint V,
      adelicMHeightKernel V lam M_mult S s
        (principalToAdelic V x + (principalToAdelic V x₀ + y))) = _
    simp_rw [← add_assoc, ← map_add]
    exact (Equiv.addRight x₀).tsum_eq
      (fun t => adelicMHeightKernel V lam M_mult S s (principalToAdelic V t + y))
  let c : VectorGroupPoint V → ℂ := globalVectorFourier V lam M_mult S s
  have hsupp_c : Function.support c ⊆ (DualVectorLattice V : Set (VectorGroupPoint V)) := by
    intro ξ hξ
    rw [Function.mem_support] at hξ
    by_contra hnot
    exact hξ (globalVectorFourier_eq_zero_of_notMem_dualVectorLattice V lam M_mult S s hnot)
  have hsum_c : Summable c := by
    refine (Subtype.val_injective (p := (· ∈ DualVectorLattice V))).summable_iff ?_ |>.mp hsum_hat
    intro ξ hξ
    by_contra hnz
    exact hξ ⟨⟨ξ, hsupp_c (Function.mem_support.mpr hnz)⟩, rfl⟩
  have hcoeff : ∀ ξ : VectorGroupPoint V,
      (∫ y in s_fd, P y * adelicVectorPsi V (-ξ) y ∂(adelicVectorHaar V)) = c ξ := by
    intro ξ
    let g : AdelicVectorGroup V → ℂ := fun y =>
      adelicMHeightKernel V lam M_mult S s y * adelicVectorPsi V (-ξ) y
    have hg_int : Integrable g (adelicVectorHaar V) :=
      integrable_adelicMHeightKernel_mul_psi V hlam_nn M_mult S hint (-ξ)
    have heq_per :
        (fun y => P y * adelicVectorPsi V (-ξ) y) =
          fun y => ∑' x : VectorGroupPoint V, g (principalVectorEquiv V x +ᵥ y) := by
      funext y
      dsimp only [P, g]
      rw [← tsum_mul_right]
      refine tsum_congr fun x => ?_
      change _ =
        adelicMHeightKernel V lam M_mult S s (principalToAdelic V x + y) *
          adelicVectorPsi V (-ξ) ((principalVectorEquiv V x).1 + y)
      rw [AddChar.map_add_eq_mul, adelicVectorPsi_principal, one_mul]
    rw [heq_per, (Thesis.unfold_periodize_add hfd (principalVectorEquiv V) hg_int).2.1]
    rfl
  have hqs := Thesis.quotient_series hfd hfd_top (adelicVectorPsi V)
    (continuous_adelicVectorPsi V) (adelicVectorPsi_zero_left V)
    (adelicVectorPsi_add_left V) (norm_adelicVectorPsi V)
    (adelicVectorPsi_principal V) (adelicVectorPsi_separates V)
    (fun _ => adelicVectorPsi_nondegenerate V) P hP_cont hP_per c hsum_c hcoeff
  rw [hfd_one, Complex.ofReal_one, one_mul, hP0] at hqs
  rw [← hqs, ← tsum_subtype_eq_of_support_subset hsupp_c]
  rfl

end TruthMines.VectorGroupMPoints
