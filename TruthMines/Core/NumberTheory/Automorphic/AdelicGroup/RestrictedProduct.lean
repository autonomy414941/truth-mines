module

public import Mathlib.LinearAlgebra.Matrix.Unique
public import TruthMines.Core.NumberTheory.Automorphic.LocalTopology

/-!
# The adelic general linear group as a restricted product

Use the existing adele ring with its restricted product topology and the
units topology on the matrix ring. At infinite places the reference
subgroup is the whole local matrix group.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open scoped RestrictedProduct

variable {K : Type*} [Field K] [NumberField K]

/-- The matrix group at an arbitrary place, including the infinite places. -/
abbrev PlaceGL (n : ℕ) (v : Place K) := GeneralLinearGroup (Fin n) v.Completion

/-- Reference subgroup for the adelic restricted product. -/
abbrev placeGLSubgroup (n : ℕ) (v : Place K) : Subgroup (PlaceGL n v) :=
  integralSubgroup n v.subring

@[simp] theorem placeGLSubgroup_fin (n : ℕ) (v : FinPlace K) :
    placeGLSubgroup n (Place.fin v) = finitePlaceIntegralSubgroup n v := rfl

@[simp] theorem placeGLSubgroup_inf (n : ℕ) (v : InfinitePlace K) :
    placeGLSubgroup n (Place.inf v) = ⊤ := by
  rw [placeGLSubgroup, Place.subring_inf, integralSubgroup_eq_matrix_units]
  ext g
  exact iff_true_intro ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- The restricted product of the existing local integer matrix groups. -/
abbrev RestrictedAdelicGL (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  Πʳ v : Place K, [PlaceGL n v, placeGLSubgroup n v]

/-- Exact target: a topological group isomorphism, pointwise the usual evaluation. -/
def AdelicGLRestrictedProductStatement (n : ℕ) (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ e : AdelicGL n K ≃ₜ* RestrictedAdelicGL n K, ∀ g (v : Place K),
    e g v = GeneralLinearGroup.map (Adele.eval v).toRingHom g

/-- Evaluate an adelic invertible matrix at a place. -/
def adelicGLEval (n : ℕ) (v : Place K) : AdelicGL n K →* PlaceGL n v :=
  GeneralLinearGroup.map (Adele.eval v).toRingHom

/-- The reference subgroup requires integrality of a matrix and its inverse. -/
private theorem mem_placeGLSubgroup_iff {n : ℕ} {v : Place K} (g : PlaceGL n v) :
    g ∈ placeGLSubgroup n v ↔
      (∀ i j, g i j ∈ v.subring) ∧ (∀ i j, (g⁻¹) i j ∈ v.subring) := by
  rw [placeGLSubgroup, integralSubgroup_eq_matrix_units]
  rfl

open Filter Topology

variable {n : ℕ}

/-- Placewise evaluation into the restricted product. -/
def adelicGLToPlaces (g : AdelicGL n K) : RestrictedAdelicGL n K :=
  ⟨fun v => adelicGLEval n v g, by
    have h₁ : ∀ᶠ v : Place K in cofinite, ∀ i j, g i j v ∈ v.subring :=
      eventually_all.2 fun i => eventually_all.2 fun j => Adele.eventually_mem (g i j)
    have h₂ : ∀ᶠ v : Place K in cofinite, ∀ i j, (g⁻¹) i j v ∈ v.subring :=
      eventually_all.2 fun i => eventually_all.2 fun j => Adele.eventually_mem ((g⁻¹) i j)
    filter_upwards [h₁, h₂] with v hv hw
    change adelicGLEval n v g ∈ placeGLSubgroup n v
    rw [mem_placeGLSubgroup_iff, ← map_inv]
    exact ⟨hv, hw⟩⟩

/-- Assemble the matrix of adeles from the entries of the local matrices. -/
def adelicMatrixOfPlaces (x : RestrictedAdelicGL n K) : Matrix (Fin n) (Fin n) (Adele K) :=
  fun i j => ⟨fun v => x v i j, by
    exact x.property.mono fun _v hv => ((mem_placeGLSubgroup_iff _).1 hv).1 i j⟩

/-- Assemble both matrices of the global unit, using the local inverses. -/
def adelicGLFromPlaces (x : RestrictedAdelicGL n K) : AdelicGL n K where
  val := adelicMatrixOfPlaces x
  inv := adelicMatrixOfPlaces x⁻¹
  val_inv := by
    ext i j v
    let e : Matrix (Fin n) (Fin n) (Adele K) →+* Matrix (Fin n) (Fin n) v.Completion :=
      (Adele.eval v).toRingHom.mapMatrix
    change (e (adelicMatrixOfPlaces x * adelicMatrixOfPlaces x⁻¹)) i j = (e 1) i j
    rw [map_mul, map_one]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) v.Completion => M i j) (x v).mul_inv
  inv_val := by
    ext i j v
    let e : Matrix (Fin n) (Fin n) (Adele K) →+* Matrix (Fin n) (Fin n) v.Completion :=
      (Adele.eval v).toRingHom.mapMatrix
    change (e (adelicMatrixOfPlaces x⁻¹ * adelicMatrixOfPlaces x)) i j = (e 1) i j
    rw [map_mul, map_one]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) v.Completion => M i j) (x v).inv_mul

/-- The algebraic equivalence is the placewise evaluation map. -/
def adelicGLMulEquiv (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    AdelicGL n K ≃* RestrictedAdelicGL n K where
  toFun := adelicGLToPlaces
  invFun := adelicGLFromPlaces
  left_inv g := by
    apply Units.ext
    ext i j v
    rfl
  right_inv x := by
    apply Subtype.ext
    funext v
    apply Units.ext
    ext i j
    rfl
  map_mul' g h := by
    apply Subtype.ext
    funext v
    exact map_mul (adelicGLEval n v) g h

/-- Each reference subgroup in the adelic restricted product is open. -/
theorem placeGLSubgroup_isOpen (n : ℕ) (v : Place K) :
    IsOpen (placeGLSubgroup n v : Set (PlaceGL n v)) := by
  cases v with
  | inf w => rw [placeGLSubgroup_inf, Subgroup.coe_top]; exact isOpen_univ
  | fin w => simpa only [placeGLSubgroup_fin] using finitePlaceIntegralSubgroup_isOpen n w

private theorem eventually_integral_matrix {X : Type*} [TopologicalSpace X]
    {m : X → Matrix (Fin n) (Fin n) (Adele K)} (hm : Continuous m) (x : X) :
    ∃ S ∈ (cofinite : Filter (Place K)),
      ∀ᶠ y in 𝓝 x, ∀ v ∈ S, ∀ i j, m y i j v ∈ v.subring := by
  have he (i j : Fin n) : ∃ S ∈ (cofinite : Filter (Place K)),
      ∀ᶠ y in 𝓝 x, ∀ v ∈ S, m y i j v ∈ v.subring := by
    have hrow : Continuous (fun M : Matrix (Fin n) (Fin n) (Adele K) => M i) :=
      continuous_apply i
    have h : Continuous (fun y => m y i j) :=
      (continuous_apply j).comp (hrow.comp hm)
    exact ((Adele.tendsto_iff).1 (h.tendsto x)).2
  choose S hS hmem using he
  refine ⟨⋂ i, ⋂ j, S i j, iInter_mem.2 fun i => iInter_mem.2 fun j => hS i j, ?_⟩
  have hAll : ∀ᶠ y in 𝓝 x, ∀ i j, ∀ v ∈ S i j, m y i j v ∈ v.subring :=
    eventually_all.2 fun i => eventually_all.2 fun j => hmem i j
  filter_upwards [hAll] with y hy v hv i j
  exact hy i j v (Set.mem_iInter.1 (Set.mem_iInter.1 hv i) j)

/-- Placewise evaluation is continuous for the restricted product topology. -/
private theorem adelicGLToPlaces_continuous : Continuous (adelicGLToPlaces (n := n) (K := K)) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨S, hS, hs⟩ := eventually_integral_matrix (m := fun x : AdelicGL n K => x.val)
    Units.continuous_val g
  obtain ⟨T, hT, ht⟩ := eventually_integral_matrix (m := fun x : AdelicGL n K => (x⁻¹).val)
    Units.continuous_coe_inv g
  apply (RProd.tendsto_iff (placeGLSubgroup_isOpen n)).2
  refine ⟨fun v => ?_, S ∩ T, inter_mem hS hT, ?_⟩
  · exact ((Adele.continuous_eval v).generalLinearGroup_map).tendsto g
  · filter_upwards [hs, ht] with y hy hy' v hv
    change adelicGLEval n v y ∈ placeGLSubgroup n v
    rw [mem_placeGLSubgroup_iff, ← map_inv]
    exact ⟨hy v hv.1, hy' v hv.2⟩

private theorem adelicMatrixOfPlaces_continuous : Continuous (adelicMatrixOfPlaces (n := n) (K := K)) := by
  apply continuous_matrix
  intro i j
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hid : Tendsto (@id (RestrictedAdelicGL n K)) (𝓝 x) (𝓝 x) := tendsto_id
  obtain ⟨hc, S, hS, hmem⟩ := (RProd.tendsto_iff (placeGLSubgroup_isOpen n)).1 hid
  apply (Adele.tendsto_iff).2
  refine ⟨fun v => ?_, S, hS, ?_⟩
  · have hrow : Continuous (fun g : PlaceGL n v => g i) :=
      GeneralLinearGroup.continuous_apply id continuous_id i
    exact (((continuous_apply j).comp hrow).tendsto (x v)).comp (hc v)
  · filter_upwards [hmem] with y hy v hv
    exact ((mem_placeGLSubgroup_iff _).1 (hy v hv)).1 i j

/-- Reassembly is continuous for the units topology. -/
private theorem adelicGLFromPlaces_continuous : Continuous (adelicGLFromPlaces (n := n) (K := K)) := by
  apply Units.continuous_iff.2
  exact ⟨adelicMatrixOfPlaces_continuous, adelicMatrixOfPlaces_continuous.comp continuous_inv⟩

/-- The canonical topological group isomorphism between adelic matrices
and the restricted product of local general linear groups. -/
def adelicGLRestrictedProductEquiv (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    AdelicGL n K ≃ₜ* RestrictedAdelicGL n K where
  __ := adelicGLMulEquiv n K
  continuous_toFun := by exact adelicGLToPlaces_continuous
  continuous_invFun := by exact adelicGLFromPlaces_continuous

/-- At every place the topological equivalence is the usual evaluation map. -/
@[simp] theorem adelicGLRestrictedProductEquiv_apply (g : AdelicGL n K) (v : Place K) :
    adelicGLRestrictedProductEquiv n K g v =
      GeneralLinearGroup.map (Adele.eval v).toRingHom g := rfl

/-- Placewise evaluation realizes the adelic restricted product with its usual topology. -/
theorem adelicGLRestrictedProduct (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    AdelicGLRestrictedProductStatement n K :=
  ⟨adelicGLRestrictedProductEquiv n K, adelicGLRestrictedProductEquiv_apply⟩

/-- The all-place comparison specializes to the existing finite-place evaluation. -/
@[simp] theorem adelicGLRestrictedProductEquiv_apply_fin (n : ℕ) (g : AdelicGL n K) (v : FinPlace K) :
    adelicGLRestrictedProductEquiv n K g (Place.fin v) = finitePlaceEval n v g := by
  rw [adelicGLRestrictedProductEquiv_apply]
  rfl

/-- At rank one, scalar matrix evaluation is exactly Core's existing idelic comparison. -/
theorem adelicGLRestrictedProductEquiv_rankOne (a : (Adele K)ˣ) (v : Place K) :
    Units.map (Matrix.uniqueRingEquiv (m := Fin 1) (A := v.Completion)).toRingHom.toMonoidHom
      (adelicGLRestrictedProductEquiv 1 K
        (Units.map (Matrix.uniqueRingEquiv (m := Fin 1) (A := Adele K)).symm.toRingHom.toMonoidHom a) v) =
      Idele.unitsEquiv.symm a v := by
  apply Units.ext
  rfl

end TruthMines.Core.NumberTheory.Automorphic
