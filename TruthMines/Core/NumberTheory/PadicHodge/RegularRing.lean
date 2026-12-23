module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# Regular rings and `D_B(V)`

Let `G` be a group and `B` a domain on which `G` acts by automorphisms linear over a field `E`.
Assume that `(Frac B)^G = B^G`, and that every `b ≠ 0` such that the line `E b` is stable under `G`
is a unit of `B` (`IsRegularRing`). Then `F = B^G` is a field (`isField_fixedPoints`). In the
statements `F` is any field with an embedding in `B` whose image is `B^G`
(`Algebra.IsInvariant F B G`), so that for `B = B_dR` one can take `F = K`.

**Relation to Fontaine's definition.** Fontaine (1.4.1) calls a ring `B ≠ 0` regular if it is
reduced, if the comparison map `B ⊗_F D_B(V) → B ⊗_E V` below is injective for every
finite-dimensional `V`, and if it satisfies the condition on stable lines. He does not assume that
`B` is a domain: some products of fields are regular (1.6.3). This file treats only domains, and it
takes as definition the criterion which Fontaine gives for them (1.6.6). The injectivity of the
comparison map is then a theorem.

For a representation `V` of `G` over `E`, let `G` act diagonally on `B ⊗ V` and put
`D_B(V) = (B ⊗ V)^G` (`periodModule`), a vector space over `F`. This file proves, for `B` regular:

* the comparison map `B ⊗_F D_B(V) → B ⊗_E V` is injective (`periodComparison_injective`);
* if `V` is finite-dimensional, then `dim_F D_B(V) ≤ dim_E V` (`finrank_periodModule_le`);
* if `x` is a family in `D_B(V)` linearly independent over `F` and indexed by a basis of `V`, the
  determinant of `x` is a unit of `B` (`isUnit_det_of_linearIndependent`).

The first two statements follow from `linearIndependent_of_forall_fixed`: fixed vectors which are
independent over `F` are independent over `B`. Its proof takes a relation of minimal length. For
the third, let `d` be the determinant. Then `d ≠ 0` and `d = det(g | V) g(d)`, so `E d` is stable
under `G`.

No topology is used. In the applications `V` is a continuous representation of a Galois group, but
the statements hold for every representation.

## Reference

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184,
  §§1.3–1.6.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Module
open scoped TensorProduct

/-- `(E, G)`-regular rings, for domains `B`. The first condition says that an element `b / c` of the
field of fractions of `B` which is fixed by `G` is an element of `B^G`. The second says that `b ≠ 0`
is a unit if the line `E b` is stable under `G`. By Fontaine's 1.6.6, a domain with these two
properties is regular in his sense. His definition also covers rings which are not domains. Here
the class is used only together with the hypothesis `IsDomain B`. -/
class IsRegularRing (E G B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
    [MulSemiringAction G B] : Prop where
  exists_fixed_mul_eq : ∀ b c : B, c ≠ 0 → (∀ g : G, (g • b) * c = b * (g • c)) →
    ∃ d : B, (∀ g : G, g • d = d) ∧ d * c = b
  isUnit_of_forall_smul_eq : ∀ b : B, b ≠ 0 → (∀ g : G, ∃ e : E, g • b = e • b) → IsUnit b

/-- A field is regular. -/
instance isRegularRing_of_field {E G B : Type*} [Field E] [Group G] [Field B] [Algebra E B]
    [MulSemiringAction G B] : IsRegularRing E G B where
  exists_fixed_mul_eq b c hc h := by
    refine ⟨b / c, fun g ↦ ?_, div_mul_cancel₀ b hc⟩
    rw [smul_div₀', div_eq_div_iff ((smul_ne_zero_iff_ne g).2 hc) hc]
    exact h g
  isUnit_of_forall_smul_eq b hb _ := hb.isUnit

section Independence

variable {G B : Type*} [Group G] [CommRing B] [IsDomain B] [MulSemiringAction G B]

/-- Let `M` be a torsion-free module over a regular ring `B`, with a semilinear action of `G`. Fixed
vectors of `M` which are linearly independent over `F = B^G` are linearly independent over `B`. -/
theorem linearIndependent_of_forall_fixed (E : Type*) [Field E] [Algebra E B] [IsRegularRing E G B]
    {F : Type*} [Field F] [Algebra F B] [Algebra.IsInvariant F B G] {M : Type*} [AddCommGroup M]
    [Module B M] [Module F M] [IsScalarTower F B M] [IsTorsionFree B M] (σ : G → M →+ M)
    (hσ : ∀ g (b : B) m, σ g (b • m) = (g • b) • σ g m)
    {ι : Type*} {v : ι → M} (hv : ∀ g i, σ g (v i) = v i) (h : LinearIndependent F v) :
    LinearIndependent B v := by
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    intro b hb
    by_cases hba : b a = 0
    · rw [Finset.sum_insert has, hba, zero_smul, zero_add] at hb
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [hba, ih b hb i hi]
    · exfalso
      have key (g : G) : ∀ i ∈ insert a s, (g • b i) * b a = b i * (g • b a) := by
        have h1 : ∑ i ∈ insert a s, (g • b i) • v i = 0 := by
          simpa [map_sum, hσ, hv] using congrArg (σ g) hb
        have h2 : ∑ i ∈ insert a s, ((g • b i) * b a - b i * (g • b a)) • v i = 0 := by
          have e1 := congrArg (b a • ·) h1
          have e2 := congrArg ((g • b a) • ·) hb
          simp only [Finset.smul_sum, smul_zero, smul_smul] at e1 e2
          simp only [sub_smul, Finset.sum_sub_distrib]
          simp only [mul_comm _ (b a), mul_comm _ (g • b a), e1, e2, sub_zero]
        rw [Finset.sum_insert has, mul_comm (g • b a), sub_self, zero_smul, zero_add] at h2
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        exacts [mul_comm _ _, sub_eq_zero.1 (ih _ h2 i hi)]
      have hd : ∀ i, ∃ d : F, i ∈ insert a s → algebraMap F B d * b a = b i := by
        intro i
        by_cases hi : i ∈ insert a s
        · obtain ⟨d, hd, e⟩ := IsRegularRing.exists_fixed_mul_eq (E := E) (G := G) (b i) (b a) hba
            fun g ↦ key g i hi
          obtain ⟨d, rfl⟩ := Algebra.IsInvariant.isInvariant (A := F) d hd
          exact ⟨d, fun _ ↦ e⟩
        · exact ⟨0, fun h ↦ absurd h hi⟩
      choose d hd using hd
      have h0 : ∑ i ∈ insert a s, d i • v i = 0 := by
        refine (smul_eq_zero_iff_right hba).1 ?_
        rw [← hb, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← hd i hi, mul_comm, mul_smul, algebraMap_smul]
      have := hd a (Finset.mem_insert_self a s)
      rw [h _ d h0 a (Finset.mem_insert_self a s)] at this
      exact hba (by simpa using this.symm)

variable (G B) in
/-- The ring `B^G` of fixed elements of a regular ring is a field. -/
theorem isField_fixedPoints (E : Type*) [Field E] [Algebra E B] [IsRegularRing E G B]
    [SMulCommClass G E B] : IsField (FixedPoints.subalgebra E B G) := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha ↦ ?_⟩
  have ha' : (a : B) ≠ 0 := fun h ↦ ha (Subtype.ext h)
  obtain ⟨u, hu⟩ := IsRegularRing.isUnit_of_forall_smul_eq (E := E) (G := G) (a : B) ha'
    fun g ↦ ⟨1, by rw [one_smul]; exact a.2 g⟩
  refine ⟨⟨↑u⁻¹, fun g ↦ ?_⟩, Subtype.ext ?_⟩
  · refine u.isUnit.mul_left_cancel ?_
    have h1 : g • (u : B) = u := by rw [hu]; exact a.2 g
    calc (u : B) * g • ((u⁻¹ : Bˣ) : B) = g • ((u : B) * ((u⁻¹ : Bˣ) : B)) := by
          rw [smul_mul', h1]
      _ = u * ((u⁻¹ : Bˣ) : B) := by simp
  · change (a : B) * ((u⁻¹ : Bˣ) : B) = 1
    rw [← hu, Units.mul_inv]

end Independence

section PeriodModule

variable {E G F B : Type*} [Field E] [Group G] [Field F] [CommRing B] [Algebra E F]
  [Algebra E B] [Algebra F B] [IsScalarTower E F B] [MulSemiringAction G B] [SMulCommClass G E B]
  [SMulCommClass G F B] {V : Type*} [AddCommGroup V] [Module E V] (ρ : Representation E G V)

variable (B) in
/-- The diagonal action `g (b ⊗ v) = g b ⊗ ρ(g) v` of `G` on `B ⊗ V`. -/
noncomputable def periodAction : Representation E G (B ⊗[E] V) :=
  (Representation.ofDistribMulAction E G B).tprod ρ

@[simp]
theorem periodAction_tmul (g : G) (b : B) (v : V) :
    periodAction B ρ g (b ⊗ₜ v) = (g • b) ⊗ₜ ρ g v := rfl

/-- The diagonal action is semilinear over `B`. -/
theorem periodAction_smul (g : G) (b : B) (x : B ⊗[E] V) :
    periodAction B ρ g (b • x) = (g • b) • periodAction B ρ g x := by
  induction x with
  | tmul c v => simp [TensorProduct.smul_tmul', smul_mul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

variable (F B) in
/-- Fontaine's `D_B(V) = (B ⊗ V)^G`, a vector space over any field `F` contained in `B` on which `G`
acts trivially. In the applications `F = B^G`. -/
def periodModule : Submodule F (B ⊗[E] V) where
  carrier := {x | ∀ g, periodAction B ρ g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c x hx g := by
    rw [← algebraMap_smul B c x, periodAction_smul, hx g, smul_algebraMap]

variable (F B) in
/-- The comparison map `B ⊗ D_B(V) → B ⊗ V`, `b ⊗ x ↦ b x`. The first tensor product is over
`B^G`, the second over `E`. -/
noncomputable def periodComparison : B ⊗[F] periodModule F B ρ →ₗ[B] B ⊗[E] V :=
  (periodModule F B ρ).subtype.liftBaseChange B

@[simp]
theorem periodComparison_tmul (b : B) (x : periodModule F B ρ) :
    periodComparison F B ρ (b ⊗ₜ x) = b • (x : B ⊗[E] V) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

instance free_periodModule : Module.Free F (periodModule F B ρ) :=
  Module.Free.of_divisionRing F (periodModule F B ρ)

variable [IsDomain B] [IsRegularRing E G B] [Algebra.IsInvariant F B G]

/-- Elements of `D_B(V)` which are linearly independent over `B^G` are linearly independent over `B`
in `B ⊗ V`. -/
theorem linearIndependent_coe_periodModule {ι : Type*} {x : ι → periodModule F B ρ}
    (hx : LinearIndependent F x) : LinearIndependent B fun i ↦ (x i : B ⊗[E] V) := by
  have h : LinearIndependent F fun i ↦ (x i : B ⊗[E] V) :=
    LinearMap.linearIndependent_iff_of_injOn (periodModule F B ρ).subtype
      (Subtype.val_injective.injOn) |>.2 hx
  let σ (g : G) : B ⊗[E] V →+ B ⊗[E] V := (periodAction B ρ g).toAddMonoidHom
  have hσ : ∀ g (b : B) m, σ g (b • m) = (g • b) • σ g m := periodAction_smul ρ
  have hv : ∀ g i, σ g (x i : B ⊗[E] V) = x i := fun g i ↦ (x i).2 g
  exact linearIndependent_of_forall_fixed E σ hσ hv h

/-- If `B` is regular, the comparison map `B ⊗ D_B(V) → B ⊗ V` is injective. -/
theorem periodComparison_injective : Function.Injective (periodComparison F B ρ) := by
  have b := Module.Free.chooseBasis F (periodModule F B ρ)
  refine LinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis B b).span_eq ?_
  convert linearIndependent_coe_periodModule ρ b.linearIndependent using 2 with i
  simp

instance finite_periodModule [FiniteDimensional E V] : Module.Finite F (periodModule F B ρ) := by
  have b := Module.Free.chooseBasis F (periodModule F B ρ)
  have := (linearIndependent_coe_periodModule ρ b.linearIndependent).finite
  exact Module.Finite.of_basis b

/-- If `B` is regular, then `dim D_B(V) ≤ dim V`. -/
theorem finrank_periodModule_le [FiniteDimensional E V] :
    finrank F (periodModule F B ρ) ≤ finrank E V := by
  rw [finrank_eq_card_chooseBasisIndex, ← finrank_baseChange (R := B) (M' := V)]
  exact (linearIndependent_coe_periodModule ρ
    (Module.Free.chooseBasis F (periodModule F B ρ)).linearIndependent).fintype_card_le_finrank

/-- Let `B` be regular. If `dim V` elements of `D_B(V)` are linearly independent over `B^G`, then
their determinant in a basis of `V` is a unit of `B`. -/
theorem isUnit_det_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι E V) {x : ι → periodModule F B ρ} (hx : LinearIndependent F x) :
    IsUnit ((Algebra.TensorProduct.basis B e).det fun i ↦ (x i : B ⊗[E] V)) := by
  set e' := Algebra.TensorProduct.basis B e with he'
  have hB := linearIndependent_coe_periodModule ρ hx
  set M := e'.toMatrix fun i ↦ (x i : B ⊗[E] V) with hM
  have hcoe (j : ι) : ∑ k, M k j • e' k = x j := e'.sum_toMatrix_smul_self _ j
  rw [Basis.det_apply, ← hM]
  refine IsRegularRing.isUnit_of_forall_smul_eq (E := E) (G := G) _ (fun h0 ↦ ?_) fun g ↦ ?_
  · obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv (funext (Fintype.linearIndependent_iff.1 hB v ?_))
    refine e'.repr.injective (Finsupp.ext fun i ↦ ?_)
    simpa [Matrix.mulVec, dotProduct, hM, Basis.toMatrix_apply, mul_comm] using congrFun h i
  · have key : M = (LinearMap.toMatrix e e (ρ g)).map (algebraMap E B) *
        (MulSemiringAction.toRingHom G B g).mapMatrix M := by
      ext i j
      have h1 : periodAction B ρ g (x j : B ⊗[E] V) = x j := (x j).2 g
      rw [← hcoe j, map_sum] at h1
      have h2 := DFunLike.congr_fun (congrArg e'.repr h1) i
      rw [hcoe j] at h2
      simp only [he', Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one, periodAction_tmul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply] at h2
      rw [hM, Basis.toMatrix_apply, ← h2, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [LinearMap.toMatrix_apply, mul_comm, ← hM]
    have hr : LinearMap.det (ρ g) ≠ 0 :=
      (LinearMap.isUnit_det (ρ g) ((Group.isUnit g).map ρ)).ne_zero
    refine ⟨(LinearMap.det (ρ g))⁻¹, ?_⟩
    have h3 : M.det = LinearMap.det (ρ g) • (g • M.det) := by
      conv_lhs => rw [key]
      rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
        LinearMap.det_toMatrix, Algebra.smul_def]
      rfl
    rw [eq_inv_smul_iff₀ hr, ← h3]

end PeriodModule

end TruthMines.Core.NumberTheory.PadicHodge
