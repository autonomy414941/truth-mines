module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.Basic
public import TruthMines.Core.NumberTheory.PadicHodge.RegularRing

/-!
# Admissible representations

Let `B` be an `(E, G)`-regular domain, `F` a field identified with `B^G`, and let `V` be a
representation of `G` over `E`. The representation is called `B`-admissible if the comparison map
`B ⊗_F D_B(V) → B ⊗_E V` is bijective (`IsAdmissible`). For `V` finite-dimensional this file
proves Fontaine's theorems:

* `V` is admissible if and only if `dim_F D_B(V) = dim_E V` (`isAdmissible_iff_finrank_eq`), and
  if and only if `B ⊗ V` has a `B`-basis of vectors fixed by `G`
  (`isAdmissible_iff_exists_basis`);
* `D_B` is left exact (`periodModuleMap_injective`, `exact_periodModuleMap`); if
  `0 → V' → V → V'' → 0` is exact and `V` is admissible, then `V'` and `V''` are admissible, and
  `D_B(V) → D_B(V'')` is surjective (`IsAdmissible.of_exact`);
* tensor products and duals of admissible representations are admissible (`IsAdmissible.tprod`,
  `IsAdmissible.dual`).

Two statements hold without the hypothesis that the rings are regular: `V` is admissible if `B ⊗ V`
has a `B`-basis of vectors fixed by `G` (`isAdmissible_of_basis`), and for an equivariant
homomorphism `B → B'` a `B`-admissible representation is `B'`-admissible
(`IsAdmissible.of_algebraMap`).

## Reference

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184,
  §§1.4–1.5.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Module
open scoped TensorProduct

variable {E G F B : Type*} [Field E] [Group G] [Field F] [CommRing B] [IsDomain B] [Algebra E F]
  [Algebra E B] [Algebra F B] [IsScalarTower E F B] [MulSemiringAction G B] [SMulCommClass G E B]
  [SMulCommClass G F B] {V : Type*} [AddCommGroup V] [Module E V] (ρ : Representation E G V)

variable (F B) in
/-- A representation `V` is `B`-admissible if `B ⊗ D_B(V) → B ⊗ V` is bijective. -/
def IsAdmissible : Prop := Function.Bijective (periodComparison F B ρ)

/-- If `V` is `B`-admissible, then `dim D_B(V) = dim V`. -/
theorem IsAdmissible.finrank_eq [FiniteDimensional E V] (h : IsAdmissible F B ρ) :
    finrank F (periodModule F B ρ) = finrank E V := by
  have := (LinearEquiv.ofBijective _ h).finrank_eq
  rwa [finrank_baseChange, finrank_baseChange] at this

variable [Algebra.IsInvariant F B G]

/-- If `B ⊗ V` has a `B`-basis of vectors fixed by `G`, then `V` is `B`-admissible. Here `B` need
not be regular. -/
theorem isAdmissible_of_basis {ι : Type*} [Finite ι]
    (c : Basis ι B (B ⊗[E] V)) (hc : ∀ i, c i ∈ periodModule F B ρ) : IsAdmissible F B ρ := by
  have := Fintype.ofFinite ι
  let d (i : ι) : periodModule F B ρ := ⟨c i, hc i⟩
  have hd : LinearIndependent F d :=
    LinearIndependent.of_comp (periodModule F B ρ).subtype (c.linearIndependent.restrict_scalars' F)
  have hs : ⊤ ≤ Submodule.span F (Set.range d) := by
    rintro x -
    -- the coordinates of `x` are fixed by `G`
    have h (i : ι) (g : G) : g • c.repr x i = c.repr x i := by
      have h1 : periodAction B ρ g (∑ j, c.repr x j • c j) = ∑ j, (g • c.repr x j) • c j := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [periodAction_smul, hc j g]
      rw [c.sum_repr, x.2 g] at h1
      have h2 := congrArg (fun y ↦ ⇑(c.repr y)) h1
      rw [c.repr_sum_self] at h2
      exact (congrFun h2 i).symm
    choose a ha using fun i ↦ Algebra.IsInvariant.isInvariant (A := F) (G := G) _ (h i)
    have hx : x = ∑ i, a i • d i := by
      refine Subtype.ext ?_
      rw [← c.sum_repr (x : B ⊗[E] V), Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ha i, algebraMap_smul]
      rfl
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let b := Algebra.TensorProduct.basis B (Basis.mk hd hs)
  have h : periodComparison F B ρ = (b.equiv c (Equiv.refl ι)).toLinearMap := by
    refine b.ext fun i ↦ ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Algebra.TensorProduct.basis_apply, Basis.mk_apply,
      periodComparison_tmul, one_smul]
    rfl
  rw [IsAdmissible, h]
  exact (b.equiv c (Equiv.refl ι)).bijective

omit [Algebra.IsInvariant F B G] in
/-- Let `B → B'` be an equivariant homomorphism, and `F'` the field of fixed elements of `B'`. If
`V` is `B`-admissible, then it is `B'`-admissible. Here `B` and `B'` need not be regular. -/
theorem IsAdmissible.of_algebraMap [FiniteDimensional E V] {F' B' : Type*} [Field F'] [CommRing B']
    [IsDomain B'] [Algebra E F'] [Algebra E B'] [Algebra F' B'] [IsScalarTower E F' B']
    [MulSemiringAction G B'] [SMulCommClass G E B'] [SMulCommClass G F' B']
    [Algebra.IsInvariant F' B' G] [Algebra B B'] [IsScalarTower E B B']
    (hG : ∀ (g : G) (b : B), algebraMap B B' (g • b) = g • algebraMap B B' b)
    (h : IsAdmissible F B ρ) : IsAdmissible F' B' ρ := by
  let b := (Algebra.TensorProduct.basis B (Free.chooseBasis F (periodModule F B ρ))).map
    (LinearEquiv.ofBijective _ h)
  have := Module.Finite.finite_basis b
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange E B B' B' V
  refine isAdmissible_of_basis (F := F') ρ ((Algebra.TensorProduct.basis B' b).map e) fun i g ↦ ?_
  have he (x : B ⊗[E] V) : periodAction B' ρ g (e (1 ⊗ₜ x)) = e (1 ⊗ₜ periodAction B ρ g x) := by
    induction x with
    | tmul a v => simp [e, Algebra.smul_def, hG]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add,
        TensorProduct.tmul_add, map_add]
  have hb : periodAction B ρ g (b i) = b i := by
    have h1 : b i = (Free.chooseBasis F (periodModule F B ρ) i : B ⊗[E] V) := by
      rw [Basis.map_apply, Algebra.TensorProduct.basis_apply]
      exact (periodComparison_tmul ρ _ _).trans (one_smul _ _)
    rw [h1]
    exact (Free.chooseBasis F (periodModule F B ρ) i).2 g
  rw [Basis.map_apply, Algebra.TensorProduct.basis_apply, he, hb]

variable [IsRegularRing E G B]

/-- **Fontaine's criterion.** Let `B` be regular and `V` finite-dimensional. Then `V` is
`B`-admissible if and only if `dim D_B(V) = dim V`. -/
theorem isAdmissible_iff_finrank_eq [FiniteDimensional E V] :
    IsAdmissible F B ρ ↔ finrank F (periodModule F B ρ) = finrank E V := by
  constructor
  · exact IsAdmissible.finrank_eq ρ
  · intro h
    refine ⟨periodComparison_injective ρ, ?_⟩
    have b := finBasisOfFinrankEq F (periodModule F B ρ) h
    have hs := ((Algebra.TensorProduct.basis B (finBasis E V)).is_basis_iff_det.2
      (isUnit_det_of_linearIndependent ρ (finBasis E V) b.linearIndependent)).2
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨1 ⊗ₜ b i, by simp⟩

/-- If `dim V` fixed vectors of `B ⊗ V` are linearly independent over `B`, then `V` is
`B`-admissible. -/
theorem isAdmissible_of_linearIndependent [FiniteDimensional E V] {ι : Type*} [Fintype ι]
    {x : ι → B ⊗[E] V} (hx : ∀ i, x i ∈ periodModule F B ρ) (hli : LinearIndependent B x)
    (hc : Fintype.card ι = finrank E V) : IsAdmissible F B ρ := by
  refine (isAdmissible_iff_finrank_eq ρ).2 (le_antisymm (finrank_periodModule_le ρ) ?_)
  rw [← hc]
  have h : LinearIndependent F x := hli.restrict_scalars' F
  have h' : LinearIndependent F fun i ↦ (⟨x i, hx i⟩ : periodModule F B ρ) :=
    LinearIndependent.of_comp (periodModule F B ρ).subtype h
  exact h'.fintype_card_le_finrank

/-- A finite-dimensional `V` is `B`-admissible if and only if `B ⊗ V` has a `B`-basis of vectors
fixed by `G`. -/
theorem isAdmissible_iff_exists_basis [FiniteDimensional E V] :
    IsAdmissible F B ρ ↔
      ∃ c : Basis (Fin (finrank E V)) B (B ⊗[E] V), ∀ i, c i ∈ periodModule F B ρ := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦
    isAdmissible_of_linearIndependent ρ hc c.linearIndependent (Fintype.card_fin _)⟩
  have b := finBasisOfFinrankEq F (periodModule F B ρ) ((isAdmissible_iff_finrank_eq ρ).1 h)
  refine ⟨(Algebra.TensorProduct.basis B b).map (LinearEquiv.ofBijective _ h), fun i ↦ ?_⟩
  have hc : periodComparison F B ρ (Algebra.TensorProduct.basis B b i) = b i := by simp
  exact (congrArg (· ∈ periodModule F B ρ) hc).mpr (b i).2

variable {V' V'' : Type*} [AddCommGroup V'] [Module E V'] [AddCommGroup V''] [Module E V'']
  {ρ' : Representation E G V'} {ρ'' : Representation E G V''}

omit [IsDomain B] [IsRegularRing E G B] in
variable {ρ} in
/-- The base change of an equivariant map is equivariant for the diagonal actions. -/
theorem periodAction_baseChange {f : V' →ₗ[E] V} (hf : ∀ g v, f (ρ' g v) = ρ g (f v)) (g : G)
    (x : B ⊗[E] V') :
    periodAction B ρ g (f.baseChange B x) = f.baseChange B (periodAction B ρ' g x) := by
  induction x with
  | tmul b v => simp [hf]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {ρ} in
variable (F B) in
/-- The map `D_B(V') → D_B(V)` induced by an equivariant map `V' → V`. -/
noncomputable def periodModuleMap (f : V' →ₗ[E] V) (hf : ∀ g v, f (ρ' g v) = ρ g (f v)) :
    periodModule F B ρ' →ₗ[F] periodModule F B ρ :=
  ((f.baseChange B).restrictScalars F).restrict fun x hx g ↦
    (periodAction_baseChange hf g x).trans (congrArg _ (hx g))

section LeftExact

omit [IsDomain B] [IsRegularRing E G B] [Algebra.IsInvariant F B G]

variable {i : V' →ₗ[E] V} {q : V →ₗ[E] V''}

/-- If `V' → V` is injective, then so is `D_B(V') → D_B(V)`. -/
theorem periodModuleMap_injective (hi : Function.Injective i)
    (hiρ : ∀ g v, i (ρ' g v) = ρ g (i v)) : Function.Injective (periodModuleMap F B i hiρ) :=
  fun _ _ h ↦ Subtype.ext
    (Module.Flat.lTensor_preserves_injective_linearMap (M := B) i hi (congrArg Subtype.val h))

/-- If `0 → V' → V → V''` is exact, then `D_B(V') → D_B(V) → D_B(V'')` is exact at `D_B(V)`. -/
theorem exact_periodModuleMap (hi : Function.Injective i) (hiq : Function.Exact i q)
    (hiρ : ∀ g v, i (ρ' g v) = ρ g (i v)) (hqρ : ∀ g v, q (ρ g v) = ρ'' g (q v)) :
    Function.Exact (periodModuleMap F B i hiρ) (periodModuleMap F B q hqρ) := by
  refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact B hiq (x : B ⊗[E] V)).1 (congrArg Subtype.val hx)
    refine ⟨⟨y, fun g ↦ Module.Flat.lTensor_preserves_injective_linearMap (M := B) i hi ?_⟩,
      Subtype.ext hy⟩
    exact (periodAction_baseChange hiρ g y).symm.trans
      ((congrArg _ hy).trans ((x.2 g).trans hy.symm))
  · rintro ⟨y, rfl⟩
    exact Subtype.ext ((Module.Flat.lTensor_exact B hiq _).2 ⟨y, rfl⟩)

end LeftExact

/-- **Subrepresentations and quotients of admissible representations are admissible.** Let
`0 → V' → V → V'' → 0` be an exact sequence of representations, with `V` finite-dimensional and
`B`-admissible. Then `V'` and `V''` are `B`-admissible, and `D_B(V) → D_B(V'')` is surjective. With
`periodModuleMap_injective` and `exact_periodModuleMap`, this says that
`0 → D_B(V') → D_B(V) → D_B(V'') → 0` is exact. -/
theorem IsAdmissible.of_exact [FiniteDimensional E V] (h : IsAdmissible F B ρ)
    {i : V' →ₗ[E] V} {q : V →ₗ[E] V''} (hi : Function.Injective i) (hq : Function.Surjective q)
    (hiq : Function.Exact i q) (hiρ : ∀ g v, i (ρ' g v) = ρ g (i v))
    (hqρ : ∀ g v, q (ρ g v) = ρ'' g (q v)) :
    IsAdmissible F B ρ' ∧ IsAdmissible F B ρ'' ∧
      Function.Surjective (periodModuleMap F B q hqρ) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective q hq
  set j := periodModuleMap F B i hiρ
  set r := periodModuleMap F B q hqρ
  have hj : Function.Injective j := periodModuleMap_injective ρ hi hiρ
  have hker : LinearMap.ker r = LinearMap.range j :=
    (exact_periodModuleMap ρ hi hiq hiρ hqρ).linearMap_ker_eq
  have h1 := LinearMap.finrank_range_add_finrank_ker (V := periodModule F B ρ)
    (V₂ := periodModule F B ρ'') r
  rw [hker, LinearMap.finrank_range_of_inj hj, (isAdmissible_iff_finrank_eq ρ).1 h] at h1
  have h2 := finrank_periodModule_le (F := F) (B := B) ρ'
  have h3 := finrank_periodModule_le (F := F) (B := B) ρ''
  have h4 := Submodule.finrank_le (LinearMap.range r)
  have h5 := LinearMap.finrank_range_add_finrank_ker q
  rw [hiq.linearMap_ker_eq, LinearMap.finrank_range_of_inj hi, LinearMap.range_eq_top.2 hq,
    finrank_top] at h5
  have h6 : finrank F (LinearMap.range r) = finrank F (periodModule F B ρ'') := by lia
  exact ⟨(isAdmissible_iff_finrank_eq ρ').2 (by lia), (isAdmissible_iff_finrank_eq ρ'').2 (by lia),
    LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
      (V := periodModule F B ρ'') h6)⟩

/-- The tensor product of two `B`-admissible representations is `B`-admissible. -/
theorem IsAdmissible.tprod [FiniteDimensional E V] [FiniteDimensional E V']
    (h : IsAdmissible F B ρ) (h' : IsAdmissible F B ρ') : IsAdmissible F B (ρ.tprod ρ') := by
  obtain ⟨c, hc⟩ := (isAdmissible_iff_exists_basis ρ).1 h
  obtain ⟨c', hc'⟩ := (isAdmissible_iff_exists_basis ρ').1 h'
  let e := (TensorProduct.AlgebraTensorModule.distribBaseChange E B V V').symm
  have he (g : G) (x : B ⊗[E] V) (y : B ⊗[E] V') : periodAction B (ρ.tprod ρ') g (e (x ⊗ₜ y)) =
      e (periodAction B ρ g x ⊗ₜ periodAction B ρ' g y) := by
    induction x with
    | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | tmul a v =>
      induction y with
      | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul a' v' => simp [e, smul_mul']
  refine isAdmissible_of_linearIndependent _ (x := (c.tensorProduct c').map e) (fun ⟨i, i'⟩ g ↦ ?_)
    (Basis.linearIndependent _) ?_
  · rw [Basis.map_apply, Basis.tensorProduct_apply, he, hc i g, hc' i' g]
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finrank_tensorProduct]

/-- The dual of a `B`-admissible representation is `B`-admissible. -/
theorem IsAdmissible.dual [FiniteDimensional E V] (h : IsAdmissible F B ρ) :
    IsAdmissible F B ρ.dual := by
  obtain ⟨c, hc⟩ := (isAdmissible_iff_exists_basis ρ).1 h
  let e := (TensorProduct.isBaseChange E V B).toDualBaseChange
  have hb (a : B) (f : Dual E V) (b : B) (v : V) :
      e (a ⊗ₜ f) (b ⊗ₜ v) = b * (a * algebraMap E B (f v)) := by
    have h1 : b ⊗ₜ[E] v = b • TensorProduct.mk E B V 1 v := by simp [TensorProduct.smul_tmul']
    rw [h1, map_smul, smul_eq_mul]
    exact congrArg (b * ·) (IsBaseChange.toDualBaseChange_tmul _ a f v)
  have he (g : G) (y : B ⊗[E] Dual E V) (x : B ⊗[E] V) :
      e (periodAction B ρ.dual g y) (periodAction B ρ g x) = g • e y x := by
    induction y with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
    | tmul a f =>
      induction x with
      | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
      | tmul b v =>
        have hf : f (ρ g⁻¹ (ρ g v)) = f v := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        have hg : g • algebraMap E B (f v) = algebraMap E B (f v) := smul_algebraMap g _
        rw [periodAction_tmul, periodAction_tmul, hb, hb, smul_mul', smul_mul', hg]
        exact congrArg (fun z ↦ g • b * (g • a * algebraMap E B z)) hf
  refine isAdmissible_of_linearIndependent _ (x := c.dualBasis.map e.symm) (fun i g ↦ ?_)
    (Basis.linearIndependent _) ((Fintype.card_fin _).trans Subspace.dual_finrank_eq.symm)
  refine e.injective (c.ext fun k ↦ ?_)
  have h1 := he g (e.symm (c.dualBasis i)) (c k)
  rw [hc k g] at h1
  rw [Basis.map_apply, h1, e.apply_symm_apply]
  by_cases hik : k = i <;> simp [hik]

end TruthMines.Core.NumberTheory.PadicHodge
