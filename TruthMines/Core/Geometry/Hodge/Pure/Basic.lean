module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Pure rational Hodge structures

The indexing is by the first Hodge index. The second index is determined by the
weight. We use projectors on the actual scalar extension from ℚ to ℂ. In
particular, stability of a rational subspace is a condition on its entire
complexification. The projectors are not required to descend to ℚ.

The complexification lemmas below record the scalar extension facts used in the
construction of the Hodge coniveau filtration and in its strictness theorem.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate TensorProduct
open LinearMap

namespace TruthMines.Core.Geometry.Hodge

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

/-- Complex conjugation fixing the underlying rational space. -/
def conjugation : (ℂ ⊗[ℚ] V) →ₗ[ℚ] (ℂ ⊗[ℚ] V) :=
  TensorProduct.map
    ({ toFun := conj
       map_add' := map_add _
       map_smul' := fun r z => map_rat_smul (starRingEnd ℂ) r z } : ℂ →ₗ[ℚ] ℂ)
    LinearMap.id

@[simp]
theorem conjugation_tmul (a : ℂ) (x : V) :
    conjugation (a ⊗ₜ[ℚ] x) = conj a ⊗ₜ[ℚ] x := rfl

@[simp]
theorem conjugation_smul (a : ℂ) (z : ℂ ⊗[ℚ] V) :
    conjugation (a • z) = conj a • conjugation z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp only [TensorProduct.smul_tmul', smul_eq_mul, conjugation_tmul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

@[simp]
theorem conjugation_conjugation (z : ℂ ⊗[ℚ] V) :
    conjugation (conjugation z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add z z' hz hz' => simp [hz, hz']

theorem complexification_induction {W : Submodule ℚ V} {P : (ℂ ⊗[ℚ] V) → Prop}
    {z : ℂ ⊗[ℚ] V} (hz : z ∈ W.baseChange ℂ)
    (pure : ∀ (a : ℂ) (x : V), x ∈ W → P (a ⊗ₜ[ℚ] x))
    (add : ∀ x y, P x → P y → P (x + y)) : P z := by
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    rw [baseChange_tmul]
    exact pure a x x.property
  | add u v hu hv =>
    rw [map_add]
    exact add _ _ hu hv

theorem conjugation_mem {W : Submodule ℚ V} {z : ℂ ⊗[ℚ] V}
    (hz : z ∈ W.baseChange ℂ) : conjugation z ∈ W.baseChange ℂ := by
  refine complexification_induction (P := fun u => conjugation u ∈ W.baseChange ℂ) hz ?_ ?_
  · intro a x hx
    exact Submodule.tmul_mem_baseChange_of_mem (conj a) hx
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem complexification_ker (f : V →ₗ[ℚ] U) :
    f.ker.baseChange ℂ = (f.baseChange ℂ).ker :=
  (Module.Flat.ker_lTensor_eq ℂ ℂ f).symm

theorem complexification_range (f : V →ₗ[ℚ] U) :
    f.range.baseChange ℂ = (f.baseChange ℂ).range := by
  apply le_antisymm
  · intro z hz
    refine complexification_induction (P := fun u => u ∈ (f.baseChange ℂ).range) hz ?_ ?_
    · intro a y hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨a ⊗ₜ[ℚ] x, baseChange_tmul _ _ _⟩
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      rw [baseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem a (mem_range_self _ _)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy

theorem complexification_map (f : V →ₗ[ℚ] U) (W : Submodule ℚ V) :
    (W.map f).baseChange ℂ = (W.baseChange ℂ).map (f.baseChange ℂ) := by
  calc
    _ = (range (f ∘ₗ W.subtype)).baseChange ℂ := by rw [range_comp, Submodule.range_subtype]
    _ = _ := by rw [complexification_range, baseChange_comp, range_comp]; rfl

theorem complexification_comap (f : V →ₗ[ℚ] U) (W : Submodule ℚ U) :
    (W.comap f).baseChange ℂ = (W.baseChange ℂ).comap (f.baseChange ℂ) := by
  calc
    _ = (ker (W.mkQ ∘ₗ f)).baseChange ℂ := by rw [ker_comp, Submodule.ker_mkQ]
    _ = _ := by
      rw [complexification_ker, baseChange_comp, ker_comp, ← complexification_ker,
        Submodule.ker_mkQ]

theorem complexification_inf (W W' : Submodule ℚ V) :
    (W ⊓ W').baseChange ℂ = W.baseChange ℂ ⊓ W'.baseChange ℂ := by
  calc
    _ = ((W'.comap W.subtype).map W.subtype).baseChange ℂ := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
    _ = _ := by rw [complexification_map, complexification_comap, Submodule.map_comap_eq]; rfl

theorem complexification_iSup {ι : Sort*} (F : ι → Submodule ℚ V) :
    (⨆ i, F i).baseChange ℂ = ⨆ i, (F i).baseChange ℂ := by
  apply le_antisymm
  · intro z hz
    refine complexification_induction (P := fun u => u ∈ ⨆ i, (F i).baseChange ℂ) hz ?_ ?_
    · intro a x hx
      refine Submodule.iSup_induction F
        (motive := fun v => a ⊗ₜ[ℚ] v ∈ ⨆ i, (F i).baseChange ℂ) hx ?_ ?_ ?_
      · exact fun i _ hy => Submodule.mem_iSup_of_mem i
          (Submodule.tmul_mem_baseChange_of_mem a hy)
      · simp
      · intro y z hy hz
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ hy hz
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  · exact iSup_le fun i => Submodule.baseChange_mono ℂ (le_iSup F i)

theorem complexification_sup (W W' : Submodule ℚ V) :
    (W ⊔ W').baseChange ℂ = W.baseChange ℂ ⊔ W'.baseChange ℂ := by
  apply le_antisymm
  · intro z hz
    refine complexification_induction (P := fun u => u ∈ W.baseChange ℂ ⊔ W'.baseChange ℂ) hz ?_ ?_
    · intro a x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem_sup (Submodule.tmul_mem_baseChange_of_mem a hy)
        (Submodule.tmul_mem_baseChange_of_mem a hz)
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  · exact sup_le (Submodule.baseChange_mono ℂ le_sup_left)
      (Submodule.baseChange_mono ℂ le_sup_right)

theorem one_tmul_eq_zero {x : V} : (1 : ℂ) ⊗ₜ[ℚ] x = 0 ↔ x = 0 :=
  Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ V x

/-- A pure rational Hodge structure of weight `w`. -/
structure PureHodge (V : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (w : ℤ) where
  /-- Projection to type `(p, w - p)`. -/
  proj : ℤ → Module.End ℂ (ℂ ⊗[ℚ] V)
  /-- A finite family of the projections sums to the identity. -/
  decompose : ∃ s : Finset ℤ, ∀ z, ∑ p ∈ s, proj p z = z
  /-- The projections are pairwise orthogonal idempotents in the endomorphism algebra. -/
  proj_proj : ∀ p q z, proj p (proj q z) = if p = q then proj q z else 0
  /-- The rational real structure exchanges the two indices. -/
  conj_proj : ∀ p z, conjugation (proj p z) = proj (w - p) (conjugation z)

namespace PureHodge

variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] {w : ℤ}
variable (H : PureHodge V w) (K : PureHodge U w)

/-- Rational subspace whose scalar extension is stable under every Hodge projection. -/
def IsSub (W : Submodule ℚ V) : Prop :=
  ∀ p z, z ∈ W.baseChange ℂ → H.proj p z ∈ W.baseChange ℂ

/-- A rational linear map that preserves all bidegrees after complexification. -/
def IsMorphism (f : V →ₗ[ℚ] U) : Prop :=
  ∀ p z, (f.baseChange ℂ) (H.proj p z) = K.proj p (f.baseChange ℂ z)

theorem eq_zero_of_proj_eq_zero {z : ℂ ⊗[ℚ] V} (hz : ∀ p, H.proj p z = 0) : z = 0 := by
  obtain ⟨s, hs⟩ := H.decompose
  exact (hs z).symm.trans (Finset.sum_eq_zero fun p _ => hz p)

theorem proj_eq_self_of_others_zero (p : ℤ) {z : ℂ ⊗[ℚ] V}
    (hz : ∀ q, q ≠ p → H.proj q z = 0) : H.proj p z = z := by
  apply sub_eq_zero.mp
  apply H.eq_zero_of_proj_eq_zero
  intro q
  rw [map_sub, H.proj_proj]
  split
  · next h => rw [h, sub_self]
  · next h => rw [hz q h, sub_zero]

theorem finite_support : {p | H.proj p ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := H.decompose
  apply s.finite_toSet.subset
  intro p hp
  by_contra h
  apply hp
  apply LinearMap.ext
  intro z
  have hz := congrArg (H.proj p) (hs z)
  rw [map_sum] at hz
  refine hz.symm.trans (Finset.sum_eq_zero fun q hq => ?_)
  have hpq : p ≠ q := by
    rintro rfl
    exact h hq
  simp [H.proj_proj, hpq]

theorem isSub_top (H : PureHodge V w) : H.IsSub ⊤ := by
  intro p z _
  rw [Submodule.baseChange_top]
  exact Submodule.mem_top

variable {H K} {W W' : Submodule ℚ V} {f : V →ₗ[ℚ] U}

theorem IsSub.inf (h : H.IsSub W) (h' : H.IsSub W') : H.IsSub (W ⊓ W') := by
  intro p z hz
  rw [complexification_inf] at hz ⊢
  exact ⟨h p z hz.1, h' p z hz.2⟩

theorem IsMorphism.ker (hf : H.IsMorphism K f) : H.IsSub f.ker := by
  intro p z hz
  rw [complexification_ker, mem_ker] at hz ⊢
  rw [hf, hz, map_zero]

theorem IsMorphism.map (hf : H.IsMorphism K f) (h : H.IsSub W) : K.IsSub (W.map f) := by
  intro p z hz
  rw [complexification_map] at hz ⊢
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨_, h p x hx, hf p x⟩

theorem IsMorphism.comap (hf : H.IsMorphism K f) {L : Submodule ℚ U} (h : K.IsSub L) :
    H.IsSub (L.comap f) := by
  intro p z hz
  rw [complexification_comap, Submodule.mem_comap] at hz ⊢
  rw [hf]
  exact h p _ hz

theorem IsMorphism.range (hf : H.IsMorphism K f) : K.IsSub f.range := by
  intro p z hz
  rw [complexification_range] at hz ⊢
  obtain ⟨x, rfl⟩ := hz
  exact ⟨_, hf p x⟩

end PureHodge

end TruthMines.Core.Geometry.Hodge
