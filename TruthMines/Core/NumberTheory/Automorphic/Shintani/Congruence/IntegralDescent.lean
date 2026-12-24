/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.FinitePlaces
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
Integral Galois descent for stable lattices over genuine unramified completed integers.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open Matrix NumberField Set Function MulAction IsLocalRing
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.IntegralDescent
variable {k l ι : Type*} [Field k] [Field l] [Algebra k l] [Fintype ι] [DecidableEq ι]

/-- The actual matrix of distinct field embeddings on a basis is
invertible, by linear independence of algebra homomorphisms. -/
theorem isUnit_embeddingMatrix (b : Module.Basis ι k l)
    (f : ι → l →ₐ[k] l) (hf : Injective f) :
    IsUnit (Matrix.of (fun i j => f i (b j))) := by
  have h := (linearIndependent_algHom_toLinearMap k l l).comp f hf
  let E : (l →ₗ[k] l) ≃ₗ[l] (ι → l) := (b.constr l).symm
  have h' := h.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  change LinearIndependent l (fun i j => f i (b j)) at h'
  exact h' 

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

set_option maxHeartbeats 600000 in
/-- The separability identity on actual unramified completed integers.
It is stronger than a trace-one scalar: it separates all the distinct
Galois translates and supplies integral descent coefficients. -/
theorem exists_integral_descent_coefficients
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let D := MulAction.stabilizer Gal(L/K) (Place.fin w)
    letI := Fintype.ofFinite D
    ∃ z c : D → integers w.place.Completion,
      ∀ g : D, ∑ i : D, c i * actualIntegerFrobHom hw g (z i) =
        if g=1 then 1 else 0 := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let W := integers w.place.Completion
  let k := res v.place.Completion
  let l := res w.place.Completion
  let D := MulAction.stabilizer Gal(L/K) (Place.fin w)
  let : Fintype D := Fintype.ofFinite _
  let : Fintype k := Fintype.ofFinite _
  let : Finite l := inferInstanceAs (Finite (res w.place.Completion))
  let : Module.Finite k l := Module.Finite.of_finite
  let : Algebra.IsAlgebraic k l := Algebra.IsAlgebraic.of_finite k l
  let : IsGalois k l := inferInstance
  let e := MulEquiv.ofBijective (actualResidueFrobHom hw) (actualResidueFrobHom_bijective hw he)
  let b := (IsGalois.normalBasis k l).reindex e.toEquiv.symm
  have hz' (i : D) : ∃ z : W, residue _ z = b i := residue_surjective _
  choose z hz using hz'
  let M : Matrix D D W := fun g i => actualIntegerFrobHom hw g (z i)
  have hres : M.map (residue W : W →+* l) = fun g i => actualResidueFrobHom hw g (b i) := by
    ext g i
    change residue _ (actualIntegerFrobHom hw g (z i)) = _
    rw [←hz i]
    rfl
  have hinj : Injective (fun g : D => (actualResidueFrobHom hw g).toAlgHom) :=
    AlgEquiv.coe_toAlgHom_injective.comp (actualResidueFrobHom_bijective hw he).1
  have hunit : IsUnit (M.map (residue W : W →+* l)) := by
    rw [hres]
    exact isUnit_embeddingMatrix b _ hinj
  have hd : IsUnit M.det := by
    have hd' := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    change IsUnit ((residue W).mapMatrix M).det at hd'
    rw [← RingHom.map_det (residue W : W →+* l)] at hd'
    exact (IsLocalRing.residue_ne_zero_iff_isUnit M.det).mp hd'.ne_zero
  obtain ⟨U,hU⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hd
  let t : D → W := fun g => if g=1 then 1 else 0
  let c : D → W := U.inv *ᵥ t
  have hvec : M *ᵥ c = t := by
    rw [←hU]
    change U.val *ᵥ (U.inv *ᵥ t) = t
    rw [Matrix.mulVec_mulVec,U.val_inv,Matrix.one_mulVec]
  refine ⟨z,c,fun g => ?_⟩
  have hg := congrFun hvec g
  change (∑ i : D, M g i*c i) = _ at hg
  simpa [M,t,mul_comm] using hg


section FixedSpan
variable (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
local notation "D" => MulAction.stabilizer Gal(L/K) (Place.fin w)
local notation "W" => integers w.place.Completion

/-- Componentwise action of the actual decomposition group on the
native completion vector space. -/
def localVectorAction (n : ℕ) (g : D) (x : Fin n → w.place.Completion) :
    Fin n → w.place.Completion :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  fun i => Place.stabilizerEquiv hw g (x i)

@[simp] theorem localVectorAction_one (n : ℕ) (x : Fin n → w.place.Completion) :
    localVectorAction hw n 1 x = x := by
  let := Place.mapAlgebra (algebraMap K L) hw
  funext i
  change Place.stabilizerEquiv hw (1:D) (x i) = _
  rw [map_one,AlgEquiv.one_apply]

theorem localVectorAction_mul (n : ℕ) (g h : D) (x : Fin n → w.place.Completion) :
    localVectorAction hw n g (localVectorAction hw n h x) = localVectorAction hw n (g*h) x := by
  let := Place.mapAlgebra (algebraMap K L) hw
  funext i
  change Place.stabilizerEquiv hw g (Place.stabilizerEquiv hw h (x i)) = Place.stabilizerEquiv hw (g*h) (x i)
  rw [map_mul]
  rfl

theorem localVectorAction_sum (n : ℕ) {ι : Type*} (g : D) (s : Finset ι)
    (x : ι → Fin n → w.place.Completion) :
    localVectorAction hw n g (∑ i ∈ s, x i) = ∑ i ∈ s, localVectorAction hw n g (x i) := by
  funext j
  simp [localVectorAction,Finset.sum_apply,map_sum]

theorem localVectorAction_smul (n : ℕ) (g : D) (a : W) (x : Fin n → w.place.Completion) :
    localVectorAction hw n g (a • x) =
      (letI := Place.mapAlgebra (algebraMap K L) hw; actualIntegerFrobHom hw g a) •
      localVectorAction hw n g x := by
  let := Place.mapAlgebra (algebraMap K L) hw
  funext i
  change Place.map g.val.toRingHom (Place.stabilizer_comap g) (a.val * x i) =
      (actualIntegerFrobHom hw g a).val * Place.map g.val.toRingHom (Place.stabilizer_comap g) (x i)
  rw [map_mul]
  rfl

/-- Full integral descent of stable submodules: every stable submodule
of the actual completion vector space is generated over the extension
integers by its genuinely fixed vectors. -/
theorem stableSubmodule_span_fixed (he : w.relE (algebraMap K L) = 1) (n : ℕ)
    (Λ : Submodule W (Fin n → w.place.Completion))
    (hstable : ∀ (g : D) (x : Fin n → w.place.Completion), x ∈ Λ →
      localVectorAction hw n g x ∈ Λ) :
    Submodule.span W {x | x ∈ Λ ∧ ∀ g : D, localVectorAction hw n g x=x} = Λ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : Fintype D := Fintype.ofFinite _
  obtain ⟨z,c,hc⟩ := exists_integral_descent_coefficients hw he
  apply le_antisymm
  · exact Submodule.span_le.mpr fun x hx => hx.1
  · intro x hx
    let y (i : D) : Fin n → w.place.Completion :=
      ∑ g : D, localVectorAction hw n g (z i • x)
    have hy (i : D) : y i ∈ Λ ∧ ∀ h : D, localVectorAction hw n h (y i) = y i := by
      constructor
      · exact Submodule.sum_mem Λ fun g _ => hstable g _ (Λ.smul_mem (z i) hx)
      · intro h
        unfold y
        rw [localVectorAction_sum]
        simp only [localVectorAction_mul]
        exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)
    have heq : x = ∑ i : D,c i • y i := by
      symm
      calc
        _ = ∑ i : D, ∑ g : D, c i • (actualIntegerFrobHom hw g (z i) •
            localVectorAction hw n g x) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [y,Finset.smul_sum,localVectorAction_smul]
        _ = ∑ g : D, ∑ i : D, c i • (actualIntegerFrobHom hw g (z i) •
            localVectorAction hw n g x) := Finset.sum_comm
        _ = ∑ g : D, (∑ i : D, c i * actualIntegerFrobHom hw g (z i)) •
            localVectorAction hw n g x := by
          apply Finset.sum_congr rfl
          intro g _
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl (fun i _ => (mul_smul _ _ _).symm)
        _ = x := by
          simp_rw [hc]
          rw [Finset.sum_eq_single (1:D)]
          · simp [localVectorAction_one]
          · intro g _ hg
            simp [hg]
          · simp
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hy i))

/-- The fixed vectors are exactly those obtained from the base completion. -/
theorem fixedVector_iff (n : ℕ) (x : Fin n → w.place.Completion) :
    (∀ g : D, localVectorAction hw n g x = x) ↔
      ∃ y : Fin n → v.place.Completion,
        ∀ i, Place.map (algebraMap K L) hw (y i) = x i := by
  constructor
  · intro h
    have hex (i : Fin n) : ∃ y : v.place.Completion,
        Place.map (algebraMap K L) hw y = x i :=
      (Place.mem_range_map hw (x i)).2 (fun g => congrFun (h g) i)
    choose y hy using hex
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩ g
    funext i
    exact (Place.mem_range_map hw (x i)).1 ⟨y i,hy i⟩ g

/-- Every finitely generated stable integral submodule has a basis
given by vectors in the genuine base completion. -/
theorem exists_base_integral_basis (he : w.relE (algebraMap K L) = 1) (n : ℕ)
    (Λ : Submodule W (Fin n → w.place.Completion)) (hfg : Λ.FG)
    (hstable : ∀ (g : D) (x : Fin n → w.place.Completion), x ∈ Λ →
      localVectorAction hw n g x ∈ Λ) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ∃ (r : ℕ) (u : Fin r → Fin n → v.place.Completion),
      LinearIndependent v.place.Completion u ∧
      Submodule.span W (Set.range (fun j i => Place.map (algebraMap K L) hw (u j i))) = Λ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let V := Fin n → v.place.Completion
  let V' := Fin n → w.place.Completion
  let f : V →ₗ[R] V' :=
    { toFun := fun x i => algebraMap v.place.Completion w.place.Completion (x i)
      map_add' := by intro x y; funext i; exact map_add _ _ _
      map_smul' := by
        intro c x
        funext i
        change algebraMap v.place.Completion w.place.Completion (c.val * x i) =
          algebraMap v.place.Completion w.place.Completion c.val *
            algebraMap v.place.Completion w.place.Completion (x i)
        exact map_mul _ _ _ }
  let S := {x : V' | x ∈ Λ ∧ ∀ g : D, localVectorAction hw n g x=x}
  have hS : Submodule.span W S = Λ := stableSubmodule_span_fixed hw he n Λ hstable
  obtain ⟨t,ht,hte⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp (hS ▸ hfg)
  have hex (x : t) : ∃ y : V, f y = x.val := by
    obtain ⟨y,hy⟩ := (fixedVector_iff hw n x.val).mp (ht x.prop).2
    exact ⟨y,funext hy⟩
  choose y hy using hex
  let M : Submodule R V := Submodule.span R (Set.range y)
  let : Module.Finite R M := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range _))
  obtain ⟨r,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=R) (M:=M)
  let u : Fin r → V := M.subtype ∘ b
  have hlinR : LinearIndependent R u :=
    b.linearIndependent.map' M.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hlin := (LinearIndependent.iff_fractionRing R v.place.Completion).mp hlinR
  refine ⟨r,u,hlin,?_⟩
  have hu : Submodule.span R (Set.range u) = M := by
    change Submodule.span R (Set.range (M.subtype ∘ b)) = _
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hh : Submodule.span R (Set.range (f ∘ u)) = Submodule.span R (Set.range (f ∘ y)) := by
    calc
      _ = (Submodule.span R (Set.range u)).map f := by rw [Submodule.map_span,Set.range_comp]
      _ = M.map f := congrArg (fun N => N.map f) hu
      _ = _ := by
        change (Submodule.span R (Set.range y)).map f = _
        rw [Submodule.map_span, Set.range_comp]
  have hh' := congrArg (fun N : Submodule R V' => Submodule.span W (N : Set V')) hh
  rw [Submodule.span_span_of_tower R W,Submodule.span_span_of_tower R W] at hh'
  have hfy : Set.range (f ∘ y) = (t : Set V') := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      simp [Function.comp_apply,hy]
    · intro hx
      exact ⟨⟨x,hx⟩,hy ⟨x,hx⟩⟩
  change Submodule.span W (Set.range (f ∘ u)) = Λ
  rw [hh',hfy,←hte,hS]

/-- Descent of actual full-rank integral lattices to a native invertible
matrix over the base completion. -/
theorem exists_descended_GL (he : w.relE (algebraMap K L) = 1) (n : ℕ)
    (Λ : Submodule W (Fin n → w.place.Completion)) (hfg : Λ.FG)
    (hfull : Submodule.span w.place.Completion (Λ : Set (Fin n → w.place.Completion)) = ⊤)
    (hstable : ∀ (g : D) (x : Fin n → w.place.Completion), x ∈ Λ →
      localVectorAction hw n g x ∈ Λ) :
    ∃ a : GeneralLinearGroup (Fin n) v.place.Completion,
      Submodule.span W (Set.range (fun j i => Place.map (algebraMap K L) hw (a.val i j))) = Λ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  obtain ⟨r,u,hlin,hspan⟩ := exists_base_integral_basis hw he n Λ hfg hstable
  let u' : Fin r → Fin n → w.place.Completion := fun j i => algebraMap v.place.Completion w.place.Completion (u j i)
  have hlin' : LinearIndependent w.place.Completion u' :=
    linearIndependent_algebraMap_comp_iff.mpr hlin
  have hspan' : Submodule.span w.place.Completion (Set.range u') = ⊤ := by
    rw [← hspan,Submodule.span_span_of_tower W w.place.Completion] at hfull
    exact hfull
  let b := Module.Basis.mk hlin' hspan'.ge
  have hr : r=n := by
    simpa using (Module.finrank_eq_card_basis b).symm
  subst r
  let A : Matrix (Fin n) (Fin n) v.place.Completion := Matrix.of fun i j => u j i
  have hA : IsUnit A := Matrix.linearIndependent_col_iff_isUnit.mp hlin
  obtain ⟨a,ha⟩ := hA
  refine ⟨a,?_⟩
  rw [ha]
  exact hspan

end FixedSpan

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.IntegralDescent
