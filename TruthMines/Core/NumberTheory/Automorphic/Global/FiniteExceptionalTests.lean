/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.FiniteWhittakerMultiplier

/-! Simultaneous finite exceptional-place tests on actual adelic cusp functions. -/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix NumberField Topology
open scoped BigOperators
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "F[" v "]" => Place.Completion (Place.fin v)

/-- On the identity of the mirabolic subgroup its block extension has the
normalization of the original compact test, without an arbitrary phase. -/
@[simp] theorem finiteWhittakerTestMultiplier_one (v : FinPlace K)
    (f : Gn n F[v] → ℂ) : finiteWhittakerTestMultiplier v f 1 = f 1 := by
  let e : mirabolicSubgroup (n + 1) F[v] := 1
  have hA : Whittaker.mirabolicTopLeft e = 1 := by
    apply Units.ext
    ext i j
    change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F[v]) i.castSucc j.castSucc =
      (1 : Matrix (Fin n) (Fin n) F[v]) i j
    simp [Matrix.one_apply]
  let b := (Whittaker.mirabolic_eq_column_mul_levi e).choose
  have hcol : Whittaker.mirabolicColumn n F[v] (Multiplicative.ofAdd b) = 1 := by
    have h := (Whittaker.mirabolic_eq_column_mul_levi e).choose_spec
    change e = Whittaker.mirabolicColumn n F[v] (Multiplicative.ofAdd b) *
      Whittaker.mirabolicLevi n F[v] (Whittaker.mirabolicTopLeft e) at h
    rw [hA, map_one, mul_one] at h
    exact h.symm
  have hu : Whittaker.mirabolicColumnUnipotent n F[v] (Multiplicative.ofAdd b) = 1 :=
    Subtype.ext (congrArg (fun t : mirabolicSubgroup (n + 1) F[v] => t.val) hcol)
  change (Whittaker.upperUnipotentWhittakerCharacter v (n + 1)
      (Whittaker.mirabolicColumnUnipotent n F[v] (Multiplicative.ofAdd b))).val *
    f (Whittaker.mirabolicTopLeft e) = _
  rw [hu, map_one, Units.val_one, one_mul, hA]

open Classical in
/-- A finite collection of possibly distinct exceptional places is handled
by a *single* vector. Its Whittaker function on every selected mirabolic
slice factors simultaneously, uniformly in the adelic argument outside the
finite set. No restricted tensor factorization is assumed. -/
theorem exists_finsetWhittakerMultiplier
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (AdelicGL (n + 1) K) V)
    (i : V →ₗ[ℂ] cuspidalFunctionSubmodule (n + 1) K)
    (hi : ∀ g w, i (ρ g w) = cuspidalRightAction (n + 1) K g (i w))
    (s : Finset (FinPlace K))
    (hρ : ∀ v ∈ s, IsSmooth (ρ.comp (placeGLEmbed (n + 1) (Place.fin v))))
    (x : V) (f : (v : FinPlace K) → Gn n F[v] → ℂ)
    (hf : ∀ v ∈ s, Whittaker.IsMirabolicCompactTest v (f v)) :
    ∃ w : V, ∀ (q : mirabolicSubgroup (n + 1) (Adele K)) (p : AdelicGL (n + 1) K),
      (∀ v ∈ s, adelicGLEval (n + 1) (Place.fin v) p = 1) →
        globalWhittakerCoeff (i w).val (adelicGLOnFinset q.val (s.image Place.fin) * p) =
          (∏ v ∈ s, finiteWhittakerTestMultiplier v (f v)
            ⟨_, mem_mirabolicSubgroup_iff_local.mp q.prop (Place.fin v)⟩) *
            globalWhittakerCoeff (i x).val p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨x, fun q p _ => by simp⟩
  | @insert v s hv ih =>
    obtain ⟨y, hy⟩ := ih (fun a ha => hρ a (Finset.mem_insert_of_mem ha))
      (fun a ha => hf a (Finset.mem_insert_of_mem ha))
    obtain ⟨w, _, hw⟩ := exists_finiteWhittakerMultiplier_in_orbitSpan v ρ i hi
      (hρ v (Finset.mem_insert_self v s)) y (f v) (hf v (Finset.mem_insert_self v s))
    refine ⟨w, fun q p hp => ?_⟩
    have hv' : Place.fin v ∉ s.image Place.fin := by
      simpa using hv
    let qv : mirabolicSubgroup (n + 1) F[v] :=
      ⟨_, mem_mirabolicSubgroup_iff_local.mp q.prop (Place.fin v)⟩
    have haway : adelicGLEval (n + 1) (Place.fin v)
        (adelicGLOnFinset q.val (s.image Place.fin) * p) = 1 := by
      rw [map_mul, adelicGLEval_onFinset, ite_eq_right hv', one_mul]
      exact hp v (Finset.mem_insert_self v s)
    rw [Finset.image_insert, adelicGLOnFinset_insert _ _ _ hv', mul_assoc,
      hw qv _ haway, hy q p (fun a ha => hp a (Finset.mem_insert_of_mem ha)),
      Finset.prod_insert hv, mul_assoc]

open Classical in
/-- In two given realizations, prescribing the same normalized compact tests
at finitely many places produces common Whittaker values on all mirabolic
matrices supported there, including value one at the identity. -/
theorem exists_shared_finsetWhittaker_slice
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (s : Finset (FinPlace K))
    (ρ : Representation ℂ (AdelicGL (n + 1) K) V)
    (τ : Representation ℂ (AdelicGL (n + 1) K) W)
    (i : V →ₗ[ℂ] cuspidalFunctionSubmodule (n + 1) K)
    (j : W →ₗ[ℂ] cuspidalFunctionSubmodule (n + 1) K)
    (hi : ∀ g w, i (ρ g w) = cuspidalRightAction (n + 1) K g (i w))
    (hj : ∀ g w, j (τ g w) = cuspidalRightAction (n + 1) K g (j w))
    (hρ : ∀ v ∈ s, IsSmooth (ρ.comp (placeGLEmbed (n + 1) (Place.fin v))))
    (hτ : ∀ v ∈ s, IsSmooth (τ.comp (placeGLEmbed (n + 1) (Place.fin v))))
    (x : V) (y : W) (hx : globalWhittakerCoeff (i x).val 1 = 1)
    (hy : globalWhittakerCoeff (j y).val 1 = 1) :
    ∃ w z, globalWhittakerCoeff (i w).val 1 = 1 ∧ globalWhittakerCoeff (j z).val 1 = 1 ∧
      ∀ q : mirabolicSubgroup (n + 1) (Adele K),
        globalWhittakerCoeff (i w).val (adelicGLOnFinset q.val (s.image Place.fin)) =
          globalWhittakerCoeff (j z).val (adelicGLOnFinset q.val (s.image Place.fin)) := by
  classical
  choose f hf h1 using fun v : FinPlace K => Whittaker.exists_mirabolicCompactTest_at_identity v n
  obtain ⟨w, hw⟩ := exists_finsetWhittakerMultiplier ρ i hi s hρ x f (fun v _ => hf v)
  obtain ⟨z, hz⟩ := exists_finsetWhittakerMultiplier τ j hj s hτ y f (fun v _ => hf v)
  have hoff (v : FinPlace K) (_ : v ∈ s) : adelicGLEval (n + 1) (Place.fin v) 1 = 1 :=
    map_one _
  have same (q : mirabolicSubgroup (n + 1) (Adele K)) := (hw q 1 hoff).trans
    (by simpa only [hx, hy] using (hz q 1 hoff).symm)
  have he : adelicGLOnFinset (1 : AdelicGL (n + 1) K) (s.image Place.fin) = 1 := by
    apply (adelicGLRestrictedProductEquiv (n + 1) K).injective
    apply Subtype.ext
    funext v
    change adelicGLEval (n + 1) v (adelicGLOnFinset 1 _) = adelicGLEval (n + 1) v 1
    simp [adelicGLEval_onFinset]
  have hloc (v : FinPlace K) : (⟨_, mem_mirabolicSubgroup_iff_local.mp
      (1 : mirabolicSubgroup (n + 1) (Adele K)).prop (Place.fin v)⟩ :
        mirabolicSubgroup (n + 1) F[v]) = 1 := Subtype.ext (map_one _)
  have hw1 := hw 1 1 hoff
  simp only [OneMemClass.coe_one, he, mul_one, hx] at hw1
  have hwone : globalWhittakerCoeff (i w).val 1 = 1 := by
    rw [hw1]
    apply Finset.prod_eq_one
    intro v _
    exact (congrArg (finiteWhittakerTestMultiplier v (f v)) (hloc v)).trans
      ((finiteWhittakerTestMultiplier_one v (f v)).trans (h1 v))
  refine ⟨w, z, hwone, ?_, fun q => by simpa only [mul_one] using same q⟩
  have hboth := same 1
  simpa only [OneMemClass.coe_one, he, mul_one, hwone] using hboth.symm

end TruthMines.Core.NumberTheory.Automorphic.Global
