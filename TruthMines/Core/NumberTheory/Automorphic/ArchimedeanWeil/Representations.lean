/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil.WeilGroup

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Classification of Irreducible and Semisimple Continuous Finite-Dimensional Complex Representations of `W_ℂ` and `W_ℝ`

This module defines continuity and boundedness for `Representation ℂ G V`, constructs
the canonical representations `χ_{n, t}` of `W_ℂ`, `η̃_{δ, t}` and `I(n, t)` of `W_ℝ`,
and proves the classification of irreducible and semisimple continuous
finite-dimensional complex representations (along with multiset Langlands parameter
bijections and non-semisimple counterexamples) following:

* A. W. Knapp, *Local Langlands Correspondence: The Archimedean Case*,
  Proc. Sympos. Pure Math. 55, Part 2 (1994), §2–§4.
* J. Tate, *Number Theoretic Background*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §2.2 & §3.
-/

@[expose] public section

open scoped Topology ComplexConjugate TensorProduct

namespace TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil

/-! ### Continuity, boundedness, and unitarizability for `Representation ℂ G V` -/

/-- A complex representation is continuous if every orbit map `g ↦ ρ g v` is continuous. -/
def IsContinuousRep {G V : Type*} [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ v : V, Continuous (fun g => ρ g v)

/-- A complex representation is bounded if all matrix coefficients `g ↦ f (ρ g v)` are bounded.
This formulation is manifestly basis-independent and isomorphism-invariant. -/
def IsBoundedRep {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ (v : V) (f : Module.Dual ℂ V), ∃ C : ℝ, ∀ g : G, ‖f (ρ g v)‖ ≤ C

/-- A representation is unitarizable if `V` admits a `G`-invariant inner product (over `ℂ`). -/
def IsUnitarizableRep {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∃ inst : InnerProductSpace.Core ℂ V, ∀ (g : G) (v w : V),
    @inner ℂ V ⟨inst.inner⟩ (ρ g v) (ρ g w) = @inner ℂ V ⟨inst.inner⟩ v w

lemma IsContinuousRep.of_equiv {G V W : Type*} [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℂ W] [FiniteDimensional ℂ W] [T2Space W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (hρ : IsContinuousRep ρ) : IsContinuousRep σ := by
  intro w
  let f : V →ₗ[ℂ] W := e.toIntertwiningMap.toLinearMap
  have hf : Continuous f := f.continuous_of_finiteDimensional
  have heq : (fun g => σ g w) = fun g => f (ρ g (e.toLinearEquiv.symm w)) := by
    ext g
    have h := congrArg (fun L : V →ₗ[ℂ] W => L (e.toLinearEquiv.symm w)) (e.isIntertwining' g)
    have h' : σ g (e.toLinearEquiv (e.toLinearEquiv.symm w)) = f (ρ g (e.toLinearEquiv.symm w)) := by
      simpa [f] using h.symm
    rwa [e.toLinearEquiv.apply_symm_apply w] at h'
  rw [heq]
  exact hf.comp (hρ _)

lemma IsContinuousRep.prod {G V W : Type*} [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : IsContinuousRep ρ) (hσ : IsContinuousRep σ) :
    IsContinuousRep (ρ.prod σ) :=
  fun vw => (hρ vw.1).prodMk (hσ vw.2)

lemma IsContinuousRep.comp {G H V : Type*} [Monoid G] [Monoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {ρ : Representation ℂ H V} (hρ : IsContinuousRep ρ)
    (φ : G →* H) (hφ : Continuous φ) : IsContinuousRep (ρ.comp φ) :=
  fun v => (hρ v).comp hφ

lemma IsBoundedRep.of_equiv {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (hρ : IsBoundedRep ρ) : IsBoundedRep σ := by
  intro w f
  obtain ⟨C, hC⟩ := hρ (e.toLinearEquiv.symm w) (f.comp e.toIntertwiningMap.toLinearMap)
  refine ⟨C, fun g => ?_⟩
  have h := congrArg (fun L : V →ₗ[ℂ] W => L (e.toLinearEquiv.symm w)) (e.isIntertwining' g)
  have h' : σ g w = e.toIntertwiningMap.toLinearMap (ρ g (e.toLinearEquiv.symm w)) := by
    have h1 : σ g (e.toLinearEquiv (e.toLinearEquiv.symm w)) =
        e.toIntertwiningMap.toLinearMap (ρ g (e.toLinearEquiv.symm w)) := by
      simpa using h.symm
    rwa [e.toLinearEquiv.apply_symm_apply w] at h1
  simpa [h'] using hC g

lemma isBoundedRep_of_isUnitarizable {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (h : IsUnitarizableRep ρ) : IsBoundedRep ρ := by
  obtain ⟨core, hinv⟩ := h
  let _ : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ core
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore core.toCore
  have hnorm_eq : ∀ g v, ‖ρ g v‖ = ‖v‖ := by
    intro g v
    have hsq : (‖ρ g v‖ : ℝ) ^ 2 = (‖v‖ : ℝ) ^ 2 := by
      have := congrArg Complex.re (hinv g v v)
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using this
    nlinarith [norm_nonneg (ρ g v), norm_nonneg v]
  intro v f
  let fCLM : V →L[ℂ] ℂ := f.toContinuousLinearMap
  refine ⟨‖fCLM‖ * ‖v‖, fun g => ?_⟩
  calc ‖f (ρ g v)‖ = ‖fCLM (ρ g v)‖ := rfl
    _ ≤ ‖fCLM‖ * ‖ρ g v‖ := fCLM.le_opNorm _
    _ = ‖fCLM‖ * ‖v‖ := by rw [hnorm_eq]

/-- Convenience helper: the 1-dimensional representation attached to a homomorphism `χ : G →* ℂˣ`. -/
def repOfChar {G : Type*} [Group G] (χ : G →* ℂˣ) : Representation ℂ G ℂ where
  toFun g := (χ g : ℂ) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' g h := by ext; simp [mul_comm]

@[simp] lemma repOfChar_apply {G : Type*} [Group G] (χ : G →* ℂˣ) (g : G) (v : ℂ) :
    repOfChar χ g v = (χ g : ℂ) * v := by
  simp [repOfChar]

lemma isContinuousRep_repOfChar {G : Type*} [Group G] [TopologicalSpace G]
    {χ : G →* ℂˣ} (hχ : Continuous χ) : IsContinuousRep (repOfChar χ) :=
  fun _ => (Units.continuous_val.comp hχ).mul continuous_const

/-- `repOfChar χ` is always irreducible because `dim ℂ = 1`. -/
instance isIrreducible_repOfChar {G : Type*} [Group G] (χ : G →* ℂˣ) :
    (repOfChar χ).IsIrreducible := by
  have : Nontrivial (Subrepresentation (repOfChar χ)) :=
    ⟨⟨⊥, ⊤, fun h => by
      have h1 : (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) := by
        have := congrArg Subrepresentation.toSubmodule h
        change (⊥ : Submodule ℂ ℂ) = ⊤ at this
        rw [this]; trivial
      exact one_ne_zero h1⟩⟩
  refine ⟨fun S => ?_⟩
  by_cases h : S.toSubmodule = ⊥
  · left; exact Subrepresentation.toSubmodule_injective h
  · right
    apply Subrepresentation.toSubmodule_injective
    have hne : ∃ v ∈ S.toSubmodule, v ≠ 0 := by
      by_contra hall; push Not at hall
      exact h ((Submodule.eq_bot_iff _).mpr hall)
    obtain ⟨v, hv, hv0⟩ := hne
    change S.toSubmodule = ⊤
    rw [eq_top_iff]
    intro w _
    have hw : w = (w * v⁻¹) • v := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv0]
    rw [hw]; exact S.toSubmodule.smul_mem _ hv

/-! ### Canonical building blocks: `χ_{n, t}`, `η̃_{δ, t}`, and `I(n, t)` -/

/-- Canonical 1-dimensional representation `χ_{n, t}` of `W_ℂ`. -/
noncomputable def repC (n : ℤ) (t : ℂ) : Representation ℂ ComplexWeil ℂ :=
  repOfChar (complexChar n t)

/-- Canonical 1-dimensional representation `η̃_{δ, t} = η_{δ, t} ∘ rec_ℝ` of `W_ℝ`. -/
noncomputable def repR1 (δ : ZMod 2) (t : ℂ) : Representation ℂ RealWeil ℂ :=
  repOfChar ((realChar δ t).comp recR)

lemma isContinuousRep_repC (n : ℤ) (t : ℂ) : IsContinuousRep (repC n t) :=
  isContinuousRep_repOfChar (continuous_complexChar n t)

lemma isContinuousRep_repR1 (δ : ZMod 2) (t : ℂ) : IsContinuousRep (repR1 δ t) :=
  isContinuousRep_repOfChar ((continuous_realChar δ t).comp continuous_recR)

private lemma quatJ_mul_imJK (z : ℂ) :
    (quatJ * ((z : ℂ) : Quaternion ℝ)).imJ = z.re ∧
    -(quatJ * ((z : ℂ) : Quaternion ℝ)).imK = z.im := by
  rw [quatJ_mul_coeComplex]; simp

/-- Helper: extract the `j`-component complex coordinate of `w = j * z`. -/
private lemma weilJ_mul_coord (z : ComplexWeil) :
    (⟨(weilJ * complexToRealWeil z).val.val.imJ,
      -(weilJ * complexToRealWeil z).val.val.imK⟩ : ℂ) = (z : ℂ) := by
  have h := quatJ_mul_imJK (z : ℂ)
  apply Complex.ext
  · exact h.1
  · exact h.2

/-- The canonical 2-dimensional linear map for `I(n, t)` on `Fin 2 → ℂ`. -/
noncomputable def repR2Map (n : ℤ) (t : ℂ) (w : RealWeil) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  if h : w.val.val.imJ = 0 ∧ w.val.val.imK = 0 then
    let z : ℂ := ⟨w.val.val.re, w.val.val.imI⟩
    let zu : ℂˣ := Units.mk0 z (by
      intro hz0; apply w.val.ne_zero
      have hre : w.val.val.re = 0 := congrArg Complex.re hz0
      have him : w.val.val.imI = 0 := congrArg Complex.im hz0
      ext <;> simp [hre, him, h.1, h.2])
    { toFun := fun v => ![((complexChar n t zu : ℂ) * v 0), ((complexChar (-n) t zu : ℂ) * v 1)]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] }
  else
    let z : ℂ := ⟨w.val.val.imJ, -w.val.val.imK⟩
    let zu : ℂˣ := Units.mk0 z (by
      intro hz0; apply w.val.ne_zero
      have hRI := w.property.resolve_left h
      have hj : w.val.val.imJ = 0 := congrArg Complex.re hz0
      have hk : w.val.val.imK = 0 := neg_eq_zero.mp (congrArg Complex.im hz0)
      ext <;> simp [hRI.1, hRI.2, hj, hk])
    { toFun := fun v =>
        ![(-1 : ℂ) ^ n * (complexChar (-n) t zu : ℂ) * v 1, (complexChar n t zu : ℂ) * v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] }

lemma repR2Map_complexToRealWeil (n : ℤ) (t : ℂ) (z : ComplexWeil) (v : Fin 2 → ℂ) :
    repR2Map n t (complexToRealWeil z) v =
      ![(complexChar n t z : ℂ) * v 0, (complexChar (-n) t z : ℂ) * v 1] := by
  have h : (complexToRealWeil z).val.val.imJ = 0 ∧ (complexToRealWeil z).val.val.imK = 0 :=
    ⟨Quaternion.imJ_coeComplex _, Quaternion.imK_coeComplex _⟩
  simp only [repR2Map, dite_eq_left h]
  have hzu : Units.mk0 (⟨(complexToRealWeil z).val.val.re, (complexToRealWeil z).val.val.imI⟩ : ℂ)
      (by intro hz0; apply z.ne_zero
          have hre := congrArg Complex.re hz0; have him := congrArg Complex.im hz0
          exact Complex.ext (by simpa [Quaternion.re_coeComplex] using hre)
            (by simpa [Quaternion.imI_coeComplex] using him)) = z := by
    ext; simp
  ext i; fin_cases i <;> simp

lemma repR2Map_weilJ_mul (n : ℤ) (t : ℂ) (z : ComplexWeil) (v : Fin 2 → ℂ) :
    repR2Map n t (weilJ * complexToRealWeil z) v =
      ![(-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * v 1, (complexChar n t z : ℂ) * v 0] := by
  have h : ¬ ((weilJ * complexToRealWeil z).val.val.imJ = 0 ∧
      (weilJ * complexToRealWeil z).val.val.imK = 0) := by
    rintro ⟨hJ, hK⟩
    apply z.ne_zero
    change (quatJ * ((z : ℂ) : Quaternion ℝ)).imJ = 0 at hJ
    change (quatJ * ((z : ℂ) : Quaternion ℝ)).imK = 0 at hK
    rw [quatJ_mul_coeComplex] at hJ hK
    exact Complex.ext (by simpa using hJ) (by simpa using hK)
  have hzu : Units.mk0 (⟨(weilJ * complexToRealWeil z).val.val.imJ,
      -(weilJ * complexToRealWeil z).val.val.imK⟩ : ℂ)
      (by intro hz0
          rw [weilJ_mul_coord z] at hz0
          exact z.ne_zero hz0) = z := by
    apply Units.ext
    exact weilJ_mul_coord z
  dsimp only [repR2Map]
  rw [dite_eq_right h, LinearMap.coe_mk, AddHom.coe_mk, hzu]

lemma complexChar_neg_one (n : ℤ) (t : ℂ) :
    (complexChar n t (-1) : ℂ) = (-1 : ℂ) ^ n := by
  simp [complexChar_coe]

/-- The canonical 2-dimensional representation `I(n, t)` of `W_ℝ` (Knapp 1994, §3). -/
noncomputable def repR2 (n : ℤ) (t : ℂ) : Representation ℂ RealWeil (Fin 2 → ℂ) where
  toFun := repR2Map n t
  map_one' := by
    apply LinearMap.ext; intro v; funext i
    have h1 := repR2Map_complexToRealWeil n t 1 v
    rw [complexToRealWeil.map_one] at h1
    rw [h1]; fin_cases i <;> simp
  map_mul' a b := by
    apply LinearMap.ext; intro v; funext i
    rcases realWeil_cases a with ⟨za, rfl⟩ | ⟨za, rfl⟩ <;>
    rcases realWeil_cases b with ⟨zb, rfl⟩ | ⟨zb, rfl⟩
    · rw [← map_mul, repR2Map_complexToRealWeil, Module.End.mul_apply,
        repR2Map_complexToRealWeil, repR2Map_complexToRealWeil]
      fin_cases i <;> simp [map_mul, mul_assoc]
    · have hmul : complexToRealWeil za * (weilJ * complexToRealWeil zb) =
          weilJ * complexToRealWeil (star za * zb) := by
        rw [← mul_assoc, complexToRealWeil_mul_weilJ, mul_assoc, ← map_mul]
      rw [hmul, repR2Map_weilJ_mul, Module.End.mul_apply,
        repR2Map_weilJ_mul, repR2Map_complexToRealWeil]
      fin_cases i <;> simp [map_mul, complexChar_star, mul_assoc, mul_left_comm]
    · have hmul : weilJ * complexToRealWeil za * complexToRealWeil zb =
          weilJ * complexToRealWeil (za * zb) := by
        rw [mul_assoc, ← map_mul]
      rw [hmul, repR2Map_weilJ_mul, Module.End.mul_apply,
        repR2Map_complexToRealWeil, repR2Map_weilJ_mul]
      fin_cases i <;> simp [map_mul, mul_assoc, mul_left_comm]
    · have hmul : (weilJ * complexToRealWeil za) * (weilJ * complexToRealWeil zb) =
          complexToRealWeil (-1 * star za * zb) := by
        calc weilJ * complexToRealWeil za * (weilJ * complexToRealWeil zb)
            = weilJ * (complexToRealWeil za * weilJ) * complexToRealWeil zb := by group
          _ = weilJ * (weilJ * complexToRealWeil (star za)) * complexToRealWeil zb := by
              rw [complexToRealWeil_mul_weilJ]
          _ = (weilJ * weilJ) * complexToRealWeil (star za) * complexToRealWeil zb := by group
          _ = complexToRealWeil (-1) * complexToRealWeil (star za) * complexToRealWeil zb := by
              rw [weilJ_mul_self]
          _ = complexToRealWeil (-1 * star za * zb) := by rw [map_mul, map_mul]
      rw [hmul, repR2Map_complexToRealWeil, Module.End.mul_apply,
        repR2Map_weilJ_mul, repR2Map_weilJ_mul]
      fin_cases i
      · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        simp only [map_mul, Units.val_mul, complexChar_star, complexChar_neg_one]
        ring
      · have hneg1 : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
          rw [zpow_neg]
          rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [show k + k = 2 * k by ring, zpow_mul]; norm_num
          · rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
        dsimp only [Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
        simp only [map_mul, Units.val_mul, complexChar_star, complexChar_neg_one, neg_neg, hneg1]
        ring

@[simp] lemma repR2_complexToRealWeil (n : ℤ) (t : ℂ) (z : ComplexWeil) (v : Fin 2 → ℂ) :
    repR2 n t (complexToRealWeil z) v =
      ![(complexChar n t z : ℂ) * v 0, (complexChar (-n) t z : ℂ) * v 1] :=
  repR2Map_complexToRealWeil n t z v

@[simp] lemma repR2_weilJ (n : ℤ) (t : ℂ) (v : Fin 2 → ℂ) :
    repR2 n t weilJ v = ![(-1 : ℂ) ^ n * v 1, v 0] := by
  have := repR2Map_weilJ_mul n t 1 v
  rw [complexToRealWeil.map_one, mul_one] at this
  simpa [repR2] using this

lemma isContinuousRep_repR2 (n : ℤ) (t : ℂ) : IsContinuousRep (repR2 n t) := by
  intro v
  rw [continuous_iff_continuousAt]
  intro w
  let U1 : Set RealWeil := {x | x.val.val.imJ = 0 ∧ x.val.val.imK = 0}
  let U2 : Set RealWeil := {x | x.val.val.re = 0 ∧ x.val.val.imI = 0}
  have hU1_open : IsOpen U1 := by
    have hpre : galoisProj ⁻¹' ({1} : Set ℤˣ) = U1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, galoisProj, U1, Set.mem_ofPred_eq]
      change (if x.val.val.imJ = 0 ∧ x.val.val.imK = 0 then (1 : ℤˣ) else -1) = 1 ↔ _
      split_ifs with hx
      · exact ⟨fun _ => hx, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h hx⟩
    rw [← hpre]
    exact isOpen_discrete _ |>.preimage continuous_galoisProj
  have hU2_open : IsOpen U2 := by
    have hpre : galoisProj ⁻¹' ({-1} : Set ℤˣ) = U2 := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, galoisProj, U2, Set.mem_ofPred_eq]
      change (if x.val.val.imJ = 0 ∧ x.val.val.imK = 0 then (1 : ℤˣ) else -1) = -1 ↔ _
      split_ifs with hx
      · constructor
        · intro h; exact absurd h (by decide)
        · intro ⟨hR, hI⟩
          exact absurd (Quaternion.ext _ _ hR hI hx.1 hx.2) x.val.ne_zero
      · exact ⟨fun _ => x.property.resolve_left hx, fun _ => rfl⟩
    rw [← hpre]
    exact isOpen_discrete _ |>.preimage continuous_galoisProj
  have hq : Continuous (fun x : RealWeil => x.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  rcases w.property with hw1 | hw2
  · have hc1 : Continuous (fun x : RealWeil => (⟨x.val.val.re, x.val.val.imI⟩ : ℂ)) :=
      ((Complex.equivRealProdCLM.symm.continuous).comp
        ((Quaternion.continuous_re.comp hq).prodMk (Quaternion.continuous_imI.comp hq))).congr
        fun x => by apply Complex.ext <;> simp
    have hne1 : (⟨w.val.val.re, w.val.val.imI⟩ : ℂ) ≠ 0 := by
      intro h0; apply w.val.ne_zero
      have hre : w.val.val.re = 0 := congrArg Complex.re h0
      have him : w.val.val.imI = 0 := congrArg Complex.im h0
      exact Quaternion.ext _ _ hre him hw1.1 hw1.2
    have hz_cont : ContinuousAt (fun x : RealWeil =>
        ((⟨x.val.val.re, x.val.val.imI⟩ : ℂ) / ‖(⟨x.val.val.re, x.val.val.imI⟩ : ℂ)‖)) w :=
      hc1.continuousAt.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc1)).continuousAt
        (by exact_mod_cast norm_ne_zero_iff.mpr hne1)
    have hval_cont : ∀ m : ℤ, ContinuousAt (fun x : RealWeil =>
        ((⟨x.val.val.re, x.val.val.imI⟩ : ℂ) / ‖(⟨x.val.val.re, x.val.val.imI⟩ : ℂ)‖) ^ m *
          Complex.exp (2 * t * Real.log ‖(⟨x.val.val.re, x.val.val.imI⟩ : ℂ)‖)) w := by
      intro m
      have hdiv_ne : ((⟨w.val.val.re, w.val.val.imI⟩ : ℂ) / ‖(⟨w.val.val.re, w.val.val.imI⟩ : ℂ)‖) ≠ 0 :=
        div_ne_zero hne1 (by exact_mod_cast norm_ne_zero_iff.mpr hne1)
      refine (ContinuousAt.zpow₀ hz_cont m (Or.inl hdiv_ne)).mul ?_
      have hlog_c : ContinuousAt (fun x : RealWeil => Real.log ‖(⟨x.val.val.re, x.val.val.imI⟩ : ℂ)‖) w :=
        ((continuous_norm.comp hc1).continuousAt).log (norm_ne_zero_iff.mpr hne1)
      exact Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hlog_c))
    have hloc : (fun x : RealWeil => repR2 n t x v) =ᶠ[𝓝 w] fun x =>
        ![(((⟨x.val.val.re, x.val.val.imI⟩ : ℂ) / ‖(⟨x.val.val.re, x.val.val.imI⟩ : ℂ)‖) ^ n *
            Complex.exp (2 * t * Real.log ‖(⟨x.val.val.re, x.val.val.imI⟩ : ℂ)‖)) * v 0,
          (((⟨x.val.val.re, x.val.val.imI⟩ : ℂ) / ‖(⟨x.val.val.re, x.val.val.imI⟩ : ℂ)‖) ^ (-n) *
            Complex.exp (2 * t * Real.log ‖(⟨x.val.val.re, x.val.val.imI⟩ : ℂ)‖)) * v 1] := by
      filter_upwards [hU1_open.mem_nhds hw1] with x hx
      funext i; fin_cases i
      · change repR2Map n t x v 0 = _
        have hx' : x.val.val.imJ = 0 ∧ x.val.val.imK = 0 := hx
        dsimp only [repR2Map]; rw [dite_eq_left hx']; simp [complexChar_coe]
      · change repR2Map n t x v 1 = _
        have hx' : x.val.val.imJ = 0 ∧ x.val.val.imK = 0 := hx
        dsimp only [repR2Map]; rw [dite_eq_left hx']; simp [complexChar_coe]
    rw [continuousAt_congr hloc]
    exact continuousAt_pi.mpr fun i => by
      fin_cases i
      · exact (hval_cont n).mul continuousAt_const
      · exact (hval_cont (-n)).mul continuousAt_const
  · have hc2 : Continuous (fun x : RealWeil => (⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ)) :=
      ((Complex.equivRealProdCLM.symm.continuous).comp
        ((Quaternion.continuous_imJ.comp hq).prodMk (Quaternion.continuous_imK.comp hq).neg)).congr
        fun x => by apply Complex.ext <;> simp
    have hne2 : (⟨w.val.val.imJ, -w.val.val.imK⟩ : ℂ) ≠ 0 := by
      intro h0; apply w.val.ne_zero
      have hj : w.val.val.imJ = 0 := congrArg Complex.re h0
      have hk : w.val.val.imK = 0 := neg_eq_zero.mp (congrArg Complex.im h0)
      exact Quaternion.ext _ _ hw2.1 hw2.2 hj hk
    have hval_cont : ∀ m : ℤ, ContinuousAt (fun x : RealWeil =>
        ((⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ) / ‖(⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ)‖) ^ m *
          Complex.exp (2 * t * Real.log ‖(⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ)‖)) w := by
      intro m
      have hdiv_ne : ((⟨w.val.val.imJ, -w.val.val.imK⟩ : ℂ) / ‖(⟨w.val.val.imJ, -w.val.val.imK⟩ : ℂ)‖) ≠ 0 :=
        div_ne_zero hne2 (by exact_mod_cast norm_ne_zero_iff.mpr hne2)
      have hz_cont := hc2.continuousAt.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc2)).continuousAt
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne2))
      refine (ContinuousAt.zpow₀ hz_cont m (Or.inl hdiv_ne)).mul ?_
      have hlog_c : ContinuousAt (fun x : RealWeil => Real.log ‖(⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ)‖) w :=
        ((continuous_norm.comp hc2).continuousAt).log (norm_ne_zero_iff.mpr hne2)
      exact Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hlog_c))
    have hloc : (fun x : RealWeil => repR2 n t x v) =ᶠ[𝓝 w] fun x =>
        ![(-1 : ℂ) ^ n * (((⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ) / ‖(⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ)‖) ^ (-n) *
            Complex.exp (2 * t * Real.log ‖(⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ)‖)) * v 1,
          (((⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ) / ‖(⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ)‖) ^ n *
            Complex.exp (2 * t * Real.log ‖(⟨x.val.val.imJ, -x.val.val.imK⟩ : ℂ)‖)) * v 0] := by
      filter_upwards [hU2_open.mem_nhds hw2] with x hx
      have hnot : ¬ (x.val.val.imJ = 0 ∧ x.val.val.imK = 0) := by
        intro ⟨hJ, hK⟩; exact x.val.ne_zero (by ext <;> simp [hx.1, hx.2, hJ, hK])
      funext i; fin_cases i <;> simp [repR2, repR2Map, dite_eq_right hnot, complexChar_coe]
    rw [continuousAt_congr hloc]
    exact continuousAt_pi.mpr fun i => by
      fin_cases i
      · exact (continuousAt_const.mul (hval_cont (-n))).mul continuousAt_const
      · exact (hval_cont n).mul continuousAt_const

/-! ### Induction isomorphism `I(n, t) ≅ Coind_{W_ℂ}^{W_ℝ}(χ_{n, t}) ≅ Ind_{W_ℂ}^{W_ℝ}(χ_{n, t})` -/

/-- Explicit isomorphism `I(n, t) ≃ Coind_{W_ℂ}^{W_ℝ}(χ_{n, t})` (using Mathlib's
`Representation.coind`). -/
noncomputable def repR2EquivCoind (n : ℤ) (t : ℂ) :
    Representation.Equiv (repR2 n t) (Representation.coind complexToRealWeil (repC n t)) := by
  let toFun : (Fin 2 → ℂ) → RealWeil → ℂ := fun v w =>
    if h : w.val.val.imJ = 0 ∧ w.val.val.imK = 0 then
      let zu : ℂˣ := Units.mk0 ⟨w.val.val.re, w.val.val.imI⟩
        (by intro h0; apply w.val.ne_zero
            have hre : w.val.val.re = 0 := congrArg Complex.re h0
            have him : w.val.val.imI = 0 := congrArg Complex.im h0
            exact Quaternion.ext _ _ hre him h.1 h.2)
      (complexChar n t zu : ℂ) * v 0
    else
      let zu : ℂˣ := Units.mk0 ⟨w.val.val.imJ, -w.val.val.imK⟩
        (by intro h0; apply w.val.ne_zero
            have hRI := w.property.resolve_left h
            have hj : w.val.val.imJ = 0 := congrArg Complex.re h0
            have hk : w.val.val.imK = 0 := neg_eq_zero.mp (congrArg Complex.im h0)
            exact Quaternion.ext _ _ hRI.1 hRI.2 hj hk)
      (-1 : ℂ) ^ n * (complexChar (-n) t zu : ℂ) * v 1
  have hto_c : ∀ v z, toFun v (complexToRealWeil z) = (complexChar n t z : ℂ) * v 0 := by
    intro v z
    have h : (complexToRealWeil z).val.val.imJ = 0 ∧ (complexToRealWeil z).val.val.imK = 0 :=
      ⟨Quaternion.imJ_coeComplex _, Quaternion.imK_coeComplex _⟩
    have hzu : Units.mk0 (⟨(complexToRealWeil z).val.val.re, (complexToRealWeil z).val.val.imI⟩ : ℂ)
        (by intro h0; apply z.ne_zero
            have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
            exact Complex.ext (by simpa [Quaternion.re_coeComplex] using hre)
              (by simpa [Quaternion.imI_coeComplex] using him)) = z := by
      ext; simp
    dsimp only [toFun]
    rw [dite_eq_left h, hzu]
  have hto_j : ∀ v z, toFun v (weilJ * complexToRealWeil z) =
      (-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * v 1 := by
    intro v z
    have hcoord : (⟨(weilJ * complexToRealWeil z).val.val.imJ,
        -(weilJ * complexToRealWeil z).val.val.imK⟩ : ℂ) = (z : ℂ) := by
      change (⟨(quatJ * ((z : ℂ) : Quaternion ℝ)).imJ,
        -(quatJ * ((z : ℂ) : Quaternion ℝ)).imK⟩ : ℂ) = (z : ℂ)
      rw [quatJ_mul_coeComplex]
      exact Complex.ext (by simp) (by simp)
    have h : ¬ ((weilJ * complexToRealWeil z).val.val.imJ = 0 ∧
        (weilJ * complexToRealWeil z).val.val.imK = 0) := by
      rintro ⟨hJ, hK⟩
      apply z.ne_zero
      rw [← hcoord]
      exact Complex.ext (by simpa using hJ) (by simp at hK ⊢; linarith)
    have hzu : Units.mk0 (⟨(weilJ * complexToRealWeil z).val.val.imJ,
        -(weilJ * complexToRealWeil z).val.val.imK⟩ : ℂ)
        (by intro h0; rw [hcoord] at h0; exact z.ne_zero h0) = z := by
      apply Units.ext; exact hcoord
    dsimp only [toFun]
    rw [dite_eq_right h, hzu]
  have hmem : ∀ v, toFun v ∈ Representation.coindV complexToRealWeil (repC n t) := by
    intro v z w
    rcases realWeil_cases w with ⟨zw, rfl⟩ | ⟨zw, rfl⟩
    · rw [← map_mul, hto_c, hto_c]; simp [repC, map_mul, mul_assoc]
    · have hmul : complexToRealWeil z * (weilJ * complexToRealWeil zw) =
          weilJ * complexToRealWeil (star z * zw) := by
        rw [← mul_assoc, complexToRealWeil_mul_weilJ, mul_assoc, ← map_mul]
      rw [hmul, hto_j, hto_j]; simp [repC, map_mul, complexChar_star, mul_assoc, mul_left_comm]
  let eLin : (Fin 2 → ℂ) ≃ₗ[ℂ] Representation.coindV complexToRealWeil (repC n t) :=
    { toFun := fun v => ⟨toFun v, hmem v⟩
      map_add' := fun u v => by
        apply Subtype.ext; funext w
        rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp [hto_c, hto_j, mul_add]
      map_smul' := fun c v => by
        apply Subtype.ext; funext w
        rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp [hto_c, hto_j, mul_left_comm]
      invFun := fun f => ![f.1 1, (-1 : ℂ) ^ n * f.1 weilJ]
      left_inv := fun v => by
        funext i; fin_cases i
        · change toFun v 1 = v 0
          have := hto_c v 1; rw [complexToRealWeil.map_one] at this; simpa using this
        · change (-1 : ℂ) ^ n * toFun v weilJ = v 1
          have := hto_j v 1; rw [complexToRealWeil.map_one, mul_one] at this
          rw [this]; simp [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
          have : (-1 : ℂ) ^ (n + n) = 1 := by
            rw [show n + n = 2 * n by ring, zpow_mul]; norm_num
          simp [this]
      right_inv := fun f => by
        apply Subtype.ext; funext w
        rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · change toFun ![f.1 1, (-1 : ℂ) ^ n * f.1 weilJ] (complexToRealWeil z) =
              f.1 (complexToRealWeil z)
          rw [hto_c]
          have := f.2 z 1
          rw [mul_one] at this
          simpa [repC] using this.symm
        · change toFun ![f.1 1, (-1 : ℂ) ^ n * f.1 weilJ] (weilJ * complexToRealWeil z) =
              f.1 (weilJ * complexToRealWeil z)
          rw [hto_j]
          have h1 : f.1 (weilJ * complexToRealWeil z) =
              f.1 (complexToRealWeil (star z) * weilJ) := by
            rw [complexToRealWeil_mul_weilJ, star_star]
          rw [h1, f.2 (star z) weilJ]
          have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
            rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show n + n = 2 * n by ring, zpow_mul]
            norm_num
          change (-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * ((-1 : ℂ) ^ n * f.1 weilJ) =
            (complexChar n t (star z) : ℂ) * f.1 weilJ
          rw [complexChar_star]
          calc (-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * ((-1 : ℂ) ^ n * f.1 weilJ)
              = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((complexChar (-n) t z : ℂ) * f.1 weilJ) := by ring
            _ = (complexChar (-n) t z : ℂ) * f.1 weilJ := by rw [hsq, one_mul] }
  refine Representation.Equiv.mk eLin fun g => ?_
  apply LinearMap.ext; intro v
  apply Subtype.ext; funext w
  change toFun (repR2 n t g v) w = toFun v (w * g)
  rcases realWeil_cases g with ⟨zg, rfl⟩ | ⟨zg, rfl⟩ <;>
  rcases realWeil_cases w with ⟨zw, rfl⟩ | ⟨zw, rfl⟩
  · rw [← map_mul, hto_c, hto_c, repR2_complexToRealWeil]
    simp [map_mul, mul_assoc]
  · rw [mul_assoc, ← map_mul, hto_j, hto_j, repR2_complexToRealWeil]
    simp [map_mul, mul_assoc]
  · have hmul : complexToRealWeil zw * (weilJ * complexToRealWeil zg) =
        weilJ * complexToRealWeil (star zw * zg) := by
      rw [← mul_assoc, complexToRealWeil_mul_weilJ, mul_assoc, ← map_mul]
    rw [hmul, hto_c, hto_j, show (repR2 n t (weilJ * complexToRealWeil zg)) v =
      repR2Map n t (weilJ * complexToRealWeil zg) v from rfl, repR2Map_weilJ_mul]
    simp [map_mul, complexChar_star, mul_assoc, mul_left_comm]
  · have hmul : (weilJ * complexToRealWeil zw) * (weilJ * complexToRealWeil zg) =
        complexToRealWeil (-1 * star zw * zg) := by
      calc weilJ * complexToRealWeil zw * (weilJ * complexToRealWeil zg)
          = weilJ * (complexToRealWeil zw * weilJ) * complexToRealWeil zg := by group
        _ = weilJ * (weilJ * complexToRealWeil (star zw)) * complexToRealWeil zg := by
            rw [complexToRealWeil_mul_weilJ]
        _ = (weilJ * weilJ) * complexToRealWeil (star zw) * complexToRealWeil zg := by group
        _ = complexToRealWeil (-1) * complexToRealWeil (star zw) * complexToRealWeil zg := by
            rw [weilJ_mul_self]
        _ = complexToRealWeil (-1 * star zw * zg) := by rw [map_mul, map_mul]
    rw [hmul, hto_j, hto_c, show (repR2 n t (weilJ * complexToRealWeil zg)) v =
      repR2Map n t (weilJ * complexToRealWeil zg) v from rfl, repR2Map_weilJ_mul]
    simp only [map_mul, Units.val_mul, complexChar_star, complexChar_neg_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- `I(-n, t) ≅ I(n, t)`. -/
noncomputable def repR2NegEquiv (n : ℤ) (t : ℂ) :
    Representation.Equiv (repR2 (-n) t) (repR2 n t) :=
  Representation.Equiv.mk
    { toFun := fun v => ![(-1 : ℂ) ^ n * v 1, v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm]
      invFun := fun v => ![v 1, (-1 : ℂ) ^ n * v 0]
      left_inv := fun v => by
        ext i; fin_cases i <;> simp [← mul_assoc]
        have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show n + n = 2 * n by ring, zpow_mul]
          norm_num
        simp [hsq]
      right_inv := fun v => by
        ext i; fin_cases i <;> simp [← mul_assoc]
        have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show n + n = 2 * n by ring, zpow_mul]
          norm_num
        simp [hsq] }
    (fun g => by
      apply LinearMap.ext; intro v; funext i
      rcases realWeil_cases g with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · fin_cases i <;> simp [mul_assoc, mul_left_comm]
      · fin_cases i <;> simp [repR2, repR2Map_weilJ_mul, mul_assoc, mul_left_comm]
        have hneg : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
          rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [show k + k = 2 * k by ring, zpow_mul]; norm_num
          · rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
        left; left; exact hneg)

/-- `I(0, t) ≅ η̃_{0, t} ⊕ η̃_{1, t}`. -/
noncomputable def repR2ZeroEquiv (t : ℂ) :
    Representation.Equiv (repR2 0 t) ((repR1 0 t).prod (repR1 1 t)) :=
  Representation.Equiv.mk
    { toFun := fun v => (v 0 + v 1, v 0 - v 1)
      map_add' := fun u v => by
        apply Prod.ext <;> dsimp <;> ring
      map_smul' := fun c v => by ext <;> simp <;> ring
      invFun := fun p => ![(p.1 + p.2) / 2, (p.1 - p.2) / 2]
      left_inv := fun v => by
        ext i; fin_cases i
        · simp
        · simp
      right_inv := fun p => by ext <;> simp <;> ring }
    (fun g => by
      have hlog : ∀ z : ComplexWeil, Real.log (Complex.normSq (z : ℂ)) = 2 * Real.log ‖(z : ℂ)‖ :=
        fun z => by rw [Complex.normSq_eq_norm_sq, Real.log_pow]; ring
      apply LinearMap.ext; intro v; apply Prod.ext
      · rcases realWeil_cases g with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · have hval : (realChar 0 t (recR (complexToRealWeil z)) : ℂ) =
              (complexChar 0 t z : ℂ) := by
            rw [realChar_coe, recR_complexToRealWeil, complexChar_coe]
            simp only [ZMod.val_zero, pow_zero, one_mul, zpow_zero,
              abs_of_pos (Complex.normSq_pos.mpr z.ne_zero), hlog]
            congr 1; push_cast; ring
          change (repR2 0 t (complexToRealWeil z) v) 0 + (repR2 0 t (complexToRealWeil z) v) 1 =
            (realChar 0 t (recR (complexToRealWeil z)) : ℂ) * (v 0 + v 1)
          rw [repR2_complexToRealWeil, hval]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero]
          ring
        · have hval0 : (realChar 0 t (recR (weilJ * complexToRealWeil z)) : ℂ) =
              (complexChar 0 t z : ℂ) := by
            rw [realChar_coe, recR_weilJ_mul, complexChar_coe]
            simp only [ZMod.val_zero, pow_zero, one_mul, zpow_zero, abs_neg,
              abs_of_pos (Complex.normSq_pos.mpr z.ne_zero), hlog]
            congr 1; push_cast; ring
          change (repR2Map 0 t (weilJ * complexToRealWeil z) v) 0 +
              (repR2Map 0 t (weilJ * complexToRealWeil z) v) 1 =
            (realChar 0 t (recR (weilJ * complexToRealWeil z)) : ℂ) * (v 0 + v 1)
          rw [repR2Map_weilJ_mul, hval0]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zpow_zero]
          ring
      · rcases realWeil_cases g with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · have hval1 : (realChar 1 t (recR (complexToRealWeil z)) : ℂ) =
              (complexChar 0 t z : ℂ) := by
            rw [realChar_coe, recR_complexToRealWeil, complexChar_coe]
            have hpos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
            simp only [show (1 : ZMod 2).val = 1 by decide, pow_one,
              signC, ite_eq_right (not_lt.mpr hpos.le), one_mul, zpow_zero, abs_of_pos hpos, hlog]
            congr 1; push_cast; ring
          change (repR2 0 t (complexToRealWeil z) v) 0 - (repR2 0 t (complexToRealWeil z) v) 1 =
            (realChar 1 t (recR (complexToRealWeil z)) : ℂ) * (v 0 - v 1)
          rw [repR2_complexToRealWeil, hval1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero]
          ring
        · have hval1 : (realChar 1 t (recR (weilJ * complexToRealWeil z)) : ℂ) =
              -(complexChar 0 t z : ℂ) := by
            rw [realChar_coe, recR_weilJ_mul, complexChar_coe]
            have hpos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
            simp only [show (1 : ZMod 2).val = 1 by decide, pow_one,
              signC, ite_eq_left (neg_lt_zero.mpr hpos), neg_one_mul, zpow_zero, one_mul, abs_neg,
              abs_of_pos hpos, hlog]
            congr 2; push_cast; ring
          change (repR2Map 0 t (weilJ * complexToRealWeil z) v) 0 -
              (repR2Map 0 t (weilJ * complexToRealWeil z) v) 1 =
            (realChar 1 t (recR (weilJ * complexToRealWeil z)) : ℂ) * (v 0 - v 1)
          rw [repR2Map_weilJ_mul, hval1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zpow_zero]
          ring)

/-- `I(n, t)` is irreducible if and only if `n ≠ 0` (Knapp 1994, §3). -/
theorem repR2_isIrreducible_iff (n : ℤ) (t : ℂ) :
    (repR2 n t).IsIrreducible ↔ n ≠ 0 := by
  constructor
  · intro hirr hn
    subst hn
    let W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![1, 1]}
    have hinv : ∀ g, W ≤ W.comap (repR2 0 t g) := by
      intro g v hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      change repR2 0 t g (c • ![1, 1]) ∈ W
      rw [map_smul]
      refine W.smul_mem c ?_
      rw [Submodule.mem_span_singleton]
      rcases realWeil_cases g with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · refine ⟨(complexChar 0 t z : ℂ), ?_⟩
        ext i; fin_cases i <;> simp
      · refine ⟨(complexChar 0 t z : ℂ), ?_⟩
        ext i; fin_cases i <;> simp [repR2, repR2Map_weilJ_mul]
    let S : Subrepresentation (repR2 0 t) := ⟨W, hinv⟩
    rcases hirr.eq_bot_or_eq_top S with hbot | htop
    · have hmem : (![1, 1] : Fin 2 → ℂ) ∈ W := Submodule.subset_span (Set.mem_singleton _)
      have : (![1, 1] : Fin 2 → ℂ) = 0 := by
        have hb := congrArg Subrepresentation.toSubmodule hbot
        change W = ⊥ at hb
        rw [hb] at hmem; exact hmem
      have := congrFun this 0; norm_num at this
    · have hmem : (![1, -1] : Fin 2 → ℂ) ∈ W := by
        have ht := congrArg Subrepresentation.toSubmodule htop
        change W = ⊤ at ht
        rw [ht]; trivial
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp at h0 h1
      have h2 : (1 : ℂ) = -1 := h0.symm.trans h1
      norm_num at h2
  · intro hn
    have : Nontrivial (Subrepresentation (repR2 n t)) :=
      ⟨⟨⊥, ⊤, fun h => by
        have hb := congrArg Subrepresentation.toSubmodule h
        change (⊥ : Submodule ℂ (Fin 2 → ℂ)) = ⊤ at hb
        have hmem : (![1, 0] : Fin 2 → ℂ) ∈ (⊤ : Submodule ℂ (Fin 2 → ℂ)) := trivial
        rw [← hb] at hmem
        have := congrFun hmem 0; norm_num at this⟩⟩
    refine ⟨fun S => ?_⟩
    by_cases hbot : S.toSubmodule = ⊥
    · left; exact Subrepresentation.toSubmodule_injective hbot
    · right
      have hne : ∃ v ∈ S.toSubmodule, v ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot ((Submodule.eq_bot_iff _).mpr hall)
      obtain ⟨v, hv, hv0⟩ := hne
      -- Pick z ∈ ℂˣ separating χ_{n, t}(z) and χ_{-n, t}(z).
      let θ : ℝ := Real.pi / (2 * (n : ℝ))
      let z : ComplexWeil := Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _)
      have hne_char : (complexChar n t z : ℂ) ≠ (complexChar (-n) t z : ℂ) := by
        intro heq
        have hnorm : ‖(z : ℂ)‖ = 1 := by
          rw [show (z : ℂ) = Complex.exp (Complex.I * θ) from rfl, mul_comm]
          exact Complex.norm_exp_ofReal_mul_I θ
        simp only [complexChar_coe, hnorm, Complex.ofReal_one, div_one, Real.log_one,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at heq
        rw [show (z : ℂ) = Complex.exp (Complex.I * θ) from rfl, ← Complex.exp_int_mul,
          ← Complex.exp_int_mul] at heq
        have h1 : Complex.exp ((n : ℂ) * (Complex.I * θ)) /
            Complex.exp (-(n : ℂ) * (Complex.I * θ)) = 1 := by
          rw [heq, Int.cast_neg, div_self (Complex.exp_ne_zero _)]
        rw [← Complex.exp_sub] at h1
        have harg : (n : ℂ) * (Complex.I * θ) - -(n : ℂ) * (Complex.I * θ) =
            (Real.pi : ℂ) * Complex.I := by
          have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
          simp only [θ]; push_cast; field_simp; ring
        rw [harg, Complex.exp_pi_mul_I] at h1
        norm_num at h1
      have hzv : repR2 n t (complexToRealWeil z) v ∈ S.toSubmodule := S.apply_mem_toSubmodule _ hv
      have hlin0 : (![(((complexChar n t z : ℂ) - (complexChar (-n) t z : ℂ)) * v 0), 0] : Fin 2 → ℂ) ∈ S.toSubmodule := by
        have := S.toSubmodule.sub_mem hzv (S.toSubmodule.smul_mem (complexChar (-n) t z : ℂ) hv)
        convert this using 1; ext i; fin_cases i
        · simp; ring
        · simp
      have hlin1 : (![0, (((complexChar (-n) t z : ℂ) - (complexChar n t z : ℂ)) * v 1)] : Fin 2 → ℂ) ∈ S.toSubmodule := by
        have := S.toSubmodule.sub_mem hzv (S.toSubmodule.smul_mem (complexChar n t z : ℂ) hv)
        convert this using 1; ext i; fin_cases i
        · simp
        · simp; ring
      have hdiff0 : (complexChar n t z : ℂ) - (complexChar (-n) t z : ℂ) ≠ 0 := sub_ne_zero.mpr hne_char
      have hdiff1 : (complexChar (-n) t z : ℂ) - (complexChar n t z : ℂ) ≠ 0 := sub_ne_zero.mpr hne_char.symm
      have he0_mem : (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule := by
        by_cases hv00 : v 0 ≠ 0
        · have hsm := S.toSubmodule.smul_mem (((complexChar n t z : ℂ) - (complexChar (-n) t z : ℂ)) * v 0)⁻¹ hlin0
          have heq_e0 : (((complexChar n t z : ℂ) - (complexChar (-n) t z : ℂ)) * v 0)⁻¹ •
              (![(((complexChar n t z : ℂ) - (complexChar (-n) t z : ℂ)) * v 0), 0] : Fin 2 → ℂ) = ![1, 0] := by
            funext i; fin_cases i
            · change (((complexChar n t z : ℂ) - (complexChar (-n) t z : ℂ)) * v 0)⁻¹ *
                (((complexChar n t z : ℂ) - (complexChar (-n) t z : ℂ)) * v 0) = 1
              exact inv_mul_cancel₀ (mul_ne_zero hdiff0 hv00)
            · simp
          rwa [heq_e0] at hsm
        · push Not at hv00
          have hv10 : v 1 ≠ 0 := fun h1 => hv0 (by funext i; fin_cases i <;> simp [hv00, h1])
          have he1 : (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule := by
            have hsm := S.toSubmodule.smul_mem (((complexChar (-n) t z : ℂ) - (complexChar n t z : ℂ)) * v 1)⁻¹ hlin1
            have heq_e1 : (((complexChar (-n) t z : ℂ) - (complexChar n t z : ℂ)) * v 1)⁻¹ •
                (![0, (((complexChar (-n) t z : ℂ) - (complexChar n t z : ℂ)) * v 1)] : Fin 2 → ℂ) = ![0, 1] := by
              funext i; fin_cases i
              · simp
              · change (((complexChar (-n) t z : ℂ) - (complexChar n t z : ℂ)) * v 1)⁻¹ *
                  (((complexChar (-n) t z : ℂ) - (complexChar n t z : ℂ)) * v 1) = 1
                exact inv_mul_cancel₀ (mul_ne_zero hdiff1 hv10)
            rwa [heq_e1] at hsm
          have hj := S.apply_mem_toSubmodule weilJ he1
          have hsm := S.toSubmodule.smul_mem ((-1 : ℂ) ^ n)⁻¹ hj
          have heq_e0 : ((-1 : ℂ) ^ n)⁻¹ • (repR2 n t weilJ ![0, 1]) = ![1, 0] := by
            funext i; fin_cases i
            · simp [inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))]
            · simp
          rwa [heq_e0] at hsm
      have he1_mem : (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule := by
        have hj := S.apply_mem_toSubmodule weilJ he0_mem
        convert hj using 1; funext i; fin_cases i <;> simp
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = ⊤
      rw [eq_top_iff]
      intro w _
      have hw : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by ext i; fin_cases i <;> simp
      rw [hw]
      exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ he0_mem) (S.toSubmodule.smul_mem _ he1_mem)

/-! ### Common eigenvector lemma and classification of irreducibles (Knapp 1994, §§2–3) -/

universe u

/-- Every commuting family of linear endomorphisms of a nontrivial finite-dimensional
complex vector space has a nonzero common eigenvector. -/
theorem exists_common_eigenvector {ι : Type*} {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    (T : ι → Module.End ℂ V) (hcomm : ∀ i j, Commute (T i) (T j)) :
    ∃ (v : V), v ≠ 0 ∧ ∀ i, ∃ μ : ℂ, T i v = μ • v := by
  suffices h : ∀ d : ℕ, ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [Nontrivial W], Module.finrank ℂ W = d →
      ∀ (S : ι → Module.End ℂ W), (∀ i j, Commute (S i) (S j)) →
      ∃ (v : W), v ≠ 0 ∧ ∀ i, ∃ μ : ℂ, S i v = μ • v by
    exact h (Module.finrank ℂ V) V rfl T hcomm
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W _ _ _ _ hd S hS
    by_cases hall : ∀ i, ∃ μ : ℂ, S i = μ • LinearMap.id
    · obtain ⟨v, hv⟩ := exists_ne (0 : W)
      refine ⟨v, hv, fun i => ?_⟩
      obtain ⟨μ, hμ⟩ := hall i
      exact ⟨μ, by simp [hμ]⟩
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue (S i₀)
      let E : Submodule ℂ W := (S i₀).eigenspace μ₀
      have hE_ne_bot : E ≠ ⊥ := by
        rw [Module.End.hasEigenvalue_iff] at hμ₀; exact hμ₀
      have hE_ne_top : E ≠ ⊤ := by
        intro htop
        apply hi₀ μ₀
        ext w
        have hw : w ∈ E := by rw [htop]; trivial
        simpa [E, Module.End.mem_eigenspace_iff] using hw
      have hE_nontriv : Nontrivial E := by
        rw [Submodule.nontrivial_iff_ne_bot]; exact hE_ne_bot
      have hE_lt : Module.finrank ℂ E < d := by
        rw [← hd]
        exact Submodule.finrank_lt hE_ne_top
      have hE_inv : ∀ i, ∀ v ∈ E, S i v ∈ E := by
        intro i v hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        calc S i₀ (S i v) = S i (S i₀ v) := by
              have := congrArg (fun L : Module.End ℂ W => L v) (hS i₀ i).eq
              simpa [Module.End.mul_apply] using this
          _ = S i (μ₀ • v) := by rw [hv]
          _ = μ₀ • S i v := map_smul _ _ _
      let S' : ι → Module.End ℂ E := fun i => (S i).restrict (hE_inv i)
      have hS' : ∀ i j, Commute (S' i) (S' j) := by
        intro i j; ext ⟨v, hv⟩
        have := congrArg (fun L : Module.End ℂ W => L v) (hS i j).eq
        simpa [S', Module.End.mul_apply] using this
      obtain ⟨⟨v, hv⟩, hv0, hvec⟩ := ih (Module.finrank ℂ E) hE_lt E rfl S' hS'
      refine ⟨v, fun h0 => hv0 (Subtype.ext h0), fun i => ?_⟩
      obtain ⟨μ, hμ⟩ := hvec i
      exact ⟨μ, by simpa [S'] using congrArg Subtype.val hμ⟩

/-- Helper: every nonzero vector in a finite-dimensional `ℂ`-space admits a linear
functional evaluating to `1` on it. -/
private lemma exists_dual_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {v : V} (hv : v ≠ 0) :
    ∃ f : Module.Dual ℂ V, f v = 1 := by
  let b := Module.finBasis ℂ V
  have hex : ∃ i, b.repr v i ≠ 0 := by
    by_contra h; push Not at h
    exact hv (b.repr.injective (by ext i; simpa using h i))
  obtain ⟨i, hi⟩ := hex
  exact ⟨(b.repr v i)⁻¹ • b.coord i, by simp [Module.Basis.coord_apply, inv_mul_cancel₀ hi]⟩

/-- Helper: extract continuity of an eigencharacter of a continuous representation. -/
private lemma continuous_eigenchar {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [FiniteDimensional ℂ V] [T2Space V]
    {ρ : Representation ℂ G V} (hρ : IsContinuousRep ρ)
    {v : V} (hv : v ≠ 0) {χ : G →* ℂˣ} (heig : ∀ g, ρ g v = (χ g : ℂ) • v) :
    Continuous χ := by
  obtain ⟨f, hf⟩ := exists_dual_eq_one hv
  have hval : Continuous (fun g => (χ g : ℂ)) := by
    have : (fun g => (χ g : ℂ)) = fun g => f (ρ g v) := by
      ext g; rw [heig g, map_smul, smul_eq_mul, hf, mul_one]
    rw [this]
    exact f.continuous_of_finiteDimensional.comp (hρ v)
  rw [Units.continuous_iff]
  exact ⟨hval, (hval.inv₀ fun g => (χ g).ne_zero).congr fun g => by simp⟩

/-- Complete classification of irreducible continuous finite-dimensional complex
representations of `W_ℂ` (Knapp 1994, §2). -/
theorem classify_irreducible_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ) (hirr : ρ.IsIrreducible) :
    Module.finrank ℂ V = 1 ∧ ∃! p : ℤ × ℂ, Nonempty (Representation.Equiv ρ (repC p.1 p.2)) := by
  have : Nontrivial V := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hirr.bot_ne_top (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨v, hv, heig⟩ := exists_common_eigenvector (fun z : ComplexWeil => ρ z)
    (fun z w => by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm])
  let lam : ComplexWeil → ℂ := fun z => Classical.choose (heig z)
  have hlam : ∀ z, ρ z v = lam z • v := fun z => Classical.choose_spec (heig z)
  have hlam_ne : ∀ z, lam z ≠ 0 := by
    intro z hz
    have : v = 0 := by
      calc v = ρ 1 v := by simp
        _ = ρ (z⁻¹ * z) v := by rw [inv_mul_cancel]
        _ = ρ z⁻¹ (ρ z v) := by simp
        _ = ρ z⁻¹ (lam z • v) := by rw [hlam z]
        _ = 0 := by simp [hz]
    exact hv this
  let χ : ComplexWeil →* ℂˣ :=
    { toFun := fun z => Units.mk0 (lam z) (hlam_ne z)
      map_one' := by
        ext; apply smul_left_injective ℂ hv
        change lam 1 • v = (1 : ℂ) • v
        rw [← hlam 1]; simp
      map_mul' := fun z w => by
        ext; apply smul_left_injective ℂ hv
        change lam (z * w) • v = (lam z * lam w) • v
        rw [← hlam (z * w), map_mul, Module.End.mul_apply, hlam w, map_smul, hlam z, smul_smul,
          mul_comm] }
  have hχ_cont : Continuous χ := continuous_eigenchar hcont hv (fun z => hlam z)
  obtain ⟨⟨n, t⟩, hχ_eq, _⟩ := existsUnique_complexChar_of_continuous χ hχ_cont
  have hspan_top : Submodule.span ℂ {v} = ⊤ := by
    let S : Subrepresentation ρ :=
      ⟨Submodule.span ℂ {v}, fun z w hw => by
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        change ρ z (c • v) ∈ Submodule.span ℂ {v}
        rw [map_smul, hlam z, smul_smul]
        exact Submodule.mem_span_singleton.mpr ⟨c * lam z, rfl⟩⟩
    rcases hirr.eq_bot_or_eq_top S with hb | ht
    · exfalso; apply hv
      have : v ∈ S.toSubmodule := Submodule.subset_span (Set.mem_singleton v)
      rw [congrArg Subrepresentation.toSubmodule hb] at this; exact this
    · exact congrArg Subrepresentation.toSubmodule ht
  have hfin : Module.finrank ℂ V = 1 := by
    rw [← finrank_top ℂ V, ← hspan_top, finrank_span_singleton hv]
  let eLin : ℂ ≃ₗ[ℂ] V := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ V v) ⟨
    fun c₁ c₂ h => smul_left_injective ℂ hv h,
    fun w => by
      have hw : w ∈ Submodule.span ℂ {v} := by rw [hspan_top]; trivial
      exact Submodule.mem_span_singleton.mp hw⟩
  have hEquiv : Representation.Equiv (repC n t) ρ :=
    Representation.Equiv.mk eLin fun z => by
      apply LinearMap.ext; intro c
      have h1 : eLin ((repC n t z) c) = (complexChar n t z : ℂ) • (c • v) := by
        change LinearMap.toSpanSingleton ℂ V v ((complexChar n t z : ℂ) * c) = _
        rw [LinearMap.toSpanSingleton_apply, mul_smul]
      have h2 : ρ z (eLin c) = c • ((complexChar n t z : ℂ) • v) := by
        change ρ z (LinearMap.toSpanSingleton ℂ V v c) = _
        rw [LinearMap.toSpanSingleton_apply, map_smul, hlam z, ← hχ_eq]; rfl
      change eLin ((repC n t z) c) = ρ z (eLin c)
      rw [h1, h2, smul_comm]
  refine ⟨hfin, ⟨(n, t), ⟨hEquiv.symm⟩, ?_⟩⟩
  rintro ⟨n', t'⟩ ⟨e'⟩
  have heq : Representation.Equiv (repC n' t') (repC n t) := e'.symm.trans hEquiv.symm
  have hchar : complexChar n' t' = complexChar n t := by
    ext z
    have h1 := congrArg (fun L : ℂ →ₗ[ℂ] ℂ => L 1) (heq.isIntertwining' z)
    have hne : heq.toLinearEquiv 1 ≠ 0 :=
      fun h0 => one_ne_zero (heq.toLinearEquiv.injective (by simp at h0))
    have h2 : (complexChar n' t' z : ℂ) * heq.toLinearEquiv 1 =
        (complexChar n t z : ℂ) * heq.toLinearEquiv 1 := by
      have hl : (heq.toLinearEquiv.toLinearMap ∘ₗ repC n' t' z) 1 =
          (complexChar n' t' z : ℂ) * heq.toLinearEquiv 1 := by
        change heq.toLinearEquiv ((complexChar n' t' z : ℂ) * 1) = _
        rw [mul_one]
        simpa [smul_eq_mul] using heq.toLinearEquiv.map_smul (complexChar n' t' z : ℂ) 1
      have hr : (repC n t z ∘ₗ heq.toLinearEquiv.toLinearMap) 1 =
          (complexChar n t z : ℂ) * heq.toLinearEquiv 1 := rfl
      rw [← hl, ← hr]; exact h1
    exact mul_right_cancel₀ hne h2
  exact complexChar_injective hchar

/-- Index type for irreducible continuous finite-dimensional representations of `W_ℂ`:
`ℤ × ℂ`, every element of weight `1`. -/
abbrev IrredParamC : Type := ℤ × ℂ

/-- Index type for irreducible continuous finite-dimensional representations of `W_ℝ`:
`(ZMod 2 × ℂ)` (weight `1`, characters `η̃_{δ, t}`) disjoint union `(ℕ+ × ℂ)` (weight `2`,
2-dimensional representations `I(n, t)` with `n ≥ 1`). -/
abbrev IrredParamR : Type := (ZMod 2 × ℂ) ⊕ (ℕ+ × ℂ)

/-- Weight (dimension) of an irreducible parameter of `W_ℝ`. -/
def IrredParamR.weight : IrredParamR → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 2

/-- Helper: `η̃_{δ, t}` realized on `Fin 1 → ℂ`. -/
noncomputable def repR1Fin (δ : ZMod 2) (t : ℂ) : Representation ℂ RealWeil (Fin 1 → ℂ) where
  toFun g := {
    toFun := fun v _ => (realChar δ t (recR g) : ℂ) * v 0
    map_add' := fun u v => by
      funext i; fin_cases i
      change (realChar δ t (recR g) : ℂ) * (u 0 + v 0) =
        (realChar δ t (recR g) : ℂ) * u 0 + (realChar δ t (recR g) : ℂ) * v 0
      ring
    map_smul' := fun c v => by
      funext i; fin_cases i
      change (realChar δ t (recR g) : ℂ) * (c * v 0) =
        c * ((realChar δ t (recR g) : ℂ) * v 0)
      ring }
  map_one' := by
    apply LinearMap.ext; intro v; funext i; fin_cases i
    change (realChar δ t (recR 1) : ℂ) * v 0 = v 0
    rw [map_one, map_one, Units.val_one, one_mul]
  map_mul' g h := by
    apply LinearMap.ext; intro v; funext i; fin_cases i
    change (realChar δ t (recR (g * h)) : ℂ) * v 0 =
      (realChar δ t (recR g) : ℂ) * ((realChar δ t (recR h) : ℂ) * v 0)
    rw [map_mul, map_mul, Units.val_mul, mul_assoc]

/-- Representative of an irreducible parameter of `W_ℝ` (packaged as a representation on `Fin w → ℂ`). -/
noncomputable def repOfParamR : (p : IrredParamR) → Representation ℂ RealWeil (Fin p.weight → ℂ)
  | Sum.inl (δ, t) => repR1Fin δ t
  | Sum.inr (n, t) => repR2 (n : ℤ) t

noncomputable def repOfParamR_inl_equiv (δ : ZMod 2) (t : ℂ) :
    Representation.Equiv (repOfParamR (Sum.inl (δ, t))) (repR1 δ t) :=
  Representation.Equiv.mk
    { toFun := fun v => v ⟨0, Nat.one_pos⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c _ => c
      left_inv := fun v => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
    (fun _ => by
      apply LinearMap.ext; intro v
      change (realChar δ t (recR _) : ℂ) * v ⟨0, Nat.one_pos⟩ =
        (realChar δ t (recR _) : ℂ) * v ⟨0, Nat.one_pos⟩
      rfl)

lemma isContinuousRep_repOfParamR (p : IrredParamR) : IsContinuousRep (repOfParamR p) := by
  cases p with
  | inl dt => exact (isContinuousRep_repR1 dt.1 dt.2).of_equiv (repOfParamR_inl_equiv dt.1 dt.2).symm
  | inr nt => exact isContinuousRep_repR2 (nt.1 : ℤ) nt.2

lemma isIrreducible_repOfParamR (p : IrredParamR) : (repOfParamR p).IsIrreducible := by
  cases p with
  | inl dt =>
    have hfin1 : Module.finrank ℂ (Fin (IrredParamR.weight (Sum.inl dt)) → ℂ) = 1 := by
      change Module.finrank ℂ (Fin 1 → ℂ) = 1
      rw [Module.finrank_fin_fun]
    refine {
      exists_pair_ne := ⟨⊥, ⊤, fun hbt => by
        have h1 : Module.finrank ℂ (⊥ : Submodule ℂ (Fin (IrredParamR.weight (Sum.inl dt)) → ℂ)) =
            Module.finrank ℂ (⊤ : Submodule ℂ (Fin (IrredParamR.weight (Sum.inl dt)) → ℂ)) :=
          congrArg (fun S : Subrepresentation (repOfParamR (Sum.inl dt)) =>
            Module.finrank ℂ S.toSubmodule) hbt
        rw [finrank_bot, finrank_top, hfin1] at h1
        exact zero_ne_one h1⟩
      eq_bot_or_eq_top := fun S => by
        by_cases h0 : S.toSubmodule = ⊥
        · left; exact Subrepresentation.toSubmodule_injective h0
        · right; apply Subrepresentation.toSubmodule_injective
          exact Submodule.eq_top_of_finrank_eq (by
            have hpos : 0 < Module.finrank ℂ S.toSubmodule := by
              obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
              exact Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
            have hle : Module.finrank ℂ S.toSubmodule ≤ 1 := by
              rw [← hfin1]; exact Submodule.finrank_le _
            omega) }
  | inr nt =>
    exact (repR2_isIrreducible_iff (nt.1 : ℤ) nt.2).mpr (by exact_mod_cast nt.1.ne_zero)

/-- Uniqueness of irreducible parameters for `W_ℝ`: distinct parameters give non-isomorphic
representations. -/
theorem repOfParamR_nonempty_equiv_iff (p q : IrredParamR) :
    Nonempty (Representation.Equiv (repOfParamR p) (repOfParamR q)) ↔ p = q := by
  constructor
  · rintro ⟨e⟩
    have hdim : p.weight = q.weight := by
      have := e.toLinearEquiv.finrank_eq
      simpa [Module.finrank_pi] using this
    cases p with
    | inl p1 =>
      cases q with
      | inr q2 => simp [IrredParamR.weight] at hdim
      | inl q1 =>
        have e' : Representation.Equiv (repR1 p1.1 p1.2) (repR1 q1.1 q1.2) :=
          (repOfParamR_inl_equiv p1.1 p1.2).symm.trans (e.trans (repOfParamR_inl_equiv q1.1 q1.2))
        have hchar : (realChar p1.1 p1.2).comp recR = (realChar q1.1 q1.2).comp recR := by
          ext w
          have h1 := congrArg (fun L : ℂ →ₗ[ℂ] ℂ => L 1) (e'.isIntertwining' w)
          have hne : e'.toLinearEquiv 1 ≠ 0 := fun h0 => one_ne_zero (e'.toLinearEquiv.injective (by simp at h0))
          have h2 : (realChar p1.1 p1.2 (recR w) : ℂ) * e'.toLinearEquiv 1 =
              (realChar q1.1 q1.2 (recR w) : ℂ) * e'.toLinearEquiv 1 := by
            rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
            simpa [repR1] using h1
          exact mul_right_cancel₀ hne h2
        have hr : realChar p1.1 p1.2 = realChar q1.1 q1.2 := by
          ext r; obtain ⟨w, rfl⟩ := recR_surjective r
          exact congrArg (fun φ : RealWeil →* ℂˣ => (φ w : ℂ)) hchar
        exact congrArg Sum.inl (realChar_injective hr)
    | inr p2 =>
      cases q with
      | inl q1 => simp [IrredParamR.weight] at hdim
      | inr q2 =>
        -- Compare eigenvalues on ℂˣ.
        have hchar_set : ∀ z : ComplexWeil,
            (complexChar (p2.1 : ℤ) p2.2 z : ℂ) = (complexChar (q2.1 : ℤ) q2.2 z : ℂ) ∨
            (complexChar (p2.1 : ℤ) p2.2 z : ℂ) = (complexChar (-(q2.1 : ℤ)) q2.2 z : ℂ) := by
          intro z
          let v : Fin 2 → ℂ := e.toLinearEquiv ![1, 0]
          have hv : v ≠ 0 := fun h0 => by
            have h := e.toLinearEquiv.injective (show e.toLinearEquiv ![1, 0] = e.toLinearEquiv 0 by
              rw [map_zero]; exact h0)
            have h1 : (1 : ℂ) = (0 : Fin 2 → ℂ) 0 := congrFun h 0
            exact absurd h1 (by change (1 : ℂ) ≠ 0; norm_num)
          have heq := congrArg (fun L : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) => L ![1, 0])
            (e.isIntertwining' (complexToRealWeil z))
          have hstep : (complexChar (p2.1 : ℤ) p2.2 z : ℂ) • v =
              repR2 (q2.1 : ℤ) q2.2 (complexToRealWeil z) v := by
            have hl : e.toLinearEquiv (repR2 (p2.1 : ℤ) p2.2 (complexToRealWeil z) ![1, 0]) =
                (complexChar (p2.1 : ℤ) p2.2 z : ℂ) • v := by
              rw [show repR2 (p2.1 : ℤ) p2.2 (complexToRealWeil z) ![1, 0] =
                (complexChar (p2.1 : ℤ) p2.2 z : ℂ) • ![1, 0] by
                  ext j; fin_cases j <;> simp [repR2_complexToRealWeil]]
              exact e.toLinearEquiv.map_smul _ _
            exact hl.symm.trans heq
          have h0 : (complexChar (p2.1 : ℤ) p2.2 z : ℂ) * v 0 =
              (complexChar (q2.1 : ℤ) q2.2 z : ℂ) * v 0 := by
            have := congrFun hstep 0
            simpa [repR2_complexToRealWeil] using this
          have h1 : (complexChar (p2.1 : ℤ) p2.2 z : ℂ) * v 1 =
              (complexChar (-(q2.1 : ℤ)) q2.2 z : ℂ) * v 1 := by
            have := congrFun hstep 1
            simpa [repR2_complexToRealWeil] using this
          by_cases hv0 : v 0 ≠ 0
          · left; exact mul_right_cancel₀ hv0 h0
          · push Not at hv0
            have hv1 : v 1 ≠ 0 := fun h => hv (by ext i; fin_cases i <;> simp [hv0, h])
            right; exact mul_right_cancel₀ hv1 h1
        -- First show p2.2 = q2.2 using positive reals z = e^{u/2}.
        have ht_eq : p2.2 = q2.2 := by
          have hrad : ∀ u : ℝ, Complex.exp (p2.2 * u) = Complex.exp (q2.2 * u) := by
            intro u
            let z : ComplexWeil := Units.mk0 (Complex.exp ((u / 2 : ℝ) : ℂ)) (Complex.exp_ne_zero _)
            have hz_coe : (z : ℂ) = ((Real.exp (u / 2) : ℝ) : ℂ) := by
              change Complex.exp ((u / 2 : ℝ) : ℂ) = ((Real.exp (u / 2) : ℝ) : ℂ)
              exact (Complex.ofReal_exp (u / 2)).symm
            have hn : ‖(z : ℂ)‖ = Real.exp (u / 2) := by
              rw [hz_coe, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hdiv : (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = 1 := by
              rw [hn, hz_coe]
              exact div_self (by exact_mod_cast (Real.exp_pos _).ne')
            have hz_div_eq : (z : ℂ) / ((Real.exp (u / 2) : ℝ) : ℂ) = 1 := by
              rw [← hn]; exact hdiv
            rcases hchar_set z with h | h <;>
            · simp only [complexChar_coe, hn, Real.log_exp,
                Complex.ofReal_div, Complex.ofReal_ofNat] at h
              rw [show (z : ℂ) / ((Real.exp (u / 2) : ℝ) : ℂ) = 1 from hz_div_eq,
                one_zpow, one_mul, one_zpow, one_mul] at h
              rw [show (2 : ℂ) * p2.2 * ((u : ℂ) / 2) = p2.2 * (u : ℂ) by ring,
                show (2 : ℂ) * q2.2 * ((u : ℂ) / 2) = q2.2 * (u : ℂ) by ring] at h
              exact h
          have hd1 : HasDerivAt (fun u : ℝ => Complex.exp (p2.2 * u)) p2.2 0 := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul p2.2).cexp
          have hd2 : HasDerivAt (fun u : ℝ => Complex.exp (q2.2 * u)) q2.2 0 := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul q2.2).cexp
          rw [funext hrad] at hd1
          exact hd1.unique hd2
        -- Now show p2.1 = q2.1 using z = e^{iθ} for small irrational-like θ, or just a finite set!
        have hn_eq : p2.1 = q2.1 := by
          let m : ℕ := p2.1.val + q2.1.val + 1
          let θ : ℝ := 2 * Real.pi / (m : ℝ)
          let z : ComplexWeil := Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _)
          have hn1 : ‖(z : ℂ)‖ = 1 := by
            rw [show (z : ℂ) = Complex.exp (Complex.I * θ) from rfl, mul_comm]
            exact Complex.norm_exp_ofReal_mul_I θ
          have hcase : ∀ a : ℤ,
              (complexChar (p2.1 : ℤ) p2.2 z : ℂ) = (complexChar a q2.2 z : ℂ) →
              ∃ k : ℤ, (p2.1 : ℤ) - a = k * m := by
            intro a ha
            simp only [complexChar_coe, hn1, Complex.ofReal_one, div_one, Real.log_one,
              Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at ha
            rw [show (z : ℂ) = Complex.exp (Complex.I * θ) from rfl,
              ← Complex.exp_int_mul, ← Complex.exp_int_mul] at ha
            obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp ha
            refine ⟨k, ?_⟩
            have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
            have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
              mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) Complex.I_ne_zero
            have : (((p2.1 : ℤ) - a : ℤ) : ℂ) / m * (2 * Real.pi * Complex.I) =
                ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              have hsub : ((p2.1 : ℤ) : ℂ) * (Complex.I * θ) - (a : ℂ) * (Complex.I * θ) =
                  (k : ℂ) * (2 * Real.pi * Complex.I) := by
                exact sub_eq_of_eq_add' hk
              simp only [θ] at hsub; push_cast at hsub ⊢
              convert hsub using 1; ring
            have h2 := mul_right_cancel₀ hpi this
            have h3 : (((p2.1 : ℤ) - a : ℤ) : ℂ) = ((k * m : ℤ) : ℂ) := by
              rw [div_eq_iff hm0] at h2; push_cast at h2 ⊢; exact h2
            exact_mod_cast h3
          rcases hchar_set z with h | h
          · obtain ⟨k, hk⟩ := hcase (q2.1 : ℤ) h
            have hlt : |(p2.1 : ℤ) - (q2.1 : ℤ)| < (m : ℤ) := by
              rw [abs_lt]; constructor <;> omega
            have hk0 : k = 0 := by
              by_contra hk0
              have : (m : ℤ) ≤ |k * m| := by
                rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < m)]
                have : 1 ≤ |k| := Int.one_le_abs hk0
                nlinarith
              rw [← hk] at this; omega
            have : (p2.1 : ℤ) = (q2.1 : ℤ) := by rw [hk0, zero_mul] at hk; omega
            exact PNat.coe_injective (by exact_mod_cast this)
          · exfalso
            obtain ⟨k, hk⟩ := hcase (-(q2.1 : ℤ)) h
            have hp_pos : (1 : ℤ) ≤ p2.1 := by exact_mod_cast p2.1.pos
            have hq_pos : (1 : ℤ) ≤ q2.1 := by exact_mod_cast q2.1.pos
            have hpos : 0 < (p2.1 : ℤ) + (q2.1 : ℤ) := by omega
            have hlt : (p2.1 : ℤ) + (q2.1 : ℤ) < (m : ℤ) := by dsimp [m]; omega
            rw [sub_neg_eq_add] at hk
            rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith
        exact congrArg Sum.inr (Prod.ext hn_eq ht_eq)
  · rintro rfl; exact ⟨Representation.Equiv.refl _⟩

/-- Complete classification of irreducible continuous finite-dimensional complex
representations of `W_ℝ` (Knapp 1994, §3). -/
theorem classify_irreducible_real {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ) (hirr : ρ.IsIrreducible) :
    (Module.finrank ℂ V = 1 ∨ Module.finrank ℂ V = 2) ∧
    ∃! p : IrredParamR, Nonempty (Representation.Equiv ρ (repOfParamR p)) := by
  have : Nontrivial V := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hirr.bot_ne_top (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨v, hv, heig⟩ := exists_common_eigenvector (fun z : ComplexWeil => ρ (complexToRealWeil z))
    (fun z w => by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm])
  let lam : ComplexWeil → ℂ := fun z => Classical.choose (heig z)
  have hlam : ∀ z, ρ (complexToRealWeil z) v = lam z • v := fun z => Classical.choose_spec (heig z)
  have hlam_ne : ∀ z, lam z ≠ 0 := fun z hz => hv <| by
    calc v = ρ 1 v := by simp
      _ = ρ (complexToRealWeil z⁻¹ * complexToRealWeil z) v := by
          rw [← complexToRealWeil.map_mul, inv_mul_cancel, complexToRealWeil.map_one]
      _ = ρ (complexToRealWeil z⁻¹) (lam z • v) := by rw [map_mul, Module.End.mul_apply, hlam]
      _ = 0 := by simp [hz]
  let χ : ComplexWeil →* ℂˣ :=
    { toFun := fun z => Units.mk0 (lam z) (hlam_ne z)
      map_one' := by
        ext; apply smul_left_injective ℂ hv
        change lam 1 • v = (1 : ℂ) • v
        rw [← hlam 1, complexToRealWeil.map_one, map_one, Module.End.one_apply, one_smul]
      map_mul' := fun z w => by
        ext; apply smul_left_injective ℂ hv
        change lam (z * w) • v = (lam z * lam w) • v
        rw [← hlam (z * w), map_mul, map_mul, Module.End.mul_apply, hlam w, map_smul, hlam z,
          smul_smul, mul_comm] }
  have hχ_cont : Continuous χ :=
    continuous_eigenchar (hcont.comp complexToRealWeil continuous_complexToRealWeil) hv (fun z => hlam z)
  obtain ⟨⟨n, t⟩, hχ_eq, _⟩ := existsUnique_complexChar_of_continuous χ hχ_cont
  have hlam_eq : ∀ z, lam z = (complexChar n t z : ℂ) := fun z => by
    have := congrArg (fun φ : ComplexWeil →* ℂˣ => (φ z : ℂ)) hχ_eq; exact this
  let v' : V := ρ weilJ v
  have hzv' : ∀ z, ρ (complexToRealWeil z) v' = (complexChar (-n) t z : ℂ) • v' := by
    intro z
    calc ρ (complexToRealWeil z) (ρ weilJ v)
        = ρ (complexToRealWeil z * weilJ) v := by rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (weilJ * complexToRealWeil (star z)) v := by rw [complexToRealWeil_mul_weilJ]
      _ = ρ weilJ (ρ (complexToRealWeil (star z)) v) := by rw [map_mul, Module.End.mul_apply]
      _ = ρ weilJ ((complexChar n t (star z) : ℂ) • v) := by rw [hlam, hlam_eq]
      _ = (complexChar (-n) t z : ℂ) • v' := by rw [map_smul, complexChar_star]
  have hjv' : ρ weilJ v' = (-1 : ℂ) ^ n • v := by
    calc ρ weilJ (ρ weilJ v)
        = ρ (weilJ * weilJ) v := by rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (complexToRealWeil (-1)) v := by rw [weilJ_mul_self]
      _ = (complexChar n t (-1) : ℂ) • v := by rw [hlam, hlam_eq]
      _ = (-1 : ℂ) ^ n • v := by rw [complexChar_neg_one]
  let W : Submodule ℂ V := Submodule.span ℂ {v, v'}
  have hW_inv : ∀ g, W ≤ W.comap (ρ g) := by
    intro g w hw
    rw [Submodule.mem_span_pair] at hw
    obtain ⟨a, b, rfl⟩ := hw
    change ρ g (a • v + b • v') ∈ W
    rw [map_add, map_smul, map_smul]
    have hmem_v : ρ g v ∈ W := by
      rcases realWeil_cases g with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rw [hlam, hlam_eq]
        exact W.smul_mem _ (Submodule.subset_span (by simp))
      · rw [map_mul, Module.End.mul_apply, hlam, hlam_eq, map_smul]
        exact W.smul_mem _ (Submodule.subset_span (by simp [v']))
    have hmem_v' : ρ g v' ∈ W := by
      rcases realWeil_cases g with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rw [hzv']
        exact W.smul_mem _ (Submodule.subset_span (by simp))
      · rw [map_mul, Module.End.mul_apply, hzv', map_smul, hjv', smul_smul]
        exact W.smul_mem _ (Submodule.subset_span (by simp))
    exact W.add_mem (W.smul_mem a hmem_v) (W.smul_mem b hmem_v')
  have hW_top : W = ⊤ := by
    let S : Subrepresentation ρ := ⟨W, hW_inv⟩
    rcases hirr.eq_bot_or_eq_top S with hb | ht
    · exfalso; apply hv
      have : v ∈ S.toSubmodule := Submodule.subset_span (by simp)
      rw [congrArg Subrepresentation.toSubmodule hb] at this; exact this
    · exact congrArg Subrepresentation.toSubmodule ht
  have hex_and_dim : (Module.finrank ℂ V = 1 ∨ Module.finrank ℂ V = 2) ∧
      ∃ p : IrredParamR, Nonempty (Representation.Equiv ρ (repOfParamR p)) := by
    by_cases hdep : LinearIndependent ℂ ![v, v']
    · -- Dimension 2: isomorphic to repR2 n t
      have hspan : Submodule.span ℂ (Set.range ![v, v']) = ⊤ := by
        convert hW_top using 2; ext x; simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
      let eLin : (Fin 2 → ℂ) ≃ₗ[ℂ] V := LinearEquiv.ofBijective
        { toFun := fun c => c 0 • v + c 1 • v'
          map_add' := fun a b => by simp [add_smul]; abel
          map_smul' := fun r c => by simp [smul_add, smul_smul] }
        ⟨fun a b hab => by
            have h0 : (a 0 - b 0) • v + (a 1 - b 1) • v' = 0 := by
              rw [sub_smul, sub_smul]
              calc a 0 • v - b 0 • v + (a 1 • v' - b 1 • v')
                  = (a 0 • v + a 1 • v') - (b 0 • v + b 1 • v') := by abel
                _ = 0 := sub_eq_zero.mpr hab
            have hf := Fintype.linearIndependent_iff.mp hdep ![a 0 - b 0, a 1 - b 1] (by
              simpa [Fin.sum_univ_two] using h0)
            ext i; fin_cases i
            · exact sub_eq_zero.mp (hf 0)
            · exact sub_eq_zero.mp (hf 1),
          fun w => by
            have hw : w ∈ W := by rw [hW_top]; trivial
            obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
            exact ⟨![a, b], by simp⟩⟩
      have hEq : Representation.Equiv (repR2 n t) ρ :=
        Representation.Equiv.mk eLin fun g => by
          apply LinearMap.ext; intro c
          rcases realWeil_cases g with ⟨z, rfl⟩ | ⟨z, rfl⟩
          · change ((repR2 n t (complexToRealWeil z) c) 0) • v +
                ((repR2 n t (complexToRealWeil z) c) 1) • v' =
              ρ (complexToRealWeil z) (c 0 • v + c 1 • v')
            rw [repR2_complexToRealWeil, map_add, map_smul, map_smul, hlam, hlam_eq, hzv',
              smul_smul, smul_smul]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            congr 1 <;> congr 1 <;> ring
          · change ((repR2Map n t (weilJ * complexToRealWeil z) c) 0) • v +
                ((repR2Map n t (weilJ * complexToRealWeil z) c) 1) • v' =
              ρ (weilJ * complexToRealWeil z) (c 0 • v + c 1 • v')
            rw [repR2Map_weilJ_mul, map_mul, Module.End.mul_apply, map_add, map_smul, map_smul,
              hlam, hlam_eq, hzv', map_add, map_smul, map_smul, map_smul, map_smul,
              show ρ weilJ v = v' from rfl, hjv', smul_smul, smul_smul, smul_smul]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [add_comm]
            module
      have hfin2 : Module.finrank ℂ V = 2 := by
        simpa [Module.finrank_pi] using eLin.finrank_eq.symm
      have hn0 : n ≠ 0 := by
        intro hn
        have hirr2 : (repR2 n t).IsIrreducible := by
          refine {
            exists_pair_ne := ⟨⊥, ⊤, fun hbt => by
              have h0 : (⊥ : Submodule ℂ (Fin 2 → ℂ)) = ⊤ :=
                congrArg Subrepresentation.toSubmodule hbt
              have hmem : (![1, 0] : Fin 2 → ℂ) ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) :=
                h0 ▸ Submodule.mem_top
              have := congrFun ((Submodule.mem_bot ℂ).mp hmem) 0
              norm_num at this⟩
            eq_bot_or_eq_top := fun S => by
              let S' : Subrepresentation ρ :=
                ⟨S.toSubmodule.map hEq.toLinearEquiv.toLinearMap, by
                  intro g _ hw
                  obtain ⟨u, hu, rfl⟩ := hw
                  refine ⟨repR2 n t g u, S.apply_mem_toSubmodule g hu, ?_⟩
                  exact congrArg (fun L : (Fin 2 → ℂ) →ₗ[ℂ] V => L u) (hEq.isIntertwining' g)⟩
              rcases hirr.eq_bot_or_eq_top S' with hb | ht
              · left; apply Subrepresentation.toSubmodule_injective
                change S.toSubmodule = ⊥
                rw [eq_bot_iff]; intro u hu
                have hmem : hEq.toLinearEquiv u ∈ S'.toSubmodule := ⟨u, hu, rfl⟩
                rw [congrArg Subrepresentation.toSubmodule hb] at hmem
                have hu0 : hEq.toLinearEquiv u = 0 := (Submodule.mem_bot ℂ).mp hmem
                exact hEq.toLinearEquiv.injective (by rw [hu0, map_zero])
              · right; apply Subrepresentation.toSubmodule_injective
                change S.toSubmodule = ⊤
                rw [eq_top_iff]; intro u _
                have hmem : hEq.toLinearEquiv u ∈ S'.toSubmodule := by
                  rw [congrArg Subrepresentation.toSubmodule ht]; trivial
                obtain ⟨u', hu', hequ⟩ := hmem
                exact (hEq.toLinearEquiv.injective hequ) ▸ hu' }
        exact (repR2_isIrreducible_iff n t).mp hirr2 hn
      let np : ℕ+ := ⟨n.natAbs, Int.natAbs_pos.mpr hn0⟩
      refine ⟨Or.inr hfin2, Sum.inr (np, t), ?_⟩
      rcases le_or_gt 0 n with hge | hlt
      · have : (np : ℤ) = n := Int.natAbs_of_nonneg hge
        exact ⟨hEq.symm.trans (by rw [repOfParamR, this]; exact Representation.Equiv.refl _)⟩
      · have : (np : ℤ) = -n := by change (n.natAbs : ℤ) = -n; omega
        exact ⟨hEq.symm.trans (by rw [repOfParamR, this]; exact (repR2NegEquiv n t).symm)⟩
    · -- Dimension 1: v' ∈ ℂ v
      have hv'_mem : v' ∈ Submodule.span ℂ {v} := by
        by_contra hnot
        apply hdep
        rw [Fintype.linearIndependent_iff]
        intro c hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        by_cases hc1 : c 1 = 0
        · simp [hc1] at hc
          have hc0 : c 0 = 0 := hc.resolve_right hv
          intro i; fin_cases i <;> assumption
        · exfalso; apply hnot
          have : v' = (-(c 1)⁻¹ * c 0) • v := by
            have := eq_neg_of_add_eq_zero_right hc
            calc v' = (c 1)⁻¹ • (c 1 • v') := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
              _ = (c 1)⁻¹ • -(c 0 • v) := by rw [this]
              _ = (-(c 1)⁻¹ * c 0) • v := by rw [smul_neg, smul_smul, neg_mul, ← neg_smul]
          rw [this]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
      have hspan1 : Submodule.span ℂ {v} = ⊤ := by
        rw [eq_top_iff, ← hW_top]
        exact Submodule.span_le.mpr (Set.pair_subset_iff.mpr
          ⟨Submodule.subset_span (Set.mem_singleton v), hv'_mem⟩)
      have hfin1 : Module.finrank ℂ V = 1 := by
        rw [← finrank_top ℂ V, ← hspan1, finrank_span_singleton hv]
      have hdim1 : ∀ g, ∃ μ : ℂ, ρ g v = μ • v := by
        intro g
        have hmem : ρ g v ∈ Submodule.span ℂ {v} := by rw [hspan1]; trivial
        obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
        exact ⟨μ, hμ.symm⟩
      let μ : RealWeil → ℂ := fun g => Classical.choose (hdim1 g)
      have hμ : ∀ g, ρ g v = μ g • v := fun g => Classical.choose_spec (hdim1 g)
      have hμ_ne : ∀ g, μ g ≠ 0 := fun g hg => hv <| by
        calc v = ρ 1 v := by simp
          _ = ρ (g⁻¹ * g) v := by rw [inv_mul_cancel]
          _ = ρ g⁻¹ (μ g • v) := by rw [map_mul, Module.End.mul_apply, hμ]
          _ = 0 := by simp [hg]
      let ψ : RealWeil →* ℂˣ :=
        { toFun := fun g => Units.mk0 (μ g) (hμ_ne g)
          map_one' := by ext; apply smul_left_injective ℂ hv; change μ 1 • v = (1 : ℂ) • v; rw [← hμ 1]; simp
          map_mul' := fun g h => by
            ext; apply smul_left_injective ℂ hv
            change μ (g * h) • v = (μ g * μ h) • v
            rw [← hμ (g * h), map_mul, Module.End.mul_apply, hμ h, map_smul, hμ g, smul_smul, mul_comm] }
      have hψ_cont : Continuous ψ := continuous_eigenchar hcont hv (fun g => hμ g)
      obtain ⟨η, ⟨hη_cont, hfac⟩, _⟩ := existsUnique_factor_recR ψ hψ_cont
      obtain ⟨⟨δ, t'⟩, hη_eq, _⟩ := existsUnique_realChar_of_continuous η hη_cont
      have hfac' : ψ = (realChar δ t').comp recR := hfac.trans (by rw [hη_eq])
      let eLin : ℂ ≃ₗ[ℂ] V := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ V v) ⟨
        fun c₁ c₂ h => smul_left_injective ℂ hv h,
        fun w => by
          have hw : w ∈ Submodule.span ℂ {v} := by rw [hspan1]; trivial
          exact Submodule.mem_span_singleton.mp hw⟩
      have hEq : Representation.Equiv (repR1 δ t') ρ :=
        Representation.Equiv.mk eLin fun g => by
          apply LinearMap.ext; intro c
          have h1 : eLin ((repR1 δ t' g) c) = (realChar δ t' (recR g) : ℂ) • (c • v) := by
            change LinearMap.toSpanSingleton ℂ V v ((realChar δ t' (recR g) : ℂ) * c) = _
            rw [LinearMap.toSpanSingleton_apply, mul_smul]
          have h2 : ρ g (eLin c) = c • ((realChar δ t' (recR g) : ℂ) • v) := by
            change ρ g (LinearMap.toSpanSingleton ℂ V v c) = _
            rw [LinearMap.toSpanSingleton_apply, map_smul, hμ g,
              show μ g = (realChar δ t' (recR g) : ℂ) from
                congrArg (fun φ : RealWeil →* ℂˣ => (φ g : ℂ)) hfac']
          change eLin ((repR1 δ t' g) c) = ρ g (eLin c)
          rw [h1, h2, smul_comm]
      exact ⟨Or.inl hfin1, Sum.inl (δ, t'), ⟨hEq.symm.trans (repOfParamR_inl_equiv δ t').symm⟩⟩
  refine ⟨hex_and_dim.1, ?_⟩
  obtain ⟨p, hp⟩ := hex_and_dim.2
  refine ⟨p, hp, ?_⟩
  intro q hq
  obtain ⟨ep⟩ := hp
  obtain ⟨eq⟩ := hq
  exact (repOfParamR_nonempty_equiv_iff q p).mp ⟨eq.symm.trans ep⟩

/-! ### Algebraic functoriality (Knapp 1994, §§2–4; Tate 1979, §2.2) -/

/-- Norm twist of a `W_ℂ`-representation by `‖·‖_{W_ℂ}^s`. -/
noncomputable def normTwistC {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : ℂ) (ρ : Representation ℂ ComplexWeil V) : Representation ℂ ComplexWeil V where
  toFun z := Complex.exp (s * (Real.log (weilNormC z) : ℂ)) • ρ z
  map_one' := by simp [weilNormC]
  map_mul' z w := by
    apply LinearMap.ext; intro v
    change Complex.exp (s * (Real.log (weilNormC (z * w)) : ℂ)) • ρ (z * w) v =
      Complex.exp (s * (Real.log (weilNormC z) : ℂ)) • ρ z
        (Complex.exp (s * (Real.log (weilNormC w) : ℂ)) • ρ w v)
    rw [map_mul, map_smul, smul_smul, Module.End.mul_apply,
      weilNormC, weilNormC, weilNormC, Units.val_mul, Complex.normSq_mul,
      Real.log_mul (Complex.normSq_pos.mpr z.ne_zero).ne' (Complex.normSq_pos.mpr w.ne_zero).ne',
      Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Norm twist of a `W_ℝ`-representation by `‖·‖_{W_ℝ}^s`. -/
noncomputable def normTwistR {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : ℂ) (ρ : Representation ℂ RealWeil V) : Representation ℂ RealWeil V where
  toFun w := Complex.exp (s * (Real.log (weilNormR w) : ℂ)) • ρ w
  map_one' := by simp [weilNormR]
  map_mul' a b := by
    apply LinearMap.ext; intro v
    change Complex.exp (s * (Real.log (weilNormR (a * b)) : ℂ)) • ρ (a * b) v =
      Complex.exp (s * (Real.log (weilNormR a) : ℂ)) • ρ a
        (Complex.exp (s * (Real.log (weilNormR b) : ℂ)) • ρ b v)
    rw [map_mul, map_smul, smul_smul, Module.End.mul_apply,
      weilNormR, weilNormR, weilNormR, map_mul, Units.val_mul, abs_mul,
      Real.log_mul (abs_ne_zero.mpr (recR a).ne_zero) (abs_ne_zero.mpr (recR b).ne_zero),
      Complex.ofReal_add, mul_add, Complex.exp_add]

noncomputable def restrict_repR1_equiv (δ : ZMod 2) (t : ℂ) :
    Representation.Equiv ((repR1 δ t).comp complexToRealWeil) (repC 0 t) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun z => by
    apply LinearMap.ext; intro c
    change (realChar δ t (recR (complexToRealWeil z)) : ℂ) * c = (complexChar 0 t z : ℂ) * c
    congr 1
    rw [realChar_coe, recR_complexToRealWeil, complexChar_coe]
    have hpos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
    rw [show signC (Complex.normSq (z : ℂ)) = 1 by simp [signC, not_lt.mpr hpos.le],
      one_pow, one_mul, abs_of_pos hpos, Complex.normSq_eq_norm_sq, Real.log_pow, zpow_zero, one_mul]
    congr 1; push_cast; ring

noncomputable def restrict_repR2_equiv (n : ℤ) (t : ℂ) :
    Representation.Equiv ((repR2 n t).comp complexToRealWeil) ((repC n t).prod (repC (-n) t)) :=
  Representation.Equiv.mk
    { toFun := fun v => (v 0, v 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ![p.1, p.2]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
    (fun z => by ext v <;> simp [repC, repR2_complexToRealWeil])

noncomputable def normTwistC_repC (n : ℤ) (t s : ℂ) :
    Representation.Equiv (normTwistC s (repC n t)) (repC n (t + s)) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun z => by
    apply LinearMap.ext; intro c
    change Complex.exp (s * (Real.log (weilNormC z) : ℂ)) * ((complexChar n t z : ℂ) * c) =
      (complexChar n (t + s) z : ℂ) * c
    rw [← mul_assoc]
    congr 1
    rw [complexChar_coe, complexChar_coe, weilNormC, Complex.normSq_eq_norm_sq, Real.log_pow]
    calc Complex.exp (s * ((2 * Real.log ‖(z : ℂ)‖ : ℝ) : ℂ)) *
            (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ n * Complex.exp (2 * t * (Real.log ‖(z : ℂ)‖ : ℂ)))
        = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ n *
            (Complex.exp (s * ((2 * Real.log ‖(z : ℂ)‖ : ℝ) : ℂ)) *
              Complex.exp (2 * t * (Real.log ‖(z : ℂ)‖ : ℂ))) := by ring
      _ = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ n *
            Complex.exp (2 * (t + s) * (Real.log ‖(z : ℂ)‖ : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring

noncomputable def normTwistR_repR1 (δ : ZMod 2) (t s : ℂ) :
    Representation.Equiv (normTwistR s (repR1 δ t)) (repR1 δ (t + s)) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun w => by
    apply LinearMap.ext; intro c
    change Complex.exp (s * (Real.log (weilNormR w) : ℂ)) * ((realChar δ t (recR w) : ℂ) * c) =
      (realChar δ (t + s) (recR w) : ℂ) * c
    rw [← mul_assoc]
    congr 1
    rw [realChar_coe, realChar_coe, weilNormR]
    calc Complex.exp (s * (Real.log |(recR w : ℝ)| : ℂ)) *
            (signC (recR w : ℝ) ^ δ.val * Complex.exp (t * (Real.log |(recR w : ℝ)| : ℂ)))
        = signC (recR w : ℝ) ^ δ.val *
            (Complex.exp (s * (Real.log |(recR w : ℝ)| : ℂ)) *
              Complex.exp (t * (Real.log |(recR w : ℝ)| : ℂ))) := by ring
      _ = signC (recR w : ℝ) ^ δ.val *
            Complex.exp ((t + s) * (Real.log |(recR w : ℝ)| : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; ring

noncomputable def normTwistR_repR2 (n : ℤ) (t s : ℂ) :
    Representation.Equiv (normTwistR s (repR2 n t)) (repR2 n (t + s)) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ (Fin 2 → ℂ)) fun w => by
    apply LinearMap.ext; intro v; funext i
    have hexp_eq : ∀ (m : ℤ) (z : ComplexWeil),
        Complex.exp (s * (Real.log (weilNormC z) : ℂ)) * (complexChar m t z : ℂ) =
          (complexChar m (t + s) z : ℂ) := fun m z => by
      rw [complexChar_coe, complexChar_coe, weilNormC, Complex.normSq_eq_norm_sq, Real.log_pow]
      calc Complex.exp (s * ((2 * Real.log ‖(z : ℂ)‖ : ℝ) : ℂ)) *
              (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ m * Complex.exp (2 * t * (Real.log ‖(z : ℂ)‖ : ℂ)))
          = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ m *
              (Complex.exp (s * ((2 * Real.log ‖(z : ℂ)‖ : ℝ) : ℂ)) *
                Complex.exp (2 * t * (Real.log ‖(z : ℂ)‖ : ℂ))) := by ring
        _ = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ m *
              Complex.exp (2 * (t + s) * (Real.log ‖(z : ℂ)‖ : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · fin_cases i
      · change Complex.exp (s * (Real.log (weilNormR (complexToRealWeil z)) : ℂ)) *
            ((repR2 n t (complexToRealWeil z) v) 0) = (repR2 n (t + s) (complexToRealWeil z) v) 0
        rw [weilNormR_complexToRealWeil, repR2_complexToRealWeil, repR2_complexToRealWeil]
        simp only [Matrix.cons_val_zero]
        rw [← mul_assoc, hexp_eq n z]
      · change Complex.exp (s * (Real.log (weilNormR (complexToRealWeil z)) : ℂ)) *
            ((repR2 n t (complexToRealWeil z) v) 1) = (repR2 n (t + s) (complexToRealWeil z) v) 1
        rw [weilNormR_complexToRealWeil, repR2_complexToRealWeil, repR2_complexToRealWeil]
        change Complex.exp (s * (Real.log (weilNormC z) : ℂ)) * ((complexChar (-n) t z : ℂ) * v 1) =
          (complexChar (-n) (t + s) z : ℂ) * v 1
        rw [← mul_assoc, hexp_eq (-n) z]
    · have hwn : weilNormR (weilJ * complexToRealWeil z) = weilNormC z := by
        simp only [weilNormR, recR_weilJ_mul, weilNormC, abs_neg,
          abs_of_pos (Complex.normSq_pos.mpr z.ne_zero)]
      fin_cases i
      · change Complex.exp (s * (Real.log (weilNormR (weilJ * complexToRealWeil z)) : ℂ)) *
            ((repR2Map n t (weilJ * complexToRealWeil z) v) 0) =
          (repR2Map n (t + s) (weilJ * complexToRealWeil z) v) 0
        rw [hwn, repR2Map_weilJ_mul, repR2Map_weilJ_mul]
        dsimp only [Matrix.cons_val_zero]
        rw [← hexp_eq (-n) z]; ring
      · change Complex.exp (s * (Real.log (weilNormR (weilJ * complexToRealWeil z)) : ℂ)) *
            ((repR2Map n t (weilJ * complexToRealWeil z) v) 1) =
          (repR2Map n (t + s) (weilJ * complexToRealWeil z) v) 1
        rw [hwn, repR2Map_weilJ_mul, repR2Map_weilJ_mul]
        dsimp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
        rw [← mul_assoc, hexp_eq n z]

noncomputable def dual_repC_equiv (n : ℤ) (t : ℂ) :
    Representation.Equiv (repC n t).dual (repC (-n) (-t)) :=
  Representation.Equiv.mk
    { toFun := fun f => f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => c • LinearMap.id
      left_inv := fun f => by ext; simp
      right_inv := fun _ => by simp }
    (fun z => by
      apply LinearMap.ext; intro f
      simp only [LinearMap.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Representation.dual_apply,
        Module.Dual.transpose_apply, repC, repOfChar_apply, mul_one]
      have hinv : (complexChar n t z⁻¹ : ℂ) = (complexChar (-n) (-t) z : ℂ) := by
        rw [map_inv, Units.val_inv_eq_inv_val, complexChar_coe, complexChar_coe,
          mul_inv, ← zpow_neg, ← Complex.exp_neg]
        congr 2; ring
      have hf := map_smul f (complexChar n t z⁻¹ : ℂ) (1 : ℂ)
      rw [smul_eq_mul, mul_one, smul_eq_mul] at hf
      exact hf.trans (congrArg (fun x => x * f 1) hinv))

noncomputable def dual_repR1_equiv (δ : ZMod 2) (t : ℂ) :
    Representation.Equiv (repR1 δ t).dual (repR1 δ (-t)) :=
  Representation.Equiv.mk
    { toFun := fun f => f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => c • LinearMap.id
      left_inv := fun f => by ext; simp
      right_inv := fun _ => by simp }
    (fun w => by
      apply LinearMap.ext; intro f
      simp only [LinearMap.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Representation.dual_apply,
        Module.Dual.transpose_apply, repR1, repOfChar_apply, MonoidHom.comp_apply, mul_one]
      have hinv : (realChar δ t (recR w⁻¹) : ℂ) = (realChar δ (-t) (recR w) : ℂ) := by
        rw [map_inv, map_inv, Units.val_inv_eq_inv_val, realChar_coe, realChar_coe,
          mul_inv, ← inv_pow, ← Complex.exp_neg]
        rw [show (signC (recR w : ℝ))⁻¹ = signC (recR w : ℝ) by
          by_cases h : (recR w : ℝ) < 0
          · simp only [signC, ite_eq_left h, inv_neg, inv_one]
          · simp only [signC, ite_eq_right h, inv_one]]
        have hneg : -(t * (Real.log |(recR w : ℝ)| : ℂ)) = -t * (Real.log |(recR w : ℝ)| : ℂ) := by
          ring
        rw [hneg]
      have hf := map_smul f (realChar δ t (recR w⁻¹) : ℂ) (1 : ℂ)
      rw [smul_eq_mul, mul_one, smul_eq_mul] at hf
      exact hf.trans (congrArg (fun x => x * f 1) hinv))

noncomputable def dual_repR2_equiv (n : ℤ) (t : ℂ) :
    Representation.Equiv (repR2 n t).dual (repR2 n (-t)) :=
  Representation.Equiv.mk
    { toFun := fun f => ![f ![0, 1], (-1 : ℂ) ^ n * f ![1, 0]]
      map_add' := fun f g => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c f => by ext i; fin_cases i <;> simp [mul_left_comm]
      invFun := fun v =>
        { toFun := fun u => (-1 : ℂ) ^ n * v 1 * u 0 + v 0 * u 1
          map_add' := fun a b => by simp; ring
          map_smul' := fun c a => by simp; ring }
      left_inv := fun f => by
        apply LinearMap.ext; intro u
        have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by ext i; fin_cases i <;> simp
        conv_rhs => rw [hu, map_add, map_smul, map_smul]
        have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show n + n = 2 * n by ring, zpow_mul]
          norm_num
        change (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * f ![1, 0]) * u 0 + f ![0, 1] * u 1 =
          u 0 * f ![1, 0] + u 1 * f ![0, 1]
        rw [← mul_assoc ((-1 : ℂ) ^ n), hsq, one_mul]; ring
      right_inv := fun v => by
        ext i; fin_cases i
        · simp
        · simp [← mul_assoc]
          have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
            rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show n + n = 2 * n by ring, zpow_mul]
            norm_num
          simp [hsq] }
    (fun w => by
      have hinv : ∀ (m : ℤ) (z : ComplexWeil),
          (complexChar m t z⁻¹ : ℂ) = (complexChar (-m) (-t) z : ℂ) := fun m z => by
        rw [map_inv, Units.val_inv_eq_inv_val, complexChar_coe, complexChar_coe,
          mul_inv, ← zpow_neg, ← Complex.exp_neg]
        congr 2; ring
      have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show n + n = 2 * n by ring, zpow_mul]
        norm_num
      have hneg : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [show k + k = 2 * k by ring, zpow_neg, zpow_mul]; norm_num
        · rw [zpow_neg, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
      ext f i
      rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · have hzinv : (complexToRealWeil z)⁻¹ = complexToRealWeil z⁻¹ :=
          (map_inv complexToRealWeil z).symm
        have hvec0 : repR2 n t (complexToRealWeil z)⁻¹ ![0, 1] =
            (complexChar (-n) t z⁻¹ : ℂ) • ![0, 1] := by
          rw [hzinv, repR2_complexToRealWeil]
          funext j; fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              Pi.smul_apply, smul_eq_mul, mul_zero, mul_one]
        have hvec1 : repR2 n t (complexToRealWeil z)⁻¹ ![1, 0] =
            (complexChar n t z⁻¹ : ℂ) • ![1, 0] := by
          rw [hzinv, repR2_complexToRealWeil]
          funext j; fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              Pi.smul_apply, smul_eq_mul, mul_zero, mul_one]
        fin_cases i
        · change f (repR2 n t (complexToRealWeil z)⁻¹ ![0, 1]) =
            (repR2 n (-t) (complexToRealWeil z) ![f ![0, 1], (-1 : ℂ) ^ n * f ![1, 0]]) 0
          rw [hvec0, map_smul, smul_eq_mul, hinv (-n) z, neg_neg, repR2_complexToRealWeil]
          rfl
        · change (-1 : ℂ) ^ n * f (repR2 n t (complexToRealWeil z)⁻¹ ![1, 0]) =
            (repR2 n (-t) (complexToRealWeil z) ![f ![0, 1], (-1 : ℂ) ^ n * f ![1, 0]]) 1
          rw [hvec1, map_smul, smul_eq_mul, hinv n z, repR2_complexToRealWeil]
          change (-1 : ℂ) ^ n * ((complexChar (-n) (-t) z : ℂ) * f ![1, 0]) =
            (complexChar (-n) (-t) z : ℂ) * ((-1 : ℂ) ^ n * f ![1, 0])
          ring
      · have hwinv : (weilJ * complexToRealWeil z)⁻¹ =
            weilJ * complexToRealWeil (-1 * (star z)⁻¹) := by
          apply mul_eq_one_iff_inv_eq.mp
          calc (weilJ * complexToRealWeil z) * (weilJ * complexToRealWeil (-1 * (star z)⁻¹))
              = weilJ * (complexToRealWeil z * weilJ) * complexToRealWeil (-1 * (star z)⁻¹) := by group
            _ = (weilJ * weilJ) * complexToRealWeil (star z) * complexToRealWeil (-1 * (star z)⁻¹) := by
                rw [complexToRealWeil_mul_weilJ]; group
            _ = complexToRealWeil (-1 * star z * (-1 * (star z)⁻¹)) := by
                rw [weilJ_mul_self, ← map_mul, ← map_mul]
            _ = 1 := by
                have : (-1 : ComplexWeil) * star z * (-1 * (star z)⁻¹) = 1 := by
                  simp [mul_comm]
                rw [this, map_one]
        fin_cases i
        · change f (repR2 n t (weilJ * complexToRealWeil z)⁻¹ ![0, 1]) =
            (repR2Map n (-t) (weilJ * complexToRealWeil z) ![f ![0, 1], (-1 : ℂ) ^ n * f ![1, 0]]) 0
          rw [hwinv]
          have hval : (-1 : ℂ) ^ n * (complexChar (-n) t (-1 * (star z)⁻¹) : ℂ) =
              (complexChar (-n) (-t) z : ℂ) := by
            rw [map_mul, Units.val_mul, complexChar_neg_one, hinv (-n) (star z), neg_neg,
              complexChar_star, hneg, ← mul_assoc, hsq, one_mul]
          rw [show repR2 n t (weilJ * complexToRealWeil (-1 * (star z)⁻¹)) ![0, 1] =
              ((-1 : ℂ) ^ n * (complexChar (-n) t (-1 * (star z)⁻¹) : ℂ)) • ![1, 0] by
              ext j; fin_cases j <;> simp [repR2, repR2Map_weilJ_mul],
            map_smul, smul_eq_mul, hval, repR2Map_weilJ_mul]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          calc (complexChar (-n) (-t) z : ℂ) * f ![1, 0]
              = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((complexChar (-n) (-t) z : ℂ) * f ![1, 0]) := by
                  rw [hsq, one_mul]
            _ = (-1 : ℂ) ^ n * (complexChar (-n) (-t) z : ℂ) * ((-1 : ℂ) ^ n * f ![1, 0]) := by ring
        · change (-1 : ℂ) ^ n * f (repR2 n t (weilJ * complexToRealWeil z)⁻¹ ![1, 0]) =
            (repR2Map n (-t) (weilJ * complexToRealWeil z) ![f ![0, 1], (-1 : ℂ) ^ n * f ![1, 0]]) 1
          rw [hwinv]
          have hval : (complexChar n t (-1 * (star z)⁻¹) : ℂ) =
              (-1 : ℂ) ^ n * (complexChar n (-t) z : ℂ) := by
            rw [map_mul, Units.val_mul, complexChar_neg_one, hinv n (star z), complexChar_star, neg_neg]
          rw [show repR2 n t (weilJ * complexToRealWeil (-1 * (star z)⁻¹)) ![1, 0] =
              (complexChar n t (-1 * (star z)⁻¹) : ℂ) • ![0, 1] by
              ext j; fin_cases j <;> simp [repR2, repR2Map_weilJ_mul],
            map_smul, smul_eq_mul, hval, repR2Map_weilJ_mul]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          calc (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (complexChar n (-t) z : ℂ) * f ![0, 1])
              = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((complexChar n (-t) z : ℂ) * f ![0, 1]) := by ring
            _ = (complexChar n (-t) z : ℂ) * f ![0, 1] := by rw [hsq, one_mul])

/-- Determinant of `I(n, t)` equals `η̃_{(n+1) mod 2, 2t}` (Knapp 1994, §3). -/
theorem det_repR2 (n : ℤ) (t : ℂ) (w : RealWeil) :
    LinearMap.det (repR2 n t w) = (realChar ((n : ZMod 2) + 1) (2 * t) (recR w) : ℂ) := by
  let b := Pi.basisFun ℂ (Fin 2)
  rw [← LinearMap.det_toMatrix b]
  have hdet_eq : ∀ z : ComplexWeil, (complexChar n t z : ℂ) * (complexChar (-n) t z : ℂ) =
      Complex.exp (2 * t * Real.log (Complex.normSq (z : ℂ))) := fun z => by
    rw [complexChar_coe, complexChar_coe, Complex.normSq_eq_norm_sq, Real.log_pow]
    calc ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ n * Complex.exp (2 * t * (Real.log ‖(z : ℂ)‖ : ℂ)) *
            (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (-n) * Complex.exp (2 * t * (Real.log ‖(z : ℂ)‖ : ℂ)))
        = (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ n * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (-n)) *
            (Complex.exp (2 * t * (Real.log ‖(z : ℂ)‖ : ℂ)) *
              Complex.exp (2 * t * (Real.log ‖(z : ℂ)‖ : ℂ))) := by ring
      _ = Complex.exp (2 * t * ((2 * Real.log ‖(z : ℂ)‖ : ℝ) : ℂ)) := by
          rw [← zpow_add₀ (div_ne_zero z.ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero)),
            add_neg_cancel, zpow_zero, one_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
  rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · rw [Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Pi.basisFun_repr,
      repR2_complexToRealWeil, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [hdet_eq z, realChar_coe, recR_complexToRealWeil]
    have hpos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
    simp [signC, not_lt.mpr hpos.le]
  · rw [Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Pi.basisFun_repr,
      show repR2 n t (weilJ * complexToRealWeil z) = repR2Map n t (weilJ * complexToRealWeil z) from rfl,
      repR2Map_weilJ_mul, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub]
    rw [show -((-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * (complexChar n t z : ℂ)) =
        (-1 : ℂ) ^ (n + 1) * ((complexChar n t z : ℂ) * (complexChar (-n) t z : ℂ)) by
        rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring]
    rw [hdet_eq z, realChar_coe, recR_weilJ_mul]
    have hpos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
    have hsgn : signC (-Complex.normSq (z : ℂ)) = -1 := by simp [signC]
    have hpow : (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ (((n : ZMod 2) + 1).val) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hmod : (((k + k : ℤ) : ZMod 2) + 1) = 1 := by
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [show (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) by ring, h2,
            zero_mul, zero_add]
        rw [hmod]
        simp only [ZMod.val_one]
        rw [show k + k + 1 = 2 * k + 1 by ring, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
          zpow_mul]; norm_num
      · have hmod : (((2 * k + 1 : ℤ) : ZMod 2) + 1) = 0 := by
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]; decide
        rw [hmod]
        simp [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, zpow_mul]
    rw [hsgn, abs_neg, abs_of_pos hpos, hpow]

/-! ### Semisimplicity criterion, boundedness, multiset bijection, and counterexample (Knapp 1994, §§2–4) -/

/-- Helper: a linear operator `A` on a finite-dimensional `ℂ`-space is diagonalizable
(its eigenspaces span `V`) iff every generalized eigenspace equals its eigenspace. -/
private lemma bounded_end_diagonalizable {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : V ≃ₗ[ℂ] V)
    (hb : ∀ (v : V) (f : Module.Dual ℂ V), ∃ C : ℝ,
      ∀ n : ℕ, ‖f ((A.toLinearMap ^ n) v)‖ ≤ C ∧ ‖f ((A.symm.toLinearMap ^ n) v)‖ ≤ C) :
    (⨆ μ : ℂ, Module.End.eigenspace A.toLinearMap μ) = ⊤ := by
  have heig_norm : ∀ (μ : ℂ) (v : V), v ≠ 0 → A.toLinearMap v = μ • v → ‖μ‖ = 1 := by
    intro μ v hv hAv
    have hμ0 : μ ≠ 0 := fun h0 => hv (A.injective (by simpa [h0] using hAv))
    have hAinv : A.symm.toLinearMap v = μ⁻¹ • v := by
      apply A.injective
      change A (A.symm v) = A (μ⁻¹ • v)
      rw [A.apply_symm_apply, map_smul, show A v = μ • v from hAv, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    obtain ⟨f, hf⟩ := exists_dual_eq_one hv
    obtain ⟨C, hC⟩ := hb v f
    have hpow_pos : ∀ n : ℕ, (A.toLinearMap ^ n) v = μ ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hAv, smul_smul, ← pow_succ]
    have hpow_neg : ∀ n : ℕ, (A.symm.toLinearMap ^ n) v = (μ⁻¹) ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hAinv, smul_smul, ← pow_succ]
    have hbound_pos : ∀ n : ℕ, ‖μ‖ ^ n ≤ C := fun n => by
      have := (hC n).1
      rw [hpow_pos n, map_smul, smul_eq_mul, hf, mul_one, norm_pow] at this
      exact this
    have hbound_neg : ∀ n : ℕ, (‖μ‖⁻¹) ^ n ≤ C := fun n => by
      have := (hC n).2
      rw [hpow_neg n, map_smul, smul_eq_mul, hf, mul_one, norm_pow, norm_inv] at this
      exact this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hinv_gt : 1 < ‖μ‖⁻¹ :=
        one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hμ0, hlt⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (C / (‖μ‖⁻¹ - 1))
      have hbern : 1 + (n : ℝ) * (‖μ‖⁻¹ - 1) ≤ (‖μ‖⁻¹) ^ n := by
        simpa using one_add_mul_le_pow (by linarith : -2 ≤ ‖μ‖⁻¹ - 1) n
      have hpos : 0 < ‖μ‖⁻¹ - 1 := by linarith
      have hC_lt : C < (‖μ‖⁻¹) ^ n := by nlinarith [(div_lt_iff₀ hpos).mp hn]
      linarith [hbound_neg n]
    · obtain ⟨n, hn⟩ := exists_nat_gt (C / (‖μ‖ - 1))
      have hbern : 1 + (n : ℝ) * (‖μ‖ - 1) ≤ ‖μ‖ ^ n := by
        simpa using one_add_mul_le_pow (by linarith : -2 ≤ ‖μ‖ - 1) n
      have hpos : 0 < ‖μ‖ - 1 := by linarith
      have hC_lt : C < ‖μ‖ ^ n := by nlinarith [(div_lt_iff₀ hpos).mp hn]
      linarith [hbound_pos n]
  -- No nontrivial 2×2 Jordan block: (A - μ)^2 v = 0 → (A - μ) v = 0.
  have hno_jordan : ∀ (μ : ℂ) (v : V),
      let B : Module.End ℂ V := A.toLinearMap - μ • LinearMap.id
      B (B v) = 0 → B v = 0 := by
    intro μ v B hv2
    set w : V := B v
    by_contra hw0
    have hAw : A.toLinearMap w = μ • w := by
      have : A.toLinearMap w - μ • w = 0 := by simpa [B] using hv2
      exact sub_eq_zero.mp this
    have hAv : A.toLinearMap v = μ • v + w := by
      have : w = A.toLinearMap v - μ • v := by simp [w, B]
      rw [this]; abel
    have hμ_norm : ‖μ‖ = 1 := heig_norm μ w hw0 hAw
    have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ_norm]; exact one_ne_zero)
    have hli : LinearIndependent ℂ ![v, w] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have happly := congrArg B hc
      rw [map_add, map_smul, map_smul, show B v = w from rfl, show B w = 0 from hv2,
        smul_zero, add_zero, map_zero] at happly
      have hc0 : c 0 = 0 := (smul_eq_zero.mp happly).resolve_right hw0
      simp [hc0] at hc
      have hc1 : c 1 = 0 := hc.resolve_right hw0
      intro i; fin_cases i <;> assumption
    -- Build f : Dual ℂ V with f v = 0, f w = 1 via the quotient V ⧸ (ℂ ∙ v).
    let S : Submodule ℂ V := Submodule.span ℂ {v}
    have hw_not : w ∉ S := by
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have := Fintype.linearIndependent_iff.mp hli ![c, -1] (by
        simp [Fin.sum_univ_two, hc])
      have := this 1; norm_num at this
    have hqw : S.mkQ w ≠ 0 := by
      intro h0
      exact hw_not (by simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h0)
    obtain ⟨f₀, hf₀⟩ := exists_dual_eq_one hqw
    let f : Module.Dual ℂ V := f₀.comp S.mkQ
    have hfv : f v = 0 := by
      change f₀ (S.mkQ v) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr
        (Submodule.subset_span (Set.mem_singleton v)), map_zero]
    have hfw : f w = 1 := hf₀
    obtain ⟨C, hC⟩ := hb v f
    have hpow : ∀ n : ℕ, (A.toLinearMap ^ n) v = μ ^ n • v + ((n : ℂ) * μ ^ (n - 1)) • w := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, map_smul, hAv, hAw,
          smul_add, smul_smul, smul_smul]
        rcases n with _ | n
        · simp [pow_zero]
        · push_cast
          simp only [pow_succ]
          module
    obtain ⟨N, hN⟩ := exists_nat_gt C
    have hle := (hC N).1
    rw [hpow N, map_add, map_smul, map_smul, hfv, hfw,
      smul_eq_mul, mul_zero, zero_add, smul_eq_mul, mul_one,
      norm_mul, norm_pow, hμ_norm, one_pow, mul_one, Complex.norm_natCast] at hle
    linarith
  -- Apply generalized eigenspace decomposition over algebraically closed ℂ.
  have hgen := Module.End.iSup_maxGenEigenspace_eq_top A.toLinearMap
  rw [← top_le_iff, ← hgen]
  refine iSup_le fun μ => ?_
  intro v hv
  have hmem : v ∈ Module.End.eigenspace A.toLinearMap μ := by
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    let B : Module.End ℂ V := A.toLinearMap - μ • LinearMap.id
    have hstep : ∀ m : ℕ, (B ^ m) v = 0 → B v = 0 := by
      intro m
      induction m with
      | zero => intro h0; simp [show v = 0 from h0]
      | succ m ih =>
        intro hm
        rcases m with _ | m
        · simpa using hm
        · apply ih
          have : B (B ((B ^ m) v)) = 0 := by
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply] at hm
            exact hm
          rw [pow_succ', Module.End.mul_apply]
          exact hno_jordan μ _ this
    rw [Module.End.mem_eigenspace_iff]
    exact sub_eq_zero.mp (hstep k hk)
  exact le_iSup (fun μ => Module.End.eigenspace A.toLinearMap μ) μ hmem

/-- Counterexample showing semisimplicity is strictly necessary for the multiset classification:
`z ↦ [[1, log ‖z‖], [0, 1]]`, `j ↦ I₂` is a continuous 2-dimensional complex representation
of `W_ℝ` (and `W_ℂ`) that is not semisimple (Knapp 1994, §§2–3). -/
noncomputable def nonSemisimpleCounterexampleR : Representation ℂ RealWeil (Fin 2 → ℂ) where
  toFun w :=
    { toFun := fun v => ![v 0 + (Real.log (weilNormR w) / 2 : ℝ) * v 1, v 1]
      map_add' := fun u v => by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c v => by
        ext i; fin_cases i
        · simp; ring
        · simp }
  map_one' := by ext v i; fin_cases i <;> simp [weilNormR]
  map_mul' a b := by
    ext v i
    have hlog : Real.log (weilNormR (a * b)) = Real.log (weilNormR a) + Real.log (weilNormR b) := by
      simp only [weilNormR, map_mul, Units.val_mul, abs_mul]
      exact Real.log_mul (abs_ne_zero.mpr (recR a).ne_zero) (abs_ne_zero.mpr (recR b).ne_zero)
    fin_cases i
    · simp [hlog]; ring
    · simp

lemma isContinuousRep_nonSemisimpleCounterexampleR :
    IsContinuousRep nonSemisimpleCounterexampleR := by
  intro v
  have hlog : Continuous fun w : RealWeil => ((Real.log (weilNormR w) / 2 : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp ?_
    refine Continuous.div_const ?_ 2
    have hwn : Continuous weilNormR := continuous_abs.comp (Units.continuous_val.comp continuous_recR)
    exact hwn.log fun w => abs_ne_zero.mpr (recR w).ne_zero
  exact continuous_pi fun i => by
    fin_cases i
    · exact continuous_const.add (hlog.mul continuous_const)
    · exact continuous_const

theorem not_isSemisimple_nonSemisimpleCounterexampleR :
    ¬ nonSemisimpleCounterexampleR.IsSemisimpleRepresentation := by
  intro hss
  let L : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![1, 0]}
  have hL_inv : ∀ w, L ≤ L.comap (nonSemisimpleCounterexampleR w) := by
    intro w v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    change nonSemisimpleCounterexampleR w (c • ![1, 0]) ∈ L
    rw [map_smul]
    refine L.smul_mem c ?_
    have heq : nonSemisimpleCounterexampleR w ![1, 0] = ![1, 0] := by
      funext i; fin_cases i
      · change (1 : ℂ) + (Real.log (weilNormR w) / 2 : ℝ) * 0 = 1; ring
      · rfl
    rw [heq]; exact Submodule.subset_span (Set.mem_singleton _)
  let S : Subrepresentation nonSemisimpleCounterexampleR := ⟨L, hL_inv⟩
  obtain ⟨T, hT_disj, hT_codisj⟩ := hss.exists_isCompl S
  have htop : S.toSubmodule ⊔ T.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hT_codisj)
  have hbot : S.toSubmodule ⊓ T.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hT_disj)
  have he1 : (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule ⊔ T.toSubmodule := by rw [htop]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp he1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hv1 : v 1 = 1 := by
    have := congrFun huv 1; simpa using this
  let z : ComplexWeil := Units.mk0 (Complex.exp 1) (Complex.exp_ne_zero 1)
  have hlog : Real.log (weilNormR (complexToRealWeil z)) / 2 = 1 := by
    rw [weilNormR_complexToRealWeil, weilNormC, Complex.normSq_eq_norm_sq, Real.log_pow]
    change (2 : ℝ) * Real.log ‖Complex.exp 1‖ / 2 = 1
    rw [Complex.norm_exp, Complex.one_re, Real.log_exp]; ring
  have hdiff : nonSemisimpleCounterexampleR (complexToRealWeil z) v - v ∈ T.toSubmodule :=
    T.toSubmodule.sub_mem (T.apply_mem_toSubmodule _ hv) hv
  have hdiff_eq : nonSemisimpleCounterexampleR (complexToRealWeil z) v - v = ![1, 0] := by
    have hlogC : ((Real.log (weilNormC z) : ℝ) : ℂ) / 2 = 1 := by
      have : Real.log (weilNormC z) / 2 = 1 := by simpa [weilNormR_complexToRealWeil] using hlog
      exact_mod_cast this
    ext i; fin_cases i
    · simp [nonSemisimpleCounterexampleR, hlogC, hv1]
    · simp [nonSemisimpleCounterexampleR]
  rw [hdiff_eq] at hdiff
  have hmem_inf : (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule ⊓ T.toSubmodule :=
    ⟨Submodule.subset_span (Set.mem_singleton _), hdiff⟩
  rw [hbot] at hmem_inf
  have := congrFun hmem_inf 0
  norm_num at this

theorem not_isSemisimple_nonSemisimpleCounterexampleC :
    ¬ Representation.IsSemisimpleRepresentation
        (nonSemisimpleCounterexampleR.comp complexToRealWeil) := by
  intro hss
  let L : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![1, 0]}
  have hL_inv : ∀ z, L ≤ L.comap ((nonSemisimpleCounterexampleR.comp complexToRealWeil) z) := by
    intro z v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    change nonSemisimpleCounterexampleR (complexToRealWeil z) (c • ![1, 0]) ∈ L
    rw [map_smul]
    refine L.smul_mem c ?_
    have heq : nonSemisimpleCounterexampleR (complexToRealWeil z) ![1, 0] = ![1, 0] := by
      funext i; fin_cases i
      · change (1 : ℂ) + (Real.log (weilNormR (complexToRealWeil z)) / 2 : ℝ) * 0 = 1; ring
      · rfl
    rw [heq]; exact Submodule.subset_span (Set.mem_singleton _)
  let S : Subrepresentation (nonSemisimpleCounterexampleR.comp complexToRealWeil) := ⟨L, hL_inv⟩
  obtain ⟨T, hT_disj, hT_codisj⟩ := hss.exists_isCompl S
  have htop : S.toSubmodule ⊔ T.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hT_codisj)
  have hbot : S.toSubmodule ⊓ T.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hT_disj)
  have he1 : (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule ⊔ T.toSubmodule := by rw [htop]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp he1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hv1 : v 1 = 1 := by
    have := congrFun huv 1; simpa using this
  let z : ComplexWeil := Units.mk0 (Complex.exp 1) (Complex.exp_ne_zero 1)
  have hlog : Real.log (weilNormR (complexToRealWeil z)) / 2 = 1 := by
    rw [weilNormR_complexToRealWeil, weilNormC, Complex.normSq_eq_norm_sq, Real.log_pow]
    change (2 : ℝ) * Real.log ‖Complex.exp 1‖ / 2 = 1
    rw [Complex.norm_exp, Complex.one_re, Real.log_exp]; ring
  have hdiff : nonSemisimpleCounterexampleR (complexToRealWeil z) v - v ∈ T.toSubmodule :=
    T.toSubmodule.sub_mem (T.apply_mem_toSubmodule z hv) hv
  have hdiff_eq : nonSemisimpleCounterexampleR (complexToRealWeil z) v - v = ![1, 0] := by
    have hlogC : ((Real.log (weilNormC z) : ℝ) : ℂ) / 2 = 1 := by
      have : Real.log (weilNormC z) / 2 = 1 := by simpa [weilNormR_complexToRealWeil] using hlog
      exact_mod_cast this
    ext i; fin_cases i
    · simp [nonSemisimpleCounterexampleR, hlogC, hv1]
    · simp [nonSemisimpleCounterexampleR]
  rw [hdiff_eq] at hdiff
  have hmem_inf : (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule ⊓ T.toSubmodule :=
    ⟨Submodule.subset_span (Set.mem_singleton _), hdiff⟩
  rw [hbot] at hmem_inf
  have := congrFun hmem_inf 0
  norm_num at this

/-! ### Tensor products of canonical representations (Knapp 1994, §3) -/

/-- `χ_{n, t} ⊗ χ_{m, s} ≅ χ_{n+m, t+s}`. -/
noncomputable def tprod_repC_equiv (n m : ℤ) (t s : ℂ) :
    Representation.Equiv ((repC n t).tprod (repC m s)) (repC (n + m) (t + s)) :=
  Representation.Equiv.mk (TensorProduct.lid ℂ ℂ) fun z => by
    apply TensorProduct.ext'
    intro a b
    have hmul : (complexChar n t z : ℂ) * (complexChar m s z : ℂ) =
        (complexChar (n + m) (t + s) z : ℂ) := by
      simp only [complexChar_coe]
      rw [zpow_add₀ (div_ne_zero z.ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero)),
        show 2 * (t + s) * Real.log ‖(z : ℂ)‖ =
          2 * t * Real.log ‖(z : ℂ)‖ + 2 * s * Real.log ‖(z : ℂ)‖ by ring,
        Complex.exp_add]
      ring
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, repC, repOfChar_apply, smul_eq_mul]
    rw [← hmul]; ring

/-- `η̃_{δ₁, t} ⊗ η̃_{δ₂, s} ≅ η̃_{δ₁ + δ₂, t + s}`. -/
noncomputable def tprod_repR1_equiv (δ₁ δ₂ : ZMod 2) (t s : ℂ) :
    Representation.Equiv ((repR1 δ₁ t).tprod (repR1 δ₂ s)) (repR1 (δ₁ + δ₂) (t + s)) :=
  Representation.Equiv.mk (TensorProduct.lid ℂ ℂ) fun w => by
    apply TensorProduct.ext'
    intro a b
    have hmul : (realChar δ₁ t (recR w) : ℂ) * (realChar δ₂ s (recR w) : ℂ) =
        (realChar (δ₁ + δ₂) (t + s) (recR w) : ℂ) := by
      simp only [realChar_coe]
      rw [show signC (recR w : ℝ) ^ δ₁.val * Complex.exp (t * Real.log |(recR w : ℝ)|) *
          (signC (recR w : ℝ) ^ δ₂.val * Complex.exp (s * Real.log |(recR w : ℝ)|)) =
          (signC (recR w : ℝ) ^ δ₁.val * signC (recR w : ℝ) ^ δ₂.val) *
          (Complex.exp (t * Real.log |(recR w : ℝ)|) * Complex.exp (s * Real.log |(recR w : ℝ)|)) by ring,
        signC_pow_zmod2_add, ← Complex.exp_add, ← add_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, repR1, repOfChar_apply,
      MonoidHom.comp_apply, smul_eq_mul]
    rw [← hmul]; ring

/-- `I(n, t) ⊗ η̃_{δ, s} ≅ I(n, t + s)`. -/
noncomputable def tprod_repR2_repR1_equiv (n : ℤ) (δ : ZMod 2) (t s : ℂ) :
    Representation.Equiv ((repR2 n t).tprod (repR1 δ s)) (repR2 n (t + s)) := by
  let eLin' : ((Fin 2 → ℂ) ⊗[ℂ] ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    (TensorProduct.rid ℂ (Fin 2 → ℂ)).trans
      { toFun := fun v => ![v 0, (-1 : ℂ) ^ δ.val * v 1]
        map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm]
        invFun := fun v => ![v 0, (-1 : ℂ) ^ δ.val * v 1]
        left_inv := fun v => by
          ext i; fin_cases i <;> simp [← mul_assoc]
          have hsq : (-1 : ℂ) ^ δ.val * (-1 : ℂ) ^ δ.val = 1 := by
            rw [← mul_pow]; norm_num
          simp [hsq]
        right_inv := fun v => by
          ext i; fin_cases i <;> simp [← mul_assoc]
          have hsq : (-1 : ℂ) ^ δ.val * (-1 : ℂ) ^ δ.val = 1 := by
            rw [← mul_pow]; norm_num
          simp [hsq] }
  refine Representation.Equiv.mk eLin' fun w => ?_
  apply TensorProduct.ext'
  intro v c
  have hchar_mul : ∀ (m : ℤ) (z : ComplexWeil),
      (complexChar m t z : ℂ) * Complex.exp (s * Real.log (Complex.normSq (z : ℂ))) =
        (complexChar m (t + s) z : ℂ) := fun m z => by
    simp only [complexChar_coe, Complex.normSq_eq_norm_sq, Real.log_pow]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsq : (-1 : ℂ) ^ δ.val * (-1 : ℂ) ^ δ.val = 1 := by rw [← mul_pow]; norm_num
  have hfin2 : ∀ f g : Fin 2 → ℂ, f 0 = g 0 → f 1 = g 1 → f = g :=
    fun f g h0 h1 => funext fun i => by fin_cases i <;> assumption
  rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have hpos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
    have hr : (realChar δ s (recR (complexToRealWeil z)) : ℂ) =
        Complex.exp (s * Real.log (Complex.normSq (z : ℂ))) := by
      rw [realChar_coe, recR_complexToRealWeil,
        show signC (Complex.normSq (z : ℂ)) = 1 by simp [signC, not_lt.mpr hpos.le],
        one_pow, one_mul, abs_of_pos hpos]
    refine hfin2 _ _ ?_ ?_
    · simp only [eLin', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.coe_mk, Representation.tprod_apply, TensorProduct.map_tmul,
        TensorProduct.rid_tmul, Matrix.cons_val_zero,
        repR1, repR2_complexToRealWeil]
      change (realChar δ s (recR (complexToRealWeil z)) : ℂ) * c *
          ((complexChar n t z : ℂ) * v 0) =
        (complexChar n (t + s) z : ℂ) * (c * v 0)
      rw [hr, ← hchar_mul n z]; ring
    · simp only [eLin', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.coe_mk, Representation.tprod_apply, TensorProduct.map_tmul,
        TensorProduct.rid_tmul, Matrix.cons_val_zero,
        Matrix.cons_val_one,
        repR1, repR2_complexToRealWeil]
      change (-1 : ℂ) ^ δ.val * ((realChar δ s (recR (complexToRealWeil z)) : ℂ) * c *
          ((complexChar (-n) t z : ℂ) * v 1)) =
        (complexChar (-n) (t + s) z : ℂ) * ((-1 : ℂ) ^ δ.val * (c * v 1))
      rw [hr, ← hchar_mul (-n) z]; ring
  · have hpos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
    have hr : (realChar δ s (recR (weilJ * complexToRealWeil z)) : ℂ) =
        (-1 : ℂ) ^ δ.val * Complex.exp (s * Real.log (Complex.normSq (z : ℂ))) := by
      rw [realChar_coe, recR_weilJ_mul,
        show signC (-Complex.normSq (z : ℂ)) = -1 by simp [signC],
        abs_neg, abs_of_pos hpos]
    refine hfin2 _ _ ?_ ?_
    · simp only [eLin', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.coe_mk, Representation.tprod_apply, TensorProduct.map_tmul,
        TensorProduct.rid_tmul, Matrix.cons_val_zero,
                repR1, MonoidHom.coe_mk, OneHom.coe_mk, repR2, repR2Map_weilJ_mul]
      change (realChar δ s (recR (weilJ * complexToRealWeil z)) : ℂ) * c *
          ((-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * v 1) =
        (-1 : ℂ) ^ n * (complexChar (-n) (t + s) z : ℂ) * ((-1 : ℂ) ^ δ.val * (c * v 1))
      rw [hr, ← hchar_mul (-n) z]; ring
    · simp only [eLin', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.coe_mk, Representation.tprod_apply, TensorProduct.map_tmul,
        TensorProduct.rid_tmul, Matrix.cons_val_zero,
        Matrix.cons_val_one,
        repR1, MonoidHom.coe_mk, OneHom.coe_mk, repR2, repR2Map_weilJ_mul]
      change (-1 : ℂ) ^ δ.val * ((realChar δ s (recR (weilJ * complexToRealWeil z)) : ℂ) * c *
          ((complexChar n t z : ℂ) * v 0)) =
        (complexChar n (t + s) z : ℂ) * (c * v 0)
      rw [hr, ← hchar_mul n z]
      calc (-1 : ℂ) ^ δ.val * ((-1 : ℂ) ^ δ.val * Complex.exp (s * Real.log (Complex.normSq (z : ℂ))) * c *
              ((complexChar n t z : ℂ) * v 0))
          = ((-1 : ℂ) ^ δ.val * (-1 : ℂ) ^ δ.val) *
              ((complexChar n t z : ℂ) * Complex.exp (s * Real.log (Complex.normSq (z : ℂ))) * (c * v 0)) := by ring
        _ = (complexChar n t z : ℂ) * Complex.exp (s * Real.log (Complex.normSq (z : ℂ))) * (c * v 0) := by
            rw [hsq, one_mul]

/-- `I(n, t) ⊗ I(m, s) ≅ I(n + m, t + s) ⊕ I(n - m, t + s)` (Knapp 1994, §3).
When `n = m`, combine with `repR2ZeroEquiv` to get
`I(2n, t + s) ⊕ η̃_{0, t + s} ⊕ η̃_{1, t + s}`. -/
noncomputable def tprod_repR2_repR2_equiv (n m : ℤ) (t s : ℂ) :
    Representation.Equiv ((repR2 n t).tprod (repR2 m s))
      ((repR2 (n + m) (t + s)).prod (repR2 (n - m) (t + s))) := by
  let e0 : Fin 2 → ℂ := ![1, 0]
  let e1 : Fin 2 → ℂ := ![0, 1]
  have hsq : ∀ k : ℤ, (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := fun k => by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + k = 2 * k by ring, zpow_mul]; norm_num
  let toLin : ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v =>
              (![u 0 * v 0, u 1 * v 1], ![u 0 * v 1, (-1 : ℂ) ^ m * u 1 * v 0])
            map_add' := fun v₁ v₂ => by ext i <;> fin_cases i <;> simp <;> ring
            map_smul' := fun c v => by ext i <;> fin_cases i <;> simp <;> ring }
        map_add' := fun u₁ u₂ => by ext v i <;> fin_cases i <;> simp <;> ring
        map_smul' := fun c u => by ext v i <;> fin_cases i <;> simp <;> ring }
  let invLin : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
    { toFun := fun p =>
        p.1 0 • (e0 ⊗ₜ[ℂ] e0) + p.1 1 • (e1 ⊗ₜ[ℂ] e1) +
        p.2 0 • (e0 ⊗ₜ[ℂ] e1) + ((-1 : ℂ) ^ m * p.2 1) • (e1 ⊗ₜ[ℂ] e0)
      map_add' := fun p q => by simp [add_smul, mul_add]; abel
      map_smul' := fun c p => by simp [smul_add, smul_smul]; ring_nf }
  let eLin : ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ≃ₗ[ℂ] ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
    LinearEquiv.ofLinearMap toLin invLin
      (by
        apply LinearMap.ext; rintro ⟨p1, p2⟩
        apply Prod.ext <;> (funext i; fin_cases i) <;>
          simp only [LinearMap.comp_apply, LinearMap.id_apply, toLin, invLin,
            LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, TensorProduct.lift.tmul,
            e0, e1, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
        rw [mul_right_comm, hsq m, one_mul]
      )
      (by
        apply TensorProduct.ext'
        intro u v
        have hu : u = u 0 • e0 + u 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
        have hv : v = v 0 • e0 + v 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
        change invLin (toLin (u ⊗ₜ[ℂ] v)) = u ⊗ₜ[ℂ] v
        conv_rhs => rw [hu, hv, TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.tmul_add]
        simp only [toLin, invLin, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul]
        rw [show (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * u 1 * v 0) = u 1 * v 0 by
          rw [← mul_assoc, ← mul_assoc, hsq, one_mul]]
        simp only [mul_comm (v 0), mul_comm (v 1)]
        abel)
  have hchar_mul : ∀ (a b : ℤ) (z : ComplexWeil),
      (complexChar a t z : ℂ) * (complexChar b s z : ℂ) =
        (complexChar (a + b) (t + s) z : ℂ) := fun a b z => by
    simp only [complexChar_coe]
    rw [zpow_add₀ (div_ne_zero z.ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero)),
      show 2 * (t + s) * Real.log ‖(z : ℂ)‖ =
        2 * t * Real.log ‖(z : ℂ)‖ + 2 * s * Real.log ‖(z : ℂ)‖ by ring,
      Complex.exp_add]
    ring
  have hpow_sub : (-1 : ℂ) ^ (n - m) = (-1 : ℂ) ^ (n + m) := by
    rw [show n + m = (n - m) + 2 * m by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
  have hfin2 : ∀ f g : Fin 2 → ℂ, f 0 = g 0 → f 1 = g 1 → f = g :=
    fun f g h0 h1 => funext fun i => by fin_cases i <;> assumption
  refine Representation.Equiv.mk eLin fun w => ?_
  apply TensorProduct.ext'
  intro u v
  rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · refine Prod.ext (hfin2 _ _ ?_ ?_) (hfin2 _ _ ?_ ?_)
    · change (repR2 n t (complexToRealWeil z) u 0) * (repR2 m s (complexToRealWeil z) v 0) =
        (repR2 (n + m) (t + s) (complexToRealWeil z) ![u 0 * v 0, u 1 * v 1]) 0
      rw [repR2_complexToRealWeil, repR2_complexToRealWeil, repR2_complexToRealWeil]
      change ((complexChar n t z : ℂ) * u 0) * ((complexChar m s z : ℂ) * v 0) =
        (complexChar (n + m) (t + s) z : ℂ) * (u 0 * v 0)
      rw [← hchar_mul n m z]; ring
    · change (repR2 n t (complexToRealWeil z) u 1) * (repR2 m s (complexToRealWeil z) v 1) =
        (repR2 (n + m) (t + s) (complexToRealWeil z) ![u 0 * v 0, u 1 * v 1]) 1
      rw [repR2_complexToRealWeil, repR2_complexToRealWeil, repR2_complexToRealWeil]
      change ((complexChar (-n) t z : ℂ) * u 1) * ((complexChar (-m) s z : ℂ) * v 1) =
        (complexChar (-(n + m)) (t + s) z : ℂ) * (u 1 * v 1)
      rw [show -(n + m) = -n + -m by ring, ← hchar_mul (-n) (-m) z]; ring
    · change (repR2 n t (complexToRealWeil z) u 0) * (repR2 m s (complexToRealWeil z) v 1) =
        (repR2 (n - m) (t + s) (complexToRealWeil z) ![u 0 * v 1, (-1 : ℂ) ^ m * u 1 * v 0]) 0
      rw [repR2_complexToRealWeil, repR2_complexToRealWeil, repR2_complexToRealWeil]
      change ((complexChar n t z : ℂ) * u 0) * ((complexChar (-m) s z : ℂ) * v 1) =
        (complexChar (n - m) (t + s) z : ℂ) * (u 0 * v 1)
      rw [show n - m = n + -m by ring, ← hchar_mul n (-m) z]; ring
    · change (-1 : ℂ) ^ m * (repR2 n t (complexToRealWeil z) u 1) * (repR2 m s (complexToRealWeil z) v 0) =
        (repR2 (n - m) (t + s) (complexToRealWeil z) ![u 0 * v 1, (-1 : ℂ) ^ m * u 1 * v 0]) 1
      rw [repR2_complexToRealWeil, repR2_complexToRealWeil, repR2_complexToRealWeil]
      change (-1 : ℂ) ^ m * ((complexChar (-n) t z : ℂ) * u 1) * ((complexChar m s z : ℂ) * v 0) =
        (complexChar (-(n - m)) (t + s) z : ℂ) * ((-1 : ℂ) ^ m * u 1 * v 0)
      rw [show -(n - m) = -n + m by ring, ← hchar_mul (-n) m z]; ring
  · refine Prod.ext (hfin2 _ _ ?_ ?_) (hfin2 _ _ ?_ ?_)
    · change (repR2Map n t (weilJ * complexToRealWeil z) u 0) * (repR2Map m s (weilJ * complexToRealWeil z) v 0) =
        (repR2Map (n + m) (t + s) (weilJ * complexToRealWeil z) ![u 0 * v 0, u 1 * v 1]) 0
      rw [repR2Map_weilJ_mul, repR2Map_weilJ_mul, repR2Map_weilJ_mul]
      change ((-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * u 1) *
          ((-1 : ℂ) ^ m * (complexChar (-m) s z : ℂ) * v 1) =
        (-1 : ℂ) ^ (n + m) * (complexChar (-(n + m)) (t + s) z : ℂ) * (u 1 * v 1)
      rw [show -(n + m) = -n + -m by ring, ← hchar_mul (-n) (-m) z,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
    · change (repR2Map n t (weilJ * complexToRealWeil z) u 1) * (repR2Map m s (weilJ * complexToRealWeil z) v 1) =
        (repR2Map (n + m) (t + s) (weilJ * complexToRealWeil z) ![u 0 * v 0, u 1 * v 1]) 1
      rw [repR2Map_weilJ_mul, repR2Map_weilJ_mul, repR2Map_weilJ_mul]
      change ((complexChar n t z : ℂ) * u 0) * ((complexChar m s z : ℂ) * v 0) =
        (complexChar (n + m) (t + s) z : ℂ) * (u 0 * v 0)
      rw [← hchar_mul n m z]; ring
    · change (repR2Map n t (weilJ * complexToRealWeil z) u 0) * (repR2Map m s (weilJ * complexToRealWeil z) v 1) =
        (repR2Map (n - m) (t + s) (weilJ * complexToRealWeil z) ![u 0 * v 1, (-1 : ℂ) ^ m * u 1 * v 0]) 0
      rw [repR2Map_weilJ_mul, repR2Map_weilJ_mul, repR2Map_weilJ_mul]
      change ((-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * u 1) * ((complexChar m s z : ℂ) * v 0) =
        (-1 : ℂ) ^ (n - m) * (complexChar (-(n - m)) (t + s) z : ℂ) * ((-1 : ℂ) ^ m * u 1 * v 0)
      rw [hpow_sub, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show -(n - m) = -n + m by ring, ← hchar_mul (-n) m z]
      calc (-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * u 1 * ((complexChar m s z : ℂ) * v 0)
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) *
              (complexChar m s z : ℂ) * u 1 * v 0) := by rw [hsq, one_mul]; ring
        _ = _ := by ring
    · change (-1 : ℂ) ^ m * (repR2Map n t (weilJ * complexToRealWeil z) u 1) * (repR2Map m s (weilJ * complexToRealWeil z) v 0) =
        (repR2Map (n - m) (t + s) (weilJ * complexToRealWeil z) ![u 0 * v 1, (-1 : ℂ) ^ m * u 1 * v 0]) 1
      rw [repR2Map_weilJ_mul, repR2Map_weilJ_mul, repR2Map_weilJ_mul]
      change (-1 : ℂ) ^ m * ((complexChar n t z : ℂ) * u 0) *
          ((-1 : ℂ) ^ m * (complexChar (-m) s z : ℂ) * v 1) =
        (complexChar (n - m) (t + s) z : ℂ) * (u 0 * v 1)
      rw [show n - m = n + -m by ring, ← hchar_mul n (-m) z]
      calc (-1 : ℂ) ^ m * ((complexChar n t z : ℂ) * u 0) *
              ((-1 : ℂ) ^ m * (complexChar (-m) s z : ℂ) * v 1)
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((complexChar n t z : ℂ) *
              (complexChar (-m) s z : ℂ) * (u 0 * v 1)) := by ring
        _ = _ := by rw [hsq, one_mul]

/-! ### Semisimplicity criterion, boundedness, and multiset classification (Knapp 1994, §§2–4) -/

/-- Helper: prepend a 1-dimensional complex character `χ_{n, t}` to a representation on `Fin d → ℂ`. -/
noncomputable def repConsC (n : ℤ) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ ComplexWeil (Fin d → ℂ)) :
    Representation ℂ ComplexWeil (Fin (1 + d) → ℂ) where
  toFun z :=
    { toFun := fun v i =>
        if h : i.val = 0 then (complexChar n t z : ℂ) * v i
        else ρ z (fun j => v ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩
      map_add' := fun u v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte, Pi.add_apply]; ring
        · simp only [h, ↓reduceDIte, Pi.add_apply]
          exact congrFun (map_add (ρ z) (fun j => u ⟨j.val + 1, by omega⟩)
            (fun j => v ⟨j.val + 1, by omega⟩)) ⟨i.val - 1, by omega⟩
      map_smul' := fun c v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
          exact congrFun (map_smul (ρ z) c (fun j => v ⟨j.val + 1, by omega⟩))
            ⟨i.val - 1, by omega⟩ }
  map_one' := by
    apply LinearMap.ext; intro v; funext i; by_cases h : i.val = 0
    · simp only [h, ↓reduceDIte, map_one, Units.val_one, one_mul,
        LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
    · simp only [h, ↓reduceDIte, map_one, Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))
  map_mul' := fun z w => by
    apply LinearMap.ext; intro v; funext i; by_cases h : i.val = 0
    · simp only [h, ↓reduceDIte, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        map_mul, Units.val_mul, mul_assoc]
    · simp only [h, ↓reduceDIte, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      congr 2

/-- Direct sum of a list of irreducible complex Weil-group representations. -/
noncomputable def repListC : List IrredParamC → Σ (d : ℕ), Representation ℂ ComplexWeil (Fin d → ℂ)
  | [] => ⟨0, Representation.trivial ℂ ComplexWeil (Fin 0 → ℂ)⟩
  | (n, t) :: rest =>
    let tail := repListC rest
    ⟨1 + tail.1, repConsC n t tail.2⟩

/-- Simultaneous eigenspace decomposition for any commuting family of diagonalizable
endomorphisms on a finite-dimensional `ℂ`-vector space. -/
theorem exists_simultaneous_eigenspace_decomp {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : ι → Module.End ℂ V)
    (hcomm : ∀ i j, Commute (T i) (T j))
    (hdiag : ∀ i, (⨆ μ : ℂ, Module.End.eigenspace (T i) μ) = ⊤) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℂ V),
      ∀ k i, ∃ μ : ℂ, T i (b k) = μ • b k := by
  suffices h : ∀ d : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
      Module.finrank ℂ W = d →
      ∀ (S : ι → Module.End ℂ W), (∀ i j, Commute (S i) (S j)) →
      (∀ i, (⨆ μ : ℂ, Module.End.eigenspace (S i) μ) = ⊤) →
      ∃ (b : Module.Basis (Fin d) ℂ W), ∀ k i, ∃ μ : ℂ, S i (b k) = μ • b k by
    obtain ⟨b, hb⟩ := h (Module.finrank ℂ V) V rfl T hcomm hdiag
    exact ⟨Module.finrank ℂ V, b, hb⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W _ _ _ hd S hS hdiagS
    by_cases htriv : d = 0
    · subst htriv
      have : Subsingleton W := Module.finrank_zero_iff.mp hd
      exact ⟨Module.Basis.empty W, fun k => k.elim0⟩
    · have : Nontrivial W := by
        by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
        exact htriv (hd.symm.trans (Module.finrank_zero_of_subsingleton))
      by_cases hall : ∀ i, ∃ μ : ℂ, S i = μ • LinearMap.id
      · let b : Module.Basis (Fin d) ℂ W := Module.finBasisOfFinrankEq ℂ W hd
        exact ⟨b, fun k i => by obtain ⟨μ, hμ⟩ := hall i; exact ⟨μ, by simp [hμ]⟩⟩
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hsup := hdiagS i₀
        have hex_ne : ∃ μ : ℂ, Module.End.eigenspace (S i₀) μ ≠ ⊥ := by
          by_contra h; push Not at h
          have : (⨆ μ : ℂ, Module.End.eigenspace (S i₀) μ) = ⊥ := by simp [h]
          rw [this] at hsup
          exact bot_ne_top hsup
        obtain ⟨μ₀, hμ₀⟩ := hex_ne
        let E : Submodule ℂ W := Module.End.eigenspace (S i₀) μ₀
        have hE_ne_top : E ≠ ⊤ := by
          intro htop; apply hi₀ μ₀; ext w
          have hw : w ∈ E := by rw [htop]; trivial
          simpa [E, Module.End.mem_eigenspace_iff] using hw
        let F : Submodule ℂ W := ⨆ (μ : ℂ) (_ : μ ≠ μ₀), Module.End.eigenspace (S i₀) μ
        have hEF_sup : E ⊔ F = ⊤ := by
          rw [eq_top_iff, ← hsup]
          refine iSup_le fun μ => ?_
          by_cases hμ : μ = μ₀
          · subst hμ; exact le_sup_left
          · exact le_sup_of_le_right (le_iSup₂_of_le μ hμ le_rfl)
        have hEF_disj : E ⊓ F = ⊥ := by
          rw [eq_bot_iff]
          intro v ⟨hvE, hvF⟩
          have hind : iSupIndep fun μ : ℂ => Module.End.eigenspace (S i₀) μ :=
            Module.End.eigenspaces_iSupIndep (S i₀)
          have hdisj : Disjoint (Module.End.eigenspace (S i₀) μ₀)
              (⨆ μ ∈ ({μ₀}ᶜ : Set ℂ), Module.End.eigenspace (S i₀) μ) :=
            hind.disjoint_biSup (by simp)
          exact hdisj.le_bot ⟨hvE, hvF⟩
        have hF_ne_bot : F ≠ ⊥ := by
          intro hFb
          rw [hFb, sup_bot_eq] at hEF_sup
          exact hE_ne_top hEF_sup
        have hE_inv : ∀ i, ∀ v ∈ E, S i v ∈ E := fun i v hv => by
          rw [Module.End.mem_eigenspace_iff] at hv ⊢
          calc S i₀ (S i v) = S i (S i₀ v) := by
                have := congrArg (fun L : Module.End ℂ W => L v) (hS i₀ i).eq
                simpa [Module.End.mul_apply] using this
            _ = S i (μ₀ • v) := by rw [hv]
            _ = μ₀ • S i v := map_smul _ _ _
        have hF_inv : ∀ i, ∀ v ∈ F, S i v ∈ F := fun i => by
          have hle : F ≤ F.comap (S i) := by
            refine iSup₂_le fun μ hμ => ?_
            intro v hv
            change S i v ∈ F
            have hmem : S i v ∈ Module.End.eigenspace (S i₀) μ := by
              rw [Module.End.mem_eigenspace_iff] at hv ⊢
              calc S i₀ (S i v) = S i (S i₀ v) := by
                    have := congrArg (fun L : Module.End ℂ W => L v) (hS i₀ i).eq
                    simpa [Module.End.mul_apply] using this
                _ = S i (μ • v) := by rw [hv]
                _ = μ • S i v := map_smul _ _ _
            exact (le_iSup₂_of_le μ hμ le_rfl : Module.End.eigenspace (S i₀) μ ≤ F) hmem
          exact fun v hv => hle hv
        have hE_lt : Module.finrank ℂ E < d := by rw [← hd]; exact Submodule.finrank_lt hE_ne_top
        have hF_ne_top : F ≠ ⊤ := fun hFt => by
          rw [hFt, inf_top_eq] at hEF_disj; exact hμ₀ hEF_disj
        have hF_lt : Module.finrank ℂ F < d := by rw [← hd]; exact Submodule.finrank_lt hF_ne_top
        have hdiag_restrict : ∀ (U : Submodule ℂ W) (hU : ∀ i, ∀ v ∈ U, S i v ∈ U),
            ∀ i, (⨆ μ : ℂ, Module.End.eigenspace ((S i).restrict (hU i)) μ) = ⊤ := by
          intro U hU i
          have hmem_parts : ∀ (s : Finset ℂ) (f : ℂ → W),
              (∀ μ ∈ s, f μ ∈ Module.End.eigenspace (S i) μ) →
              (∑ μ ∈ s, f μ) ∈ U →
              ∀ μ ∈ s, f μ ∈ U := by
            intro s
            induction s using Finset.strongInductionOn with
            | _ s ih =>
              intro f hfeig hsum μ hμ
              by_cases hcard : s.card ≤ 1
              · have hs : s = {μ} := by
                  rw [Finset.card_le_one] at hcard
                  ext x; simp only [Finset.mem_singleton]
                  exact ⟨fun hx => hcard x hx μ hμ, fun hx => hx ▸ hμ⟩
                subst hs; simpa using hsum
              · have hne : (s.erase μ).Nonempty :=
                  Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hμ]; omega)
                obtain ⟨ν, hν⟩ := hne
                have hν_ne : ν ≠ μ := Finset.ne_of_mem_erase hν
                have hν_mem : ν ∈ s := Finset.mem_of_mem_erase hν
                let g : ℂ → W := fun x => (x - ν) • f x
                have hg_eig : ∀ x ∈ s.erase ν, g x ∈ Module.End.eigenspace (S i) x := fun x hx =>
                  Submodule.smul_mem _ _ (hfeig x (Finset.mem_of_mem_erase hx))
                have hg_sum : ∑ x ∈ s.erase ν, g x = S i (∑ x ∈ s, f x) - ν • (∑ x ∈ s, f x) := by
                  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
                    ← Finset.add_sum_erase s _ hν_mem]
                  have hzero : S i (f ν) - ν • f ν = 0 :=
                    sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp (hfeig ν hν_mem))
                  rw [hzero, zero_add]
                  refine Finset.sum_congr rfl fun x hx => ?_
                  rw [Module.End.mem_eigenspace_iff.mp (hfeig x (Finset.mem_of_mem_erase hx))]
                  dsimp only [g]; rw [sub_smul]
                have hg_in_U : (∑ x ∈ s.erase ν, g x) ∈ U := by
                  rw [hg_sum]
                  exact U.sub_mem (hU i _ hsum) (U.smul_mem ν hsum)
                have hgμ : g μ ∈ U :=
                  ih (s.erase ν) (Finset.erase_ssubset hν_mem) g hg_eig hg_in_U μ
                    (Finset.mem_erase.mpr ⟨hν_ne.symm, hμ⟩)
                have hdiff_ne : μ - ν ≠ 0 := sub_ne_zero.mpr hν_ne.symm
                have := U.smul_mem (μ - ν)⁻¹ hgμ
                simpa [g, smul_smul, inv_mul_cancel₀ hdiff_ne] using this
          rw [eq_top_iff]
          intro ⟨v, hv⟩ _
          have hv_sup : v ∈ ⨆ μ : ℂ, Module.End.eigenspace (S i) μ := by rw [hdiagS i]; trivial
          classical
          obtain ⟨f, hf_sum⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp _ v).mp hv_sup
          let s : Finset ℂ := f.support
          have hfeig : ∀ μ ∈ s, (f μ : W) ∈ Module.End.eigenspace (S i) μ := fun μ _ => (f μ).2
          have hv_eq : ∑ μ ∈ s, (f μ : W) = v := by
            have hf_sum' : (DFinsupp.sumAddHom fun μ => ((S i).eigenspace μ).subtype.toAddMonoidHom) f = v := by
              rw [show (DFinsupp.sumAddHom fun μ => ((S i).eigenspace μ).subtype.toAddMonoidHom) f =
                (DFinsupp.lsum ℕ fun μ => ((S i).eigenspace μ).subtype) f from rfl]
              exact hf_sum
            rw [DFinsupp.sumAddHom_apply] at hf_sum'
            simpa [s, DFinsupp.sum] using hf_sum'
          have hparts : ∀ μ ∈ s, (f μ : W) ∈ U := hmem_parts s (fun μ => (f μ : W)) hfeig (hv_eq.symm ▸ hv)
          change (⟨v, hv⟩ : U) ∈ ⨆ μ : ℂ, Module.End.eigenspace ((S i).restrict (hU i)) μ
          have hv_sub : (⟨v, hv⟩ : U) = ∑ μ ∈ s, (if h : μ ∈ s then (⟨(f μ : W), hparts μ h⟩ : U) else 0) := by
            apply Subtype.ext
            rw [AddSubmonoidClass.coe_finsetSum]
            exact hv_eq.symm.trans (Finset.sum_congr rfl fun μ hμ => by rw [dite_eq_left hμ])
          rw [hv_sub]
          refine Submodule.sum_mem _ fun μ hμ => ?_
          rw [dite_eq_left hμ]
          refine le_iSup (fun μ => Module.End.eigenspace ((S i).restrict (hU i)) μ) μ ?_
          rw [Module.End.mem_eigenspace_iff]
          exact Subtype.ext (Module.End.mem_eigenspace_iff.mp (hfeig μ hμ))
        let SE : ι → Module.End ℂ E := fun i => (S i).restrict (hE_inv i)
        let SF : ι → Module.End ℂ F := fun i => (S i).restrict (hF_inv i)
        have hSE_comm : ∀ i j, Commute (SE i) (SE j) := fun i j => by
          ext ⟨v, hv⟩
          simpa [SE, Module.End.mul_apply] using congrArg (fun L : Module.End ℂ W => L v) (hS i j).eq
        have hSF_comm : ∀ i j, Commute (SF i) (SF j) := fun i j => by
          ext ⟨v, hv⟩
          simpa [SF, Module.End.mul_apply] using congrArg (fun L : Module.End ℂ W => L v) (hS i j).eq
        obtain ⟨bE, hbE⟩ := ih _ hE_lt E rfl SE hSE_comm (hdiag_restrict E hE_inv)
        obtain ⟨bF, hbF⟩ := ih _ hF_lt F rfl SF hSF_comm (hdiag_restrict F hF_inv)
        have hsum_dim : Module.finrank ℂ E + Module.finrank ℂ F = d := by
          rw [← hd]
          have := Submodule.finrank_sup_add_finrank_inf_eq E F
          rw [hEF_sup, hEF_disj, finrank_top, finrank_bot, add_zero] at this
          exact this.symm
        let eEF : (E × F) ≃ₗ[ℂ] W := LinearEquiv.ofBijective
          { toFun := fun p => p.1.1 + p.2.1
            map_add' := fun p q => by simp; abel
            map_smul' := fun c p => by simp [smul_add] }
          ⟨fun p q hpq => by
              have hmem : p.1.1 - q.1.1 ∈ E ⊓ F :=
                ⟨E.sub_mem p.1.2 q.1.2, by
                  have hadd : p.1.1 + p.2.1 = q.1.1 + q.2.1 := hpq
                  have : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
                    calc p.1.1 - q.1.1 = (p.1.1 + p.2.1) - q.1.1 - p.2.1 := by abel
                      _ = (q.1.1 + q.2.1) - q.1.1 - p.2.1 := by rw [hadd]
                      _ = q.2.1 - p.2.1 := by abel
                  rw [this]; exact F.sub_mem q.2.2 p.2.2⟩
              rw [hEF_disj] at hmem
              have h1v : p.1.1 = q.1.1 := sub_eq_zero.mp hmem
              have h2v : p.2.1 = q.2.1 := by
                have hadd : p.1.1 + p.2.1 = q.1.1 + q.2.1 := hpq
                rw [h1v] at hadd; exact add_left_cancel hadd
              exact Prod.ext (Subtype.ext h1v) (Subtype.ext h2v),
            fun w => by
              have hw : w ∈ E ⊔ F := by rw [hEF_sup]; trivial
              obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
              exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩⟩
        let eFin : Fin d ≃ Fin (Module.finrank ℂ E) ⊕ Fin (Module.finrank ℂ F) :=
          (finCongr hsum_dim.symm).trans finSumFinEquiv.symm
        let b : Module.Basis (Fin d) ℂ W :=
          ((bE.prod bF).map eEF).reindex eFin.symm
        refine ⟨b, fun k i => ?_⟩
        rw [show b k = ((bE.prod bF).map eEF) (eFin k) by simp [b]]
        cases hk : eFin k with
        | inl j =>
          obtain ⟨μ, hμ⟩ := hbE j i
          refine ⟨μ, ?_⟩
          have hbk : ((bE.prod bF).map eEF) (Sum.inl j) = (bE j : W) := by
            simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl]
            exact add_zero (bE j : W)
          rw [hbk]
          exact congrArg Subtype.val hμ
        | inr j =>
          obtain ⟨μ, hμ⟩ := hbF j i
          refine ⟨μ, ?_⟩
          have hbk : ((bE.prod bF).map eEF) (Sum.inr j) = (bF j : W) := by
            simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr]
            exact zero_add (bF j : W)
          rw [hbk]
          exact congrArg Subtype.val hμ

/-! ### Induction isomorphism `I(n, t) ≅ Ind_{W_ℂ}^{W_ℝ}(χ_{n, t})` (Knapp 1994, §3) -/

lemma realWeil_cases_right (w : RealWeil) :
    (∃ z : ComplexWeil, w = complexToRealWeil z) ∨
    (∃ z : ComplexWeil, w = complexToRealWeil z * weilJ) := by
  rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · left; exact ⟨z, rfl⟩
  · right; refine ⟨star z, ?_⟩
    calc weilJ * complexToRealWeil z
        = weilJ * complexToRealWeil (star (star z)) := by rw [star_star]
      _ = complexToRealWeil (star z) * weilJ := (complexToRealWeil_mul_weilJ (star z)).symm

private lemma complexToRealWeil_ne_mul_weilJ (z₁ z₂ : ComplexWeil) :
    complexToRealWeil z₁ ≠ complexToRealWeil z₂ * weilJ := fun h => by
  have := congrArg galoisProj h
  simp [galoisProj_complexToRealWeil, galoisProj_weilJ] at this

/-- Explicit isomorphism `I(n, t) ≅ Ind_{W_ℂ}^{W_ℝ}(χ_{n, t})` using Mathlib's
`Representation.ind`. -/
noncomputable def repR2EquivInd (n : ℤ) (t : ℂ) :
    Representation.Equiv (repR2 n t) (Representation.ind complexToRealWeil (repC n t)) := by
  classical
  let φ := complexToRealWeil
  let ρ := repC n t
  let invEntry : RealWeil → ℂ →ₗ[ℂ] (Fin 2 → ℂ) := fun w =>
    if h : ∃ z : ComplexWeil, w = φ z then
      { toFun := fun a => ![(-1 : ℂ) ^ n * (complexChar n t (Classical.choose h)⁻¹ : ℂ) * a, 0]
        map_add' := fun a b => by
          funext i; fin_cases i
          · change _ * (a + b) = _ * a + _ * b; ring
          · change (0 : ℂ) = 0 + 0; ring
        map_smul' := fun r a => by
          funext i; fin_cases i
          · change _ * (r * a) = r * (_ * a); ring
          · change (0 : ℂ) = r * 0; ring }
    else
      { toFun := fun a => ![(0 : ℂ), (complexChar n t (Classical.choose ((realWeil_cases_right w).resolve_left h))⁻¹ : ℂ) * a]
        map_add' := fun a b => by
          funext i; fin_cases i
          · change (0 : ℂ) = 0 + 0; ring
          · change _ * (a + b) = _ * a + _ * b; ring
        map_smul' := fun r a => by
          funext i; fin_cases i
          · change (0 : ℂ) = r * 0; ring
          · change (complexChar n t (Classical.choose ((realWeil_cases_right w).resolve_left h))⁻¹ : ℂ) * (r * a) =
              r * ((complexChar n t (Classical.choose ((realWeil_cases_right w).resolve_left h))⁻¹ : ℂ) * a)
            ring }
  have hinvEntry_inl : ∀ (z : ComplexWeil) (a : ℂ),
      invEntry (φ z) a = ![(-1 : ℂ) ^ n * (complexChar n t z⁻¹ : ℂ) * a, 0] := fun z a => by
    have hex : ∃ z' : ComplexWeil, φ z = φ z' := ⟨z, rfl⟩
    simp only [invEntry, hex, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    have hz : Classical.choose hex = z := (complexToRealWeil_injective (Classical.choose_spec hex)).symm
    rw [hz]
  have hinvEntry_inr : ∀ (z : ComplexWeil) (a : ℂ),
      invEntry (φ z * weilJ) a = ![0, (complexChar n t z⁻¹ : ℂ) * a] := fun z a => by
    have hnot : ¬ ∃ z' : ComplexWeil, φ z * weilJ = φ z' :=
      fun ⟨z', hz'⟩ => complexToRealWeil_ne_mul_weilJ z' z hz'.symm
    simp only [invEntry, hnot, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    have hz : Classical.choose ((realWeil_cases_right (φ z * weilJ)).resolve_left hnot) = z :=
      (complexToRealWeil_injective (mul_right_cancel
        (Classical.choose_spec ((realWeil_cases_right (φ z * weilJ)).resolve_left hnot)))).symm
    rw [hz]
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show n + n = 2 * n by ring, zpow_mul]; norm_num
  let mkInd : RealWeil → ℂ →ₗ[ℂ] Representation.IndV φ ρ := Representation.IndV.mk φ ρ
  have hrel : ∀ (g : ComplexWeil) (h : RealWeil) (a : ℂ),
      mkInd (φ g * h) (ρ g a) = mkInd h a := fun g h a => by
    have hc := Representation.Coinvariants.mk_self_apply
      (Representation.tprod ((Representation.leftRegular ℂ RealWeil).comp φ) ρ)
      g (MonoidAlgebra.single h 1 ⊗ₜ[ℂ] a)
    simpa [mkInd, Representation.IndV.mk, Representation.leftRegular,
      MonoidAlgebra.lsingle_apply, Finsupp.mapDomain_single] using hc
  let toLin : (Fin 2 → ℂ) →ₗ[ℂ] Representation.IndV φ ρ :=
    { toFun := fun v => ((-1 : ℂ) ^ n * v 0) • mkInd 1 1 + v 1 • mkInd weilJ 1
      map_add' := fun u v => by simp [mul_add, add_smul]; abel
      map_smul' := fun c v => by simp [smul_add, smul_smul]; ring_nf }
  let invMap : MonoidAlgebra ℂ RealWeil →ₗ[ℂ] (ℂ →ₗ[ℂ] (Fin 2 → ℂ)) :=
    (Finsupp.lsum (R := ℂ) (S := ℂ) (M := ℂ) (N := ℂ →ₗ[ℂ] (Fin 2 → ℂ)) (fun w =>
      ({ toFun := fun c => c • invEntry w
         map_add' := fun c₁ c₂ => add_smul c₁ c₂ _
         map_smul' := fun r c => by simp [smul_smul] } : ℂ →ₗ[ℂ] (ℂ →ₗ[ℂ] (Fin 2 → ℂ))))).comp
      (MonoidAlgebra.coeffLinearEquiv (R := ℂ) (S := ℂ) (M := RealWeil)).toLinearMap
  let invAux : TensorProduct ℂ (MonoidAlgebra ℂ RealWeil) ℂ →ₗ[ℂ] (Fin 2 → ℂ) :=
    TensorProduct.lift invMap
  have hinvAux_single : ∀ (w : RealWeil) (a : ℂ),
      invAux (MonoidAlgebra.single w 1 ⊗ₜ[ℂ] a) = invEntry w a := fun w a => by
    change invMap (MonoidAlgebra.single w 1) a = invEntry w a
    change (Finsupp.lsum (R := ℂ) (S := ℂ) (M := ℂ) (N := ℂ →ₗ[ℂ] (Fin 2 → ℂ)) (fun w =>
      ({ toFun := fun c => c • invEntry w
         map_add' := fun c₁ c₂ => add_smul c₁ c₂ _
         map_smul' := fun r c => by simp [smul_smul] } : ℂ →ₗ[ℂ] (ℂ →ₗ[ℂ] (Fin 2 → ℂ)))))
      (Finsupp.single w (1 : ℂ)) a = invEntry w a
    rw [Finsupp.lsum_single]
    change ((1 : ℂ) • invEntry w) a = invEntry w a
    simp
  have hinv_equiv : ∀ (g : ComplexWeil),
      invAux ∘ₗ (Representation.tprod ((Representation.ofMulAction ℂ RealWeil RealWeil).comp φ) ρ g) = invAux := by
    intro g
    apply TensorProduct.ext
    apply MonoidAlgebra.lhom_ext'
    intro w
    apply LinearMap.ext; intro a
    apply LinearMap.ext; intro b
    simp only [LinearMap.comp_apply,
      TensorProduct.mk_apply, MonoidAlgebra.lsingle_apply, Representation.tprod_apply,
      TensorProduct.map_tmul, MonoidHom.comp_apply, Representation.ofMulAction_single,
      smul_eq_mul, LinearMap.compr₂ₛₗ_apply]
    change invAux (MonoidAlgebra.single (φ g * w) a ⊗ₜ[ℂ] (ρ g b)) =
      invAux (MonoidAlgebra.single w a ⊗ₜ[ℂ] b)
    have hsm1 : MonoidAlgebra.single (φ g * w) a ⊗ₜ[ℂ] (ρ g b) =
        a • (MonoidAlgebra.single (φ g * w) (1 : ℂ) ⊗ₜ[ℂ] (ρ g b)) := by
      rw [TensorProduct.smul_tmul', MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hsm2 : MonoidAlgebra.single w a ⊗ₜ[ℂ] b =
        a • (MonoidAlgebra.single w (1 : ℂ) ⊗ₜ[ℂ] b) := by
      rw [TensorProduct.smul_tmul', MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsm1, hsm2, map_smul, map_smul, hinvAux_single, hinvAux_single]
    congr 1
    change invEntry (φ g * w) ((complexChar n t g : ℂ) * b) = invEntry w b
    have hcg : (complexChar n t g⁻¹ : ℂ) * (complexChar n t g : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    rcases realWeil_cases_right w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [show φ g * φ z = φ (g * z) from (map_mul φ g z).symm,
        hinvEntry_inl, hinvEntry_inl]
      funext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, mul_inv_rev, map_mul, Units.val_mul]
        calc (-1 : ℂ) ^ n * ((complexChar n t z⁻¹ : ℂ) * (complexChar n t g⁻¹ : ℂ)) *
                ((complexChar n t g : ℂ) * b)
            = (-1 : ℂ) ^ n * (complexChar n t z⁻¹ : ℂ) *
                ((complexChar n t g⁻¹ : ℂ) * (complexChar n t g : ℂ)) * b := by ring
          _ = (-1 : ℂ) ^ n * (complexChar n t z⁻¹ : ℂ) * b := by rw [hcg, mul_one]
      · simp
    · rw [show φ g * (φ z * weilJ) = φ (g * z) * weilJ by rw [← mul_assoc, map_mul],
        hinvEntry_inr, hinvEntry_inr]
      funext i; fin_cases i
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, mul_inv_rev, map_mul, Units.val_mul]
        calc ((complexChar n t z⁻¹ : ℂ) * (complexChar n t g⁻¹ : ℂ)) * ((complexChar n t g : ℂ) * b)
            = (complexChar n t z⁻¹ : ℂ) * ((complexChar n t g⁻¹ : ℂ) * (complexChar n t g : ℂ)) * b := by ring
          _ = (complexChar n t z⁻¹ : ℂ) * b := by rw [hcg, mul_one]
  let invLin : Representation.IndV φ ρ →ₗ[ℂ] (Fin 2 → ℂ) :=
    Representation.Coinvariants.lift _ invAux hinv_equiv
  have hinv_mk : ∀ (w : RealWeil) (a : ℂ), invLin (mkInd w a) = invEntry w a := fun w a => by
    have := congrArg (fun f : TensorProduct ℂ (MonoidAlgebra ℂ RealWeil) ℂ →ₗ[ℂ] (Fin 2 → ℂ) =>
      f (MonoidAlgebra.single w 1 ⊗ₜ[ℂ] a))
      (Representation.Coinvariants.lift_comp_mk _ invAux hinv_equiv)
    exact this.trans (hinvAux_single w a)
  have hmk_smul : ∀ (w : RealWeil) (c a : ℂ), mkInd w (c * a) = c • mkInd w a := fun w c a => by
    have := (mkInd w).map_smul c a; simpa [smul_eq_mul] using this
  let eLin : (Fin 2 → ℂ) ≃ₗ[ℂ] Representation.IndV φ ρ :=
    LinearEquiv.ofLinearMap toLin invLin
      (by
        apply Representation.IndV.hom_ext
        intro w
        apply LinearMap.ext_ring
        change toLin (invLin (mkInd w 1)) = mkInd w 1
        rw [hinv_mk]
        rcases realWeil_cases_right w with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · rw [hinvEntry_inl]
          change ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (complexChar n t z⁻¹ : ℂ) * 1)) • mkInd 1 1 +
              (0 : ℂ) • mkInd weilJ 1 = mkInd (φ z) 1
          rw [zero_smul, add_zero, mul_one, ← mul_assoc, hsq, one_mul, ← hmk_smul]
          have := hrel z⁻¹ (φ z) 1
          simp only [show φ z⁻¹ * φ z = 1 by rw [← map_mul, inv_mul_cancel, map_one]] at this
          exact this
        · rw [hinvEntry_inr]
          change ((-1 : ℂ) ^ n * (0 : ℂ)) • mkInd 1 1 +
              ((complexChar n t z⁻¹ : ℂ) * 1) • mkInd weilJ 1 = mkInd (φ z * weilJ) 1
          rw [mul_zero, zero_smul, zero_add, mul_one, ← hmk_smul]
          have := hrel z⁻¹ (φ z * weilJ) 1
          simp only [show φ z⁻¹ * (φ z * weilJ) = weilJ by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]] at this
          exact this)
      (by
        apply LinearMap.ext; intro v; funext i
        change invLin (((-1 : ℂ) ^ n * v 0) • mkInd 1 1 + v 1 • mkInd weilJ 1) i = v i
        rw [map_add, map_smul, map_smul, hinv_mk, hinv_mk,
          show (1 : RealWeil) = φ 1 by simp [map_one],
          show weilJ = φ 1 * weilJ by simp [map_one],
          hinvEntry_inl, hinvEntry_inr]
        fin_cases i
        · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            inv_one, map_one, Units.val_one, Matrix.cons_val_zero, mul_one, mul_zero, add_zero]
          calc (-1 : ℂ) ^ n * v 0 * (-1 : ℂ) ^ n = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * v 0 := by ring
            _ = v 0 := by rw [hsq, one_mul]
        · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            inv_one, map_one, Units.val_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            mul_one, mul_zero, zero_add])
  have hmk_phi : ∀ (z : ComplexWeil),
      Representation.ind φ ρ (φ z) (mkInd 1 1) = (complexChar n t z : ℂ) • mkInd 1 1 := fun z => by
    rw [Representation.ind_mk, one_mul, show (φ z)⁻¹ = φ z⁻¹ from (map_inv φ z).symm]
    have := hrel z (φ z⁻¹) 1
    rw [show φ z * φ z⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one]] at this
    rw [← this]
    change mkInd 1 ((complexChar n t z : ℂ) * 1) = (complexChar n t z : ℂ) • mkInd 1 1
    simpa only [mul_one] using hmk_smul 1 (complexChar n t z : ℂ) 1
  have hmk_phi_j : ∀ (z : ComplexWeil),
      Representation.ind φ ρ (φ z) (mkInd weilJ 1) = (complexChar (-n) t z : ℂ) • mkInd weilJ 1 := fun z => by
    rw [Representation.ind_mk,
      show (φ z)⁻¹ = φ z⁻¹ from (map_inv φ z).symm,
      show weilJ * φ z⁻¹ = φ (star z⁻¹) * weilJ by
        calc weilJ * φ z⁻¹ = weilJ * φ (star (star z⁻¹)) := by rw [star_star]
          _ = φ (star z⁻¹) * weilJ := (complexToRealWeil_mul_weilJ (star z⁻¹)).symm]
    have hconj_mul : star z * star z⁻¹ = 1 := by rw [← star_mul, mul_comm, mul_inv_cancel, star_one]
    have := hrel (star z) (φ (star z⁻¹) * weilJ) 1
    rw [show φ (star z) * (φ (star z⁻¹) * weilJ) = weilJ by
      rw [← mul_assoc, ← map_mul, hconj_mul, map_one, one_mul]] at this
    rw [← this]
    change mkInd weilJ ((complexChar n t (star z) : ℂ) * 1) = (complexChar (-n) t z : ℂ) • mkInd weilJ 1
    have hsm := hmk_smul weilJ (complexChar n t (star z) : ℂ) 1
    rw [complexChar_star] at hsm
    rw [complexChar_star]
    simpa only [mul_one] using hsm
  have hmk_j_1 : Representation.ind φ ρ weilJ (mkInd 1 1) = (-1 : ℂ) ^ n • mkInd weilJ 1 := by
    rw [Representation.ind_mk, one_mul,
      show weilJ⁻¹ = φ (-1) * weilJ by
        apply mul_eq_one_iff_inv_eq.mp
        have hc : star (-1 : ComplexWeil) = -1 := by
          apply Units.ext; change star (-1 : ℂ) = (-1 : ℂ); simp
        calc weilJ * (φ (-1) * weilJ) = (weilJ * φ (-1)) * weilJ := by rw [mul_assoc]
          _ = (φ (star (-1)) * weilJ) * weilJ := by
              rw [show weilJ * φ (-1) = φ (star (-1)) * weilJ by
                calc weilJ * φ (-1) = weilJ * φ (star (star (-1))) := by rw [star_star]
                  _ = φ (star (-1)) * weilJ := (complexToRealWeil_mul_weilJ (star (-1))).symm]
          _ = φ (-1) * (weilJ * weilJ) := by rw [hc, mul_assoc]
          _ = φ (-1) * φ (-1) := by rw [weilJ_mul_self]
          _ = 1 := by rw [← map_mul]; simp]
    have := hrel (-1) (φ (-1) * weilJ) 1
    rw [show φ (-1) * (φ (-1) * weilJ) = weilJ by
      rw [← mul_assoc, ← map_mul]; simp] at this
    rw [← this]
    change mkInd weilJ ((complexChar n t (-1) : ℂ) * 1) = (-1 : ℂ) ^ n • mkInd weilJ 1
    have hsm := hmk_smul weilJ (complexChar n t (-1) : ℂ) 1
    rw [complexChar_neg_one] at hsm
    rw [complexChar_neg_one]
    simpa only [mul_one] using hsm
  have hmk_j_j : Representation.ind φ ρ weilJ (mkInd weilJ 1) = mkInd 1 1 := by
    rw [Representation.ind_mk, mul_inv_cancel]
  refine Representation.Equiv.mk eLin fun w => ?_
  apply LinearMap.ext; intro v
  rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · change toLin (repR2 n t (φ z) v) =
      Representation.ind φ ρ (φ z) (((-1 : ℂ) ^ n * v 0) • mkInd 1 1 + v 1 • mkInd weilJ 1)
    rw [map_add, map_smul, map_smul, hmk_phi, hmk_phi_j, smul_smul, smul_smul]
    simp only [φ, toLin, LinearMap.coe_mk, AddHom.coe_mk, repR2_complexToRealWeil,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (fun c : ℂ => c • mkInd 1 1) (by ring)
    · exact congrArg (fun c : ℂ => c • mkInd weilJ 1) (by ring)
  · have hstep : Representation.ind φ ρ (weilJ * φ z) (toLin v) =
        Representation.ind φ ρ weilJ (Representation.ind φ ρ (φ z) (toLin v)) := by
      rw [map_mul, Module.End.mul_apply]
    change toLin (repR2Map n t (weilJ * φ z) v) = Representation.ind φ ρ (weilJ * φ z) (toLin v)
    rw [hstep]
    change toLin (repR2Map n t (weilJ * φ z) v) =
      Representation.ind φ ρ weilJ
        (Representation.ind φ ρ (φ z) (((-1 : ℂ) ^ n * v 0) • mkInd 1 1 + v 1 • mkInd weilJ 1))
    rw [map_add, map_smul, map_smul, hmk_phi, hmk_phi_j, smul_smul, smul_smul,
      map_add, map_smul, map_smul, hmk_j_1, hmk_j_j, smul_smul]
    simp only [φ, toLin, LinearMap.coe_mk, AddHom.coe_mk, repR2Map_weilJ_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (add_comm _ _).trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (fun c : ℂ => c • mkInd weilJ 1) (by
        calc (complexChar n t z : ℂ) * v 0 = v 0 * (complexChar n t z : ℂ) := by ring
          _ = (-1 : ℂ) ^ n * v 0 * (complexChar n t z : ℂ) * (-1 : ℂ) ^ n := by
              symm
              calc (-1 : ℂ) ^ n * v 0 * (complexChar n t z : ℂ) * (-1 : ℂ) ^ n
                  = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (v 0 * (complexChar n t z : ℂ)) := by ring
                _ = v 0 * (complexChar n t z : ℂ) := by rw [hsq, one_mul])
    · exact congrArg (fun c : ℂ => c • mkInd 1 1) (by
        calc (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (complexChar (-n) t z : ℂ) * v 1)
            = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (v 1 * (complexChar (-n) t z : ℂ)) := by ring
          _ = v 1 * (complexChar (-n) t z : ℂ) := by rw [hsq, one_mul])

/-- `Ind_{W_ℂ}^{W_ℝ}(χ_{n, t}) ≅ I(n, t)` (Knapp 1994, §3). -/
noncomputable def ind_repC_equiv_repR2 (n : ℤ) (t : ℂ) :
    Representation.Equiv (Representation.ind complexToRealWeil (repC n t)) (repR2 n t) :=
  (repR2EquivInd n t).symm

/-- `Ind_{W_ℂ}^{W_ℝ}(χ_{0, t}) ≅ η̃_{0, t} ⊕ η̃_{1, t}` (Knapp 1994, §3). -/
noncomputable def ind_repC_zero_equiv (t : ℂ) :
    Representation.Equiv (Representation.ind complexToRealWeil (repC 0 t))
      ((repR1 0 t).prod (repR1 1 t)) :=
  (ind_repC_equiv_repR2 0 t).trans (repR2ZeroEquiv t)

/-- `Ind_{W_ℂ}^{W_ℝ}(χ_{n, t}) ≅ I(|n|, t)` (Knapp 1994, §3). -/
noncomputable def ind_repC_equiv_repR2_abs (n : ℤ) (t : ℂ) :
    Representation.Equiv (Representation.ind complexToRealWeil (repC n t))
      (repR2 (n.natAbs : ℤ) t) :=
  (ind_repC_equiv_repR2 n t).trans (if h : 0 ≤ n then
    by rw [Int.natAbs_of_nonneg h]; exact Representation.Equiv.refl _
  else
    by rw [show (n.natAbs : ℤ) = -n by omega]; exact (repR2NegEquiv n t).symm)

/-! ### Semisimplicity criterion, boundedness, and multiset classification (Knapp 1994, §§2–4) -/

/-- A representation whose simple subrepresentations span the whole space is semisimple. -/
theorem isSemisimple_of_sSup_simple_eq_top {G V : Type*} [Monoid G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V)
    (h : sSup { m : Submodule (MonoidAlgebra ℂ G) ρ.asModule |
      IsSimpleModule (MonoidAlgebra ℂ G) m } = ⊤) :
    ρ.IsSemisimpleRepresentation :=
  (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
    (IsSemisimpleModule.of_sSup_simples_eq_top h)

/-- Helper: any nonzero subrepresentation of a finite-dimensional representation contains an
atomic (irreducible) subrepresentation. -/
private lemma exists_atom_le_subrep {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (S : Subrepresentation ρ) (hS : S ≠ ⊥) :
    ∃ A : Subrepresentation ρ,
      IsAtom (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ) A) ∧ A ≤ S := by
  let P : ℕ → Prop := fun d => ∃ T : Subrepresentation ρ, T ≠ ⊥ ∧ T ≤ S ∧
    Module.finrank ℂ T.toSubmodule = d
  have hex : ∃ d, P d := ⟨Module.finrank ℂ S.toSubmodule, S, hS, le_rfl, rfl⟩
  classical
  obtain ⟨A, hA_ne, hA_le, hA_dim⟩ := Nat.find_spec hex
  let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  refine ⟨A, ⟨fun h0 => hA_ne (iso.injective (by simpa [iso] using h0)), fun B hB => ?_⟩, hA_le⟩
  by_contra hB_ne
  let B' : Subrepresentation ρ := iso.symm B
  have hB'_ne : B' ≠ ⊥ := fun h0 => hB_ne (iso.symm.injective (by simpa [B', iso] using h0))
  have hB'_lt : B' < A := by
    rw [show A = iso.symm (iso A) from (iso.symm_apply_apply A).symm]
    exact iso.symm.lt_iff_lt.mpr hB
  have hlt : Module.finrank ℂ B'.toSubmodule < Module.finrank ℂ A.toSubmodule :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hB'_lt.le fun heq =>
      hB'_lt.ne (Subrepresentation.toSubmodule_injective heq))
  exact Nat.find_min hex (hA_dim ▸ hlt) ⟨B', hB'_ne, hB'_lt.le.trans hA_le, rfl⟩

/-- Prepend a 1D real representation `η̃_{δ, t}` to a representation on `Fin d → ℂ`. -/
noncomputable def repConsR1 (δ : ZMod 2) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ)) :
    Representation ℂ RealWeil (Fin (1 + d) → ℂ) where
  toFun w :=
    { toFun := fun v i =>
        if h : i.val = 0 then (realChar δ t (recR w) : ℂ) * v i
        else ρ w (fun j => v ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩
      map_add' := fun u v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte, Pi.add_apply]; ring
        · simp only [h, ↓reduceDIte, Pi.add_apply]
          exact congrFun (map_add (ρ w) (fun j => u ⟨j.val + 1, by omega⟩)
            (fun j => v ⟨j.val + 1, by omega⟩)) ⟨i.val - 1, by omega⟩
      map_smul' := fun c v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
          exact congrFun (map_smul (ρ w) c (fun j => v ⟨j.val + 1, by omega⟩))
            ⟨i.val - 1, by omega⟩ }
  map_one' := by
    apply LinearMap.ext; intro v; funext i; by_cases h : i.val = 0
    · simp only [h, ↓reduceDIte, map_one, Units.val_one, one_mul,
        LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
    · simp only [h, ↓reduceDIte, map_one, Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))
  map_mul' := fun w₁ w₂ => by
    apply LinearMap.ext; intro v; funext i; by_cases h : i.val = 0
    · simp only [h, ↓reduceDIte, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        map_mul, Units.val_mul, mul_assoc]
    · simp only [h, ↓reduceDIte, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      congr 2

/-- Prepend a 2D real representation `I(n, t)` to a representation on `Fin d → ℂ`. -/
noncomputable def repConsR2 (n : ℕ+) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ)) :
    Representation ℂ RealWeil (Fin (2 + d) → ℂ) where
  toFun w :=
    { toFun := fun v i =>
        if h : i.val < 2 then
          repR2 (n : ℤ) t w ![v ⟨0, by omega⟩, v ⟨1, by omega⟩] ⟨i.val, h⟩
        else ρ w (fun j => v ⟨j.val + 2, by omega⟩) ⟨i.val - 2, by omega⟩
      map_add' := fun u v => by
        funext i; by_cases h : i.val < 2
        · simp only [h, ↓reduceDIte, Pi.add_apply]
          have hpair : ![u ⟨0, by omega⟩ + v ⟨0, by omega⟩, u ⟨1, by omega⟩ + v ⟨1, by omega⟩] =
              ![u ⟨0, by omega⟩, u ⟨1, by omega⟩] + ![v ⟨0, by omega⟩, v ⟨1, by omega⟩] := by
            funext k; fin_cases k <;> rfl
          rw [hpair, map_add, Pi.add_apply]
        · simp only [h, ↓reduceDIte, Pi.add_apply]
          exact congrFun (map_add (ρ w) (fun j => u ⟨j.val + 2, by omega⟩)
            (fun j => v ⟨j.val + 2, by omega⟩)) ⟨i.val - 2, by omega⟩
      map_smul' := fun c v => by
        funext i; by_cases h : i.val < 2
        · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hpair : ![c * v ⟨0, by omega⟩, c * v ⟨1, by omega⟩] =
              c • ![v ⟨0, by omega⟩, v ⟨1, by omega⟩] := by
            funext k; fin_cases k <;> rfl
          rw [hpair, map_smul, Pi.smul_apply, smul_eq_mul]
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
          exact congrFun (map_smul (ρ w) c (fun j => v ⟨j.val + 2, by omega⟩))
            ⟨i.val - 2, by omega⟩ }
  map_one' := by
    apply LinearMap.ext; intro v; funext i; by_cases h : i.val < 2
    · simp only [h, ↓reduceDIte, map_one, Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have h01 : i.val = 0 ∨ i.val = 1 := by omega
      rcases h01 with h0 | h1
      · simp only [h0]; exact congrArg v (Fin.ext h0.symm)
      · simp only [h1]; exact congrArg v (Fin.ext h1.symm)
    · simp only [h, ↓reduceDIte, map_one, Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg v (Fin.ext (show i.val - 2 + 2 = i.val by omega))
  map_mul' := fun w₁ w₂ => by
    apply LinearMap.ext; intro v; funext i; by_cases h : i.val < 2
    · simp only [h, ↓reduceDIte, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      have hvec : (fun k : Fin 2 =>
        (if hk : k.val < 2 then repR2 (n : ℤ) t w₂ ![v ⟨0, by omega⟩, v ⟨1, by omega⟩] ⟨k.val, hk⟩
         else ρ w₂ (fun j => v ⟨j.val + 2, by omega⟩) ⟨k.val - 2, by omega⟩)) =
        repR2 (n : ℤ) t w₂ ![v ⟨0, by omega⟩, v ⟨1, by omega⟩] := by
        funext k; fin_cases k <;> simp
      change repR2 (n : ℤ) t w₁ (repR2 (n : ℤ) t w₂ ![v ⟨0, by omega⟩, v ⟨1, by omega⟩]) ⟨i.val, h⟩ =
        repR2 (n : ℤ) t w₁ _ ⟨i.val, h⟩
      convert congrFun (congrArg (repR2 (n : ℤ) t w₁) hvec.symm) ⟨i.val, h⟩ using 2
      funext k; fin_cases k <;> simp
    · simp only [h, ↓reduceDIte, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      congr 2

/-- Direct sum of a list of irreducible real Weil-group representations. -/
noncomputable def repListR : List IrredParamR → Σ (d : ℕ), Representation ℂ RealWeil (Fin d → ℂ)
  | [] => ⟨0, Representation.trivial ℂ RealWeil (Fin 0 → ℂ)⟩
  | Sum.inl (δ, t) :: rest =>
    let tail := repListR rest
    ⟨1 + tail.1, repConsR1 δ t tail.2⟩
  | Sum.inr (n, t) :: rest =>
    let tail := repListR rest
    ⟨2 + tail.1, repConsR2 n t tail.2⟩

/-- Total dimension (sum of weights) of a list of irreducible real parameters. -/
def weightListR (l : List IrredParamR) : ℕ :=
  (l.map IrredParamR.weight).sum

lemma repListR_fst (l : List IrredParamR) : (repListR l).1 = weightListR l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | inl dt => simp [repListR, weightListR, IrredParamR.weight, ih]
    | inr nt => simp [repListR, weightListR, IrredParamR.weight, ih]

lemma repListC_fst (l : List IrredParamC) : (repListC l).1 = l.length := by
  induction l with
  | nil => rfl
  | cons p rest ih => simp [repListC, ih, add_comm]

/-- Canonical representation associated to a finite multiset of complex parameters. -/
noncomputable def repOfMultisetC (m : Multiset IrredParamC) :
    Σ (d : ℕ), Representation ℂ ComplexWeil (Fin d → ℂ) :=
  repListC m.toList

/-- Canonical representation associated to a finite multiset of real parameters. -/
noncomputable def repOfMultisetR (m : Multiset IrredParamR) :
    Σ (d : ℕ), Representation ℂ RealWeil (Fin d → ℂ) :=
  repListR m.toList

/-- Simultaneous eigenspace for `χ_{n, t}` on a representation of `W_ℂ`. -/
noncomputable def simEigenspaceC {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ ComplexWeil V) (n : ℤ) (t : ℂ) : Submodule ℂ V :=
  ⨅ z : ComplexWeil, Module.End.eigenspace (ρ z) (complexChar n t z : ℂ)

/-- Simultaneous eigenspace for `χ_{n, t}` (restricted to `W_ℂ`) on a representation of `W_ℝ`. -/
noncomputable def simEigenspaceR_C {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ RealWeil V) (n : ℤ) (t : ℂ) : Submodule ℂ V :=
  ⨅ z : ComplexWeil, Module.End.eigenspace (ρ (complexToRealWeil z)) (complexChar n t z : ℂ)

/-- Simultaneous eigenspace for `η̃_{δ, t}` on a representation of `W_ℝ`. -/
noncomputable def simEigenspaceR1 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ RealWeil V) (δ : ZMod 2) (t : ℂ) : Submodule ℂ V :=
  simEigenspaceR_C ρ 0 t ⊓ Module.End.eigenspace (ρ weilJ) ((-1 : ℂ) ^ δ.val)

lemma simEigenspaceC_finrank_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ₁ : Representation ℂ ComplexWeil V}
    {ρ₂ : Representation ℂ ComplexWeil W} (e : ρ₁.Equiv ρ₂) (n : ℤ) (t : ℂ) :
    Module.finrank ℂ (simEigenspaceC ρ₁ n t) = Module.finrank ℂ (simEigenspaceC ρ₂ n t) := by
  have hmap : (simEigenspaceC ρ₁ n t).map e.toLinearEquiv.toLinearMap = simEigenspaceC ρ₂ n t := by
    ext w
    simp only [Submodule.mem_map, simEigenspaceC, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ z
      have h1 := congrArg (fun L => L v) (e.isIntertwining' z)
      calc ρ₂ z (e.toLinearEquiv v)
          = e.toLinearEquiv (ρ₁ z v) := h1.symm
        _ = e.toLinearEquiv ((complexChar n t z : ℂ) • v) := by rw [hv z]
        _ = (complexChar n t z : ℂ) • e.toLinearEquiv v := map_smul _ _ _
    · intro hw
      refine ⟨e.toLinearEquiv.symm w, fun z => ?_, e.toLinearEquiv.apply_symm_apply w⟩
      apply e.toLinearEquiv.injective
      have h1 := congrArg (fun L => L (e.toLinearEquiv.symm w)) (e.isIntertwining' z)
      calc e.toLinearEquiv (ρ₁ z (e.toLinearEquiv.symm w))
          = ρ₂ z (e.toLinearEquiv (e.toLinearEquiv.symm w)) := h1
        _ = ρ₂ z w := by rw [e.toLinearEquiv.apply_symm_apply]
        _ = (complexChar n t z : ℂ) • w := hw z
        _ = e.toLinearEquiv ((complexChar n t z : ℂ) • e.toLinearEquiv.symm w) := by
            rw [map_smul, e.toLinearEquiv.apply_symm_apply]
  rw [← hmap]
  exact (e.toLinearEquiv.submoduleMap (simEigenspaceC ρ₁ n t)).finrank_eq

private lemma repConsC_apply (n : ℤ) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ ComplexWeil (Fin d → ℂ))
    (z : ComplexWeil) (v : Fin (1 + d) → ℂ) (i : Fin (1 + d)) :
    repConsC n t ρ z v i =
      if h : i.val = 0 then (complexChar n t z : ℂ) * v i
      else ρ z (fun j => v ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩ := rfl

lemma simEigenspaceC_finrank_repConsC (n : ℤ) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ ComplexWeil (Fin d → ℂ)) (m : ℤ) (s : ℂ) :
    Module.finrank ℂ (simEigenspaceC (repConsC n t ρ) m s) =
      (if (n, t) = (m, s) then 1 else 0) + Module.finrank ℂ (simEigenspaceC ρ m s) := by
  have hmem : ∀ v : Fin (1 + d) → ℂ,
      v ∈ simEigenspaceC (repConsC n t ρ) m s ↔
        ((complexChar n t = complexChar m s) ∨ v ⟨0, by omega⟩ = 0) ∧
        (fun j : Fin d => v ⟨j.val + 1, by omega⟩) ∈ simEigenspaceC ρ m s := by
    intro v
    simp only [simEigenspaceC, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · intro hv
      refine ⟨?_, fun z => funext fun j => ?_⟩
      · by_cases h0 : v ⟨0, by omega⟩ = 0
        · right; exact h0
        · left; ext z
          have hz := congrFun (hv z) ⟨0, by omega⟩
          rw [repConsC_apply] at hz
          simp only [↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hz
          exact mul_right_cancel₀ h0 hz
      · have hz := congrFun (hv z) ⟨j.val + 1, by omega⟩
        rw [repConsC_apply] at hz
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hz
        exact hz
    · rintro ⟨h0, htail⟩ z
      funext i; rw [repConsC_apply]; by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        rcases h0 with hch | hv0
        · rw [hch]
        · have : v i = 0 := by rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; exact hv0
          simp [this]
      · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        have htail_i := congrFun (htail z) ⟨i.val - 1, by omega⟩
        simp only [Pi.smul_apply, smul_eq_mul] at htail_i
        have hvi : v ⟨i.val - 1 + 1, by omega⟩ = v i :=
          congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))
        simpa only [hvi] using htail_i
  by_cases heq : (n, t) = (m, s)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [ite_eq_left rfl]
    let eLin : (ℂ × simEigenspaceC ρ n t) ≃ₗ[ℂ] simEigenspaceC (repConsC n t ρ) n t :=
      { toFun := fun p => ⟨fun i => if h : i.val = 0 then p.1 else p.2.1 ⟨i.val - 1, by omega⟩,
          (hmem _).mpr ⟨Or.inl rfl, by
            have heq_f : (fun j : Fin d => if h : j.val + 1 = 0 then p.1 else p.2.1 ⟨j.val + 1 - 1, by omega⟩) =
                p.2.1 := funext fun j => by
              simp only [Nat.succ_ne_zero, ↓reduceDIte]
              exact congrArg p.2.1 (Fin.ext (Nat.add_sub_cancel j.val 1))
            simpa only [heq_f] using p.2.2⟩⟩
        map_add' := fun p q => by
          apply Subtype.ext; funext i
          simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
          split_ifs <;> rfl
        map_smul' := fun c p => by
          apply Subtype.ext; funext i
          simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
          split_ifs <;> rfl
        invFun := fun v => (v.1 ⟨0, by omega⟩,
          ⟨fun j => v.1 ⟨j.val + 1, by omega⟩, ((hmem v.1).mp v.2).2⟩)
        left_inv := fun ⟨c, u⟩ => by
          apply Prod.ext
          · simp
          · apply Subtype.ext; funext j; simp
        right_inv := fun v => by
          apply Subtype.ext; funext i; by_cases h : i.val = 0
          · simp only [h, ↓reduceDIte]; exact congrArg v.1 (Fin.ext h.symm)
          · simp only [h, ↓reduceDIte]; exact congrArg v.1 (Fin.ext (show i.val - 1 + 1 = i.val by omega)) }
    rw [← eLin.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · rw [ite_eq_right heq, zero_add]
    have hch_ne : complexChar n t ≠ complexChar m s := fun h => heq (complexChar_injective h)
    let eLin : simEigenspaceC ρ m s ≃ₗ[ℂ] simEigenspaceC (repConsC n t ρ) m s :=
      { toFun := fun u => ⟨fun i => if h : i.val = 0 then 0 else u.1 ⟨i.val - 1, by omega⟩,
          (hmem _).mpr ⟨Or.inr (by simp), by
            have heq_f : (fun j : Fin d => if h : j.val + 1 = 0 then (0 : ℂ) else u.1 ⟨j.val + 1 - 1, by omega⟩) =
                u.1 := funext fun j => by
              simp only [Nat.succ_ne_zero, ↓reduceDIte]
              exact congrArg u.1 (Fin.ext (Nat.add_sub_cancel j.val 1))
            simpa only [heq_f] using u.2⟩⟩
        map_add' := fun u v => by
          apply Subtype.ext; funext i
          simp only [Submodule.coe_add, Pi.add_apply]
          split_ifs <;> simp
        map_smul' := fun c u => by
          apply Subtype.ext; funext i
          simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]
          split_ifs <;> simp
        invFun := fun v => ⟨fun j => v.1 ⟨j.val + 1, by omega⟩, ((hmem v.1).mp v.2).2⟩
        left_inv := fun u => by apply Subtype.ext; funext j; simp
        right_inv := fun v => by
          have hv0 : v.1 ⟨0, by omega⟩ = 0 := (((hmem v.1).mp v.2).1).resolve_left hch_ne
          apply Subtype.ext; funext i; by_cases h : i.val = 0
          · simp only [h, ↓reduceDIte]
            exact hv0.symm.trans (congrArg v.1 (Fin.ext h.symm))
          · simp only [h, ↓reduceDIte]
            exact congrArg v.1 (Fin.ext (show i.val - 1 + 1 = i.val by omega)) }
    exact eLin.finrank_eq.symm

lemma simEigenspaceC_finrank_repListC (l : List IrredParamC) (n : ℤ) (t : ℂ) :
    Module.finrank ℂ (simEigenspaceC (repListC l).2 n t) = l.count (n, t) := by
  induction l with
  | nil =>
    have : Subsingleton (simEigenspaceC (repListC []).2 n t) :=
      ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
    simp [Module.finrank_zero_of_subsingleton]
  | cons p rest ih =>
    rcases p with ⟨m, s⟩
    rw [repListC, simEigenspaceC_finrank_repConsC, ih, List.count_cons]
    by_cases h : (m, s) = (n, t)
    · simp [h, add_comm]
    · simp [h]

/-- Congruence for `repConsC`: equivalent tails give equivalent prepended representations. -/
private noncomputable def repConsC_equiv_of_equiv (n : ℤ) (t : ℂ) {d₁ d₂ : ℕ}
    {ρ₁ : Representation ℂ ComplexWeil (Fin d₁ → ℂ)}
    {ρ₂ : Representation ℂ ComplexWeil (Fin d₂ → ℂ)} (e : ρ₁.Equiv ρ₂) :
    (repConsC n t ρ₁).Equiv (repConsC n t ρ₂) := by
  have hd : d₁ = d₂ := by simpa [Module.finrank_fin_fun] using e.toLinearEquiv.finrank_eq
  subst hd
  let eLin : (Fin (1 + d₁) → ℂ) ≃ₗ[ℂ] (Fin (1 + d₁) → ℂ) :=
    { toFun := fun v i =>
        if h : i.val = 0 then v i
        else e.toLinearEquiv (fun j => v ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩
      map_add' := fun u v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte, Pi.add_apply]
        · simp only [h, ↓reduceDIte, Pi.add_apply]
          exact congrFun (map_add e.toLinearEquiv _ _) ⟨i.val - 1, by omega⟩
      map_smul' := fun c v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
          exact congrFun (map_smul e.toLinearEquiv c _) ⟨i.val - 1, by omega⟩
      invFun := fun v i =>
        if h : i.val = 0 then v i
        else e.toLinearEquiv.symm (fun j => v ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩
      left_inv := fun v => by
        funext i; by_cases h : i.val = 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hf : (fun j : Fin d₁ =>
              if h' : j.val + 1 = 0 then v ⟨j.val + 1, by omega⟩
              else e.toLinearEquiv (fun k => v ⟨k.val + 1, by omega⟩)
                ⟨j.val + 1 - 1, by omega⟩) =
              e.toLinearEquiv (fun k => v ⟨k.val + 1, by omega⟩) :=
            funext fun j => by
              simp only [Nat.succ_ne_zero, ↓reduceDIte]
              exact congrArg (e.toLinearEquiv _) (Fin.ext (Nat.add_sub_cancel j.val 1))
          have heq := congrFun (e.toLinearEquiv.symm_apply_apply (fun k => v ⟨k.val + 1, by omega⟩))
            ⟨i.val - 1, by omega⟩
          rw [hf]
          exact heq.trans (congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega)))
      right_inv := fun v => by
        funext i; by_cases h : i.val = 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hf : (fun j : Fin d₁ =>
              if h' : j.val + 1 = 0 then v ⟨j.val + 1, by omega⟩
              else e.toLinearEquiv.symm (fun k => v ⟨k.val + 1, by omega⟩)
                ⟨j.val + 1 - 1, by omega⟩) =
              e.toLinearEquiv.symm (fun k => v ⟨k.val + 1, by omega⟩) :=
            funext fun j => by
              simp only [Nat.succ_ne_zero, ↓reduceDIte]
              exact congrArg (e.toLinearEquiv.symm _) (Fin.ext (Nat.add_sub_cancel j.val 1))
          have heq := congrFun (e.toLinearEquiv.apply_symm_apply (fun k => v ⟨k.val + 1, by omega⟩))
            ⟨i.val - 1, by omega⟩
          rw [hf]
          exact heq.trans (congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))) }
  refine Representation.Equiv.mk eLin fun z => ?_
  apply LinearMap.ext; intro v; funext i; by_cases h : i.val = 0
  · simp only [LinearMap.comp_apply, eLin, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte, repConsC_apply]
  · simp only [LinearMap.comp_apply, eLin, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte, repConsC_apply]
    have hf : (fun j : Fin d₁ =>
        if h' : j.val + 1 = 0 then v ⟨j.val + 1, by omega⟩
        else e.toLinearEquiv (fun k => v ⟨k.val + 1, by omega⟩)
          ⟨j.val + 1 - 1, by omega⟩) =
        e.toLinearEquiv (fun k => v ⟨k.val + 1, by omega⟩) :=
      funext fun j => by
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        exact congrArg (e.toLinearEquiv _) (Fin.ext (Nat.add_sub_cancel j.val 1))
    have hstep := congrFun (congrArg (fun L => L (fun k => v ⟨k.val + 1, by omega⟩))
      (e.isIntertwining' z)) ⟨i.val - 1, by omega⟩
    exact hstep.trans (congrFun (congrArg (ρ₂ z) hf.symm) ⟨i.val - 1, by omega⟩)

/-- Swapping the first two summands in `repConsC`. -/
private noncomputable def repConsC_swap (n₁ n₂ : ℤ) (t₁ t₂ : ℂ) {d : ℕ}
    (ρ : Representation ℂ ComplexWeil (Fin d → ℂ)) :
    (repConsC n₁ t₁ (repConsC n₂ t₂ ρ)).Equiv (repConsC n₂ t₂ (repConsC n₁ t₁ ρ)) := by
  let eLin : (Fin (1 + (1 + d)) → ℂ) ≃ₗ[ℂ] (Fin (1 + (1 + d)) → ℂ) :=
    { toFun := fun v i =>
        if h0 : i.val = 0 then v ⟨1, by omega⟩
        else if h1 : i.val = 1 then v ⟨0, by omega⟩
        else v i
      map_add' := fun u v => by
        funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c v => by
        funext i; simp only [RingHom.id_apply, Pi.smul_apply]; split_ifs <;> rfl
      invFun := fun v i =>
        if h0 : i.val = 0 then v ⟨1, by omega⟩
        else if h1 : i.val = 1 then v ⟨0, by omega⟩
        else v i
      left_inv := fun v => by
        funext i; rcases i with ⟨iv, ilt⟩
        match iv with
        | 0 => simp
        | 1 => simp
        | iv + 2 => simp
      right_inv := fun v => by
        funext i; rcases i with ⟨iv, ilt⟩
        match iv with
        | 0 => simp
        | 1 => simp
        | iv + 2 => simp }
  refine Representation.Equiv.mk eLin fun z => ?_
  apply LinearMap.ext; intro v; funext i; rcases i with ⟨iv, ilt⟩
  match iv with
  | 0 => simp [eLin, repConsC]
  | 1 => simp [eLin, repConsC]
  | iv + 2 =>
    simp only [LinearMap.comp_apply, eLin,
      LinearMap.coe_mk, AddHom.coe_mk, repConsC, show iv + 2 ≠ 0 by omega,
      show iv + 2 ≠ 1 by omega, ↓reduceDIte]
    exact congrArg (fun u => ρ z u ⟨iv, by omega⟩) (funext fun j => by
      simp only [show j.val + 1 + 1 ≠ 0 by omega, show j.val + 1 + 1 ≠ 1 by omega, ↓reduceDIte])

/-- Permutation invariance of `repListC` up to isomorphism. -/
theorem repListC_perm_equiv {l₁ l₂ : List IrredParamC} (hp : l₁.Perm l₂) :
    Nonempty ((repListC l₁).2.Equiv (repListC l₂).2) := by
  induction hp with
  | nil => exact ⟨Representation.Equiv.refl _⟩
  | cons p _ ih =>
    rcases p with ⟨n, t⟩
    obtain ⟨e⟩ := ih
    exact ⟨repConsC_equiv_of_equiv n t e⟩
  | swap p q rest =>
    rcases p with ⟨n₁, t₁⟩; rcases q with ⟨n₂, t₂⟩
    exact ⟨repConsC_swap n₂ n₁ t₂ t₁ (repListC rest).2⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁.trans e₂⟩

/-- Complex case (Knapp 1994, §2): a continuous finite-dimensional complex representation of
`W_ℂ` is semisimple iff every operator `ρ z` is diagonalizable over `ℂ`. -/
theorem isSemisimple_complex_iff_forall_diagonalizable {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ) :
    ρ.IsSemisimpleRepresentation ↔
      ∀ z : ComplexWeil, (⨆ μ : ℂ, Module.End.eigenspace (ρ z) μ) = ⊤ := by
  constructor
  · intro hss z
    rw [eq_top_iff]
    suffices hle : ∀ S : Subrepresentation ρ,
        S.toSubmodule ≤ ⨆ μ : ℂ, Module.End.eigenspace (ρ z) μ from hle ⊤
    intro S
    have hss_S : ∀ U T : Subrepresentation ρ, T ≤ U →
        ∃ T' : Subrepresentation ρ, T ⊓ T' = ⊥ ∧ T ⊔ T' = U := by
      intro U T hT
      obtain ⟨C, hdisj, hcodisj⟩ := hss.exists_isCompl T
      refine ⟨C ⊓ U, ?_, ?_⟩
      · rw [eq_bot_iff]
        calc T ⊓ (C ⊓ U) = (T ⊓ C) ⊓ U := (inf_assoc T C U).symm
          _ ≤ T ⊓ C := inf_le_left
          _ ≤ ⊥ := (disjoint_iff.mp hdisj).le
      · apply Subrepresentation.toSubmodule_injective
        change T.toSubmodule ⊔ (C.toSubmodule ⊓ U.toSubmodule) = U.toSubmodule
        rw [← sup_inf_assoc_of_le C.toSubmodule hT,
          show T.toSubmodule ⊔ C.toSubmodule = ⊤ from
            congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hcodisj),
          top_inf_eq]
    suffices haux : ∀ d : ℕ, ∀ U : Subrepresentation ρ, Module.finrank ℂ U.toSubmodule = d →
        U.toSubmodule ≤ ⨆ μ : ℂ, Module.End.eigenspace (ρ z) μ from haux _ S rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro U hd
      by_cases hU0 : U = ⊥
      · rw [hU0]; exact bot_le
      · obtain ⟨A, hA_atom, hA_le⟩ := exists_atom_le_subrep ρ U hU0
        let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
        have hA_ne : A ≠ ⊥ := fun h0 => hA_atom.1 (h0.symm ▸ map_bot iso)
        have hA_irr : A.toRepresentation.IsIrreducible := by
          refine {
            exists_pair_ne := ⟨⊥, ⊤, fun hbt => hA_ne (Subrepresentation.toSubmodule_injective (by
              have h0 : (⊥ : Submodule ℂ A.toSubmodule) = ⊤ := congrArg Subrepresentation.toSubmodule hbt
              change A.toSubmodule = ⊥
              rw [eq_bot_iff]; intro v hv
              have : (⟨v, hv⟩ : A.toSubmodule) ∈ (⊥ : Submodule ℂ A.toSubmodule) := h0 ▸ Submodule.mem_top
              exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp this)))⟩
            eq_bot_or_eq_top := fun B => by
              let B' : Subrepresentation ρ :=
                ⟨B.toSubmodule.map A.toSubmodule.subtype, fun g _ hw => by
                  obtain ⟨u, hu, rfl⟩ := hw
                  exact ⟨A.toRepresentation g u, B.apply_mem_toSubmodule g hu, rfl⟩⟩
              have hB'_le : B' ≤ A := fun _ ⟨u, _, hu⟩ => hu ▸ u.2
              rcases eq_or_lt_of_le hB'_le with heq | hlt
              · right; apply Subrepresentation.toSubmodule_injective
                change B.toSubmodule = ⊤
                rw [eq_top_iff]; intro u _
                have : (u : V) ∈ B'.toSubmodule := by rw [heq]; exact u.2
                obtain ⟨u', hu', hequ⟩ := this
                exact (Subtype.ext hequ) ▸ hu'
              · left; apply Subrepresentation.toSubmodule_injective
                have hbot_mod := hA_atom.2 (iso B') (iso.lt_iff_lt.mpr hlt)
                have hbot : B' = ⊥ := iso.injective (by simpa [iso] using hbot_mod)
                change B.toSubmodule = ⊥
                rw [eq_bot_iff]; intro u hu
                have : (u : V) ∈ B'.toSubmodule := ⟨u, hu, rfl⟩
                rw [hbot] at this
                exact Subtype.ext ((Submodule.mem_bot ℂ).mp this) }
        have hA_cont : IsContinuousRep A.toRepresentation := fun u =>
          continuous_induced_rng.mpr (hcont u.1)
        obtain ⟨hfin1, _, _⟩ := classify_irreducible_complex A.toRepresentation hA_cont hA_irr
        obtain ⟨v, hv⟩ : ∃ v : A.toSubmodule, v ≠ 0 := by
          by_contra h; push Not at h
          have : Subsingleton A.toSubmodule := ⟨fun a b => by rw [h a, h b]⟩
          have : Module.finrank ℂ A.toSubmodule = 0 := Module.finrank_zero_of_subsingleton
          omega
        have hspan : Submodule.span ℂ {v} = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hfin1])
        have hA_le_eig : A.toSubmodule ≤ ⨆ μ : ℂ, Module.End.eigenspace (ρ z) μ := by
          intro w hw
          have hmem : (⟨w, hw⟩ : A.toSubmodule) ∈ Submodule.span ℂ {v} := by rw [hspan]; trivial
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
          have heig : A.toRepresentation z v ∈ Submodule.span ℂ {v} := by rw [hspan]; trivial
          obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp heig
          have hw_eq : w = c • v.1 := congrArg Subtype.val hc.symm
          rw [hw_eq]
          refine Submodule.smul_mem _ c (le_iSup (fun μ => Module.End.eigenspace (ρ z) μ) μ ?_)
          rw [Module.End.mem_eigenspace_iff]
          exact congrArg Subtype.val hμ.symm
        obtain ⟨T, hAT_bot, hAT_sup⟩ := hss_S U A hA_le
        have hT_lt : Module.finrank ℂ T.toSubmodule < d := by
          rw [← hd]
          have hTU : T.toSubmodule ≤ U.toSubmodule := le_sup_right.trans hAT_sup.le
          refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hTU fun heq => ?_)
          have hA_in_T : A.toSubmodule ≤ T.toSubmodule := hA_le.trans heq.symm.le
          have hinf : A.toSubmodule ⊓ T.toSubmodule = A.toSubmodule := inf_eq_left.mpr hA_in_T
          rw [show A.toSubmodule ⊓ T.toSubmodule = (A ⊓ T).toSubmodule from rfl,
            congrArg Subrepresentation.toSubmodule hAT_bot] at hinf
          exact hA_ne (Subrepresentation.toSubmodule_injective hinf.symm)
        have hT_le_eig : T.toSubmodule ≤ ⨆ μ : ℂ, Module.End.eigenspace (ρ z) μ := ih _ hT_lt T rfl
        rw [← congrArg Subrepresentation.toSubmodule hAT_sup]
        exact sup_le hA_le_eig hT_le_eig
  · intro hdiag
    have hcomm : ∀ z₁ z₂ : ComplexWeil, Commute (ρ z₁) (ρ z₂) := fun z₁ z₂ => by
      change ρ z₁ * ρ z₂ = ρ z₂ * ρ z₁
      rw [← map_mul, mul_comm, map_mul]
    obtain ⟨d, b, hb⟩ := exists_simultaneous_eigenspace_decomp (fun z => ρ z) hcomm hdiag
    refine isSemisimple_of_sSup_simple_eq_top ρ ?_
    let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
    rw [eq_top_iff]
    intro v _
    let M : Submodule (MonoidAlgebra ℂ ComplexWeil) ρ.asModule :=
      sSup { m : Submodule (MonoidAlgebra ℂ ComplexWeil) ρ.asModule |
        IsSimpleModule (MonoidAlgebra ℂ ComplexWeil) m }
    have hv_mem : ρ.asModuleEquiv v ∈ Submodule.span ℂ (Set.range b) := by rw [b.span_eq]; trivial
    have hsmul_mem : ∀ (c : ℂ) (x : V), ρ.asModuleEquiv.symm x ∈ M →
        ρ.asModuleEquiv.symm (c • x) ∈ M := fun c x hx => by
      rw [Representation.asModuleEquiv_symm_map_smul]
      exact M.smul_mem _ hx
    suffices h : ∀ w : V, w ∈ Submodule.span ℂ (Set.range b) → ρ.asModuleEquiv.symm w ∈ M by
      simpa using h (ρ.asModuleEquiv v) hv_mem
    intro w hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by
      simpa using M.add_mem hx hy) (fun c x _ hx => hsmul_mem c x hx) hw
    rintro _ ⟨k, rfl⟩
    let L : Subrepresentation ρ :=
      ⟨Submodule.span ℂ {b k}, fun z w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        obtain ⟨μ, hμ⟩ := hb k z
        rw [map_smul, hμ, smul_smul]
        exact Submodule.mem_span_singleton.mpr ⟨c * μ, rfl⟩⟩
    have hL_atom : IsAtom (iso L) := by
      refine ⟨fun h0 => b.ne_zero k ?_, fun B hB => ?_⟩
      · have hL_bot : L = ⊥ := iso.injective (by simpa [iso] using h0)
        have hmem : b k ∈ L.toSubmodule := Submodule.subset_span (Set.mem_singleton _)
        rw [hL_bot] at hmem
        exact (Submodule.mem_bot ℂ).mp hmem
      · let B' : Subrepresentation ρ := iso.symm B
        have hlt_sub : B' < L := by
          rw [show L = iso.symm (iso L) from (iso.symm_apply_apply L).symm]
          exact iso.symm.lt_iff_lt.mpr hB
        have hlt : Module.finrank ℂ B'.toSubmodule < 1 := by
          rw [← @finrank_span_singleton ℂ V _ _ _ _ (b.ne_zero k)]
          exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hlt_sub.le fun heq =>
            hlt_sub.ne (Subrepresentation.toSubmodule_injective heq))
        have hB'_bot : B' = ⊥ :=
          Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp (by omega))
        exact iso.symm.injective (by simpa [B', iso] using hB'_bot)
    have hL_simple : IsSimpleModule (MonoidAlgebra ℂ ComplexWeil) (iso L) :=
      isSimpleModule_iff_isAtom.mpr hL_atom
    have hbk_mem : ρ.asModuleEquiv.symm (b k) ∈ iso L := by
      change ρ.asModuleEquiv (ρ.asModuleEquiv.symm (b k)) ∈ L.toSubmodule
      rw [LinearEquiv.apply_symm_apply]
      exact Submodule.subset_span (Set.mem_singleton _)
    exact (le_sSup hL_simple : iso L ≤ M) hbk_mem

/-- Complex case (Knapp 1994, §2): every bounded continuous finite-dimensional complex
representation of `W_ℂ` is semisimple. -/
theorem isBoundedRep_isSemisimple_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ) (hbdd : IsBoundedRep ρ) :
    ρ.IsSemisimpleRepresentation := by
  refine (isSemisimple_complex_iff_forall_diagonalizable ρ hcont).mpr fun z => ?_
  let A : V ≃ₗ[ℂ] V :=
    { toFun := ρ z
      map_add' := (ρ z).map_add
      map_smul' := (ρ z).map_smul
      invFun := ρ z⁻¹
      left_inv := fun v => by simp [← Module.End.mul_apply, ← map_mul]
      right_inv := fun v => by simp [← Module.End.mul_apply, ← map_mul] }
  exact bounded_end_diagonalizable A fun v f => by
    obtain ⟨C, hC⟩ := hbdd v f
    refine ⟨C, fun k => ⟨?_, ?_⟩⟩
    · have : (A.toLinearMap ^ k) v = ρ (z ^ k) v := by rw [map_pow]; rfl
      rw [this]; exact hC (z ^ k)
    · have : (A.symm.toLinearMap ^ k) v = ρ (z⁻¹ ^ k) v := by rw [map_pow]; rfl
      rw [this]; exact hC (z⁻¹ ^ k)

/-- Every continuous finite-dimensional semisimple representation of `W_ℂ` is equivalent to
`repListC l` for some list `l : List IrredParamC`. -/
theorem exists_repListC_equiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) :
    ∃ l : List IrredParamC, Nonempty (ρ.Equiv (repListC l).2) := by
  have hdiag := (isSemisimple_complex_iff_forall_diagonalizable ρ hcont).mp hss
  have hcomm : ∀ z₁ z₂ : ComplexWeil, Commute (ρ z₁) (ρ z₂) := fun z₁ z₂ => by
    change ρ z₁ * ρ z₂ = ρ z₂ * ρ z₁; rw [← map_mul, mul_comm, map_mul]
  obtain ⟨d, b, hb⟩ := exists_simultaneous_eigenspace_decomp (fun z => ρ z) hcomm hdiag
  have hparam : ∀ k : Fin d, ∃ p : IrredParamC,
      ∀ z : ComplexWeil, ρ z (b k) = (complexChar p.1 p.2 z : ℂ) • b k := by
    intro k
    let μ : ComplexWeil → ℂ := fun z => Classical.choose (hb k z)
    have hμ : ∀ z, ρ z (b k) = μ z • b k := fun z => Classical.choose_spec (hb k z)
    have hμ_ne : ∀ z, μ z ≠ 0 := fun z hz => b.ne_zero k <| by
      calc b k = ρ 1 (b k) := by simp
        _ = ρ (z⁻¹ * z) (b k) := by rw [inv_mul_cancel]
        _ = ρ z⁻¹ (μ z • b k) := by rw [map_mul, Module.End.mul_apply, hμ]
        _ = 0 := by simp [hz]
    let ψ : ComplexWeil →* ℂˣ :=
      { toFun := fun z => Units.mk0 (μ z) (hμ_ne z)
        map_one' := by ext; apply smul_left_injective ℂ (b.ne_zero k); change μ 1 • b k = (1 : ℂ) • b k; rw [← hμ 1]; simp
        map_mul' := fun z w => by
          ext; apply smul_left_injective ℂ (b.ne_zero k)
          change μ (z * w) • b k = (μ z * μ w) • b k
          rw [← hμ (z * w), map_mul, Module.End.mul_apply, hμ w, map_smul, hμ z, smul_smul, mul_comm] }
    have hψ_cont : Continuous ψ := continuous_eigenchar hcont (b.ne_zero k) hμ
    obtain ⟨p, hp, _⟩ := existsUnique_complexChar_of_continuous ψ hψ_cont
    exact ⟨p, fun z => by rw [hμ z, show μ z = (ψ z : ℂ) from rfl, hp]⟩
  let f := fun k : Fin d => Classical.choose (hparam k)
  have hl_spec : ∀ k : Fin d, ∀ z : ComplexWeil,
      ρ z (b k) = (complexChar (f k).1 (f k).2 z : ℂ) • b k :=
    fun k => Classical.choose_spec (hparam k)
  have hrepList_get : ∀ (l : List IrredParamC) (z : ComplexWeil)
      (v : Fin (repListC l).1 → ℂ) (i : Fin (repListC l).1),
      (repListC l).2 z v i =
        (complexChar (l.get ⟨i.val, by simpa [repListC_fst] using i.isLt⟩).1
          (l.get ⟨i.val, by simpa [repListC_fst] using i.isLt⟩).2 z : ℂ) * v i := by
    intro l
    induction l with
    | nil =>
      intro z v i
      exact absurd (by simpa [repListC_fst] using i.isLt : i.val < 0) (Nat.not_lt_zero _)
    | cons p rest ih =>
      rcases p with ⟨n, t⟩
      have hcons : ∀ (z : ComplexWeil) (v : Fin (1 + (repListC rest).1) → ℂ)
          (i : Fin (1 + (repListC rest).1)),
          (repListC ((n, t) :: rest)).2 z v i =
            if h0 : i.val = 0 then (complexChar n t z : ℂ) * v i
            else (repListC rest).2 z (fun j => v ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩ :=
        fun z v i => repConsC_apply n t (repListC rest).2 z v i
      intro z v i
      rw [hcons z v i]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceDIte, List.get_eq_getElem, List.getElem_cons_zero]
      · simp only [h0, ↓reduceDIte]
        have htail_lt : i.val - 1 < (repListC rest).1 := by
          have hi_lt := i.isLt; simp only [repListC] at hi_lt; omega
        have hih := ih z (fun j => v ⟨j.val + 1, by
            have hj := j.isLt; simp only [repListC]; omega⟩) ⟨i.val - 1, htail_lt⟩
        have hi_lt : i.val < ((n, t) :: rest).length := by simpa [repListC_fst] using i.isLt
        have hget : rest.get ⟨i.val - 1, by simp only [List.length_cons] at hi_lt; omega⟩ =
            ((n, t) :: rest).get ⟨i.val, hi_lt⟩ := by
          obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
          simp [List.get_eq_getElem, hm]
        refine (show (repListC rest).2 z (fun j => v ⟨j.val + 1, by
            have hj := j.isLt; simp only [repListC]; omega⟩) ⟨i.val - 1, htail_lt⟩ = _ from hih).trans ?_
        rw [hget]
        congr 1; exact congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))
  let eFin : Fin d ≃ Fin (repListC (List.ofFn f)).1 := finCongr (by simp [repListC_fst])
  let eLin : V ≃ₗ[ℂ] (Fin (repListC (List.ofFn f)).1 → ℂ) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft ℂ ℂ eFin.symm)
  refine ⟨List.ofFn f, ⟨Representation.Equiv.mk eLin fun z => ?_⟩⟩
  apply b.ext; intro k; funext i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eLin, LinearEquiv.trans_apply,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Module.Basis.equivFun_apply, hrepList_get]
  rw [hl_spec k z, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hik : eFin.symm i = k
  · subst hik
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    have hget : (List.ofFn f).get ⟨i.val, by simpa [repListC_fst] using i.isLt⟩ = f (eFin.symm i) := by
      simp only [List.get_eq_getElem, List.getElem_ofFn]; exact congrArg f (Fin.ext rfl)
    rw [hget]
  · simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hik]

/-- Complex case (Knapp 1994, §2): every continuous finite-dimensional semisimple representation
of `W_ℂ` corresponds to a unique finite multiset `m : Multiset IrredParamC`. -/
theorem existsUnique_multiset_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) :
    ∃! m : Multiset IrredParamC, Nonempty (ρ.Equiv (repOfMultisetC m).2) := by
  obtain ⟨l, ⟨e⟩⟩ := exists_repListC_equiv ρ hcont hss
  refine ⟨Multiset.ofList l, ?_, ?_⟩
  · have hperm : l.Perm (Multiset.ofList l).toList :=
      Multiset.coe_eq_coe.mp (Multiset.coe_toList (Multiset.ofList l)).symm
    obtain ⟨ep⟩ := repListC_perm_equiv hperm
    exact ⟨e.trans ep⟩
  · rintro m ⟨em⟩
    ext p
    rcases p with ⟨n, t⟩
    have h1 := simEigenspaceC_finrank_eq_of_equiv (em.symm.trans e) n t
    rw [repOfMultisetC, simEigenspaceC_finrank_repListC, simEigenspaceC_finrank_repListC] at h1
    conv_lhs => rw [← Multiset.coe_toList m, Multiset.coe_count]
    rw [h1, ← Multiset.coe_count]

/-! ### Real case: semisimplicity, boundedness, and multiset bijection (Knapp 1994, §§3–4) -/

private lemma repConsR1_apply (δ : ZMod 2) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ))
    (w : RealWeil) (v : Fin (1 + d) → ℂ) (i : Fin (1 + d)) :
    repConsR1 δ t ρ w v i =
      if h : i.val = 0 then (realChar δ t (recR w) : ℂ) * v i
      else ρ w (fun j => v ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩ := rfl

private lemma repConsR2_apply (n : ℕ+) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ))
    (w : RealWeil) (v : Fin (2 + d) → ℂ) (i : Fin (2 + d)) :
    repConsR2 n t ρ w v i =
      if h : i.val < 2 then repR2 (n : ℤ) t w ![v ⟨0, by omega⟩, v ⟨1, by omega⟩] ⟨i.val, h⟩
      else ρ w (fun j => v ⟨j.val + 2, by omega⟩) ⟨i.val - 2, by omega⟩ := rfl

private lemma realChar_recR_complexToRealWeil (δ : ZMod 2) (t : ℂ) (z : ComplexWeil) :
    (realChar δ t (recR (complexToRealWeil z)) : ℂ) = (complexChar 0 t z : ℂ) := by
  have hpos : 0 < (Complex.normSq (z : ℂ) : ℝ) := Complex.normSq_pos.mpr z.ne_zero
  rw [realChar_coe, recR_complexToRealWeil, complexChar_coe]
  have hs : signC (Complex.normSq (z : ℂ)) = 1 := by simp [signC, not_lt.mpr hpos.le]
  rw [hs, one_pow, one_mul, zpow_zero, one_mul, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
    Real.log_pow]
  congr 1; push_cast; ring

private lemma realChar_recR_weilJ (δ : ZMod 2) (t : ℂ) :
    (realChar δ t (recR weilJ) : ℂ) = (-1 : ℂ) ^ δ.val := by
  rw [recR_weilJ, realChar_coe]
  simp [signC]

private lemma subrep_isIrreducible_of_isAtom {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (A : Subrepresentation ρ)
    (hA_atom : IsAtom (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ) A)) :
    A.toRepresentation.IsIrreducible := by
  let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  have hA_ne : A ≠ ⊥ := fun h0 => hA_atom.1 (h0.symm ▸ map_bot iso)
  refine {
    exists_pair_ne := ⟨⊥, ⊤, fun hbt => hA_ne (Subrepresentation.toSubmodule_injective (by
      have h0 : (⊥ : Submodule ℂ A.toSubmodule) = ⊤ := congrArg Subrepresentation.toSubmodule hbt
      change A.toSubmodule = ⊥
      rw [eq_bot_iff]; intro v hv
      have : (⟨v, hv⟩ : A.toSubmodule) ∈ (⊥ : Submodule ℂ A.toSubmodule) := h0 ▸ Submodule.mem_top
      exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp this)))⟩
    eq_bot_or_eq_top := fun B => by
      let B' : Subrepresentation ρ :=
        ⟨B.toSubmodule.map A.toSubmodule.subtype, fun g _ hw => by
          obtain ⟨u, hu, rfl⟩ := hw
          exact ⟨A.toRepresentation g u, B.apply_mem_toSubmodule g hu, rfl⟩⟩
      have hB'_le : B' ≤ A := fun _ ⟨u, _, hu⟩ => hu ▸ u.2
      rcases eq_or_lt_of_le hB'_le with heq | hlt
      · right; apply Subrepresentation.toSubmodule_injective
        change B.toSubmodule = ⊤
        rw [eq_top_iff]; intro u _
        have : (u : V) ∈ B'.toSubmodule := by rw [heq]; exact u.2
        obtain ⟨u', hu', hequ⟩ := this
        exact (Subtype.ext hequ) ▸ hu'
      · left; apply Subrepresentation.toSubmodule_injective
        have hbot_mod := hA_atom.2 (iso B') (iso.lt_iff_lt.mpr hlt)
        have hbot : B' = ⊥ := iso.injective (by simpa [iso] using hbot_mod)
        change B.toSubmodule = ⊥
        rw [eq_bot_iff]; intro u hu
        have : (u : V) ∈ B'.toSubmodule := ⟨u, hu, rfl⟩
        rw [hbot] at this
        exact Subtype.ext ((Submodule.mem_bot ℂ).mp this) }

private lemma isAtom_of_subrep_isIrreducible {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (A : Subrepresentation ρ) (hirr : A.toRepresentation.IsIrreducible) :
    IsAtom (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ) A) := by
  let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  have hA_ne : A ≠ ⊥ := by
    intro h0
    have hbt : (⊥ : Subrepresentation A.toRepresentation) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      ext ⟨v, hv⟩
      have hv0 : v = 0 := by rw [h0] at hv; exact (Submodule.mem_bot ℂ).mp hv
      subst hv0; exact iff_of_true ((Submodule.mem_bot ℂ).mpr rfl) trivial
    exact hirr.exists_pair_ne.choose_spec.choose_spec (by
      have h1 := hirr.eq_bot_or_eq_top hirr.exists_pair_ne.choose
      have h2 := hirr.eq_bot_or_eq_top hirr.exists_pair_ne.choose_spec.choose
      exact (h1.elim (·.trans hbt) id).trans (h2.elim (·.trans hbt) id).symm)
  refine ⟨fun h0 => hA_ne (iso.injective (by simpa [iso] using h0)), fun B hB => ?_⟩
  let B' : Subrepresentation ρ := iso.symm B
  have hlt : B' < A := by
    rw [show A = iso.symm (iso A) from (iso.symm_apply_apply A).symm]
    exact iso.symm.lt_iff_lt.mpr hB
  let B_sub : Subrepresentation A.toRepresentation :=
    ⟨B'.toSubmodule.comap A.toSubmodule.subtype, fun g u hu => B'.apply_mem_toSubmodule g hu⟩
  rcases hirr.eq_bot_or_eq_top B_sub with hbot | htop
  · have hB'_bot : B' = ⊥ := Subrepresentation.toSubmodule_injective <| by
      change B'.toSubmodule = ⊥
      rw [eq_bot_iff]; intro v hv
      have hmem : (⟨v, hlt.le hv⟩ : A.toSubmodule) ∈ B_sub.toSubmodule := hv
      rw [hbot] at hmem
      exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hmem)
    exact iso.symm.injective (by simpa [B', iso] using hB'_bot)
  · exfalso; apply hlt.ne
    apply Subrepresentation.toSubmodule_injective
    exact le_antisymm hlt.le fun v hv => by
      have : (⟨v, hv⟩ : A.toSubmodule) ∈ B_sub.toSubmodule := by rw [htop]; trivial
      exact this

private lemma sq_scalar_diagonalizable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {c : ℂ} (hc : c ≠ 0) (hsq : T * T = c • (1 : Module.End ℂ V)) :
    (⨆ μ : ℂ, Module.End.eigenspace T μ) = ⊤ := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
  have hμ_ne : μ ≠ 0 := fun h => hc (by rw [← hμ, h]; norm_num)
  rw [eq_top_iff]; intro v _
  let v₁ : V := ((2 : ℂ)⁻¹) • (v + μ⁻¹ • T v)
  let v₂ : V := ((2 : ℂ)⁻¹) • (v - μ⁻¹ • T v)
  have hsum : v = v₁ + v₂ := by
    simp only [v₁, v₂, ← smul_add, add_add_sub_cancel, ← two_smul ℂ v, smul_smul]
    norm_num
  have hTT : T (T v) = c • v := congrArg (fun L : Module.End ℂ V => L v) hsq
  have hv₁ : v₁ ∈ Module.End.eigenspace T μ := by
    rw [Module.End.mem_eigenspace_iff]
    have hμc : μ⁻¹ * c = μ := by rw [← hμ, sq]; field_simp [hμ_ne]
    calc T v₁ = ((2 : ℂ)⁻¹) • (T v + μ⁻¹ • T (T v)) := by simp [v₁, map_smul, map_add]
      _ = ((2 : ℂ)⁻¹) • (T v + (μ⁻¹ * c) • v) := by rw [hTT, smul_smul]
      _ = ((2 : ℂ)⁻¹) • (T v + μ • v) := by rw [hμc]
      _ = ((2 : ℂ)⁻¹) • (μ • (μ⁻¹ • T v + v)) := by
          congr 1
          rw [smul_add, smul_smul, mul_inv_cancel₀ hμ_ne, one_smul, add_comm]
      _ = μ • (((2 : ℂ)⁻¹) • (v + μ⁻¹ • T v)) := by
          rw [add_comm, smul_comm]
  have hv₂ : v₂ ∈ Module.End.eigenspace T (-μ) := by
    rw [Module.End.mem_eigenspace_iff]
    have hμc : μ⁻¹ * c = μ := by rw [← hμ, sq]; field_simp [hμ_ne]
    calc T v₂ = ((2 : ℂ)⁻¹) • (T v - μ⁻¹ • T (T v)) := by simp [v₂, map_smul, map_sub]
      _ = ((2 : ℂ)⁻¹) • (T v - (μ⁻¹ * c) • v) := by rw [hTT, smul_smul]
      _ = ((2 : ℂ)⁻¹) • (T v - μ • v) := by rw [hμc]
      _ = ((2 : ℂ)⁻¹) • ((-μ) • (v - μ⁻¹ • T v)) := by
          congr 1
          rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hμ_ne]
          simp only [neg_smul, one_smul, sub_neg_eq_add]
          abel
      _ = (-μ) • (((2 : ℂ)⁻¹) • (v - μ⁻¹ • T v)) := by
          rw [smul_comm]
  rw [hsum]
  exact Submodule.add_mem _
    (le_iSup (fun μ => Module.End.eigenspace T μ) μ hv₁)
    (le_iSup (fun μ => Module.End.eigenspace T μ) (-μ) hv₂)

/-- Real case (restriction criterion; Knapp 1994, §3): a continuous finite-dimensional complex
representation of `W_ℝ` is semisimple iff its restriction to `W_ℂ` is semisimple. -/
theorem isSemisimple_real_iff_res {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ) :
    ρ.IsSemisimpleRepresentation ↔
      Representation.IsSemisimpleRepresentation (ρ.comp complexToRealWeil) := by
  have hcont_C : IsContinuousRep (ρ.comp complexToRealWeil) := fun v =>
    (hcont v).comp continuous_complexToRealWeil
  constructor
  · intro hss
    refine (isSemisimple_complex_iff_forall_diagonalizable (ρ.comp complexToRealWeil) hcont_C).mpr fun z => ?_
    rw [eq_top_iff]
    have hss_S : ∀ U T : Subrepresentation ρ, T ≤ U →
        ∃ T' : Subrepresentation ρ, T ⊓ T' = ⊥ ∧ T ⊔ T' = U := by
      intro U T hT
      obtain ⟨C, hdisj, hcodisj⟩ := hss.exists_isCompl T
      refine ⟨C ⊓ U, ?_, ?_⟩
      · rw [eq_bot_iff]
        calc T ⊓ (C ⊓ U) = (T ⊓ C) ⊓ U := (inf_assoc T C U).symm
          _ ≤ T ⊓ C := inf_le_left
          _ ≤ ⊥ := (disjoint_iff.mp hdisj).le
      · apply Subrepresentation.toSubmodule_injective
        change T.toSubmodule ⊔ (C.toSubmodule ⊓ U.toSubmodule) = U.toSubmodule
        rw [← sup_inf_assoc_of_le C.toSubmodule hT,
          show T.toSubmodule ⊔ C.toSubmodule = ⊤ from
            congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hcodisj),
          top_inf_eq]
    suffices haux : ∀ d : ℕ, ∀ U : Subrepresentation ρ, Module.finrank ℂ U.toSubmodule = d →
        U.toSubmodule ≤ ⨆ μ : ℂ, Module.End.eigenspace (ρ (complexToRealWeil z)) μ from
      haux _ ⊤ rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro U hd
      by_cases hU0 : U = ⊥
      · rw [hU0]; exact bot_le
      · obtain ⟨A, hA_atom, hA_le⟩ := exists_atom_le_subrep ρ U hU0
        let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
        have hA_ne : A ≠ ⊥ := fun h0 => hA_atom.1 (h0.symm ▸ map_bot iso)
        have hA_irr := subrep_isIrreducible_of_isAtom ρ A hA_atom
        have hA_cont : IsContinuousRep A.toRepresentation := fun u =>
          continuous_induced_rng.mpr (hcont u.1)
        obtain ⟨_, p, ⟨e⟩, _⟩ := classify_irreducible_real A.toRepresentation hA_cont hA_irr
        have hA_eig : A.toSubmodule ≤
            ⨆ μ : ℂ, Module.End.eigenspace (ρ (complexToRealWeil z)) μ := by
          intro w hw
          have heig_param : ∀ u : Fin p.weight → ℂ,
              u ∈ ⨆ μ : ℂ, Module.End.eigenspace (repOfParamR p (complexToRealWeil z)) μ := by
            intro u
            cases p with
            | inl dt =>
              have hu : repOfParamR (Sum.inl dt) (complexToRealWeil z) u =
                  (complexChar 0 dt.2 z : ℂ) • u := by
                funext i
                let u' : Fin 1 → ℂ := u
                change (realChar dt.1 dt.2 (recR (complexToRealWeil z)) : ℂ) * u' 0 =
                  (complexChar 0 dt.2 z : ℂ) * u' i
                rw [realChar_recR_complexToRealWeil]
                exact congrArg _ (congrArg u' (Subsingleton.elim (α := Fin 1) 0 i))
              exact le_iSup (fun μ => Module.End.eigenspace (repOfParamR (Sum.inl dt) (complexToRealWeil z)) μ)
                (complexChar 0 dt.2 z : ℂ) (by rw [Module.End.mem_eigenspace_iff]; exact hu)
            | inr nt =>
              let u' : Fin 2 → ℂ := u
              change u' ∈ ⨆ μ : ℂ, Module.End.eigenspace (repR2 (nt.1 : ℤ) nt.2 (complexToRealWeil z)) μ
              let u₀ : Fin 2 → ℂ := ![u' 0, 0]
              let u₁ : Fin 2 → ℂ := ![0, u' 1]
              have hsum : u' = u₀ + u₁ := by funext i; fin_cases i <;> simp [u₀, u₁]
              have h0 : u₀ ∈ Module.End.eigenspace (repR2 (nt.1 : ℤ) nt.2 (complexToRealWeil z))
                  (complexChar (nt.1 : ℤ) nt.2 z : ℂ) := by
                rw [Module.End.mem_eigenspace_iff, repR2_complexToRealWeil]
                funext i; fin_cases i <;> simp [u₀]
              have h1 : u₁ ∈ Module.End.eigenspace (repR2 (nt.1 : ℤ) nt.2 (complexToRealWeil z))
                  (complexChar (-(nt.1 : ℤ)) nt.2 z : ℂ) := by
                rw [Module.End.mem_eigenspace_iff, repR2_complexToRealWeil]
                funext i; fin_cases i <;> simp [u₁]
              rw [hsum]
              exact Submodule.add_mem _
                (le_iSup (fun μ : ℂ => Module.End.eigenspace (repR2 (nt.1 : ℤ) nt.2 (complexToRealWeil z)) μ) _ h0)
                (le_iSup (fun μ : ℂ => Module.End.eigenspace (repR2 (nt.1 : ℤ) nt.2 (complexToRealWeil z)) μ) _ h1)
          have hmem : e.toLinearEquiv ⟨w, hw⟩ ∈
              ⨆ μ : ℂ, Module.End.eigenspace (repOfParamR p (complexToRealWeil z)) μ :=
            heig_param _
          have hmap : (⨆ μ : ℂ, Module.End.eigenspace (repOfParamR p (complexToRealWeil z)) μ) ≤
              (⨆ μ : ℂ, Module.End.eigenspace (ρ (complexToRealWeil z)) μ).comap
                (A.toSubmodule.subtype.comp e.toLinearEquiv.symm.toLinearMap) := by
            refine iSup_le fun μ x hx => ?_
            rw [Submodule.mem_comap, LinearMap.comp_apply, Submodule.coe_subtype]
            refine le_iSup (fun μ => Module.End.eigenspace (ρ (complexToRealWeil z)) μ) μ ?_
            rw [Module.End.mem_eigenspace_iff] at hx ⊢
            have h1 := congrArg (fun L => L (e.toLinearEquiv.symm x))
              (e.isIntertwining' (complexToRealWeil z))
            have h2 : e.toLinearEquiv (A.toRepresentation (complexToRealWeil z) (e.toLinearEquiv.symm x)) =
                e.toLinearEquiv (μ • e.toLinearEquiv.symm x) := by
              calc e.toLinearEquiv (A.toRepresentation (complexToRealWeil z) (e.toLinearEquiv.symm x))
                  = repOfParamR p (complexToRealWeil z) (e.toLinearEquiv (e.toLinearEquiv.symm x)) := h1
                _ = repOfParamR p (complexToRealWeil z) x := by rw [e.toLinearEquiv.apply_symm_apply]
                _ = μ • x := hx
                _ = e.toLinearEquiv (μ • e.toLinearEquiv.symm x) := by
                    rw [map_smul, e.toLinearEquiv.apply_symm_apply]
            exact congrArg Subtype.val (e.toLinearEquiv.injective h2)
          have hres := hmap hmem
          simp only [Submodule.mem_comap, LinearMap.comp_apply, Submodule.coe_subtype] at hres
          convert hres using 1
          exact (congrArg Subtype.val (e.toLinearEquiv.symm_apply_apply ⟨w, hw⟩)).symm
        obtain ⟨T, hAT_bot, hAT_sup⟩ := hss_S U A hA_le
        have hT_lt : Module.finrank ℂ T.toSubmodule < d := by
          rw [← hd]
          have hTU : T.toSubmodule ≤ U.toSubmodule := le_sup_right.trans hAT_sup.le
          refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hTU fun heq => ?_)
          have hA_in_T : A.toSubmodule ≤ T.toSubmodule := hA_le.trans heq.symm.le
          have hinf : A.toSubmodule ⊓ T.toSubmodule = A.toSubmodule := inf_eq_left.mpr hA_in_T
          rw [show A.toSubmodule ⊓ T.toSubmodule = (A ⊓ T).toSubmodule from rfl,
            congrArg Subrepresentation.toSubmodule hAT_bot] at hinf
          exact hA_ne (Subrepresentation.toSubmodule_injective hinf.symm)
        rw [← congrArg Subrepresentation.toSubmodule hAT_sup]
        exact sup_le hA_eig (ih _ hT_lt T rfl)
  · intro hss_C
    have hdiag := (isSemisimple_complex_iff_forall_diagonalizable (ρ.comp complexToRealWeil) hcont_C).mp hss_C
    have hcomm : ∀ z₁ z₂ : ComplexWeil, Commute (ρ (complexToRealWeil z₁)) (ρ (complexToRealWeil z₂)) :=
      fun z₁ z₂ => by
        change ρ (complexToRealWeil z₁) * ρ (complexToRealWeil z₂) =
          ρ (complexToRealWeil z₂) * ρ (complexToRealWeil z₁)
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]
    obtain ⟨d, b, hb⟩ := exists_simultaneous_eigenspace_decomp
      (fun z => ρ (complexToRealWeil z)) hcomm hdiag
    refine isSemisimple_of_sSup_simple_eq_top ρ ?_
    let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
    let M : Submodule (MonoidAlgebra ℂ RealWeil) ρ.asModule :=
      sSup { m : Submodule (MonoidAlgebra ℂ RealWeil) ρ.asModule |
        IsSimpleModule (MonoidAlgebra ℂ RealWeil) m }
    rw [eq_top_iff]; intro v _
    have hsmul_mem : ∀ (c : ℂ) (x : V), ρ.asModuleEquiv.symm x ∈ M →
        ρ.asModuleEquiv.symm (c • x) ∈ M := fun c x hx => by
      rw [Representation.asModuleEquiv_symm_map_smul]
      exact M.smul_mem (algebraMap ℂ (MonoidAlgebra ℂ RealWeil) c) hx
    suffices h : ∀ w : V, w ∈ Submodule.span ℂ (Set.range b) → ρ.asModuleEquiv.symm w ∈ M by
      simpa using h (ρ.asModuleEquiv v) (by rw [b.span_eq]; trivial)
    intro w hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by
      simpa using M.add_mem hx hy) (fun c x _ hx => hsmul_mem c x hx) hw
    rintro _ ⟨k, rfl⟩
    let μ : ComplexWeil → ℂ := fun z => Classical.choose (hb k z)
    have hμ : ∀ z, ρ (complexToRealWeil z) (b k) = μ z • b k := fun z => Classical.choose_spec (hb k z)
    have hμ_ne : ∀ z, μ z ≠ 0 := fun z hz => b.ne_zero k <| by
      calc b k = ρ 1 (b k) := by rw [map_one, Module.End.one_apply]
        _ = ρ (complexToRealWeil z⁻¹ * complexToRealWeil z) (b k) := by
            rw [← map_mul, inv_mul_cancel, map_one (f := complexToRealWeil)]
        _ = ρ (complexToRealWeil z⁻¹) (μ z • b k) := by rw [map_mul, Module.End.mul_apply, hμ]
        _ = 0 := by simp [hz]
    let ψ : ComplexWeil →* ℂˣ :=
      { toFun := fun z => Units.mk0 (μ z) (hμ_ne z)
        map_one' := by
          ext; apply smul_left_injective ℂ (b.ne_zero k)
          change μ 1 • b k = (1 : ℂ) • b k
          rw [← hμ 1, map_one, map_one, Module.End.one_apply, one_smul]
        map_mul' := fun z w => by
          ext; apply smul_left_injective ℂ (b.ne_zero k)
          change μ (z * w) • b k = (μ z * μ w) • b k
          rw [← hμ (z * w), map_mul, map_mul, Module.End.mul_apply, hμ w, map_smul, hμ z, smul_smul, mul_comm] }
    have hψ_cont : Continuous ψ := continuous_eigenchar hcont_C (b.ne_zero k) hμ
    obtain ⟨⟨n, t⟩, hnt, _⟩ := existsUnique_complexChar_of_continuous ψ hψ_cont
    have hbk_z : ∀ z : ComplexWeil, ρ (complexToRealWeil z) (b k) = (complexChar n t z : ℂ) • b k :=
      fun z => by rw [hμ z, show μ z = (ψ z : ℂ) from rfl, hnt]
    let v' : V := ρ weilJ (b k)
    have hv'_z : ∀ z : ComplexWeil, ρ (complexToRealWeil z) v' = (complexChar (-n) t z : ℂ) • v' :=
      fun z => by
        calc ρ (complexToRealWeil z) (ρ weilJ (b k))
            = ρ (complexToRealWeil z * weilJ) (b k) := by rw [map_mul, Module.End.mul_apply]
          _ = ρ (weilJ * complexToRealWeil (star z)) (b k) := by rw [complexToRealWeil_mul_weilJ]
          _ = ρ weilJ (ρ (complexToRealWeil (star z)) (b k)) := by rw [map_mul, Module.End.mul_apply]
          _ = ρ weilJ ((complexChar n t (star z) : ℂ) • b k) := by rw [hbk_z]
          _ = (complexChar (-n) t z : ℂ) • v' := by rw [map_smul, complexChar_star]
    have hjj : ρ weilJ v' = (-1 : ℂ) ^ n • b k := by
      calc ρ weilJ (ρ weilJ (b k)) = ρ (weilJ * weilJ) (b k) := by rw [map_mul, Module.End.mul_apply]
        _ = ρ (complexToRealWeil (-1)) (b k) := by rw [weilJ_mul_self]
        _ = (complexChar n t (-1) : ℂ) • b k := hbk_z (-1)
        _ = (-1 : ℂ) ^ n • b k := by rw [complexChar_neg_one]
    by_cases hn : n = 0
    · subst hn
      rw [zpow_zero, one_smul] at hjj
      let vp : V := ((2 : ℂ)⁻¹) • (b k + v')
      let vm : V := ((2 : ℂ)⁻¹) • (b k - v')
      have hsum : b k = vp + vm := by
        simp only [vp, vm, ← smul_add, add_add_sub_cancel, ← two_smul ℂ (b k), smul_smul]; norm_num
      have hline_mem : ∀ (u : V) (s : ℂ),
          (∀ z : ComplexWeil, ρ (complexToRealWeil z) u = (complexChar 0 t z : ℂ) • u) →
          ρ weilJ u = s • u → ρ.asModuleEquiv.symm u ∈ M := by
        intro u s hu_z hu_j
        by_cases hu : u = 0
        · rw [hu, map_zero]; exact M.zero_mem
        · let L : Subrepresentation ρ :=
            ⟨Submodule.span ℂ {u}, fun w x hx => by
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
              rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
              · rw [map_smul, hu_z, smul_smul]
                exact Submodule.mem_span_singleton.mpr ⟨c * (complexChar 0 t z : ℂ), rfl⟩
              · rw [map_smul, map_mul, Module.End.mul_apply, hu_z, map_smul, hu_j, smul_smul, smul_smul]
                exact Submodule.mem_span_singleton.mpr ⟨c * (complexChar 0 t z : ℂ) * s, by ring_nf⟩⟩
          have hL_atom : IsAtom (iso L) := by
            refine ⟨fun h0 => hu ?_, fun B hB => ?_⟩
            · have hL_bot : L = ⊥ := iso.injective (by simpa [iso] using h0)
              have hmem : u ∈ L.toSubmodule := Submodule.subset_span (Set.mem_singleton _)
              rw [hL_bot] at hmem; exact (Submodule.mem_bot ℂ).mp hmem
            · let B' : Subrepresentation ρ := iso.symm B
              have hlt_sub : B' < L := by
                rw [show L = iso.symm (iso L) from (iso.symm_apply_apply L).symm]
                exact iso.symm.lt_iff_lt.mpr hB
              have hlt : Module.finrank ℂ B'.toSubmodule < 1 := by
                rw [← @finrank_span_singleton ℂ V _ _ _ _ hu]
                exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hlt_sub.le fun heq =>
                  hlt_sub.ne (Subrepresentation.toSubmodule_injective heq))
              have hzero : B' = ⊥ :=
                Subrepresentation.toSubmodule_injective
                  (Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hlt))
              exact iso.symm.injective (by simpa [B', iso] using hzero)
          have hL_simple : IsSimpleModule (MonoidAlgebra ℂ RealWeil) (iso L) :=
            isSimpleModule_iff_isAtom.mpr hL_atom
          have hu_mem : ρ.asModuleEquiv.symm u ∈ iso L := by
            change ρ.asModuleEquiv (ρ.asModuleEquiv.symm u) ∈ L.toSubmodule
            rw [LinearEquiv.apply_symm_apply]; exact Submodule.subset_span (Set.mem_singleton _)
          exact (le_sSup hL_simple : iso L ≤ M) hu_mem
      rw [hsum, map_add]
      refine M.add_mem (hline_mem vp 1 (fun z => ?_) ?_) (hline_mem vm (-1) (fun z => ?_) ?_)
      · simp only [vp, map_smul, map_add, hbk_z, hv'_z, neg_zero, ← smul_add]
        exact smul_comm (2 : ℂ)⁻¹ (complexChar 0 t z : ℂ) (b k + v')
      · simp only [vp, map_smul, map_add, hjj, one_smul, add_comm]; rfl
      · simp only [vm, map_smul, map_sub, hbk_z, hv'_z, neg_zero, ← smul_sub]
        exact smul_comm (2 : ℂ)⁻¹ (complexChar 0 t z : ℂ) (b k - v')
      · simp only [vm, map_smul, map_sub, hjj, neg_one_smul, ← smul_neg, neg_sub, v']
    · let W_sub : Submodule ℂ V := Submodule.span ℂ {b k, v'}
      let W : Subrepresentation ρ :=
        ⟨W_sub, fun w x hx => by
          refine Submodule.span_induction ?_ (by simp)
            (fun a c _ _ ha hc => by rw [map_add]; exact W_sub.add_mem ha hc)
            (fun r a _ ha => by rw [map_smul]; exact W_sub.smul_mem r ha) hx
          rintro y (rfl | rfl)
          · rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
            · rw [hbk_z]; exact W_sub.smul_mem _ (Submodule.subset_span (by simp))
            · rw [map_mul, Module.End.mul_apply, hbk_z, map_smul]
              exact W_sub.smul_mem _ (Submodule.subset_span (by simp [v']))
          · rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
            · rw [hv'_z]; exact W_sub.smul_mem _ (Submodule.subset_span (by simp [v']))
            · rw [map_mul, Module.End.mul_apply, hv'_z, map_smul, hjj, smul_smul]
              exact W_sub.smul_mem _ (Submodule.subset_span (by simp))⟩
      have hli : LinearIndependent ℂ ![b k, v'] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h1 : g 0 • b k + g 1 • v' = 0 := by simpa [Fin.sum_univ_two] using hg
        have hch_ne : complexChar n t ≠ complexChar (-n) t := fun h => by
          have := congrArg Prod.fst (complexChar_injective (a₁ := (n, t)) (a₂ := (-n, t)) h); omega
        obtain ⟨z, hz⟩ : ∃ z : ComplexWeil, (complexChar n t z : ℂ) ≠ (complexChar (-n) t z : ℂ) := by
          by_contra hall; push Not at hall
          exact hch_ne (by ext z; exact hall z)
        have h2 := congrArg (fun x => ρ (complexToRealWeil z) x - (complexChar (-n) t z : ℂ) • x) h1
        simp only [map_add, map_smul, hbk_z, hv'_z, smul_add, smul_smul, map_zero, smul_zero, sub_zero] at h2
        have h3 : (g 0 * ((complexChar n t z : ℂ) - (complexChar (-n) t z : ℂ))) • b k = 0 := by
          have : (g 0 * (complexChar n t z : ℂ)) • b k + (g 1 * (complexChar (-n) t z : ℂ)) • v' -
              ((g 0 * (complexChar (-n) t z : ℂ)) • b k + (g 1 * (complexChar (-n) t z : ℂ)) • v') = 0 := by
            simpa [mul_comm] using h2
          rw [add_sub_add_right_eq_sub, ← sub_smul, ← mul_sub] at this
          exact this
        have hg0 : g 0 = 0 := by
          rcases smul_eq_zero.mp h3 with hm | hbk0
          · exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hz)
          · exact absurd hbk0 (b.ne_zero k)
        have hv'_ne : v' ≠ 0 := fun hv0 => b.ne_zero k <| by
          have h0 := hjj; rw [hv0, map_zero] at h0
          exact (smul_eq_zero.mp h0.symm).resolve_left (zpow_ne_zero _ (by norm_num))
        have hg1 : g 1 = 0 := by
          rw [hg0, zero_smul, zero_add] at h1
          exact (smul_eq_zero.mp h1).resolve_right hv'_ne
        intro i; fin_cases i <;> assumption
      let fW : (Fin 2 → ℂ) →ₗ[ℂ] W.toSubmodule :=
        { toFun := fun c => ⟨c 0 • b k + c 1 • v',
            W_sub.add_mem (W_sub.smul_mem _ (Submodule.subset_span (by simp)))
              (W_sub.smul_mem _ (Submodule.subset_span (by simp [v'])))⟩
          map_add' := fun c₁ c₂ => Subtype.ext <| by
            dsimp only [Pi.add_apply, Submodule.coe_add]
            rw [add_smul, add_smul]; abel
          map_smul' := fun r c => Subtype.ext <| by
            dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul]
            rw [smul_add, smul_smul, smul_smul] }
      let eLin : (Fin 2 → ℂ) ≃ₗ[ℂ] W.toSubmodule :=
        LinearEquiv.ofBijective fW
          ⟨fun c₁ c₂ hc => by
            have hv : c₁ 0 • b k + c₁ 1 • v' = c₂ 0 • b k + c₂ 1 • v' := congrArg Subtype.val hc
            have h0 : (c₁ 0 - c₂ 0) • b k + (c₁ 1 - c₂ 1) • v' = 0 := by
              rw [sub_smul, sub_smul]
              calc (c₁ 0 • b k - c₂ 0 • b k) + (c₁ 1 • v' - c₂ 1 • v')
                  = (c₁ 0 • b k + c₁ 1 • v') - (c₂ 0 • b k + c₂ 1 • v') := by abel
                _ = 0 := sub_eq_zero.mpr hv
            have := Fintype.linearIndependent_iff.mp hli (fun i => c₁ i - c₂ i)
              (by simpa [Fin.sum_univ_two] using h0)
            funext i; exact sub_eq_zero.mp (this i),
           fun ⟨x, hx⟩ => by
            have hmem : x ∈ Submodule.span ℂ (Set.range ![b k, v']) := by
              convert hx using 1; congr 1; ext y; simp [or_comm]
            obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
            refine ⟨fun i => c i, Subtype.ext (by
              simpa [fW, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hc)⟩⟩
      let eW : (repR2 n t).Equiv W.toRepresentation :=
        Representation.Equiv.mk eLin fun w => by
          apply LinearMap.ext; intro c; apply Subtype.ext
          rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
          · change (repR2 n t (complexToRealWeil z) c) 0 • b k +
                (repR2 n t (complexToRealWeil z) c) 1 • v' =
                ρ (complexToRealWeil z) (c 0 • b k + c 1 • v')
            rw [repR2_complexToRealWeil, map_add, map_smul, map_smul, hbk_z, hv'_z,
              smul_smul, smul_smul]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm]
          · change (repR2 n t (weilJ * complexToRealWeil z) c) 0 • b k +
                (repR2 n t (weilJ * complexToRealWeil z) c) 1 • v' =
                ρ (weilJ * complexToRealWeil z) (c 0 • b k + c 1 • v')
            rw [show repR2 n t (weilJ * complexToRealWeil z) c =
                repR2Map n t (weilJ * complexToRealWeil z) c from rfl,
              repR2Map_weilJ_mul, map_mul, Module.End.mul_apply, map_add, map_smul, map_smul,
              hbk_z, hv'_z, smul_smul, smul_smul, map_add, map_smul, map_smul, hjj, smul_smul]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [add_comm]
            congr 1
            · congr 1; ring
            · congr 1; ring
      have hW_irr : W.toRepresentation.IsIrreducible := by
        have hr2 := (repR2_isIrreducible_iff n t).mpr hn
        refine {
          exists_pair_ne := ⟨⊥, ⊤, fun hbt => hr2.exists_pair_ne.choose_spec.choose_spec (by
            have hbt' : (⊥ : Subrepresentation (repR2 n t)) = ⊤ := by
              apply Subrepresentation.toSubmodule_injective
              have h0 : (⊥ : Submodule ℂ W.toSubmodule) = ⊤ := congrArg Subrepresentation.toSubmodule hbt
              ext u
              have : eW.toLinearEquiv u ∈ (⊥ : Submodule ℂ W.toSubmodule) := h0 ▸ Submodule.mem_top
              have hu0 : u = 0 := eW.toLinearEquiv.injective (by
                simpa using (Submodule.mem_bot ℂ).mp this)
              exact iff_of_true ((Submodule.mem_bot ℂ).mpr hu0) trivial
            have h1 := hr2.eq_bot_or_eq_top hr2.exists_pair_ne.choose
            have h2 := hr2.eq_bot_or_eq_top hr2.exists_pair_ne.choose_spec.choose
            exact (h1.elim (·.trans hbt') id).trans (h2.elim (·.trans hbt') id).symm)⟩
          eq_bot_or_eq_top := fun B => by
            let B' : Subrepresentation (repR2 n t) :=
              ⟨B.toSubmodule.comap eW.toLinearEquiv.toLinearMap, fun w u hu => by
                change eW.toLinearEquiv (repR2 n t w u) ∈ B.toSubmodule
                have h1 : eW.toLinearEquiv (repR2 n t w u) =
                    W.toRepresentation w (eW.toLinearEquiv u) :=
                  congrArg (fun L => L u) (eW.isIntertwining' w)
                rw [h1]
                exact B.apply_mem_toSubmodule w hu⟩
            rcases hr2.eq_bot_or_eq_top B' with hb' | ht'
            · left; apply Subrepresentation.toSubmodule_injective
              change B.toSubmodule = ⊥; rw [eq_bot_iff]; intro x hx
              have hmem : eW.toLinearEquiv.symm x ∈ B'.toSubmodule := by
                change eW.toLinearEquiv (eW.toLinearEquiv.symm x) ∈ B.toSubmodule
                rw [eW.toLinearEquiv.apply_symm_apply]; exact hx
              rw [hb'] at hmem
              have hs0 : eW.toLinearEquiv.symm x = 0 := (Submodule.mem_bot ℂ).mp hmem
              exact (Submodule.mem_bot ℂ).mpr (by
                have := congrArg eW.toLinearEquiv hs0
                rwa [eW.toLinearEquiv.apply_symm_apply, map_zero] at this)
            · right; apply Subrepresentation.toSubmodule_injective
              change B.toSubmodule = ⊤; rw [eq_top_iff]; intro x _
              have hmem : eW.toLinearEquiv.symm x ∈ B'.toSubmodule := by rw [ht']; trivial
              change eW.toLinearEquiv (eW.toLinearEquiv.symm x) ∈ B.toSubmodule at hmem
              rwa [eW.toLinearEquiv.apply_symm_apply] at hmem }
      have hW_simple : IsSimpleModule (MonoidAlgebra ℂ RealWeil) (iso W) :=
        isSimpleModule_iff_isAtom.mpr (isAtom_of_subrep_isIrreducible ρ W hW_irr)
      have hbk_mem : ρ.asModuleEquiv.symm (b k) ∈ iso W := by
        change ρ.asModuleEquiv (ρ.asModuleEquiv.symm (b k)) ∈ W.toSubmodule
        rw [LinearEquiv.apply_symm_apply]; exact Submodule.subset_span (by simp)
      exact (le_sSup hW_simple : iso W ≤ M) hbk_mem

/-- Real case (operator criterion; Knapp 1994, §3): a continuous finite-dimensional complex
representation of `W_ℝ` is semisimple iff every operator `ρ w` is diagonalizable over `ℂ`. -/
theorem isSemisimple_real_iff_forall_diagonalizable {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ) :
    ρ.IsSemisimpleRepresentation ↔
      ∀ w : RealWeil, (⨆ μ : ℂ, Module.End.eigenspace (ρ w) μ) = ⊤ := by
  constructor
  · intro hss w
    rcases realWeil_cases w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hss_C := (isSemisimple_real_iff_res ρ hcont).mp hss
      have hcont_C : IsContinuousRep (ρ.comp complexToRealWeil) := fun v =>
        (hcont v).comp continuous_complexToRealWeil
      exact (isSemisimple_complex_iff_forall_diagonalizable (ρ.comp complexToRealWeil) hcont_C).mp hss_C z
    · rw [eq_top_iff]
      have hss_S : ∀ U T : Subrepresentation ρ, T ≤ U →
          ∃ T' : Subrepresentation ρ, T ⊓ T' = ⊥ ∧ T ⊔ T' = U := by
        intro U T hT
        obtain ⟨C, hdisj, hcodisj⟩ := hss.exists_isCompl T
        refine ⟨C ⊓ U, ?_, ?_⟩
        · rw [eq_bot_iff]
          calc T ⊓ (C ⊓ U) = (T ⊓ C) ⊓ U := (inf_assoc T C U).symm
            _ ≤ T ⊓ C := inf_le_left
            _ ≤ ⊥ := (disjoint_iff.mp hdisj).le
        · apply Subrepresentation.toSubmodule_injective
          change T.toSubmodule ⊔ (C.toSubmodule ⊓ U.toSubmodule) = U.toSubmodule
          rw [← sup_inf_assoc_of_le C.toSubmodule hT,
            show T.toSubmodule ⊔ C.toSubmodule = ⊤ from
              congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hcodisj),
            top_inf_eq]
      suffices haux : ∀ d : ℕ, ∀ U : Subrepresentation ρ, Module.finrank ℂ U.toSubmodule = d →
          U.toSubmodule ≤ ⨆ μ : ℂ, Module.End.eigenspace (ρ (weilJ * complexToRealWeil z)) μ from
        haux _ ⊤ rfl
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro U hd
        by_cases hU0 : U = ⊥
        · rw [hU0]; exact bot_le
        · obtain ⟨A, hA_atom, hA_le⟩ := exists_atom_le_subrep ρ U hU0
          let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
          have hA_ne : A ≠ ⊥ := fun h0 => hA_atom.1 (h0.symm ▸ map_bot iso)
          have hA_irr := subrep_isIrreducible_of_isAtom ρ A hA_atom
          have hA_cont : IsContinuousRep A.toRepresentation := fun u =>
            continuous_induced_rng.mpr (hcont u.1)
          obtain ⟨_, p, ⟨e⟩, _⟩ := classify_irreducible_real A.toRepresentation hA_cont hA_irr
          have hA_eig : A.toSubmodule ≤
              ⨆ μ : ℂ, Module.End.eigenspace (ρ (weilJ * complexToRealWeil z)) μ := by
            intro v hv
            have hparam_diag : (⨆ μ : ℂ,
                Module.End.eigenspace (repOfParamR p (weilJ * complexToRealWeil z)) μ) = ⊤ := by
              cases p with
              | inl dt =>
                rw [eq_top_iff]; intro u _
                refine le_iSup (fun μ => Module.End.eigenspace _ μ)
                  (realChar dt.1 dt.2 (recR (weilJ * complexToRealWeil z)) : ℂ) ?_
                rw [Module.End.mem_eigenspace_iff]; funext i
                let u' : Fin 1 → ℂ := u
                change (realChar dt.1 dt.2 (recR (weilJ * complexToRealWeil z)) : ℂ) * u' 0 =
                  (realChar dt.1 dt.2 (recR (weilJ * complexToRealWeil z)) : ℂ) * u' i
                exact congrArg _ (congrArg u' (Subsingleton.elim (α := Fin 1) 0 i))
              | inr nt =>
                let c : ℂ := (-1 : ℂ) ^ (nt.1 : ℤ) * (complexChar 0 nt.2 (z * star z) : ℂ)
                have hc_ne : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num))
                  (complexChar 0 nt.2 (z * star z)).ne_zero
                refine sq_scalar_diagonalizable (repR2 (nt.1 : ℤ) nt.2 (weilJ * complexToRealWeil z))
                  hc_ne ?_
                apply LinearMap.ext; intro u
                change repR2Map (nt.1 : ℤ) nt.2 (weilJ * complexToRealWeil z)
                    (repR2Map (nt.1 : ℤ) nt.2 (weilJ * complexToRealWeil z) u) = c • u
                rw [repR2Map_weilJ_mul, repR2Map_weilJ_mul]
                have hprod : (complexChar (-(nt.1 : ℤ)) nt.2 z : ℂ) * (complexChar (nt.1 : ℤ) nt.2 z : ℂ) =
                    (complexChar 0 nt.2 (z * star z) : ℂ) := by
                  rw [map_mul, Units.val_mul, complexChar_star]
                  simp only [complexChar_coe, zpow_zero, neg_zero, one_mul]
                  have hcan : ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (-(nt.1 : ℤ)) *
                      ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (nt.1 : ℤ) = 1 := by
                    rw [← zpow_add₀ (div_ne_zero z.ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero)),
                      neg_add_cancel, zpow_zero]
                  rw [show ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (-(nt.1 : ℤ)) *
                        Complex.exp (2 * nt.2 * (Real.log ‖(z : ℂ)‖ : ℂ)) *
                        (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (nt.1 : ℤ) *
                          Complex.exp (2 * nt.2 * (Real.log ‖(z : ℂ)‖ : ℂ))) =
                      (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (-(nt.1 : ℤ)) *
                        ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (nt.1 : ℤ)) *
                      (Complex.exp (2 * nt.2 * (Real.log ‖(z : ℂ)‖ : ℂ)) *
                        Complex.exp (2 * nt.2 * (Real.log ‖(z : ℂ)‖ : ℂ))) by ring,
                    hcan, one_mul, ← Complex.exp_add]
                funext i; fin_cases i
                · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Pi.smul_apply, smul_eq_mul, c]
                  rw [← hprod]; ring
                · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
                    Pi.smul_apply, smul_eq_mul, c]
                  rw [← hprod]; ring
            have hmem : e.toLinearEquiv ⟨v, hv⟩ ∈
                ⨆ μ : ℂ, Module.End.eigenspace (repOfParamR p (weilJ * complexToRealWeil z)) μ := by
              rw [hparam_diag]; trivial
            have hmap : (⨆ μ : ℂ,
                Module.End.eigenspace (repOfParamR p (weilJ * complexToRealWeil z)) μ) ≤
                (⨆ μ : ℂ, Module.End.eigenspace (ρ (weilJ * complexToRealWeil z)) μ).comap
                  (A.toSubmodule.subtype.comp e.toLinearEquiv.symm.toLinearMap) := by
              refine iSup_le fun μ x hx => ?_
              rw [Submodule.mem_comap, LinearMap.comp_apply, Submodule.coe_subtype]
              refine le_iSup (fun μ => Module.End.eigenspace (ρ (weilJ * complexToRealWeil z)) μ) μ ?_
              rw [Module.End.mem_eigenspace_iff] at hx ⊢
              have h1 := congrArg (fun L => L (e.toLinearEquiv.symm x))
                (e.isIntertwining' (weilJ * complexToRealWeil z))
              have h2 : e.toLinearEquiv (A.toRepresentation (weilJ * complexToRealWeil z)
                    (e.toLinearEquiv.symm x)) = e.toLinearEquiv (μ • e.toLinearEquiv.symm x) := by
                calc _ = repOfParamR p (weilJ * complexToRealWeil z) (e.toLinearEquiv (e.toLinearEquiv.symm x)) := h1
                  _ = repOfParamR p (weilJ * complexToRealWeil z) x := by rw [e.toLinearEquiv.apply_symm_apply]
                  _ = μ • x := hx
                  _ = e.toLinearEquiv (μ • e.toLinearEquiv.symm x) := by
                      rw [map_smul, e.toLinearEquiv.apply_symm_apply]
              exact congrArg Subtype.val (e.toLinearEquiv.injective h2)
            have hres := hmap hmem
            simp only [Submodule.mem_comap, LinearMap.comp_apply, Submodule.coe_subtype] at hres
            convert hres using 1
            exact (congrArg Subtype.val (e.toLinearEquiv.symm_apply_apply ⟨v, hv⟩)).symm
          obtain ⟨T, hAT_bot, hAT_sup⟩ := hss_S U A hA_le
          have hT_lt : Module.finrank ℂ T.toSubmodule < d := by
            rw [← hd]
            have hTU : T.toSubmodule ≤ U.toSubmodule := le_sup_right.trans hAT_sup.le
            refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hTU fun heq => ?_)
            have hA_in_T : A.toSubmodule ≤ T.toSubmodule := hA_le.trans heq.symm.le
            have hinf : A.toSubmodule ⊓ T.toSubmodule = A.toSubmodule := inf_eq_left.mpr hA_in_T
            rw [show A.toSubmodule ⊓ T.toSubmodule = (A ⊓ T).toSubmodule from rfl,
              congrArg Subrepresentation.toSubmodule hAT_bot] at hinf
            exact hA_ne (Subrepresentation.toSubmodule_injective hinf.symm)
          rw [← congrArg Subrepresentation.toSubmodule hAT_sup]
          exact sup_le hA_eig (ih _ hT_lt T rfl)
  · intro hdiag
    have hcont_C : IsContinuousRep (ρ.comp complexToRealWeil) := fun v =>
      (hcont v).comp continuous_complexToRealWeil
    exact (isSemisimple_real_iff_res ρ hcont).mpr
      ((isSemisimple_complex_iff_forall_diagonalizable (ρ.comp complexToRealWeil) hcont_C).mpr
        fun z => hdiag (complexToRealWeil z))

/-- Real case (Knapp 1994, §3): every bounded continuous finite-dimensional complex
representation of `W_ℝ` is semisimple. -/
theorem isBoundedRep_isSemisimple_real {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ) (hbdd : IsBoundedRep ρ) :
    ρ.IsSemisimpleRepresentation := by
  have hcont_C : IsContinuousRep (ρ.comp complexToRealWeil) := fun v =>
    (hcont v).comp continuous_complexToRealWeil
  have hbdd_C : IsBoundedRep (ρ.comp complexToRealWeil) := fun v f => by
    obtain ⟨C, hC⟩ := hbdd v f
    exact ⟨C, fun z => hC (complexToRealWeil z)⟩
  exact (isSemisimple_real_iff_res ρ hcont).mpr
    (isBoundedRep_isSemisimple_complex (ρ.comp complexToRealWeil) hcont_C hbdd_C)

/-! ### Boundedness forces purely imaginary exponent (`Re t = 0`) -/

private lemma re_eq_zero_of_exp_bounded {t : ℂ} (C : ℝ)
    (h : ∀ u : ℝ, Real.exp (2 * t.re * u) ≤ C) : t.re = 0 := by
  by_contra hne
  have hC : 0 ≤ C := (Real.exp_pos _).le.trans (h 0)
  have hu := h ((Real.log (C + 1) + 1) / (2 * t.re))
  have hval : 2 * t.re * ((Real.log (C + 1) + 1) / (2 * t.re)) = Real.log (C + 1) + 1 := by
    field_simp [hne]
  rw [hval, Real.exp_add, Real.exp_log (by linarith : 0 < C + 1)] at hu
  have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  nlinarith

lemma isBoundedRep_repC_re_eq_zero (n : ℤ) (t : ℂ) (hbdd : IsBoundedRep (repC n t)) :
    t.re = 0 := by
  obtain ⟨C, hC⟩ := hbdd 1 (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  refine re_eq_zero_of_exp_bounded C fun u => ?_
  let z : ComplexWeil := Units.mk0 (Real.exp u : ℂ) (by exact_mod_cast (Real.exp_pos u).ne')
  have h := hC z
  have hnorm : ‖(complexChar n t z : ℂ)‖ = Real.exp (2 * t.re * u) := by
    rw [complexChar_coe, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr z.ne_zero), one_zpow, one_mul, Complex.norm_exp]
    have hz : ‖(z : ℂ)‖ = Real.exp u := by
      simp [z]
    rw [hz, Real.log_exp]
    congr 1; simp [Complex.mul_re]
  rw [← hnorm]
  simpa [repC, repOfChar] using h

lemma isBoundedRep_repR1_re_eq_zero (δ : ZMod 2) (t : ℂ) (hbdd : IsBoundedRep (repR1 δ t)) :
    t.re = 0 := by
  obtain ⟨C, hC⟩ := hbdd 1 (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  refine re_eq_zero_of_exp_bounded C fun u => ?_
  let z : ComplexWeil := Units.mk0 (Real.exp u : ℂ) (by exact_mod_cast (Real.exp_pos u).ne')
  have h := hC (complexToRealWeil z)
  have hnorm : ‖(realChar δ t (recR (complexToRealWeil z)) : ℂ)‖ = Real.exp (2 * t.re * u) := by
    rw [realChar_recR_complexToRealWeil, complexChar_coe, norm_mul, norm_zpow, norm_div,
      Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr z.ne_zero), one_zpow, one_mul,
      Complex.norm_exp]
    have hz : ‖(z : ℂ)‖ = Real.exp u := by
      simp [z]
    rw [hz, Real.log_exp]; congr 1; simp [Complex.mul_re]
  rw [← hnorm]
  simpa [repR1, repOfChar] using h

lemma isBoundedRep_repR2_re_eq_zero (n : ℤ) (t : ℂ) (hbdd : IsBoundedRep (repR2 n t)) :
    t.re = 0 := by
  let f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  obtain ⟨C, hC⟩ := hbdd ![1, 0] f
  refine re_eq_zero_of_exp_bounded C fun u => ?_
  let z : ComplexWeil := Units.mk0 (Real.exp u : ℂ) (by exact_mod_cast (Real.exp_pos u).ne')
  have h := hC (complexToRealWeil z)
  have hnorm : ‖(complexChar n t z : ℂ)‖ = Real.exp (2 * t.re * u) := by
    rw [complexChar_coe, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr z.ne_zero), one_zpow, one_mul, Complex.norm_exp]
    have hz : ‖(z : ℂ)‖ = Real.exp u := by
      simp [z]
    rw [hz, Real.log_exp]; congr 1; simp [Complex.mul_re]
  rw [← hnorm]
  simpa [f, repR2_complexToRealWeil] using h

/-! ### Simultaneous eigenspace multiplicities and multiset bijection over `W_ℝ` (Knapp 1994, §§3–4) -/

lemma simEigenspaceR_C_finrank_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ₁ : Representation ℂ RealWeil V}
    {ρ₂ : Representation ℂ RealWeil W} (e : ρ₁.Equiv ρ₂) (n : ℤ) (t : ℂ) :
    Module.finrank ℂ (simEigenspaceR_C ρ₁ n t) = Module.finrank ℂ (simEigenspaceR_C ρ₂ n t) := by
  have hmap : (simEigenspaceR_C ρ₁ n t).map e.toLinearEquiv.toLinearMap = simEigenspaceR_C ρ₂ n t := by
    ext w
    simp only [Submodule.mem_map, simEigenspaceR_C, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ z
      have h1 := congrArg (fun L => L v) (e.isIntertwining' (complexToRealWeil z))
      calc ρ₂ (complexToRealWeil z) (e.toLinearEquiv v)
          = e.toLinearEquiv (ρ₁ (complexToRealWeil z) v) := h1.symm
        _ = (complexChar n t z : ℂ) • e.toLinearEquiv v := by rw [hv z, map_smul]
    · intro hw
      refine ⟨e.toLinearEquiv.symm w, fun z => ?_, e.toLinearEquiv.apply_symm_apply w⟩
      apply e.toLinearEquiv.injective
      have h1 := congrArg (fun L => L (e.toLinearEquiv.symm w))
        (e.isIntertwining' (complexToRealWeil z))
      calc e.toLinearEquiv (ρ₁ (complexToRealWeil z) (e.toLinearEquiv.symm w))
          = ρ₂ (complexToRealWeil z) w := by
              change e.toLinearEquiv (ρ₁ (complexToRealWeil z) (e.toLinearEquiv.symm w)) =
                ρ₂ (complexToRealWeil z) (e.toLinearEquiv (e.toLinearEquiv.symm w)) at h1
              rw [e.toLinearEquiv.apply_symm_apply] at h1; exact h1
        _ = (complexChar n t z : ℂ) • w := hw z
        _ = e.toLinearEquiv ((complexChar n t z : ℂ) • e.toLinearEquiv.symm w) := by
            rw [map_smul, e.toLinearEquiv.apply_symm_apply]
  rw [← hmap]
  exact (e.toLinearEquiv.submoduleMap (simEigenspaceR_C ρ₁ n t)).finrank_eq

lemma simEigenspaceR1_finrank_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ₁ : Representation ℂ RealWeil V}
    {ρ₂ : Representation ℂ RealWeil W} (e : ρ₁.Equiv ρ₂) (δ : ZMod 2) (t : ℂ) :
    Module.finrank ℂ (simEigenspaceR1 ρ₁ δ t) = Module.finrank ℂ (simEigenspaceR1 ρ₂ δ t) := by
  have hmap : (simEigenspaceR1 ρ₁ δ t).map e.toLinearEquiv.toLinearMap = simEigenspaceR1 ρ₂ δ t := by
    ext w
    simp only [Submodule.mem_map, simEigenspaceR1, Submodule.mem_inf, simEigenspaceR_C,
      Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨v, ⟨hvC, hvJ⟩, rfl⟩
      refine ⟨fun z => ?_, ?_⟩
      · have h1 := congrArg (fun L => L v) (e.isIntertwining' (complexToRealWeil z))
        calc ρ₂ (complexToRealWeil z) (e.toLinearEquiv v)
            = e.toLinearEquiv (ρ₁ (complexToRealWeil z) v) := h1.symm
          _ = (complexChar 0 t z : ℂ) • e.toLinearEquiv v := by rw [hvC z, map_smul]
      · have h1 := congrArg (fun L => L v) (e.isIntertwining' weilJ)
        calc ρ₂ weilJ (e.toLinearEquiv v)
            = e.toLinearEquiv (ρ₁ weilJ v) := h1.symm
          _ = (-1 : ℂ) ^ δ.val • e.toLinearEquiv v := by rw [hvJ, map_smul]
    · rintro ⟨hwC, hwJ⟩
      refine ⟨e.toLinearEquiv.symm w, ⟨fun z => ?_, ?_⟩, e.toLinearEquiv.apply_symm_apply w⟩
      · apply e.toLinearEquiv.injective
        have h1 := congrArg (fun L => L (e.toLinearEquiv.symm w))
          (e.isIntertwining' (complexToRealWeil z))
        calc e.toLinearEquiv (ρ₁ (complexToRealWeil z) (e.toLinearEquiv.symm w))
            = ρ₂ (complexToRealWeil z) w := by
                change e.toLinearEquiv (ρ₁ (complexToRealWeil z) (e.toLinearEquiv.symm w)) =
                  ρ₂ (complexToRealWeil z) (e.toLinearEquiv (e.toLinearEquiv.symm w)) at h1
                rwa [e.toLinearEquiv.apply_symm_apply] at h1
          _ = (complexChar 0 t z : ℂ) • w := hwC z
          _ = e.toLinearEquiv ((complexChar 0 t z : ℂ) • e.toLinearEquiv.symm w) := by
              rw [map_smul, e.toLinearEquiv.apply_symm_apply]
      · apply e.toLinearEquiv.injective
        have h1 := congrArg (fun L => L (e.toLinearEquiv.symm w)) (e.isIntertwining' weilJ)
        calc e.toLinearEquiv (ρ₁ weilJ (e.toLinearEquiv.symm w))
            = ρ₂ weilJ w := by
                change e.toLinearEquiv (ρ₁ weilJ (e.toLinearEquiv.symm w)) =
                  ρ₂ weilJ (e.toLinearEquiv (e.toLinearEquiv.symm w)) at h1
                rwa [e.toLinearEquiv.apply_symm_apply] at h1
          _ = (-1 : ℂ) ^ δ.val • w := hwJ
          _ = e.toLinearEquiv ((-1 : ℂ) ^ δ.val • e.toLinearEquiv.symm w) := by
              rw [map_smul, e.toLinearEquiv.apply_symm_apply]
  rw [← hmap]
  exact (e.toLinearEquiv.submoduleMap (simEigenspaceR1 ρ₁ δ t)).finrank_eq

private lemma simEigenspaceR_C_finrank_repConsR1 (δ : ZMod 2) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ)) (m : ℕ+) (s : ℂ) :
    Module.finrank ℂ (simEigenspaceR_C (repConsR1 δ t ρ) (m : ℤ) s) =
      Module.finrank ℂ (simEigenspaceR_C ρ (m : ℤ) s) := by
  have hne : complexChar 0 t ≠ complexChar (m : ℤ) s := fun h => by
    have := congrArg Prod.fst (complexChar_injective (a₁ := (0, t)) (a₂ := ((m : ℤ), s)) h)
    have := m.pos; omega
  have hmem : ∀ v : Fin (1 + d) → ℂ,
      v ∈ simEigenspaceR_C (repConsR1 δ t ρ) (m : ℤ) s ↔
        v ⟨0, by omega⟩ = 0 ∧
        (fun j : Fin d => v ⟨j.val + 1, by omega⟩) ∈ simEigenspaceR_C ρ (m : ℤ) s := by
    intro v
    simp only [simEigenspaceR_C, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · intro hv
      refine ⟨?_, fun z => funext fun j => ?_⟩
      · by_contra h0
        apply hne; ext z
        have hz := congrFun (hv z) ⟨0, by omega⟩
        rw [repConsR1_apply, realChar_recR_complexToRealWeil] at hz
        simp only [↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hz
        exact mul_right_cancel₀ h0 hz
      · have hz := congrFun (hv z) ⟨j.val + 1, by omega⟩
        rw [repConsR1_apply] at hz
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hz
        exact hz
    · rintro ⟨hv0, htail⟩ z
      funext i; rw [repConsR1_apply]; by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        have : v i = 0 := by rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; exact hv0
        simp [this]
      · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        have htail_i := congrFun (htail z) ⟨i.val - 1, by omega⟩
        simp only [Pi.smul_apply, smul_eq_mul] at htail_i
        have hvi : v ⟨i.val - 1 + 1, by omega⟩ = v i :=
          congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))
        simpa only [hvi] using htail_i
  let eLin : simEigenspaceR_C ρ (m : ℤ) s ≃ₗ[ℂ] simEigenspaceR_C (repConsR1 δ t ρ) (m : ℤ) s :=
    { toFun := fun u => ⟨fun i => if h : i.val = 0 then 0 else u.1 ⟨i.val - 1, by omega⟩,
        (hmem _).mpr ⟨by simp, by
          have heq_f : (fun j : Fin d => if h : j.val + 1 = 0 then (0 : ℂ) else u.1 ⟨j.val + 1 - 1, by omega⟩) =
              u.1 := funext fun j => by
            simp only [Nat.succ_ne_zero, ↓reduceDIte]
            exact congrArg u.1 (Fin.ext (Nat.add_sub_cancel j.val 1))
          simpa only [heq_f] using u.2⟩⟩
      map_add' := fun u v => by
        apply Subtype.ext; funext i; simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by
        apply Subtype.ext; funext i; simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]; split_ifs <;> simp
      invFun := fun v => ⟨fun j => v.1 ⟨j.val + 1, by omega⟩, ((hmem v.1).mp v.2).2⟩
      left_inv := fun u => by apply Subtype.ext; funext j; simp
      right_inv := fun v => by
        have hv0 := ((hmem v.1).mp v.2).1
        apply Subtype.ext; funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte]; exact hv0.symm.trans (congrArg v.1 (Fin.ext h.symm))
        · simp only [h, ↓reduceDIte]; exact congrArg v.1 (Fin.ext (show i.val - 1 + 1 = i.val by omega)) }
  exact eLin.finrank_eq.symm

private lemma simEigenspaceR_C_finrank_repConsR2 (n : ℕ+) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ)) (m : ℕ+) (s : ℂ) :
    Module.finrank ℂ (simEigenspaceR_C (repConsR2 n t ρ) (m : ℤ) s) =
      (if (n, t) = (m, s) then 1 else 0) + Module.finrank ℂ (simEigenspaceR_C ρ (m : ℤ) s) := by
  have hne_neg : complexChar (-(n : ℤ)) t ≠ complexChar (m : ℤ) s := fun h => by
    have := congrArg Prod.fst (complexChar_injective (a₁ := (-(n : ℤ), t)) (a₂ := ((m : ℤ), s)) h)
    have := n.pos; have := m.pos; omega
  have hmem : ∀ v : Fin (2 + d) → ℂ,
      v ∈ simEigenspaceR_C (repConsR2 n t ρ) (m : ℤ) s ↔
        (complexChar (n : ℤ) t = complexChar (m : ℤ) s ∨ v ⟨0, by omega⟩ = 0) ∧
        v ⟨1, by omega⟩ = 0 ∧
        (fun j : Fin d => v ⟨j.val + 2, by omega⟩) ∈ simEigenspaceR_C ρ (m : ℤ) s := by
    intro v
    simp only [simEigenspaceR_C, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · intro hv
      refine ⟨?_, ?_, fun z => funext fun j => ?_⟩
      · by_cases h0 : v ⟨0, by omega⟩ = 0
        · right; exact h0
        · left; ext z
          have hz := congrFun (hv z) ⟨0, by omega⟩
          rw [repConsR2_apply, repR2_complexToRealWeil] at hz
          simp only [show (0 : ℕ) < 2 by omega, ↓reduceDIte, Matrix.cons_val_zero,
            Pi.smul_apply, smul_eq_mul] at hz
          exact mul_right_cancel₀ h0 hz
      · by_contra h1
        apply hne_neg; ext z
        have hz := congrFun (hv z) ⟨1, by omega⟩
        rw [repConsR2_apply, repR2_complexToRealWeil] at hz
        simp only [show (1 : ℕ) < 2 by omega, ↓reduceDIte, Matrix.cons_val_one,
          Pi.smul_apply, smul_eq_mul] at hz
        exact mul_right_cancel₀ h1 hz
      · have hz := congrFun (hv z) ⟨j.val + 2, by omega⟩
        rw [repConsR2_apply] at hz
        simp only [show ¬(j.val + 2 < 2) by omega, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hz
        exact hz
    · rintro ⟨h0, hv1, htail⟩ z
      funext i; rw [repConsR2_apply]; by_cases hi : i.val < 2
      · simp only [hi, ↓reduceDIte, repR2_complexToRealWeil, Pi.smul_apply, smul_eq_mul]
        have h01 : i.val = 0 ∨ i.val = 1 := by omega
        rcases h01 with hi0 | hi1
        · have hvi : v i = v ⟨0, by omega⟩ := congrArg v (Fin.ext (hi0 : i.val = 0))
          simp only [hi0, Matrix.cons_val_zero, Matrix.cons_val_one, hvi]
          rcases h0 with hch | h0z
          · rw [hch]; rfl
          · rw [h0z, mul_zero, mul_zero]; rfl
        · have hvi : v i = v ⟨1, by omega⟩ := congrArg v (Fin.ext (hi1 : i.val = 1))
          simp only [hi1, Matrix.cons_val_zero, Matrix.cons_val_one, hvi, hv1, mul_zero]
          rfl
      · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        have htail_i := congrFun (htail z) ⟨i.val - 2, by omega⟩
        simp only [Pi.smul_apply, smul_eq_mul] at htail_i
        have hvi : v ⟨i.val - 2 + 2, by omega⟩ = v i :=
          congrArg v (Fin.ext (show i.val - 2 + 2 = i.val by omega))
        simpa only [hvi] using htail_i
  by_cases heq : (n, t) = (m, s)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [ite_eq_left rfl]
    let eLin : (ℂ × simEigenspaceR_C ρ (n : ℤ) t) ≃ₗ[ℂ]
        simEigenspaceR_C (repConsR2 n t ρ) (n : ℤ) t :=
      { toFun := fun p => ⟨fun i =>
            if h0 : i.val = 0 then p.1
            else if h1 : i.val = 1 then 0
            else p.2.1 ⟨i.val - 2, by omega⟩,
          (hmem _).mpr ⟨Or.inl rfl, by simp, by
            have heq_f : (fun j : Fin d =>
                if h0 : j.val + 2 = 0 then p.1
                else if h1 : j.val + 2 = 1 then 0
                else p.2.1 ⟨j.val + 2 - 2, by omega⟩) = p.2.1 :=
              funext fun j => by
                simp only [show j.val + 2 ≠ 0 by omega, show j.val + 2 ≠ 1 by omega, ↓reduceDIte]
                exact congrArg p.2.1 (Fin.ext (show j.val + 2 - 2 = j.val by omega))
            simpa only [heq_f] using p.2.2⟩⟩
        map_add' := fun p q => by
          apply Subtype.ext; funext i
          simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
          split_ifs <;> simp
        map_smul' := fun c p => by
          apply Subtype.ext; funext i
          simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
          split_ifs <;> simp
        invFun := fun v => (v.1 ⟨0, by omega⟩,
          ⟨fun j => v.1 ⟨j.val + 2, by omega⟩, ((hmem v.1).mp v.2).2.2⟩)
        left_inv := fun ⟨c, u⟩ => by
          apply Prod.ext
          · simp
          · apply Subtype.ext; funext j
            simp [show j.val + 2 ≠ 1 by omega]
        right_inv := fun v => by
          have hv1 := ((hmem v.1).mp v.2).2.1
          apply Subtype.ext; funext i; by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceDIte]; exact congrArg v.1 (Fin.ext h0.symm)
          · by_cases h1 : i.val = 1
            · simp only [h1, ↓reduceDIte]
              exact hv1.symm.trans (congrArg v.1 (Fin.ext h1.symm))
            · simp only [h0, h1, ↓reduceDIte]
              exact congrArg v.1 (Fin.ext (show i.val - 2 + 2 = i.val by omega)) }
    rw [← eLin.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · rw [ite_eq_right heq, zero_add]
    have hch_ne : complexChar (n : ℤ) t ≠ complexChar (m : ℤ) s := fun h => by
      have hp := Prod.mk.inj (complexChar_injective (a₁ := ((n : ℤ), t)) (a₂ := ((m : ℤ), s)) h)
      exact heq (Prod.ext (Subtype.ext (Int.ofNat.inj hp.1)) hp.2)
    let eLin : simEigenspaceR_C ρ (m : ℤ) s ≃ₗ[ℂ] simEigenspaceR_C (repConsR2 n t ρ) (m : ℤ) s :=
      { toFun := fun u => ⟨fun i => if h : i.val < 2 then 0 else u.1 ⟨i.val - 2, by omega⟩,
          (hmem _).mpr ⟨Or.inr (by simp), by simp, by
            have heq_f : (fun j : Fin d => if h : j.val + 2 < 2 then (0 : ℂ) else u.1 ⟨j.val + 2 - 2, by omega⟩) =
                u.1 := funext fun j => by
              simp only [show ¬(j.val + 2 < 2) by omega, ↓reduceDIte]
              exact congrArg u.1 (Fin.ext (show j.val + 2 - 2 = j.val by omega))
            simpa only [heq_f] using u.2⟩⟩
        map_add' := fun u v => by
          apply Subtype.ext; funext i; simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun c u => by
          apply Subtype.ext; funext i; simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]; split_ifs <;> simp
        invFun := fun v => ⟨fun j => v.1 ⟨j.val + 2, by omega⟩, ((hmem v.1).mp v.2).2.2⟩
        left_inv := fun u => by
          apply Subtype.ext; funext j; simp [show ¬(j.val + 2 < 2) by omega]
        right_inv := fun v => by
          have hv0 := (((hmem v.1).mp v.2).1).resolve_left hch_ne
          have hv1 := ((hmem v.1).mp v.2).2.1
          apply Subtype.ext; funext i; by_cases h : i.val < 2
          · simp only [h, ↓reduceDIte]
            rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
            · exact hv0.symm.trans (congrArg v.1 (Fin.ext h0.symm))
            · exact hv1.symm.trans (congrArg v.1 (Fin.ext h1.symm))
          · simp only [h, ↓reduceDIte]
            exact congrArg v.1 (Fin.ext (show i.val - 2 + 2 = i.val by omega)) }
    exact eLin.finrank_eq.symm

private lemma simEigenspaceR1_finrank_repConsR1 (δ : ZMod 2) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ)) (δ' : ZMod 2) (s : ℂ) :
    Module.finrank ℂ (simEigenspaceR1 (repConsR1 δ t ρ) δ' s) =
      (if (δ, t) = (δ', s) then 1 else 0) + Module.finrank ℂ (simEigenspaceR1 ρ δ' s) := by
  have hmem : ∀ v : Fin (1 + d) → ℂ,
      v ∈ simEigenspaceR1 (repConsR1 δ t ρ) δ' s ↔
        (((δ, t) = (δ', s)) ∨ v ⟨0, by omega⟩ = 0) ∧
        (fun j : Fin d => v ⟨j.val + 1, by omega⟩) ∈ simEigenspaceR1 ρ δ' s := by
    intro v
    simp only [simEigenspaceR1, Submodule.mem_inf, simEigenspaceR_C,
      Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨hvC, hvJ⟩
      refine ⟨?_, fun z => funext fun j => ?_, funext fun j => ?_⟩
      · by_cases h0 : v ⟨0, by omega⟩ = 0
        · right; exact h0
        · left
          have hch : complexChar 0 t = complexChar 0 s := by
            ext z
            have hz := congrFun (hvC z) ⟨0, by omega⟩
            rw [repConsR1_apply, realChar_recR_complexToRealWeil] at hz
            simp only [↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hz
            exact mul_right_cancel₀ h0 hz
          have hts : t = s := congrArg Prod.snd (complexChar_injective (a₁ := (0, t)) (a₂ := (0, s)) hch)
          have hJ := congrFun hvJ ⟨0, by omega⟩
          rw [repConsR1_apply, realChar_recR_weilJ] at hJ
          simp only [↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hJ
          have hsg : (-1 : ℂ) ^ δ.val = (-1 : ℂ) ^ δ'.val := mul_right_cancel₀ h0 hJ
          have hδ : δ = δ' := by
            fin_cases δ <;> fin_cases δ'
            · rfl
            · exfalso; change (-1 : ℂ) ^ (0 : ℕ) = (-1 : ℂ) ^ (1 : ℕ) at hsg; norm_num at hsg
            · exfalso; change (-1 : ℂ) ^ (1 : ℕ) = (-1 : ℂ) ^ (0 : ℕ) at hsg; norm_num at hsg
            · rfl
          exact Prod.ext hδ hts
      · have hz := congrFun (hvC z) ⟨j.val + 1, by omega⟩
        rw [repConsR1_apply] at hz
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hz
        exact hz
      · have hJ := congrFun hvJ ⟨j.val + 1, by omega⟩
        rw [repConsR1_apply] at hJ
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hJ
        exact hJ
    · rintro ⟨h0, htailC, htailJ⟩
      refine ⟨fun z => funext fun i => ?_, funext fun i => ?_⟩
      · rw [repConsR1_apply]; by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, realChar_recR_complexToRealWeil]
          rcases h0 with heq | hv0
          · rw [(Prod.mk.inj heq).2]
          · have : v i = 0 := by rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; exact hv0
            simp [this]
        · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          have htail_i := congrFun (htailC z) ⟨i.val - 1, by omega⟩
          simp only [Pi.smul_apply, smul_eq_mul] at htail_i
          have hvi : v ⟨i.val - 1 + 1, by omega⟩ = v i :=
            congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))
          simpa only [hvi] using htail_i
      · rw [repConsR1_apply]; by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, realChar_recR_weilJ]
          rcases h0 with heq | hv0
          · rw [(Prod.mk.inj heq).1]
          · have : v i = 0 := by rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; exact hv0
            simp [this]
        · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          have htail_i := congrFun htailJ ⟨i.val - 1, by omega⟩
          simp only [Pi.smul_apply, smul_eq_mul] at htail_i
          have hvi : v ⟨i.val - 1 + 1, by omega⟩ = v i :=
            congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))
          simpa only [hvi] using htail_i
  by_cases heq : (δ, t) = (δ', s)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [ite_eq_left rfl]
    let eLin : (ℂ × simEigenspaceR1 ρ δ t) ≃ₗ[ℂ] simEigenspaceR1 (repConsR1 δ t ρ) δ t :=
      { toFun := fun p => ⟨fun i => if h : i.val = 0 then p.1 else p.2.1 ⟨i.val - 1, by omega⟩,
          (hmem _).mpr ⟨Or.inl rfl, by
            have heq_f : (fun j : Fin d => if h : j.val + 1 = 0 then p.1 else p.2.1 ⟨j.val + 1 - 1, by omega⟩) =
                p.2.1 := funext fun j => by
              simp only [Nat.succ_ne_zero, ↓reduceDIte]
              exact congrArg p.2.1 (Fin.ext (Nat.add_sub_cancel j.val 1))
            simpa only [heq_f] using p.2.2⟩⟩
        map_add' := fun p q => by
          apply Subtype.ext; funext i
          simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
        map_smul' := fun c p => by
          apply Subtype.ext; funext i
          simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]; split_ifs <;> rfl
        invFun := fun v => (v.1 ⟨0, by omega⟩,
          ⟨fun j => v.1 ⟨j.val + 1, by omega⟩, ((hmem v.1).mp v.2).2⟩)
        left_inv := fun ⟨c, u⟩ => by
          apply Prod.ext
          · simp
          · apply Subtype.ext; funext j; simp
        right_inv := fun v => by
          apply Subtype.ext; funext i; by_cases h : i.val = 0
          · simp only [h, ↓reduceDIte]; exact congrArg v.1 (Fin.ext h.symm)
          · simp only [h, ↓reduceDIte]; exact congrArg v.1 (Fin.ext (show i.val - 1 + 1 = i.val by omega)) }
    rw [← eLin.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · rw [ite_eq_right heq, zero_add]
    let eLin : simEigenspaceR1 ρ δ' s ≃ₗ[ℂ] simEigenspaceR1 (repConsR1 δ t ρ) δ' s :=
      { toFun := fun u => ⟨fun i => if h : i.val = 0 then 0 else u.1 ⟨i.val - 1, by omega⟩,
          (hmem _).mpr ⟨Or.inr (by simp), by
            have heq_f : (fun j : Fin d => if h : j.val + 1 = 0 then (0 : ℂ) else u.1 ⟨j.val + 1 - 1, by omega⟩) =
                u.1 := funext fun j => by
              simp only [Nat.succ_ne_zero, ↓reduceDIte]
              exact congrArg u.1 (Fin.ext (Nat.add_sub_cancel j.val 1))
            simpa only [heq_f] using u.2⟩⟩
        map_add' := fun u v => by
          apply Subtype.ext; funext i; simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun c u => by
          apply Subtype.ext; funext i; simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]; split_ifs <;> simp
        invFun := fun v => ⟨fun j => v.1 ⟨j.val + 1, by omega⟩, ((hmem v.1).mp v.2).2⟩
        left_inv := fun u => by apply Subtype.ext; funext j; simp
        right_inv := fun v => by
          have hv0 := (((hmem v.1).mp v.2).1).resolve_left heq
          apply Subtype.ext; funext i; by_cases h : i.val = 0
          · simp only [h, ↓reduceDIte]; exact hv0.symm.trans (congrArg v.1 (Fin.ext h.symm))
          · simp only [h, ↓reduceDIte]; exact congrArg v.1 (Fin.ext (show i.val - 1 + 1 = i.val by omega)) }
    exact eLin.finrank_eq.symm

private lemma simEigenspaceR1_finrank_repConsR2 (n : ℕ+) (t : ℂ) {d : ℕ}
    (ρ : Representation ℂ RealWeil (Fin d → ℂ)) (δ' : ZMod 2) (s : ℂ) :
    Module.finrank ℂ (simEigenspaceR1 (repConsR2 n t ρ) δ' s) =
      Module.finrank ℂ (simEigenspaceR1 ρ δ' s) := by
  have hne1 : complexChar (n : ℤ) t ≠ complexChar 0 s := fun h => by
    have := congrArg Prod.fst (complexChar_injective (a₁ := ((n : ℤ), t)) (a₂ := (0, s)) h)
    have := n.pos; omega
  have hne2 : complexChar (-(n : ℤ)) t ≠ complexChar 0 s := fun h => by
    have := congrArg Prod.fst (complexChar_injective (a₁ := (-(n : ℤ), t)) (a₂ := (0, s)) h)
    have := n.pos; omega
  have hmem : ∀ v : Fin (2 + d) → ℂ,
      v ∈ simEigenspaceR1 (repConsR2 n t ρ) δ' s ↔
        v ⟨0, by omega⟩ = 0 ∧ v ⟨1, by omega⟩ = 0 ∧
        (fun j : Fin d => v ⟨j.val + 2, by omega⟩) ∈ simEigenspaceR1 ρ δ' s := by
    intro v
    simp only [simEigenspaceR1, Submodule.mem_inf, simEigenspaceR_C,
      Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨hvC, hvJ⟩
      refine ⟨?_, ?_, fun z => funext fun j => ?_, funext fun j => ?_⟩
      · by_contra h0; apply hne1; ext z
        have hz := congrFun (hvC z) ⟨0, by omega⟩
        rw [repConsR2_apply, repR2_complexToRealWeil] at hz
        simp only [show (0 : ℕ) < 2 by omega, ↓reduceDIte, Matrix.cons_val_zero,
          Pi.smul_apply, smul_eq_mul] at hz
        exact mul_right_cancel₀ h0 hz
      · by_contra h1; apply hne2; ext z
        have hz := congrFun (hvC z) ⟨1, by omega⟩
        rw [repConsR2_apply, repR2_complexToRealWeil] at hz
        simp only [show (1 : ℕ) < 2 by omega, ↓reduceDIte, Matrix.cons_val_one,
          Pi.smul_apply, smul_eq_mul] at hz
        exact mul_right_cancel₀ h1 hz
      · have hz := congrFun (hvC z) ⟨j.val + 2, by omega⟩
        rw [repConsR2_apply] at hz
        simp only [show ¬(j.val + 2 < 2) by omega, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hz
        exact hz
      · have hJ := congrFun hvJ ⟨j.val + 2, by omega⟩
        rw [repConsR2_apply] at hJ
        simp only [show ¬(j.val + 2 < 2) by omega, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hJ
        exact hJ
    · rintro ⟨hv0, hv1, htailC, htailJ⟩
      refine ⟨fun z => funext fun i => ?_, funext fun i => ?_⟩
      · rw [repConsR2_apply]; by_cases hi : i.val < 2
        · simp only [hi, ↓reduceDIte, repR2_complexToRealWeil, Pi.smul_apply, smul_eq_mul]
          rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1
          · have hvi : v i = v ⟨0, by omega⟩ := congrArg v (Fin.ext (hi0 : i.val = 0))
            simp only [hi0, Matrix.cons_val_zero, Matrix.cons_val_one, hvi, hv0, mul_zero]; rfl
          · have hvi : v i = v ⟨1, by omega⟩ := congrArg v (Fin.ext (hi1 : i.val = 1))
            simp only [hi1, Matrix.cons_val_zero, Matrix.cons_val_one, hvi, hv1, mul_zero]; rfl
        · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          have htail_i := congrFun (htailC z) ⟨i.val - 2, by omega⟩
          simp only [Pi.smul_apply, smul_eq_mul] at htail_i
          have hvi : v ⟨i.val - 2 + 2, by omega⟩ = v i :=
            congrArg v (Fin.ext (show i.val - 2 + 2 = i.val by omega))
          simpa only [hvi] using htail_i
      · rw [repConsR2_apply]; by_cases hi : i.val < 2
        · simp only [hi, ↓reduceDIte, repR2_weilJ, Pi.smul_apply, smul_eq_mul]
          rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1
          · have hvi : v i = v ⟨0, by omega⟩ := congrArg v (Fin.ext (hi0 : i.val = 0))
            simp only [hi0, Matrix.cons_val_zero, Matrix.cons_val_one, hvi, hv0, hv1, mul_zero]; rfl
          · have hvi : v i = v ⟨1, by omega⟩ := congrArg v (Fin.ext (hi1 : i.val = 1))
            simp only [hi1, Matrix.cons_val_zero, Matrix.cons_val_one, hvi, hv0, hv1, mul_zero]; rfl
        · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          have htail_i := congrFun htailJ ⟨i.val - 2, by omega⟩
          simp only [Pi.smul_apply, smul_eq_mul] at htail_i
          have hvi : v ⟨i.val - 2 + 2, by omega⟩ = v i :=
            congrArg v (Fin.ext (show i.val - 2 + 2 = i.val by omega))
          simpa only [hvi] using htail_i
  let eLin : simEigenspaceR1 ρ δ' s ≃ₗ[ℂ] simEigenspaceR1 (repConsR2 n t ρ) δ' s :=
    { toFun := fun u => ⟨fun i => if h : i.val < 2 then 0 else u.1 ⟨i.val - 2, by omega⟩,
        (hmem _).mpr ⟨by simp, by simp, by
          have heq_f : (fun j : Fin d => if h : j.val + 2 < 2 then (0 : ℂ) else u.1 ⟨j.val + 2 - 2, by omega⟩) =
              u.1 := funext fun j => by
            simp only [show ¬(j.val + 2 < 2) by omega, ↓reduceDIte]
            exact congrArg u.1 (Fin.ext (show j.val + 2 - 2 = j.val by omega))
          simpa only [heq_f] using u.2⟩⟩
      map_add' := fun u v => by
        apply Subtype.ext; funext i; simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by
        apply Subtype.ext; funext i; simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]; split_ifs <;> simp
      invFun := fun v => ⟨fun j => v.1 ⟨j.val + 2, by omega⟩, ((hmem v.1).mp v.2).2.2⟩
      left_inv := fun u => by
        apply Subtype.ext; funext j; simp [show ¬(j.val + 2 < 2) by omega]
      right_inv := fun v => by
        have ⟨hv0, hv1, _⟩ := (hmem v.1).mp v.2
        apply Subtype.ext; funext i; by_cases h : i.val < 2
        · simp only [h, ↓reduceDIte]
          rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
          · exact hv0.symm.trans (congrArg v.1 (Fin.ext h0.symm))
          · exact hv1.symm.trans (congrArg v.1 (Fin.ext h1.symm))
        · simp only [h, ↓reduceDIte]
          exact congrArg v.1 (Fin.ext (show i.val - 2 + 2 = i.val by omega)) }
  exact eLin.finrank_eq.symm

lemma simEigenspaceR_C_finrank_repListR (l : List IrredParamR) (n : ℕ+) (t : ℂ) :
    Module.finrank ℂ (simEigenspaceR_C (repListR l).2 (n : ℤ) t) = l.count (Sum.inr (n, t)) := by
  induction l with
  | nil =>
    have : Subsingleton (simEigenspaceR_C (repListR []).2 (n : ℤ) t) :=
      ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
    simp [Module.finrank_zero_of_subsingleton]
  | cons p rest ih =>
    cases p with
    | inl dt =>
      rw [repListR, simEigenspaceR_C_finrank_repConsR1, ih, List.count_cons]; simp
    | inr ms =>
      rcases ms with ⟨m, s⟩
      rw [repListR, simEigenspaceR_C_finrank_repConsR2, ih, List.count_cons]
      by_cases h : (m, s) = (n, t)
      · simp [h, add_comm]
      · simp [h]

lemma simEigenspaceR1_finrank_repListR (l : List IrredParamR) (δ : ZMod 2) (t : ℂ) :
    Module.finrank ℂ (simEigenspaceR1 (repListR l).2 δ t) = l.count (Sum.inl (δ, t)) := by
  induction l with
  | nil =>
    have : Subsingleton (simEigenspaceR1 (repListR []).2 δ t) :=
      ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
    simp [Module.finrank_zero_of_subsingleton]
  | cons p rest ih =>
    cases p with
    | inl dt =>
      rcases dt with ⟨δ', s⟩
      rw [repListR, simEigenspaceR1_finrank_repConsR1, ih, List.count_cons]
      by_cases h : (δ', s) = (δ, t)
      · simp [h, add_comm]
      · simp [h]
    | inr ms =>
      rw [repListR, simEigenspaceR1_finrank_repConsR2, ih, List.count_cons]; simp

private noncomputable def repConsR1_equiv_of_equiv (δ : ZMod 2) (t : ℂ) {d₁ d₂ : ℕ}
    {ρ₁ : Representation ℂ RealWeil (Fin d₁ → ℂ)}
    {ρ₂ : Representation ℂ RealWeil (Fin d₂ → ℂ)} (e : ρ₁.Equiv ρ₂) :
    (repConsR1 δ t ρ₁).Equiv (repConsR1 δ t ρ₂) := by
  have hd : d₁ = d₂ := by simpa [Module.finrank_fin_fun] using e.toLinearEquiv.finrank_eq
  subst hd
  let eLin : (Fin (1 + d₁) → ℂ) ≃ₗ[ℂ] (Fin (1 + d₁) → ℂ) :=
    { toFun := fun v i =>
        if h : i.val = 0 then v i
        else e.toLinearEquiv (fun j => v ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩
      map_add' := fun u v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte, Pi.add_apply]
        · simp only [h, ↓reduceDIte, Pi.add_apply]
          exact congrFun (map_add e.toLinearEquiv _ _) ⟨i.val - 1, by omega⟩
      map_smul' := fun c v => by
        funext i; by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
          exact congrFun (map_smul e.toLinearEquiv c _) ⟨i.val - 1, by omega⟩
      invFun := fun v i =>
        if h : i.val = 0 then v i
        else e.toLinearEquiv.symm (fun j => v ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩
      left_inv := fun v => by
        funext i; by_cases h : i.val = 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hf : (fun j : Fin d₁ =>
              if h' : j.val + 1 = 0 then v ⟨j.val + 1, by omega⟩
              else e.toLinearEquiv (fun k => v ⟨k.val + 1, by omega⟩) ⟨j.val + 1 - 1, by omega⟩) =
              e.toLinearEquiv (fun k => v ⟨k.val + 1, by omega⟩) :=
            funext fun j => by
              simp only [Nat.succ_ne_zero, ↓reduceDIte]
              exact congrArg (e.toLinearEquiv _) (Fin.ext (Nat.add_sub_cancel j.val 1))
          rw [hf]
          exact (congrFun (e.toLinearEquiv.symm_apply_apply _) ⟨i.val - 1, by omega⟩).trans
            (congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega)))
      right_inv := fun v => by
        funext i; by_cases h : i.val = 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hf : (fun j : Fin d₁ =>
              if h' : j.val + 1 = 0 then v ⟨j.val + 1, by omega⟩
              else e.toLinearEquiv.symm (fun k => v ⟨k.val + 1, by omega⟩) ⟨j.val + 1 - 1, by omega⟩) =
              e.toLinearEquiv.symm (fun k => v ⟨k.val + 1, by omega⟩) :=
            funext fun j => by
              simp only [Nat.succ_ne_zero, ↓reduceDIte]
              exact congrArg (e.toLinearEquiv.symm _) (Fin.ext (Nat.add_sub_cancel j.val 1))
          rw [hf]
          exact (congrFun (e.toLinearEquiv.apply_symm_apply _) ⟨i.val - 1, by omega⟩).trans
            (congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))) }
  refine Representation.Equiv.mk eLin fun w => ?_
  apply LinearMap.ext; intro v; funext i; by_cases h : i.val = 0
  · simp only [LinearMap.comp_apply, eLin, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, h, ↓reduceDIte, repConsR1_apply]
  · simp only [LinearMap.comp_apply, eLin, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, h, ↓reduceDIte, repConsR1_apply]
    have hf : (fun j : Fin d₁ =>
        if h' : j.val + 1 = 0 then v ⟨j.val + 1, by omega⟩
        else e.toLinearEquiv (fun k => v ⟨k.val + 1, by omega⟩) ⟨j.val + 1 - 1, by omega⟩) =
        e.toLinearEquiv (fun k => v ⟨k.val + 1, by omega⟩) :=
      funext fun j => by
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        exact congrArg (e.toLinearEquiv _) (Fin.ext (Nat.add_sub_cancel j.val 1))
    have hstep := congrFun (congrArg (fun L => L (fun k => v ⟨k.val + 1, by omega⟩))
      (e.isIntertwining' w)) ⟨i.val - 1, by omega⟩
    exact hstep.trans (congrFun (congrArg (ρ₂ w) hf.symm) ⟨i.val - 1, by omega⟩)

private noncomputable def repConsR2_equiv_of_equiv (n : ℕ+) (t : ℂ) {d₁ d₂ : ℕ}
    {ρ₁ : Representation ℂ RealWeil (Fin d₁ → ℂ)}
    {ρ₂ : Representation ℂ RealWeil (Fin d₂ → ℂ)} (e : ρ₁.Equiv ρ₂) :
    (repConsR2 n t ρ₁).Equiv (repConsR2 n t ρ₂) := by
  have hd : d₁ = d₂ := by simpa [Module.finrank_fin_fun] using e.toLinearEquiv.finrank_eq
  subst hd
  let eLin : (Fin (2 + d₁) → ℂ) ≃ₗ[ℂ] (Fin (2 + d₁) → ℂ) :=
    { toFun := fun v i =>
        if h : i.val < 2 then v i
        else e.toLinearEquiv (fun j => v ⟨j.val + 2, by omega⟩) ⟨i.val - 2, by omega⟩
      map_add' := fun u v => by
        funext i; by_cases h : i.val < 2
        · simp only [h, ↓reduceDIte, Pi.add_apply]
        · simp only [h, ↓reduceDIte, Pi.add_apply]
          exact congrFun (map_add e.toLinearEquiv _ _) ⟨i.val - 2, by omega⟩
      map_smul' := fun c v => by
        funext i; by_cases h : i.val < 2
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
        · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
          exact congrFun (map_smul e.toLinearEquiv c _) ⟨i.val - 2, by omega⟩
      invFun := fun v i =>
        if h : i.val < 2 then v i
        else e.toLinearEquiv.symm (fun j => v ⟨j.val + 2, by omega⟩) ⟨i.val - 2, by omega⟩
      left_inv := fun v => by
        funext i; by_cases h : i.val < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hf : (fun j : Fin d₁ =>
              if h' : j.val + 2 < 2 then v ⟨j.val + 2, by omega⟩
              else e.toLinearEquiv (fun k => v ⟨k.val + 2, by omega⟩) ⟨j.val + 2 - 2, by omega⟩) =
              e.toLinearEquiv (fun k => v ⟨k.val + 2, by omega⟩) :=
            funext fun j => by
              simp only [show ¬(j.val + 2 < 2) by omega, ↓reduceDIte]
              exact congrArg (e.toLinearEquiv _) (Fin.ext (show j.val + 2 - 2 = j.val by omega))
          rw [hf]
          exact (congrFun (e.toLinearEquiv.symm_apply_apply _) ⟨i.val - 2, by omega⟩).trans
            (congrArg v (Fin.ext (show i.val - 2 + 2 = i.val by omega)))
      right_inv := fun v => by
        funext i; by_cases h : i.val < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hf : (fun j : Fin d₁ =>
              if h' : j.val + 2 < 2 then v ⟨j.val + 2, by omega⟩
              else e.toLinearEquiv.symm (fun k => v ⟨k.val + 2, by omega⟩) ⟨j.val + 2 - 2, by omega⟩) =
              e.toLinearEquiv.symm (fun k => v ⟨k.val + 2, by omega⟩) :=
            funext fun j => by
              simp only [show ¬(j.val + 2 < 2) by omega, ↓reduceDIte]
              exact congrArg (e.toLinearEquiv.symm _) (Fin.ext (show j.val + 2 - 2 = j.val by omega))
          rw [hf]
          exact (congrFun (e.toLinearEquiv.apply_symm_apply _) ⟨i.val - 2, by omega⟩).trans
            (congrArg v (Fin.ext (show i.val - 2 + 2 = i.val by omega))) }
  refine Representation.Equiv.mk eLin fun w => ?_
  apply LinearMap.ext; intro v; funext i; by_cases h : i.val < 2
  · simp only [LinearMap.comp_apply, eLin, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, h, ↓reduceDIte, repConsR2_apply, show (0 : ℕ) < 2 by omega,
      show (1 : ℕ) < 2 by omega]
  · simp only [LinearMap.comp_apply, eLin, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, h, ↓reduceDIte, repConsR2_apply]
    have hf : (fun j : Fin d₁ =>
        if h' : j.val + 2 < 2 then v ⟨j.val + 2, by omega⟩
        else e.toLinearEquiv (fun k => v ⟨k.val + 2, by omega⟩) ⟨j.val + 2 - 2, by omega⟩) =
        e.toLinearEquiv (fun k => v ⟨k.val + 2, by omega⟩) :=
      funext fun j => by
        simp only [show ¬(j.val + 2 < 2) by omega, ↓reduceDIte]
        exact congrArg (e.toLinearEquiv _) (Fin.ext (show j.val + 2 - 2 = j.val by omega))
    have hstep := congrFun (congrArg (fun L => L (fun k => v ⟨k.val + 2, by omega⟩))
      (e.isIntertwining' w)) ⟨i.val - 2, by omega⟩
    exact hstep.trans (congrFun (congrArg (ρ₂ w) hf.symm) ⟨i.val - 2, by omega⟩)

private noncomputable def repListR_perm_reindex {k₁ k₂ : ℕ} (σ : Fin k₁ ≃ Fin k₂)
    {ρ₁ : Representation ℂ RealWeil (Fin k₁ → ℂ)}
    {ρ₂ : Representation ℂ RealWeil (Fin k₂ → ℂ)}
    (h : ∀ w v i, ρ₁ w v (σ.symm i) = ρ₂ w (v ∘ σ.symm) i) :
    ρ₁.Equiv ρ₂ :=
  Representation.Equiv.mk (LinearEquiv.funCongrLeft ℂ ℂ σ.symm) fun w => by
    apply LinearMap.ext; intro v; funext i; exact h w v i

/-- Permutation invariance of `repListR` up to isomorphism. -/
theorem repListR_perm_equiv {l₁ l₂ : List IrredParamR} (hp : l₁.Perm l₂) :
    Nonempty ((repListR l₁).2.Equiv (repListR l₂).2) := by
  induction hp with
  | nil => exact ⟨Representation.Equiv.refl _⟩
  | cons p _ ih =>
    obtain ⟨e⟩ := ih
    cases p with
    | inl dt => exact ⟨repConsR1_equiv_of_equiv dt.1 dt.2 e⟩
    | inr nt => exact ⟨repConsR2_equiv_of_equiv nt.1 nt.2 e⟩
  | swap p q rest =>
    cases q with
    | inl dt₁ =>
      cases p with
      | inl dt₂ =>
        let σ : Fin (1 + (1 + (repListR rest).1)) ≃ Fin (1 + (1 + (repListR rest).1)) :=
          { toFun := fun i =>
              if i.val = 0 then ⟨1, by omega⟩
              else if i.val = 1 then ⟨0, by omega⟩
              else i
            invFun := fun i =>
              if i.val = 0 then ⟨1, by omega⟩
              else if i.val = 1 then ⟨0, by omega⟩
              else i
            left_inv := fun ⟨iv, ilt⟩ => by
              match iv with | 0 => simp | 1 => simp | iv + 2 => simp
            right_inv := fun ⟨iv, ilt⟩ => by
              match iv with | 0 => simp | 1 => simp | iv + 2 => simp }
        refine ⟨repListR_perm_reindex σ fun w v ⟨iv, ilt⟩ => ?_⟩
        match iv with
        | 0 => simp [σ, repListR, repConsR1_apply]
        | 1 => simp [σ, repListR, repConsR1_apply]
        | iv + 2 =>
          simp only [σ, repListR, repConsR1_apply, Equiv.coe_fn_symm_mk,
            show iv + 2 ≠ 0 by omega, show iv + 2 ≠ 1 by omega, ↓reduceDIte,
            show iv + 2 - 1 ≠ 0 by omega, show iv + 2 - 1 - 1 = iv by omega]
          have hf : (fun j : Fin (repListR rest).1 =>
              (v ∘ (fun i : Fin (1 + (1 + (repListR rest).1)) =>
                if i.val = 0 then ⟨1, by omega⟩
                else if i.val = 1 then ⟨0, by omega⟩ else i)) ⟨j.val + 1 + 1, by omega⟩) =
              fun j : Fin (repListR rest).1 => v ⟨j.val + 1 + 1, by omega⟩ :=
            funext fun j => by
              simp only [Function.comp_apply,
                show j.val + 1 + 1 ≠ 0 by omega, show j.val + 1 + 1 ≠ 1 by omega, ↓reduceIte]
          exact congrFun (congrArg ((repListR rest).2 w) hf.symm) ⟨iv, by omega⟩
      | inr nt₂ =>
        let σ : Fin (1 + (2 + (repListR rest).1)) ≃ Fin (2 + (1 + (repListR rest).1)) :=
          { toFun := fun i =>
              if h0 : i.val = 0 then ⟨2, by omega⟩
              else if h1 : i.val = 1 then ⟨0, by omega⟩
              else if h2 : i.val = 2 then ⟨1, by omega⟩
              else ⟨i.val, by omega⟩
            invFun := fun i =>
              if h0 : i.val = 0 then ⟨1, by omega⟩
              else if h1 : i.val = 1 then ⟨2, by omega⟩
              else if h2 : i.val = 2 then ⟨0, by omega⟩
              else ⟨i.val, by omega⟩
            left_inv := fun ⟨iv, ilt⟩ => by
              match iv with | 0 => simp | 1 => simp | 2 => simp | iv + 3 => simp
            right_inv := fun ⟨iv, ilt⟩ => by
              match iv with | 0 => simp | 1 => simp | 2 => simp | iv + 3 => simp }
        refine ⟨repListR_perm_reindex σ fun w v ⟨iv, ilt⟩ => ?_⟩
        match iv with
        | 0 => simp [σ, repListR, repConsR1_apply, repConsR2_apply, Function.comp]
        | 1 => simp [σ, repListR, repConsR1_apply, repConsR2_apply, Function.comp]
        | 2 => simp [σ, repListR, repConsR1_apply, repConsR2_apply, Function.comp]
        | iv + 3 =>
          simp only [σ, repListR, repConsR1_apply, repConsR2_apply, Equiv.coe_fn_symm_mk,
            show iv + 3 ≠ 0 by omega, show iv + 3 ≠ 1 by omega, show iv + 3 ≠ 2 by omega,
            show ¬(iv + 3 < 2) by omega, ↓reduceDIte]
          refine congrArg (fun f => (repListR rest).2 w f ⟨iv, by omega⟩) ?_
          funext j
          simp [Function.comp, show j.val + 2 + 1 ≠ 1 by omega]
    | inr nt₁ =>
      cases p with
      | inl dt₂ =>
        let σ : Fin (2 + (1 + (repListR rest).1)) ≃ Fin (1 + (2 + (repListR rest).1)) :=
          { toFun := fun i =>
              if h0 : i.val = 0 then ⟨1, by omega⟩
              else if h1 : i.val = 1 then ⟨2, by omega⟩
              else if h2 : i.val = 2 then ⟨0, by omega⟩
              else ⟨i.val, by omega⟩
            invFun := fun i =>
              if h0 : i.val = 0 then ⟨2, by omega⟩
              else if h1 : i.val = 1 then ⟨0, by omega⟩
              else if h2 : i.val = 2 then ⟨1, by omega⟩
              else ⟨i.val, by omega⟩
            left_inv := fun ⟨iv, ilt⟩ => by
              match iv with | 0 => simp | 1 => simp | 2 => simp | iv + 3 => simp
            right_inv := fun ⟨iv, ilt⟩ => by
              match iv with | 0 => simp | 1 => simp | 2 => simp | iv + 3 => simp }
        refine ⟨repListR_perm_reindex σ fun w v ⟨iv, ilt⟩ => ?_⟩
        match iv with
        | 0 => simp [σ, repListR, repConsR1_apply, repConsR2_apply, Function.comp]
        | 1 => simp [σ, repListR, repConsR1_apply, repConsR2_apply, Function.comp]
        | 2 => simp [σ, repListR, repConsR1_apply, repConsR2_apply, Function.comp]
        | iv + 3 =>
          simp only [σ, repListR, repConsR1_apply, repConsR2_apply, Equiv.coe_fn_symm_mk,
            show iv + 3 ≠ 0 by omega, show iv + 3 ≠ 1 by omega, show iv + 3 ≠ 2 by omega,
            show ¬(iv + 3 < 2) by omega, ↓reduceDIte]
          refine congrArg (fun f => (repListR rest).2 w f ⟨iv, by omega⟩) ?_
          funext j
          simp [Function.comp,
            show j.val + 1 + 2 ≠ 2 by omega]
      | inr nt₂ =>
        let σ : Fin (2 + (2 + (repListR rest).1)) ≃ Fin (2 + (2 + (repListR rest).1)) :=
          { toFun := fun i =>
              if h0 : i.val = 0 then ⟨2, by omega⟩
              else if h1 : i.val = 1 then ⟨3, by omega⟩
              else if h2 : i.val = 2 then ⟨0, by omega⟩
              else if h3 : i.val = 3 then ⟨1, by omega⟩
              else ⟨i.val, by omega⟩
            invFun := fun i =>
              if h0 : i.val = 0 then ⟨2, by omega⟩
              else if h1 : i.val = 1 then ⟨3, by omega⟩
              else if h2 : i.val = 2 then ⟨0, by omega⟩
              else if h3 : i.val = 3 then ⟨1, by omega⟩
              else ⟨i.val, by omega⟩
            left_inv := fun ⟨iv, ilt⟩ => by
              match iv with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | iv + 4 => simp
            right_inv := fun ⟨iv, ilt⟩ => by
              match iv with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | iv + 4 => simp }
        refine ⟨repListR_perm_reindex σ fun w v ⟨iv, ilt⟩ => ?_⟩
        match iv with
        | 0 => simp [σ, repListR, repConsR2_apply, Function.comp]
        | 1 => simp [σ, repListR, repConsR2_apply, Function.comp]
        | 2 => simp [σ, repListR, repConsR2_apply, Function.comp]
        | 3 => simp [σ, repListR, repConsR2_apply, Function.comp]
        | iv + 4 =>
          simp only [σ, repListR, repConsR2_apply, Equiv.coe_fn_symm_mk,
            show iv + 4 ≠ 0 by omega, show iv + 4 ≠ 1 by omega, show iv + 4 ≠ 2 by omega,
            show iv + 4 ≠ 3 by omega, show ¬(iv + 4 < 2) by omega, ↓reduceDIte]
          refine congrArg (fun f => (repListR rest).2 w f ⟨iv, by omega⟩) ?_
          funext j
          simp [Function.comp, show j.val + 2 + 2 ≠ 1 by omega,
            show j.val + 2 + 2 ≠ 3 by omega]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁.trans e₂⟩

/-- Every continuous finite-dimensional semisimple representation of `W_ℝ` is equivalent to
`repListR l` for some list `l : List IrredParamR`. -/
theorem exists_repListR_equiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) :
    ∃ l : List IrredParamR, Nonempty (ρ.Equiv (repListR l).2) := by
  have haux : ∀ d : ℕ, ∀ U : Subrepresentation ρ, Module.finrank ℂ U.toSubmodule = d →
      ∃ l : List IrredParamR, Nonempty (U.toRepresentation.Equiv (repListR l).2) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro U hd
      by_cases hU0 : U = ⊥
      · refine ⟨[], ⟨Representation.Equiv.mk
          { toFun := fun _ i => i.elim0
            map_add' := fun _ _ => funext fun i => i.elim0
            map_smul' := fun _ _ => funext fun i => i.elim0
            invFun := fun _ => 0
            left_inv := fun ⟨v, hv⟩ => Subtype.ext (by rw [hU0] at hv; exact ((Submodule.mem_bot ℂ).mp hv).symm)
            right_inv := fun _ => funext fun i => i.elim0 }
          fun _ => by apply LinearMap.ext; intro _; funext i; exact i.elim0⟩⟩
      · obtain ⟨A, hA_atom, hA_le⟩ := exists_atom_le_subrep ρ U hU0
        let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
        have hA_ne : A ≠ ⊥ := fun h0 => hA_atom.1 (h0.symm ▸ map_bot iso)
        obtain ⟨C, hdisj, hcodisj⟩ := hss.exists_isCompl A
        let T : Subrepresentation ρ := C ⊓ U
        have hAT_bot : A ⊓ T = ⊥ := by
          rw [eq_bot_iff]
          calc A ⊓ (C ⊓ U) = (A ⊓ C) ⊓ U := (inf_assoc A C U).symm
            _ ≤ A ⊓ C := inf_le_left
            _ ≤ ⊥ := (disjoint_iff.mp hdisj).le
        have hAT_sup : A ⊔ T = U := by
          apply Subrepresentation.toSubmodule_injective
          change A.toSubmodule ⊔ (C.toSubmodule ⊓ U.toSubmodule) = U.toSubmodule
          rw [← sup_inf_assoc_of_le C.toSubmodule hA_le,
            show A.toSubmodule ⊔ C.toSubmodule = ⊤ from
              congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hcodisj),
            top_inf_eq]
        have hT_lt : Module.finrank ℂ T.toSubmodule < d := by
          rw [← hd]
          have hTU : T.toSubmodule ≤ U.toSubmodule := le_sup_right.trans hAT_sup.le
          refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hTU fun heq => ?_)
          have hA_in_T : A.toSubmodule ≤ T.toSubmodule := hA_le.trans heq.symm.le
          have hinf : A.toSubmodule ⊓ T.toSubmodule = A.toSubmodule := inf_eq_left.mpr hA_in_T
          rw [show A.toSubmodule ⊓ T.toSubmodule = (A ⊓ T).toSubmodule from rfl,
            congrArg Subrepresentation.toSubmodule hAT_bot] at hinf
          exact hA_ne (Subrepresentation.toSubmodule_injective hinf.symm)
        obtain ⟨rest, ⟨eT⟩⟩ := ih _ hT_lt T rfl
        have hA_irr := subrep_isIrreducible_of_isAtom ρ A hA_atom
        have hA_cont : IsContinuousRep A.toRepresentation := fun u =>
          continuous_induced_rng.mpr (hcont u.1)
        obtain ⟨_, p, ⟨eA⟩, _⟩ := classify_irreducible_real A.toRepresentation hA_cont hA_irr
        have hsplit : ∀ u ∈ U.toSubmodule,
            ∃! ab : A.toSubmodule × T.toSubmodule, ab.1.1 + ab.2.1 = u := by
          intro u hu
          have hmem : u ∈ A.toSubmodule ⊔ T.toSubmodule := by
            rw [show A.toSubmodule ⊔ T.toSubmodule = (A ⊔ T).toSubmodule from rfl,
              congrArg Subrepresentation.toSubmodule hAT_sup]
            exact hu
          obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.mp hmem
          refine ⟨(⟨a, ha⟩, ⟨t, ht⟩), rfl, ?_⟩
          rintro ⟨⟨a', ha'⟩, ⟨t', ht'⟩⟩ heq
          have hdiff : a' - a ∈ A.toSubmodule ⊓ T.toSubmodule :=
            ⟨A.toSubmodule.sub_mem ha' ha, by
              have hsub : a' - a = t - t' := by
                have := congrArg (fun x => x - a - t') heq; abel_nf at this ⊢; exact this
              rw [hsub]; exact T.toSubmodule.sub_mem ht ht'⟩
          rw [show A.toSubmodule ⊓ T.toSubmodule = (A ⊓ T).toSubmodule from rfl,
            congrArg Subrepresentation.toSubmodule hAT_bot] at hdiff
          have ha_eq : a' = a := sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hdiff)
          have ht_eq : t' = t := by subst ha_eq; exact add_left_cancel heq
          exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext ht_eq)
        let eAT : U.toSubmodule ≃ₗ[ℂ] (A.toSubmodule × T.toSubmodule) :=
          (LinearEquiv.ofBijective
            { toFun := fun ab : A.toSubmodule × T.toSubmodule =>
                ⟨ab.1.1 + ab.2.1, (show A.toSubmodule ⊔ T.toSubmodule ≤ U.toSubmodule from
                  congrArg Subrepresentation.toSubmodule hAT_sup |>.le)
                  (Submodule.add_mem_sup ab.1.2 ab.2.2)⟩
              map_add' := fun _ _ => Subtype.ext (by simp [add_left_comm, add_comm])
              map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]) }
            ⟨fun ab₁ ab₂ h => by
              have hval : ab₁.1.1 + ab₁.2.1 = ab₂.1.1 + ab₂.2.1 := congrArg Subtype.val h
              exact ((hsplit _ (by
                rw [← congrArg Subrepresentation.toSubmodule hAT_sup]
                exact Submodule.add_mem_sup ab₂.1.2 ab₂.2.2)).unique hval rfl),
             fun ⟨u, hu⟩ => by
              obtain ⟨ab, hab, _⟩ := hsplit u hu
              exact ⟨ab, Subtype.ext hab⟩⟩).symm
        cases p with
        | inl dt =>
          rcases dt with ⟨δ, t⟩
          let eGlue : (A.toSubmodule × T.toSubmodule) ≃ₗ[ℂ] (Fin (1 + (repListR rest).1) → ℂ) :=
            { toFun := fun ab i =>
                if h : i.val = 0 then eA.toLinearEquiv ab.1 ⟨0, Nat.one_pos⟩
                else eT.toLinearEquiv ab.2 ⟨i.val - 1, by omega⟩
              map_add' := fun a₁ a₂ => by
                funext i; by_cases h : i.val = 0
                · simp only [h, ↓reduceDIte, Pi.add_apply, Prod.fst_add, map_add]
                · simp only [h, ↓reduceDIte, Pi.add_apply, Prod.snd_add, map_add]
              map_smul' := fun c a => by
                funext i; by_cases h : i.val = 0
                · simp only [h, ↓reduceDIte, Pi.smul_apply, Prod.smul_fst, map_smul, RingHom.id_apply]
                · simp only [h, ↓reduceDIte, Pi.smul_apply, Prod.smul_snd, map_smul, RingHom.id_apply]
              invFun := fun v =>
                (eA.toLinearEquiv.symm (fun _ => v ⟨0, by omega⟩),
                 eT.toLinearEquiv.symm (fun j => v ⟨j.val + 1, by omega⟩))
              left_inv := fun ⟨a, b⟩ => by
                apply Prod.ext
                · apply eA.toLinearEquiv.injective; funext i
                  simp only [LinearEquiv.apply_symm_apply]
                  exact congrArg (eA.toLinearEquiv a) (Subsingleton.elim (α := Fin 1) ⟨0, Nat.one_pos⟩ i)
                · apply eT.toLinearEquiv.injective; funext j
                  simp only [LinearEquiv.apply_symm_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                    ↓reduceDIte, Nat.add_sub_cancel]
              right_inv := fun v => by
                funext i; by_cases h : i.val = 0
                · simp only [h, ↓reduceDIte, LinearEquiv.apply_symm_apply]
                  exact congrArg v (Fin.ext h.symm)
                · simp only [h, ↓reduceDIte, LinearEquiv.apply_symm_apply]
                  exact congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega)) }
          refine ⟨Sum.inl (δ, t) :: rest, ⟨Representation.Equiv.mk (eAT.trans eGlue) fun w => ?_⟩⟩
          apply LinearMap.ext; intro u; funext i
          obtain ⟨⟨a, b⟩, hab⟩ : ∃ ab : A.toSubmodule × T.toSubmodule, eAT u = ab := ⟨eAT u, rfl⟩
          have hu_eq : u.1 = a.1 + b.1 := by
            have := congrArg (fun x => (eAT.symm x).1) hab
            rwa [eAT.symm_apply_apply] at this
          have heAT_w : eAT (U.toRepresentation w u) =
              (A.toRepresentation w a, T.toRepresentation w b) := by
            apply eAT.symm.injective; apply Subtype.ext
            simp only [LinearEquiv.symm_apply_apply]
            change ρ w u.1 = ρ w a.1 + ρ w b.1
            rw [hu_eq, map_add]
          have hi : i.val < 1 + (repListR rest).1 := i.isLt
          have hLHS : ((eAT.trans eGlue) (U.toRepresentation w u)) i =
              if h0 : i.val = 0 then eA.toLinearEquiv (A.toRepresentation w a) ⟨0, Nat.one_pos⟩
              else eT.toLinearEquiv (T.toRepresentation w b) ⟨i.val - 1, by omega⟩ := by
            rw [LinearEquiv.trans_apply, heAT_w]; rfl
          have hRHS : (repConsR1 δ t (repListR rest).2 w ((eAT.trans eGlue) u)) i =
              if h0 : i.val = 0 then (realChar δ t (recR w) : ℂ) * eGlue (a, b) i
              else (repListR rest).2 w (fun j => eGlue (a, b) ⟨j.val + 1, by have := j.isLt; omega⟩) ⟨i.val - 1, by omega⟩ := by
            rw [LinearEquiv.trans_apply, hab]; rfl
          change ((eAT.trans eGlue) (U.toRepresentation w u)) i =
            (repConsR1 δ t (repListR rest).2 w ((eAT.trans eGlue) u)) i
          rw [hLHS, hRHS]
          by_cases h0 : i.val = 0
          · rw [dite_eq_left h0, dite_eq_left h0]
            have h1 := congrFun (congrArg (fun L => L a) (eA.isIntertwining' w)) ⟨0, Nat.one_pos⟩
            refine h1.trans ?_
            have hgi : eGlue (a, b) i = eA.toLinearEquiv a ⟨0, Nat.one_pos⟩ := by
              show (if h' : i.val = 0 then eA.toLinearEquiv a ⟨0, Nat.one_pos⟩ else _) = _
              rw [dite_eq_left h0]
            rw [hgi]; rfl
          · rw [dite_eq_right h0, dite_eq_right h0]
            have h1 := congrFun (congrArg (fun L => L b) (eT.isIntertwining' w)) ⟨i.val - 1, by omega⟩
            exact h1.trans (by
              have hf : (fun j : Fin (repListR rest).1 => eGlue (a, b) ⟨j.val + 1, by have := j.isLt; omega⟩) =
                  eT.toLinearEquiv b :=
                funext fun j => by
                  dsimp only [eGlue, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                  rw [dite_eq_right (Nat.succ_ne_zero j.val)]
                  exact congrArg (eT.toLinearEquiv b) (Fin.ext (Nat.add_sub_cancel j.val 1))
              exact congrFun (congrArg ((repListR rest).2 w) hf.symm) ⟨i.val - 1, by omega⟩)
        | inr nt =>
          rcases nt with ⟨n, t⟩
          let eGlue : (A.toSubmodule × T.toSubmodule) ≃ₗ[ℂ] (Fin (2 + (repListR rest).1) → ℂ) :=
            { toFun := fun ab i =>
                if h : i.val < 2 then eA.toLinearEquiv ab.1 ⟨i.val, h⟩
                else eT.toLinearEquiv ab.2 ⟨i.val - 2, by omega⟩
              map_add' := fun a₁ a₂ => by
                funext i; by_cases h : i.val < 2
                · simp only [h, ↓reduceDIte, Pi.add_apply, Prod.fst_add, map_add]
                · simp only [h, ↓reduceDIte, Pi.add_apply, Prod.snd_add, map_add]
              map_smul' := fun c a => by
                funext i; by_cases h : i.val < 2
                · simp only [h, ↓reduceDIte, Pi.smul_apply, Prod.smul_fst, map_smul, RingHom.id_apply]
                · simp only [h, ↓reduceDIte, Pi.smul_apply, Prod.smul_snd, map_smul, RingHom.id_apply]
              invFun := fun v =>
                (eA.toLinearEquiv.symm (fun k => v ⟨k.val, by have := k.isLt; change k.val < 2 at this; omega⟩),
                 eT.toLinearEquiv.symm (fun j => v ⟨j.val + 2, by omega⟩))
              left_inv := fun ⟨a, b⟩ => by
                apply Prod.ext
                · apply eA.toLinearEquiv.injective; funext k
                  have hk : k.val < 2 := k.isLt
                  simp only [LinearEquiv.apply_symm_apply, hk, ↓reduceDIte]
                · apply eT.toLinearEquiv.injective; funext j
                  simp only [LinearEquiv.apply_symm_apply, show ¬(j.val + 2 < 2) by omega, ↓reduceDIte]
                  exact congrArg (eT.toLinearEquiv b) (Fin.ext (show j.val + 2 - 2 = j.val by omega))
              right_inv := fun v => by
                funext i; by_cases h : i.val < 2
                · simp only [h, ↓reduceDIte, LinearEquiv.apply_symm_apply]
                · simp only [h, ↓reduceDIte, LinearEquiv.apply_symm_apply]
                  exact congrArg v (Fin.ext (show i.val - 2 + 2 = i.val by omega)) }
          refine ⟨Sum.inr (n, t) :: rest, ⟨Representation.Equiv.mk (eAT.trans eGlue) fun w => ?_⟩⟩
          apply LinearMap.ext; intro u; funext i
          obtain ⟨⟨a, b⟩, hab⟩ : ∃ ab : A.toSubmodule × T.toSubmodule, eAT u = ab := ⟨eAT u, rfl⟩
          have hu_eq : u.1 = a.1 + b.1 := by
            have := congrArg (fun x => (eAT.symm x).1) hab
            rwa [eAT.symm_apply_apply] at this
          have heAT_w : eAT (U.toRepresentation w u) =
              (A.toRepresentation w a, T.toRepresentation w b) := by
            apply eAT.symm.injective; apply Subtype.ext
            simp only [LinearEquiv.symm_apply_apply]
            change ρ w u.1 = ρ w a.1 + ρ w b.1
            rw [hu_eq, map_add]
          have hi : i.val < 2 + (repListR rest).1 := i.isLt
          have hLHS : ((eAT.trans eGlue) (U.toRepresentation w u)) i =
              if h : i.val < 2 then eA.toLinearEquiv (A.toRepresentation w a) ⟨i.val, h⟩
              else eT.toLinearEquiv (T.toRepresentation w b) ⟨i.val - 2, by omega⟩ := by
            rw [LinearEquiv.trans_apply, heAT_w]; rfl
          have hRHS : (repConsR2 n t (repListR rest).2 w ((eAT.trans eGlue) u)) i =
              if h : i.val < 2 then
                repR2 (n : ℤ) t w ![eGlue (a, b) ⟨0, by omega⟩, eGlue (a, b) ⟨1, by omega⟩] ⟨i.val, h⟩
              else
                (repListR rest).2 w (fun j => eGlue (a, b) ⟨j.val + 2, by have := j.isLt; omega⟩) ⟨i.val - 2, by omega⟩ := by
            rw [LinearEquiv.trans_apply, hab]; rfl
          change ((eAT.trans eGlue) (U.toRepresentation w u)) i =
            (repConsR2 n t (repListR rest).2 w ((eAT.trans eGlue) u)) i
          rw [hLHS, hRHS]
          by_cases h : i.val < 2
          · rw [dite_eq_left h, dite_eq_left h]
            have h1 := congrFun (congrArg (fun L => L a) (eA.isIntertwining' w)) ⟨i.val, h⟩
            refine h1.trans ?_
            let a' : Fin 2 → ℂ := eA.toLinearEquiv a
            have hv : ![eGlue (a, b) ⟨0, by omega⟩, eGlue (a, b) ⟨1, by omega⟩] = a' := by
              funext k; fin_cases k
              · dsimp only [Matrix.cons_val_zero, eGlue, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                rw [dite_eq_left Nat.zero_lt_two]; rfl
              · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, eGlue, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                rw [dite_eq_left Nat.one_lt_two]; rfl
            exact congrFun (congrArg (repR2 (n : ℤ) t w) hv.symm) ⟨i.val, h⟩
          · rw [dite_eq_right h, dite_eq_right h]
            have h1 := congrFun (congrArg (fun L => L b) (eT.isIntertwining' w)) ⟨i.val - 2, by omega⟩
            refine h1.trans ?_
            have hf : (fun j : Fin (repListR rest).1 => eGlue (a, b) ⟨j.val + 2, by have := j.isLt; omega⟩) =
                eT.toLinearEquiv b :=
              funext fun j => by
                have hj := j.isLt
                dsimp only [eGlue, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                rw [dite_eq_right (by omega)]
                exact congrArg (eT.toLinearEquiv b) (Fin.ext (show j.val + 2 - 2 = j.val by omega))
            exact congrFun (congrArg ((repListR rest).2 w) hf.symm) ⟨i.val - 2, by omega⟩
  obtain ⟨l, ⟨e⟩⟩ := haux (Module.finrank ℂ V) ⊤ (finrank_top ℂ V)
  let eTop : ρ.Equiv (⊤ : Subrepresentation ρ).toRepresentation :=
    Representation.Equiv.mk
      { toFun := fun v => ⟨v, trivial⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      fun _ => rfl
  exact ⟨l, ⟨eTop.trans e⟩⟩

/-- Real case (Knapp 1994, §§3–4): every continuous finite-dimensional semisimple representation
of `W_ℝ` corresponds to a unique finite multiset `m : Multiset IrredParamR`. -/
theorem existsUnique_multiset_real {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) :
    ∃! m : Multiset IrredParamR, Nonempty (ρ.Equiv (repOfMultisetR m).2) := by
  obtain ⟨l, ⟨e⟩⟩ := exists_repListR_equiv ρ hcont hss
  refine ⟨Multiset.ofList l, ?_, ?_⟩
  · have hperm : l.Perm (Multiset.ofList l).toList :=
      Multiset.coe_eq_coe.mp (Multiset.coe_toList (Multiset.ofList l)).symm
    obtain ⟨ep⟩ := repListR_perm_equiv hperm
    exact ⟨e.trans ep⟩
  · rintro m ⟨em⟩
    have hcnt : ∀ (xs : List IrredParamR) (q : IrredParamR),
        @List.count IrredParamR Sum.instBEq q xs = @List.count IrredParamR instBEqOfDecidableEq q xs := by
      intro xs q; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.count_cons, ih]
        congr 1
        have hbeq : @BEq.beq IrredParamR Sum.instBEq x q =
            @BEq.beq IrredParamR instBEqOfDecidableEq x q := by
          apply Bool.eq_iff_iff.mpr
          cases x with
          | inl a =>
            cases q with
            | inl b =>
              rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
              change (a1 == b1 && a2 == b2) = true ↔ decide (Sum.inl (a1, a2) = Sum.inl (b1, b2)) = true
              simp [Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
            | inr b =>
              change false = true ↔ decide ((Sum.inl a : IrredParamR) = Sum.inr b) = true
              simp
          | inr a =>
            cases q with
            | inl b =>
              change false = true ↔ decide ((Sum.inr a : IrredParamR) = Sum.inl b) = true
              simp
            | inr b =>
              rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
              change (a1 == b1 && a2 == b2) = true ↔ decide (Sum.inr (a1, a2) = Sum.inr (b1, b2)) = true
              simp [Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
        rw [hbeq]
    ext p
    cases p with
    | inl dt =>
      rcases dt with ⟨δ, t⟩
      have h1 := simEigenspaceR1_finrank_eq_of_equiv (em.symm.trans e) δ t
      rw [repOfMultisetR, simEigenspaceR1_finrank_repListR, simEigenspaceR1_finrank_repListR,
        hcnt, hcnt] at h1
      rw [← Multiset.coe_toList m, Multiset.coe_count, Multiset.coe_count]
      exact h1
    | inr nt =>
      rcases nt with ⟨n, t⟩
      have h1 := simEigenspaceR_C_finrank_eq_of_equiv (em.symm.trans e) (n : ℤ) t
      rw [repOfMultisetR, simEigenspaceR_C_finrank_repListR, simEigenspaceR_C_finrank_repListR,
        hcnt, hcnt] at h1
      rw [← Multiset.coe_toList m, Multiset.coe_count, Multiset.coe_count]
      exact h1

/-! ### Explicit bijections for isomorphism classes of dimension `d` (Knapp 1994, §§2–4) -/

/-- A continuous semisimple complex representation of `W_ℂ` on `Fin d → ℂ`. -/
abbrev SemisimpleRepC (d : ℕ) :=
  { ρ : Representation ℂ ComplexWeil (Fin d → ℂ) //
    IsContinuousRep ρ ∧ ρ.IsSemisimpleRepresentation }

/-- A continuous semisimple complex representation of `W_ℝ` on `Fin d → ℂ`. -/
abbrev SemisimpleRepR (d : ℕ) :=
  { ρ : Representation ℂ RealWeil (Fin d → ℂ) //
    IsContinuousRep ρ ∧ ρ.IsSemisimpleRepresentation }

instance instSetoidSemisimpleRepC (d : ℕ) : Setoid (SemisimpleRepC d) where
  r ρ₁ ρ₂ := Nonempty (ρ₁.1.Equiv ρ₂.1)
  iseqv := ⟨fun _ => ⟨Representation.Equiv.refl _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

instance instSetoidSemisimpleRepR (d : ℕ) : Setoid (SemisimpleRepR d) where
  r ρ₁ ρ₂ := Nonempty (ρ₁.1.Equiv ρ₂.1)
  iseqv := ⟨fun _ => ⟨Representation.Equiv.refl _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

private lemma isContinuousRep_repListC (l : List IrredParamC) :
    IsContinuousRep (repListC l).2 := by
  induction l with
  | nil => intro v; exact continuous_const
  | cons p rest ih =>
    rcases p with ⟨n, t⟩
    intro v; refine continuous_pi fun i => ?_
    by_cases h0 : i.val = 0
    · have : (fun z => (repListC ((n, t) :: rest)).2 z v i) =
          fun z => (complexChar n t z : ℂ) * v i := funext fun z => by
        change (if h : i.val = 0 then (complexChar n t z : ℂ) * v i else _) = _
        simp only [h0, ↓reduceDIte]
      rw [this]; exact (Units.continuous_val.comp (continuous_complexChar n t)).mul continuous_const
    · have : (fun z => (repListC ((n, t) :: rest)).2 z v i) =
          fun z => (repListC rest).2 z (fun j => v ⟨j.val + 1, by dsimp [repListC] at i ⊢; omega⟩)
            ⟨i.val - 1, by dsimp [repListC] at i ⊢; omega⟩ :=
        funext fun z => by
          change (if h : i.val = 0 then _ else (repListC rest).2 z
            (fun j => v ⟨j.val + 1, _⟩) ⟨i.val - 1, _⟩) = _
          simp only [h0, ↓reduceDIte]
      rw [this]; exact (continuous_apply _).comp (ih _)

lemma isSemisimple_repListC (l : List IrredParamC) :
    (repListC l).2.IsSemisimpleRepresentation := by
  refine (isSemisimple_complex_iff_forall_diagonalizable (repListC l).2 (isContinuousRep_repListC l)).mpr fun z => ?_
  have hdiag : ∀ (l' : List IrredParamC) (v : Fin (repListC l').1 → ℂ),
      v ∈ ⨆ μ : ℂ, Module.End.eigenspace ((repListC l').2 z) μ := by
    intro l'
    induction l' with
    | nil => intro v; rw [show v = 0 from funext fun i => i.elim0]; exact Submodule.zero_mem _
    | cons p rest ih =>
      rcases p with ⟨n, t⟩; intro v
      let v₀ : Fin (1 + (repListC rest).1) → ℂ := fun i => if i.val = 0 then v i else 0
      let v₁ : Fin (1 + (repListC rest).1) → ℂ := fun i => if i.val = 0 then 0 else v i
      have hsum : v = v₀ + v₁ := funext fun i => by
        change v i = v₀ i + v₁ i
        by_cases h : i.val = 0
        · simp only [v₀, v₁, h, ↓reduceIte, add_zero]
        · simp only [v₀, v₁, h, ↓reduceIte, zero_add]
      rw [hsum]
      refine Submodule.add_mem _ ?_ ?_
      · refine le_iSup (fun μ => Module.End.eigenspace ((repConsC n t (repListC rest).2) z) μ)
          (complexChar n t z : ℂ) ?_
        rw [Module.End.mem_eigenspace_iff]; funext i
        rw [repConsC_apply]; by_cases h0 : i.val = 0
        · simp [v₀, h0]
        · simp only [h0, ↓reduceDIte, v₀, Pi.smul_apply, smul_eq_mul, mul_zero, ↓reduceIte]
          let g : Fin (repListC rest).1 → ℂ := fun j =>
            if j.val + 1 = 0 then v ⟨j.val + 1, by dsimp [repListC]; omega⟩ else 0
          have hg : g = 0 := funext fun j => by simp [g]
          change (repListC rest).2 z g ⟨i.val - 1, _⟩ = 0
          rw [hg, map_zero]; rfl
      · have htail := ih (fun j => v ⟨j.val + 1, by dsimp [repListC]; omega⟩)
        let liftLM : (Fin (repListC rest).1 → ℂ) →ₗ[ℂ] (Fin (1 + (repListC rest).1) → ℂ) :=
          { toFun := fun u i => if h : i.val = 0 then 0 else u ⟨i.val - 1, by omega⟩
            map_add' := fun u₁ u₂ => funext fun i => by
              by_cases h : i.val = 0
              · simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
              · simp only [h, ↓reduceDIte, Pi.add_apply]
            map_smul' := fun c u => funext fun i => by
              by_cases h : i.val = 0
              · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, smul_zero]
              · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply] }
        have hlift : (⨆ μ : ℂ, Module.End.eigenspace ((repListC rest).2 z) μ) ≤
            (⨆ μ : ℂ, Module.End.eigenspace (repConsC n t (repListC rest).2 z) μ).comap liftLM := by
          refine iSup_le fun μ x hx => ?_
          rw [Submodule.mem_comap]
          refine le_iSup (fun μ => Module.End.eigenspace (repConsC n t (repListC rest).2 z) μ) μ ?_
          rw [Module.End.mem_eigenspace_iff] at hx ⊢; funext i
          rw [repConsC_apply]; by_cases h0 : i.val = 0
          · simp only [liftLM, LinearMap.coe_mk, AddHom.coe_mk, h0, ↓reduceDIte,
              Pi.smul_apply, smul_eq_mul, mul_zero]
          · simp only [liftLM, LinearMap.coe_mk, AddHom.coe_mk, h0, ↓reduceDIte,
              Pi.smul_apply, smul_eq_mul]
            have hf : (fun j : Fin (repListC rest).1 =>
                if h' : j.val + 1 = 0 then (0 : ℂ) else x ⟨j.val + 1 - 1, by omega⟩) = x :=
              funext fun j => by
                simp only [Nat.succ_ne_zero, ↓reduceDIte]
                exact congrArg x (Fin.ext (Nat.add_sub_cancel j.val 1))
            rw [hf]
            exact congrFun hx ⟨i.val - 1, by omega⟩
        have hv₁_eq : liftLM (fun j => v ⟨j.val + 1, by dsimp [repListC]; omega⟩) = v₁ :=
          funext fun i => by
            dsimp only [liftLM, LinearMap.coe_mk, AddHom.coe_mk, v₁]
            by_cases h0 : i.val = 0
            · simp only [h0, ↓reduceDIte, ↓reduceIte]
            · simp only [h0, ↓reduceDIte, ↓reduceIte]
              exact congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))
        exact hv₁_eq ▸ (Submodule.mem_comap.mp (hlift htail))
  exact eq_top_iff.mpr fun v _ => hdiag l v

private lemma isContinuousRep_repListR (l : List IrredParamR) :
    IsContinuousRep (repListR l).2 := by
  induction l with
  | nil => intro v; exact continuous_const
  | cons p rest ih =>
    cases p with
    | inl dt =>
      rcases dt with ⟨δ, t⟩; intro v; refine continuous_pi fun i => ?_
      by_cases h0 : i.val = 0
      · have : (fun w => (repListR (Sum.inl (δ, t) :: rest)).2 w v i) =
            fun w => (realChar δ t (recR w) : ℂ) * v i := funext fun w => by
          change (if h : i.val = 0 then (realChar δ t (recR w) : ℂ) * v i else _) = _
          simp only [h0, ↓reduceDIte]
        rw [this]; exact (Units.continuous_val.comp ((continuous_realChar δ t).comp continuous_recR)).mul continuous_const
      · have : (fun w => (repListR (Sum.inl (δ, t) :: rest)).2 w v i) =
            fun w => (repListR rest).2 w (fun j => v ⟨j.val + 1, by dsimp [repListR] at i ⊢; omega⟩)
              ⟨i.val - 1, by dsimp [repListR] at i ⊢; omega⟩ :=
          funext fun w => by
            change (if h : i.val = 0 then _ else (repListR rest).2 w
              (fun j => v ⟨j.val + 1, _⟩) ⟨i.val - 1, _⟩) = _
            simp only [h0, ↓reduceDIte]
        rw [this]; exact (continuous_apply _).comp (ih _)
    | inr nt =>
      rcases nt with ⟨n, t⟩; intro v; refine continuous_pi fun i => ?_
      by_cases h : i.val < 2
      · have : (fun w => (repListR (Sum.inr (n, t) :: rest)).2 w v i) =
            fun w => repR2 (n : ℤ) t w
              ![v ⟨0, by dsimp [repListR] at i ⊢; omega⟩,
                v ⟨1, by dsimp [repListR] at i ⊢; omega⟩] ⟨i.val, h⟩ :=
          funext fun w => by
            change (if h' : i.val < 2 then repR2 (n : ℤ) t w
              ![v ⟨0, _⟩, v ⟨1, _⟩] ⟨i.val, h'⟩ else _) = _
            simp only [h, ↓reduceDIte]
        rw [this]; exact (continuous_apply _).comp (isContinuousRep_repR2 (n : ℤ) t _)
      · have : (fun w => (repListR (Sum.inr (n, t) :: rest)).2 w v i) =
            fun w => (repListR rest).2 w (fun j => v ⟨j.val + 2, by dsimp [repListR] at i ⊢; omega⟩)
              ⟨i.val - 2, by have := i.isLt; dsimp [repListR] at this ⊢; omega⟩ :=
          funext fun w => by
            change (if h' : i.val < 2 then _ else (repListR rest).2 w
              (fun j => v ⟨j.val + 2, _⟩) ⟨i.val - 2, _⟩) = _
            simp only [h, ↓reduceDIte]
        rw [this]; exact (continuous_apply _).comp (ih _)

lemma isSemisimple_repListR (l : List IrredParamR) :
    (repListR l).2.IsSemisimpleRepresentation := by
  refine (isSemisimple_real_iff_res (repListR l).2 (isContinuousRep_repListR l)).mpr ?_
  have hcont_C : IsContinuousRep ((repListR l).2.comp complexToRealWeil) := fun v =>
    ((isContinuousRep_repListR l) v).comp continuous_complexToRealWeil
  refine (isSemisimple_complex_iff_forall_diagonalizable _ hcont_C).mpr fun z => ?_
  have hdiag : ∀ (l' : List IrredParamR) (v : Fin (repListR l').1 → ℂ),
      v ∈ ⨆ μ : ℂ, Module.End.eigenspace ((repListR l').2 (complexToRealWeil z)) μ := by
    intro l'
    induction l' with
    | nil => intro v; rw [show v = 0 from funext fun i => i.elim0]; exact Submodule.zero_mem _
    | cons p rest ih =>
      cases p with
      | inl dt =>
        rcases dt with ⟨δ, t⟩; intro v
        let v₀ : Fin (1 + (repListR rest).1) → ℂ := fun i => if i.val = 0 then v i else 0
        let v₁ : Fin (1 + (repListR rest).1) → ℂ := fun i => if i.val = 0 then 0 else v i
        have hsum : v = v₀ + v₁ := funext fun i => by
          change v i = v₀ i + v₁ i
          by_cases h : i.val = 0
          · simp only [v₀, v₁, h, ↓reduceIte, add_zero]
          · simp only [v₀, v₁, h, ↓reduceIte, zero_add]
        rw [hsum]; refine Submodule.add_mem _ ?_ ?_
        · refine le_iSup (fun μ => Module.End.eigenspace (repConsR1 δ t (repListR rest).2 (complexToRealWeil z)) μ)
            (complexChar 0 t z : ℂ) ?_
          rw [Module.End.mem_eigenspace_iff]; funext i
          rw [repConsR1_apply]; by_cases h0 : i.val = 0
          · simp only [v₀, h0, ↓reduceDIte, ↓reduceIte, realChar_recR_complexToRealWeil,
              Pi.smul_apply, smul_eq_mul]
          · simp only [h0, ↓reduceDIte, ↓reduceIte, v₀, Pi.smul_apply, smul_eq_mul, mul_zero]
            let g : Fin (repListR rest).1 → ℂ := fun j =>
              if j.val + 1 = 0 then v ⟨j.val + 1, by dsimp [repListR]; omega⟩ else 0
            have hg : g = 0 := funext fun j => by simp [g]
            change (repListR rest).2 (complexToRealWeil z) g ⟨i.val - 1, _⟩ = 0
            rw [hg, map_zero]; rfl
        · let liftLM : (Fin (repListR rest).1 → ℂ) →ₗ[ℂ] (Fin (1 + (repListR rest).1) → ℂ) :=
            { toFun := fun u i => if h : i.val = 0 then 0 else u ⟨i.val - 1, by omega⟩
              map_add' := fun u₁ u₂ => funext fun i => by
                by_cases h : i.val = 0
                · simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
                · simp only [h, ↓reduceDIte, Pi.add_apply]
              map_smul' := fun c u => funext fun i => by
                by_cases h : i.val = 0
                · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, smul_zero]
                · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply] }
          have hlift : (⨆ μ : ℂ, Module.End.eigenspace ((repListR rest).2 (complexToRealWeil z)) μ) ≤
              (⨆ μ : ℂ, Module.End.eigenspace (repConsR1 δ t (repListR rest).2 (complexToRealWeil z)) μ).comap liftLM := by
            refine iSup_le fun μ x hx => ?_
            rw [Submodule.mem_comap]
            refine le_iSup (fun μ => Module.End.eigenspace (repConsR1 δ t (repListR rest).2 (complexToRealWeil z)) μ) μ ?_
            rw [Module.End.mem_eigenspace_iff] at hx ⊢; funext i
            rw [repConsR1_apply]; by_cases h0 : i.val = 0
            · simp only [liftLM, LinearMap.coe_mk, AddHom.coe_mk, h0, ↓reduceDIte,
                Pi.smul_apply, smul_eq_mul, mul_zero]
            · simp only [liftLM, LinearMap.coe_mk, AddHom.coe_mk, h0, ↓reduceDIte,
                Pi.smul_apply, smul_eq_mul]
              have hf : (fun j : Fin (repListR rest).1 =>
                  if h' : j.val + 1 = 0 then (0 : ℂ) else x ⟨j.val + 1 - 1, by omega⟩) = x :=
                funext fun j => by
                  simp only [Nat.succ_ne_zero, ↓reduceDIte]
                  exact congrArg x (Fin.ext (Nat.add_sub_cancel j.val 1))
              rw [hf]
              exact congrFun hx ⟨i.val - 1, by omega⟩
          have hv₁_eq : liftLM (fun j => v ⟨j.val + 1, by dsimp [repListR]; omega⟩) = v₁ :=
            funext fun i => by
              dsimp only [liftLM, LinearMap.coe_mk, AddHom.coe_mk, v₁]
              by_cases h0 : i.val = 0
              · simp only [h0, ↓reduceDIte, ↓reduceIte]
              · simp only [h0, ↓reduceDIte, ↓reduceIte]
                exact congrArg v (Fin.ext (show i.val - 1 + 1 = i.val by omega))
          exact hv₁_eq ▸ (Submodule.mem_comap.mp (hlift (ih (fun j => v ⟨j.val + 1, by dsimp [repListR]; omega⟩))))
      | inr nt =>
        rcases nt with ⟨n, t⟩; intro v
        let v₀ : Fin (2 + (repListR rest).1) → ℂ := fun i => if i.val = 0 then v i else 0
        let v₁ : Fin (2 + (repListR rest).1) → ℂ := fun i => if i.val = 1 then v i else 0
        let v₂ : Fin (2 + (repListR rest).1) → ℂ := fun i => if i.val < 2 then 0 else v i
        have hsum : v = v₀ + (v₁ + v₂) := funext fun i => by
          change v i = v₀ i + (v₁ i + v₂ i)
          by_cases h0 : i.val = 0
          · simp only [v₀, v₁, v₂, h0, ↓reduceIte, zero_ne_one, Nat.zero_lt_succ, add_zero]
          · by_cases h1 : i.val = 1
            · simp only [v₀, v₁, v₂, h1, ↓reduceIte, one_ne_zero, Nat.one_lt_two, zero_add, add_zero]
            · simp only [v₀, v₁, v₂, h0, h1, show ¬(i.val < 2) by omega, ↓reduceIte, zero_add]
        rw [hsum]; refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
        · refine le_iSup (fun μ => Module.End.eigenspace (repConsR2 n t (repListR rest).2 (complexToRealWeil z)) μ)
            (complexChar (n : ℤ) t z : ℂ) ?_
          rw [Module.End.mem_eigenspace_iff]; funext i
          rw [repConsR2_apply]; by_cases h : i.val < 2
          · simp only [h, ↓reduceDIte, repR2_complexToRealWeil, Pi.smul_apply, smul_eq_mul]
            rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
            · simp only [v₀, h0, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
                mul_zero]
              change (complexChar (n : ℤ) t z : ℂ) * v ⟨0, by dsimp [repListR]; omega⟩ =
                (complexChar (n : ℤ) t z : ℂ) * v i
              exact congrArg ((complexChar (n : ℤ) t z : ℂ) * ·) (congrArg v (Fin.ext h0.symm))
            · simp only [v₀, h1, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
                mul_zero]; rfl
          · simp only [h, ↓reduceDIte, v₀, show i.val ≠ 0 by omega, ↓reduceIte,
              Pi.smul_apply, smul_eq_mul, mul_zero]
            let g : Fin (repListR rest).1 → ℂ := fun j =>
              if j.val + 2 = 0 then v ⟨j.val + 2, by dsimp [repListR]; omega⟩ else 0
            have hg : g = 0 := funext fun j => by simp [g]
            change (repListR rest).2 (complexToRealWeil z) g ⟨i.val - 2, _⟩ = 0
            rw [hg, map_zero]; rfl
        · refine le_iSup (fun μ => Module.End.eigenspace (repConsR2 n t (repListR rest).2 (complexToRealWeil z)) μ)
            (complexChar (-(n : ℤ)) t z : ℂ) ?_
          rw [Module.End.mem_eigenspace_iff]; funext i
          rw [repConsR2_apply]; by_cases h : i.val < 2
          · simp only [h, ↓reduceDIte, repR2_complexToRealWeil, Pi.smul_apply, smul_eq_mul]
            rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
            · simp only [v₁, h0, ↓reduceIte, zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one,
                mul_zero]; rfl
            · simp only [v₁, h1, ↓reduceIte, zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one,
                mul_zero]
              change (complexChar (-(n : ℤ)) t z : ℂ) * v ⟨1, by dsimp [repListR]; omega⟩ =
                (complexChar (-(n : ℤ)) t z : ℂ) * v i
              exact congrArg ((complexChar (-(n : ℤ)) t z : ℂ) * ·) (congrArg v (Fin.ext h1.symm))
          · simp only [h, ↓reduceDIte, v₁, show i.val ≠ 1 by omega, ↓reduceIte,
              Pi.smul_apply, smul_eq_mul, mul_zero]
            let g : Fin (repListR rest).1 → ℂ := fun j =>
              if j.val + 2 = 1 then v ⟨j.val + 2, by dsimp [repListR]; omega⟩ else 0
            have hg : g = 0 := funext fun j => by simp [g]
            change (repListR rest).2 (complexToRealWeil z) g ⟨i.val - 2, _⟩ = 0
            rw [hg, map_zero]; rfl
        · let liftLM : (Fin (repListR rest).1 → ℂ) →ₗ[ℂ] (Fin (2 + (repListR rest).1) → ℂ) :=
            { toFun := fun u i => if h : i.val < 2 then 0 else u ⟨i.val - 2, by omega⟩
              map_add' := fun u₁ u₂ => funext fun i => by
                by_cases h : i.val < 2
                · simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
                · simp only [h, ↓reduceDIte, Pi.add_apply]
              map_smul' := fun c u => funext fun i => by
                by_cases h : i.val < 2
                · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, smul_zero]
                · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply] }
          have hlift : (⨆ μ : ℂ, Module.End.eigenspace ((repListR rest).2 (complexToRealWeil z)) μ) ≤
              (⨆ μ : ℂ, Module.End.eigenspace (repConsR2 n t (repListR rest).2 (complexToRealWeil z)) μ).comap liftLM := by
            refine iSup_le fun μ x hx => ?_
            rw [Submodule.mem_comap]
            refine le_iSup (fun μ => Module.End.eigenspace (repConsR2 n t (repListR rest).2 (complexToRealWeil z)) μ) μ ?_
            rw [Module.End.mem_eigenspace_iff] at hx ⊢; funext i
            rw [repConsR2_apply]; by_cases h : i.val < 2
            · simp only [liftLM, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte,
                repR2_complexToRealWeil, Pi.smul_apply, smul_eq_mul, mul_zero,
                show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega]
              rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
              · simp [h0]
              · simp [h1]
            · simp only [liftLM, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte,
                Pi.smul_apply, smul_eq_mul]
              have hf : (fun j : Fin (repListR rest).1 =>
                  if h' : j.val + 2 < 2 then (0 : ℂ) else x ⟨j.val + 2 - 2, by omega⟩) = x :=
                funext fun j => by
                  simp only [show ¬(j.val + 2 < 2) by omega, ↓reduceDIte]
                  exact congrArg x (Fin.ext (show j.val + 2 - 2 = j.val by omega))
              rw [hf]
              exact congrFun hx ⟨i.val - 2, by omega⟩
          have hv₂_eq : liftLM (fun j => v ⟨j.val + 2, by dsimp [repListR]; omega⟩) = v₂ :=
            funext fun i => by
              dsimp only [liftLM, LinearMap.coe_mk, AddHom.coe_mk, v₂]
              by_cases h : i.val < 2
              · simp only [h, ↓reduceDIte, ↓reduceIte]
              · simp only [h, ↓reduceDIte, ↓reduceIte]
                exact congrArg v (Fin.ext (show i.val - 2 + 2 = i.val by omega))
          exact hv₂_eq ▸ (Submodule.mem_comap.mp (hlift (ih (fun j => v ⟨j.val + 2, by dsimp [repListR]; omega⟩))))
  exact eq_top_iff.mpr fun v _ => hdiag l v

public noncomputable def repTransport {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V) : Representation ℂ G W where
  toFun g := e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
  map_one' := by apply LinearMap.ext; intro w; simp
  map_mul' g h := by apply LinearMap.ext; intro w; simp [map_mul, Module.End.mul_apply]

public noncomputable def repTransportEquiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V) : ρ.Equiv (repTransport e ρ) :=
  Representation.Equiv.mk e fun _ => by apply LinearMap.ext; intro v; simp [repTransport]

public lemma isSemisimple_of_equiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ₁ : Representation ℂ G V} {ρ₂ : Representation ℂ G W}
    (hss : ρ₁.IsSemisimpleRepresentation) (e : ρ₁.Equiv ρ₂) :
    ρ₂.IsSemisimpleRepresentation := by
  let pull : Subrepresentation ρ₂ → Subrepresentation ρ₁ := fun U =>
    ⟨U.toSubmodule.comap e.toLinearEquiv.toLinearMap, fun g v hv => by
      change e.toLinearEquiv (ρ₁ g v) ∈ U.toSubmodule
      rw [show e.toLinearEquiv (ρ₁ g v) = ρ₂ g (e.toLinearEquiv v) from
        congrArg (fun L => L v) (e.isIntertwining' g)]
      exact U.apply_mem_toSubmodule g hv⟩
  let push : Subrepresentation ρ₁ → Subrepresentation ρ₂ := fun T =>
    ⟨T.toSubmodule.map e.toLinearEquiv.toLinearMap, fun g w hw => by
      obtain ⟨v, hv, rfl⟩ := hw
      refine ⟨ρ₁ g v, T.apply_mem_toSubmodule g hv, ?_⟩
      exact congrArg (fun L => L v) (e.isIntertwining' g)⟩
  refine ⟨fun U => ?_⟩
  obtain ⟨T, hdisj, hcodisj⟩ := hss.exists_isCompl (pull U)
  refine ⟨push T, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply Subrepresentation.toSubmodule_injective
    change U.toSubmodule ⊓ T.toSubmodule.map e.toLinearEquiv.toLinearMap = ⊥
    rw [eq_bot_iff]; rintro w ⟨hwU, v, hvT, rfl⟩
    have hv_inf : v ∈ (pull U ⊓ T).toSubmodule := ⟨hwU, hvT⟩
    rw [disjoint_iff.mp hdisj] at hv_inf
    exact (Submodule.mem_bot ℂ).mpr (by rw [(Submodule.mem_bot ℂ).mp hv_inf, map_zero])
  · apply Subrepresentation.toSubmodule_injective
    change U.toSubmodule ⊔ T.toSubmodule.map e.toLinearEquiv.toLinearMap = ⊤
    rw [eq_top_iff]; intro w _
    have hmem : e.toLinearEquiv.symm w ∈ (pull U ⊔ T).toSubmodule := by
      rw [codisjoint_iff.mp hcodisj]; trivial
    obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.mp hmem
    have hw : e.toLinearEquiv u + e.toLinearEquiv t = w := by
      rw [← map_add, hut, e.toLinearEquiv.apply_symm_apply]
    rw [← hw]
    exact Submodule.add_mem_sup hu ⟨t, ht, rfl⟩

/-- Complex case (Knapp 1994, §2): bijection between isomorphism classes of `d`-dimensional
continuous semisimple representations of `W_ℂ` and multisets of cardinality `d` in
`IrredParamC`. -/
noncomputable def semisimpleParamEquivC (d : ℕ) :
    Quotient (instSetoidSemisimpleRepC d) ≃ { m : Multiset IrredParamC // m.card = d } where
  toFun q := Quotient.liftOn q
    (fun ρ => ⟨Classical.choose (existsUnique_multiset_complex ρ.1 ρ.2.1 ρ.2.2), by
      obtain ⟨e⟩ := (Classical.choose_spec (existsUnique_multiset_complex ρ.1 ρ.2.1 ρ.2.2)).1
      have hdim := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, repOfMultisetC, repListC_fst] at hdim
      simpa using hdim.symm⟩)
    (fun ρ₁ ρ₂ ⟨e⟩ => Subtype.ext <| by
      dsimp only
      obtain ⟨e₁⟩ := (Classical.choose_spec (existsUnique_multiset_complex ρ₁.1 ρ₁.2.1 ρ₁.2.2)).1
      exact (Classical.choose_spec (existsUnique_multiset_complex ρ₂.1 ρ₂.2.1 ρ₂.2.2)).2
        (Classical.choose (existsUnique_multiset_complex ρ₁.1 ρ₁.2.1 ρ₁.2.2))
        ⟨e.symm.trans e₁⟩)
  invFun m := Quotient.mk _
    ⟨repTransport (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (show d = (repListC m.1.toList).1 by
        rw [repListC_fst]; simp [m.2]))) (repListC m.1.toList).2,
      by
        intro v
        let eF := LinearEquiv.funCongrLeft ℂ ℂ (finCongr (show d = (repListC m.1.toList).1 by
          rw [repListC_fst]; simp [m.2]))
        exact eF.continuous_of_finiteDimensional.comp (isContinuousRep_repListC _ (eF.symm v)),
      isSemisimple_of_equiv (isSemisimple_repListC m.1.toList)
        (repTransportEquiv _ (repListC m.1.toList).2)⟩
  left_inv q := Quotient.inductionOn q fun ρ => Quotient.sound <| by
    let m := Classical.choose (existsUnique_multiset_complex ρ.1 ρ.2.1 ρ.2.2)
    obtain ⟨e⟩ := (Classical.choose_spec (existsUnique_multiset_complex ρ.1 ρ.2.1 ρ.2.2)).1
    have hd : d = (repListC m.toList).1 := by
      rw [repListC_fst]; have := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, repOfMultisetC, repListC_fst] at this
      simpa only [Multiset.length_toList] using this
    let eR := repTransportEquiv (LinearEquiv.funCongrLeft ℂ ℂ (finCongr hd)) (repListC m.toList).2
    exact ⟨eR.symm.trans e.symm⟩
  right_inv m := Subtype.ext <| by
    dsimp only [Quotient.liftOn_mk]
    let eF := LinearEquiv.funCongrLeft ℂ ℂ (finCongr (show d = (repListC m.1.toList).1 by
      rw [repListC_fst]; simp [m.2]))
    let ρm := repTransport eF (repListC m.1.toList).2
    have hcont : IsContinuousRep ρm := fun v =>
      eF.continuous_of_finiteDimensional.comp (isContinuousRep_repListC _ (eF.symm v))
    have hss : ρm.IsSemisimpleRepresentation :=
      isSemisimple_of_equiv (isSemisimple_repListC m.1.toList) (repTransportEquiv eF (repListC m.1.toList).2)
    let eR : (repOfMultisetC m.1).2.Equiv ρm := repTransportEquiv eF (repListC m.1.toList).2
    exact ((Classical.choose_spec (existsUnique_multiset_complex ρm hcont hss)).2 m.1 ⟨eR.symm⟩).symm

/-- Real case (Knapp 1994, §§3–4): bijection between isomorphism classes of `d`-dimensional
continuous semisimple representations of `W_ℝ` and multisets of total weight `d` in
`IrredParamR`. -/
noncomputable def semisimpleParamEquivR (d : ℕ) :
    Quotient (instSetoidSemisimpleRepR d) ≃
      { m : Multiset IrredParamR // (m.map IrredParamR.weight).sum = d } where
  toFun q := Quotient.liftOn q
    (fun ρ => ⟨Classical.choose (existsUnique_multiset_real ρ.1 ρ.2.1 ρ.2.2), by
      obtain ⟨e⟩ := (Classical.choose_spec (existsUnique_multiset_real ρ.1 ρ.2.1 ρ.2.2)).1
      have hdim := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, repOfMultisetR, repListR_fst, weightListR] at hdim
      simpa using hdim.symm⟩)
    (fun ρ₁ ρ₂ ⟨e⟩ => Subtype.ext <| by
      dsimp only
      obtain ⟨e₁⟩ := (Classical.choose_spec (existsUnique_multiset_real ρ₁.1 ρ₁.2.1 ρ₁.2.2)).1
      exact (Classical.choose_spec (existsUnique_multiset_real ρ₂.1 ρ₂.2.1 ρ₂.2.2)).2
        (Classical.choose (existsUnique_multiset_real ρ₁.1 ρ₁.2.1 ρ₁.2.2))
        ⟨e.symm.trans e₁⟩)
  invFun m := Quotient.mk _
    ⟨repTransport (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (show d = (repListR m.1.toList).1 by
        rw [repListR_fst, weightListR]; simpa using m.2.symm))) (repListR m.1.toList).2,
      by
        intro v
        let eF := LinearEquiv.funCongrLeft ℂ ℂ (finCongr (show d = (repListR m.1.toList).1 by
          rw [repListR_fst, weightListR]; simpa using m.2.symm))
        exact eF.continuous_of_finiteDimensional.comp (isContinuousRep_repListR _ (eF.symm v)),
      isSemisimple_of_equiv (isSemisimple_repListR m.1.toList)
        (repTransportEquiv _ (repListR m.1.toList).2)⟩
  left_inv q := Quotient.inductionOn q fun ρ => Quotient.sound <| by
    let m := Classical.choose (existsUnique_multiset_real ρ.1 ρ.2.1 ρ.2.2)
    obtain ⟨e⟩ := (Classical.choose_spec (existsUnique_multiset_real ρ.1 ρ.2.1 ρ.2.2)).1
    have hd : d = (repListR m.toList).1 := by
      rw [repListR_fst, weightListR]; have := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, repOfMultisetR, repListR_fst, weightListR] at this
      simpa only [Multiset.coe_toList, Multiset.map_coe, Multiset.sum_coe] using this
    let eR := repTransportEquiv (LinearEquiv.funCongrLeft ℂ ℂ (finCongr hd)) (repListR m.toList).2
    exact ⟨eR.symm.trans e.symm⟩
  right_inv m := Subtype.ext <| by
    dsimp only [Quotient.liftOn_mk]
    let eF := LinearEquiv.funCongrLeft ℂ ℂ (finCongr (show d = (repListR m.1.toList).1 by
      rw [repListR_fst, weightListR]; simpa using m.2.symm))
    let ρm := repTransport eF (repListR m.1.toList).2
    have hcont : IsContinuousRep ρm := fun v =>
      eF.continuous_of_finiteDimensional.comp (isContinuousRep_repListR _ (eF.symm v))
    have hss : ρm.IsSemisimpleRepresentation :=
      isSemisimple_of_equiv (isSemisimple_repListR m.1.toList) (repTransportEquiv eF (repListR m.1.toList).2)
    let eR : (repOfMultisetR m.1).2.Equiv ρm := repTransportEquiv eF (repListR m.1.toList).2
    exact ((Classical.choose_spec (existsUnique_multiset_real ρm hcont hss)).2 m.1 ⟨eR.symm⟩).symm

end TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil
