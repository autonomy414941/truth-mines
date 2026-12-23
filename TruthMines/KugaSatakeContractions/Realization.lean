module

public import TruthMines.KugaSatakeContractions.Clifford
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.Module
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Rational vectors and real even Clifford algebras

We identify the real extension of the even algebra with the even algebra of
the extended form. The isomorphism on the full Clifford algebra gives
injectivity, and induction on the even part gives surjectivity.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The scalar extension of the vector space. -/
abbrev Space (V : Type*) [AddCommGroup V] [Module ℚ V] := ℝ ⊗[ℚ] V

/-- The standard rational inclusion into the real vector space. -/
def inc : V →ₗ[ℚ] Space V := TensorProduct.mk ℚ ℝ V 1

theorem inc_injective : Function.Injective (inc (V := V)) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  intro x y h
  change (1 : ℝ) ⊗ₜ[ℚ] x = (1 : ℝ) ⊗ₜ[ℚ] y at h
  have e := congrArg (fun t => TensorProduct.lid ℚ V
    (TensorProduct.map f (LinearMap.id : V →ₗ[ℚ] V) t)) h
  simpa [hf] using e

/-- The real polarization. -/
abbrev realForm (q : QuadraticForm ℚ V) := q.baseChange ℝ

@[simp] theorem realForm_inc (q : QuadraticForm ℚ V) (x : V) :
    realForm q (inc x) = (q x : ℝ) := by
  change q.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] x) = _
  rw [QuadraticForm.baseChange_tmul, Rat.smul_def, one_mul, mul_one]

theorem evenExtension (q : QuadraticForm ℚ V) (c : even q) :
    ofBaseChangeAux ℝ q c ∈ even (realForm q) := by
  obtain ⟨c, hc⟩ := c
  change ofBaseChangeAux ℝ q c ∈ even (realForm q)
  change c ∈ evenOdd q 0 at hc
  induction c, hc using even_induction with
  | algebraMap a =>
    rw [AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply ℚ ℝ]
    exact (even (realForm q)).algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | ι_mul_ι_mul x y c _ hc =>
    rw [map_mul, map_mul, ofBaseChangeAux_ι, ofBaseChangeAux_ι]
    exact (even (realForm q)).mul_mem (ι_mul_ι_mem_evenOdd_zero _ _ _) hc

/-- Inclusion of the rational weight-one space in its real realization. -/
def realize (q : QuadraticForm ℚ V) : even q →ₐ[ℚ] even (realForm q) :=
  ((ofBaseChangeAux ℝ q).comp (even q).val).codRestrict
    ((even (realForm q)).restrictScalars ℚ) (evenExtension q)

theorem realize_val {q : QuadraticForm ℚ V} (c : even q) :
    (realize q c : CliffordAlgebra (realForm q)) = ofBaseChangeAux ℝ q c := rfl

@[simp] theorem realize_pair (q : QuadraticForm ℚ V) (x y : V) :
    realize q ((even.ι q).bilin x y) = (even.ι (realForm q)).bilin (inc x) (inc y) := by
  apply Subtype.ext
  change ofBaseChangeAux ℝ q (ι q x * ι q y) = _
  rw [map_mul, ofBaseChangeAux_ι, ofBaseChangeAux_ι]
  rfl

@[simp] theorem realize_kappa (q : QuadraticForm ℚ V) (e x : V) (c : even q) :
    realize q (Spin.kappa q e x c) =
      Spin.kappa (realForm q) (inc e) (inc x) (realize q c) := by
  apply Subtype.ext
  rw [realize_val, Spin.kappa_val, map_mul, map_mul, ofBaseChangeAux_ι, ofBaseChangeAux_ι]
  rfl

theorem polar_inc (q : QuadraticForm ℚ V) (x y : V) :
    QuadraticMap.polar (realForm q) (inc x) (inc y) = ((QuadraticMap.polar q x y : ℚ) : ℝ) := by
  rw [QuadraticMap.polar, ← map_add, realForm_inc, realForm_inc, realForm_inc,
    QuadraticMap.polar, Rat.cast_sub, Rat.cast_sub]

end KS

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Extend the inclusion of rational even products to a real algebra homomorphism. -/
def scalarMap (q : QuadraticForm ℚ V) : (ℝ ⊗[ℚ] even q) →ₐ[ℝ] even (realForm q) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (realize q) fun _ _ => Algebra.commutes _ _

@[simp] theorem scalarMap_tmul (q : QuadraticForm ℚ V) (a : ℝ) (c : even q) :
    scalarMap q (a ⊗ₜ[ℚ] c) = a • realize q c := by
  change algebraMap ℝ (even (realForm q)) a * realize q c = _
  exact (Algebra.smul_def a (realize q c)).symm

theorem scalarMap_val (q : QuadraticForm ℚ V) (v : ℝ ⊗[ℚ] even q) :
    (scalarMap q v : CliffordAlgebra (realForm q)) =
      ofBaseChange ℝ q ((even q).val.toLinearMap.baseChange ℝ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a c =>
    rw [scalarMap_tmul, Subalgebra.coe_smul, realize_val, LinearMap.baseChange_tmul]
    exact Algebra.smul_def _ _
  | add x y hx hy => rw [map_add, Subalgebra.coe_add, map_add, map_add, hx, hy]

theorem scalarMap_injective (q : QuadraticForm ℚ V) : Function.Injective (scalarMap q) := by
  let f := (even q).val.toLinearMap
  have hi : Function.Injective f := fun _ _ h => Subtype.ext h
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have h (v : ℝ ⊗[ℚ] even q) : g.baseChange ℝ (f.baseChange ℝ v) = v := by
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        show g (f x) = x from DFunLike.congr_fun hg x]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro x y e
  have he := congrArg (fun z : even (realForm q) => toBaseChange ℝ q z.val) e
  change toBaseChange ℝ q (scalarMap q x) = toBaseChange ℝ q (scalarMap q y) at he
  rw [scalarMap_val, scalarMap_val, toBaseChange_ofBaseChange, toBaseChange_ofBaseChange] at he
  exact (h x).symm.trans ((congrArg (g.baseChange ℝ) he).trans (h y))

theorem smul_inc (a : ℝ) (x : V) : a • inc x = a ⊗ₜ[ℚ] x := by
  change a • ((1 : ℝ) ⊗ₜ[ℚ] x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem pair_mem_range (q : QuadraticForm ℚ V) (x y : Space V) :
    (even.ι (realForm q)).bilin x y ∈ (scalarMap q).range := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    rw [map_add (even.ι (realForm q)).bilin, LinearMap.add_apply]
    exact add_mem hx hx'
  | tmul a x =>
    rw [← smul_inc, map_smul (even.ι (realForm q)).bilin, LinearMap.smul_apply]
    apply (scalarMap q).range.smul_mem
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
    | tmul b y =>
      rw [← smul_inc, map_smul, ← realize_pair]
      exact ⟨_, scalarMap_tmul q b _⟩

theorem scalarMap_surjective (q : QuadraticForm ℚ V) : Function.Surjective (scalarMap q) := by
  intro c
  change c ∈ (scalarMap q).range
  obtain ⟨c, hc⟩ := c
  change c ∈ evenOdd (realForm q) 0 at hc
  induction c, hc using even_induction with
  | algebraMap a => exact (scalarMap q).range.algebraMap_mem a
  | add x y _ _ hx hy => exact add_mem hx hy
  | ι_mul_ι_mul x y z _ hz => exact (scalarMap q).range.mul_mem (pair_mem_range q x y) hz

/-- Canonical scalar extension isomorphism for the even Clifford algebra. -/
def scalarEquiv (q : QuadraticForm ℚ V) : (ℝ ⊗[ℚ] even q) ≃ₐ[ℝ] even (realForm q) :=
  AlgEquiv.ofBijective (scalarMap q) ⟨scalarMap_injective q, scalarMap_surjective q⟩

end KS

end TruthMines.KugaSatakeContractions
