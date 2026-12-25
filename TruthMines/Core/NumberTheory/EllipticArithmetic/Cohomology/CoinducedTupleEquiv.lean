/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.OpenCoinduced
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.EquivariantTupleHomotopy

@[expose] public noncomputable section

open CategoryTheory Filter Opposite
open scoped Topology Simplicial

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (S : OpenSubgroup G) (A : Rep.{u} k S)

abbrev CoinducedTuples (n : ℕ) :=
  equivariantTupleSubmodule (openCoinduced S A) G n

abbrev RestrictedTuples (n : ℕ) := equivariantTupleSubmodule A G n

/-- Evaluate a G-equivariant tuple cochain with coinduced values at
the identity, obtaining an S-equivariant tuple cochain with values in A. -/
def coinducedTupleEval (n : ℕ) :
    CoinducedTuples S A n →ₗ[k] RestrictedTuples S A n where
  toFun f := ⟨fun v => (f.val v).val 1, f.prop.1.comp (fun a => a.val 1), fun s v => by
    change (f.val (fun i => (s : G) • v i)).val 1 = A.ρ s ((f.val v).val 1)
    rw [f.prop.2]
    change (f.val v).val (1*(s : G)) = _
    rw [one_mul, ← mul_one (s : G)]
    exact (f.val v).prop s 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Translation of all vertices simultaneously reconstructs the genuine
coinduced value from a restricted-equivariant tuple cochain. -/
def coinducedTupleValue (n : ℕ) (c : RestrictedTuples S A n)
    (v : Fin (n+1) → G) : openCoinduced S A :=
  ⟨fun x => c.val (fun i => x * v i), fun s x => by
    change c.val (fun i => ((s : G)*x)*v i) = A.ρ s (c.val (fun i => x*v i))
    have hh : (fun i => ((s : G)*x)*v i) = fun i => s • (x*v i) := by
      funext i
      exact mul_assoc _ _ _
    rw [hh,c.prop.2]⟩

/-- Continuity of the coinduced-valued tuple function is detected by
finitely many section evaluations. -/
theorem coinducedTupleValue_locallyConstant [CompactSpace G] (n : ℕ)
    (c : RestrictedTuples S A n) :
    IsLocallyConstant (coinducedTupleValue S A n c) := by
  let : Finite (G ⧸ S.toSubgroup) := S.toSubgroup.quotient_finite_of_isOpen S.isOpen
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have hc (q : G ⧸ S.toSubgroup) : IsLocallyConstant
      (fun w : Fin (n+1) → G => c.val (fun i => rightCosetSection S q * w i)) :=
    c.prop.1.comp_continuous (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  have h : ∀ᶠ w in 𝓝 v, ∀ q : G ⧸ S.toSubgroup,
      c.val (fun i => rightCosetSection S q*w i) =
        c.val (fun i => rightCosetSection S q*v i) :=
    Filter.eventually_all.mpr fun q => (hc q).eventually_eq v
  filter_upwards [h] with w hw
  apply openCoinduced_eval_injective S A
  funext q
  exact hw q

/-- The inverse coinduced tuple reconstruction. -/
def coinducedTuplePack [CompactSpace G] (n : ℕ) :
    RestrictedTuples S A n →ₗ[k] CoinducedTuples S A n where
  toFun c := ⟨coinducedTupleValue S A n c, coinducedTupleValue_locallyConstant S A n c,
    fun g v => by
      apply Subtype.ext
      funext x
      change c.val (fun i => x*(g*v i)) = c.val (fun i => (x*g)*v i)
      exact congrArg c.val (funext fun i => (mul_assoc _ _ _).symm)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical, degreewise identification of the actual two tuple modules. -/
def coinducedTupleEquiv [CompactSpace G] (n : ℕ) :
    CoinducedTuples S A n ≃ₗ[k] RestrictedTuples S A n := by
  refine { coinducedTupleEval S A n with
    invFun := coinducedTuplePack S A n
    left_inv := ?_
    right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext v
    apply Subtype.ext
    funext x
    dsimp [coinducedTuplePack, coinducedTupleEval, coinducedTupleValue]
    change (f.val (fun i => x • v i)).val 1 = (f.val v).val x
    rw [f.prop.2]
    change (f.val v).val (1*x) = _
    rw [one_mul]
  · intro c
    apply Subtype.ext
    funext v
    dsimp [coinducedTuplePack, coinducedTupleEval, coinducedTupleValue]
    simp

/-- Evaluation is compatible with every simplex-index map. -/
def coinducedTupleSimplicialIso [CompactSpace G] :
    equivariantTupleSimplicial A G ≅ equivariantTupleSimplicial (openCoinduced S A) G :=
  NatIso.ofComponents (fun n => (coinducedTupleEquiv S A (unop n).len).toModuleIso.op) (by
    intro m n φ
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    rfl)

/-- Evaluation at the identity is a genuine isomorphism of tuple cochain complexes. -/
def coinducedTupleComplexIso [CompactSpace G] :
    equivariantTupleComplex (openCoinduced S A) G ≅ equivariantTupleComplex A G :=
  (HomologicalComplex.unopFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ)).mapIso
    (((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} k)ᵒᵖ).mapIso
      (coinducedTupleSimplicialIso S A)).op)

@[simp] theorem coinducedTupleComplexIso_hom_apply [CompactSpace G] (n : ℕ)
    (c : CoinducedTuples S A n) (v : Fin (n+1) → G) :
    ((coinducedTupleComplexIso S A).hom.f n c).val v = (c.val v).val 1 := rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
