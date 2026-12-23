module

public import TruthMines.BiquadraticDicksonK3.Partials
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Rational two-forms and evaluation

Use the second exterior power of the actual relative Kähler module.
Pairing with two derivations separates its elements, with no finiteness
assumption. This lets us transport the Jacobian calculation to exterior
powers.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open KaehlerDifferential exteriorPower Module

variable {K L : Type*} [Field K] [Field L]

abbrev OneForm (i : K →+* L) :=
  let _ := i.toAlgebra
  Ω[L⁄K]

abbrev TwoForm (i : K →+* L) := ⋀[L]^2 (OneForm i)

def differential (i : K →+* L) (x : L) : OneForm i :=
  let _ := i.toAlgebra
  KaehlerDifferential.D K L x

def dPair (i : K →+* L) (x y : L) : TwoForm i :=
  ιMulti L 2 ![differential i x, differential i y]

/-- Evaluation of the universal derivation in a covector. -/
def tangent (i : K →+* L) (f : Dual L (OneForm i)) : Tangent L :=
  let _ := i.toAlgebra
  (f.compDer (KaehlerDifferential.D K L)).restrictScalars ℤ

theorem tangent_apply (i : K →+* L) (f : Dual L (OneForm i)) (x : L) :
    tangent i f x = f (differential i x) := rfl

theorem tangent_kills (i : K →+* L) (f : Dual L (OneForm i)) : Kills i (tangent i f) := by
  let _ := i.toAlgebra
  intro c
  rw [tangent_apply]
  change f (KaehlerDifferential.D K L (algebraMap K L c)) = 0
  rw [Derivation.map_algebraMap, map_zero]

theorem Kills.realized {i : K →+* L} {d : Tangent L} (h : Kills i d) :
    ∃ f : Dual L (OneForm i), tangent i f = d := by
  let _ := i.toAlgebra
  let j : L →ₗ[K] L :=
    { toFun := d
      map_add' := map_add d
      map_smul' := by
        intro c x
        change d (c • x) = c • d x
        rw [Algebra.smul_def, Algebra.smul_def, d.leibniz, smul_eq_mul]
        change i c * d x + x • d (i c) = i c * d x
        rw [h c, smul_zero, add_zero] }
  let d' : Derivation K L L := Derivation.mk' j d.leibniz
  refine ⟨d'.liftKaehlerDifferential, ?_⟩
  ext x
  exact d'.liftKaehlerDifferential_comp_D x

def evaluate (i : K →+* L) (f : Fin 2 → Dual L (OneForm i)) : Dual L (TwoForm i) :=
  pairingDual L _ 2 (ιMulti L 2 f)

theorem evaluate_pair (i : K →+* L) (f : Fin 2 → Dual L (OneForm i)) (x y : L) :
    evaluate i f (dPair i x y) =
      tangent i (f 0) x * tangent i (f 1) y - tangent i (f 1) x * tangent i (f 0) y := by
  rw [evaluate, dPair, pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
  rfl

theorem twoForm_ext {i : K →+* L} {u v : TwoForm i}
    (h : ∀ f, evaluate i f u = evaluate i f v) : u = v := by
  classical
  let I := Free.ChooseBasisIndex L (OneForm i)
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let b : Basis I L (OneForm i) := Free.chooseBasis L (OneForm i)
  apply (b.exteriorPower 2).ext_elem
  intro s
  rw [basis_repr_apply, basis_repr_apply]
  exact h (b.coord ∘ (Set.powersetCard.ofFinEmbEquiv.symm s))


end TruthMines.BiquadraticDicksonK3
