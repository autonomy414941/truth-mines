/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.RestrictedProduct
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Group.Units

/-!
# Borel and locally compact adelic matrix groups

The actual adelic matrix group uses the native unit topology, not just
the subspace topology of its matrix-value image. The closed embedding
of units by a matrix and its inverse gives the locally compact and
second-countable topology used for Haar and quotient measures.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open NumberField Topology TopologicalSpace MeasureTheory
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic

variable {E : Type*} [Field E] [NumberField E]

/-- Borel sigma algebra for the native unit topology, including inversion.
The field-local construction via a matrix value embedding does not directly
apply to the adelic ring. Even when an imported measurable-space instance
for the adele ring gives a matrix-unit value comap, the structure used here
is explicitly the Borel space of the native unit topology. -/
instance adelicGLMeasurableSpace (n : ℕ) : MeasurableSpace (AdelicGL n E) := borel _

instance adelicGLBorel (n : ℕ) : BorelSpace (AdelicGL n E) := ⟨rfl⟩

instance adelicMatrixLocallyCompact (n : ℕ) :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) (Adele E)) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → Adele E))

instance adelicMatrixSecondCountable (n : ℕ) :
    SecondCountableTopology (Matrix (Fin n) (Fin n) (Adele E)) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → Adele E))

instance adelicGLLocallyCompact (n : ℕ) : LocallyCompactSpace (AdelicGL n E) :=
  inferInstanceAs (LocallyCompactSpace (Matrix (Fin n) (Fin n) (Adele E))ˣ)

instance adelicGLSecondCountable (n : ℕ) : SecondCountableTopology (AdelicGL n E) := by
  let M := Matrix (Fin n) (Fin n) (Adele E)
  let : SecondCountableTopology M := adelicMatrixSecondCountable n
  let : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (M × Mᵐᵒᵖ) := inferInstance
  exact Units.isEmbedding_embedProduct.secondCountableTopology

end TruthMines.Core.NumberTheory.Automorphic
