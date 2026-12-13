-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Update module paths and namespaces for Lean and Mathlib 4.35.0.
module

public import TruthMines.Core.NumberTheory.Vojta.Geometry.Slope.JacobianControl
public import TruthMines.Core.NumberTheory.Vojta.Geometry.Slope.AdelicMetric
import TruthMines.Core.NumberTheory.Vojta.Geometry.Foliation.SlopeTransfer
import Mathlib.Algebra.CharP.Algebra

/-!
Reduction of the explicit tensor bound to:
* A multilinear slope inequality.
* Local log differential comparison (encapsulated here as the reduction to
  the first-integrals statement).
-/

namespace TruthMines.Core.NumberTheory.Vojta.Geometry

public theorem tensorReduction (h : SlopeInequality) (hf : Foliation.Transfer → TangentBound) :
    TensorBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hτ hj ι _ t ht g hg hunit
  let : CharZero K := charZero_of_injective_ringHom (algebraMap k K).injective
  obtain ⟨m, hm, hmin, hv⟩ := hf (foliationTransfer h) K V k G τ hk hτ hj
  have hu := h.unit m hm (hv.mono fun _ hx ↦ hx.1) 0 hmin ι t (by
    contrapose! ht
    ext d
    exact ht _) g hg
  rw [mul_zero] at hu
  apply hu
  filter_upwards [hv, hunit] with v hv hunit d hd
  exact hunit d (fun i ↦ (hv.2 _ _).mp (hd i))

end TruthMines.Core.NumberTheory.Vojta.Geometry
