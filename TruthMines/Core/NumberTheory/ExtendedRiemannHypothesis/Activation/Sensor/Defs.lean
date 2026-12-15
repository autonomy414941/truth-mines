-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Mask
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Change

/-!
# Sensor systems and prices

A sensor has one input and the two-clause mask of a tent over the
horizontal coordinate. Here we equip a sensor family with labels and a
price, and pass to the barred limit.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter

/-- Fixed barred limit: an ultrafilter on `t` tending to infinity. -/
abbrev barFilter : Filter ℝ := (Ultrafilter.of atTop : Ultrafilter ℝ)

lemma barFilter_le : barFilter ≤ atTop := Ultrafilter.of_le _

lemma barFilter_pos : ∀ᶠ t in barFilter, 0 < t :=
  (eventually_gt_atTop 0).filter_mono barFilter_le

namespace Sensors
open TruthMines.Core.NumberTheory.Transcendence.Tensor

variable {R L A : Type} (S : Sensors R L)

/-- Total dummy subtraction. -/
def dummy (t : ℝ) : ℝ := ∑ i, (S.masks i).dummy t

variable [CommRing R] (V : View Plane L)

/-- System applying the sensors to their inputs. -/
abbrev bose := V.maskBose S.masks S.z

variable [Finite L] [Field A] (P : Pricing R A)

/-- Normalized pressure: after dummy subtraction; still includes
the base price of the centered label tensor. -/
def price (t : ℝ) : ℝ := P.maskPrice t V S.masks S.z

/-- Barred normalized pressure (same convention). -/
def bar : ℝ := limUnder barFilter (S.price V P)

end Sensors
end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation
