/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Hankel
public import TruthMines.Results.TripleProductFiberObstruction.GammaModulus

/-!
# Regularity of the multiplier on the ordered torus

Absorb each unramified part of a test into the inducing parameters.
The powers of those parameters may vary with the angular character.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open MeasureTheory

public lemma shift_char (D : InducingData) (dual : Bool) (χ : BaseChar) (z a : Circle) :
    planeGamma D dual (χ * unramChar ground a)⁻¹ (1/2) z =
      planeGamma D dual χ⁻¹ (1/2) (z * (if dual then a else a⁻¹)) := by
  let h : ground ≤ D.E := bot_le
  have ht :
      twisted D dual (χ * unramChar ground a)⁻¹ *
          (unramChar ground (if dual then z⁻¹ else z)).normPullback h =
        twisted D dual χ⁻¹ *
          (unramChar ground (if dual then (z * (if dual then a else a⁻¹))⁻¹
            else z * (if dual then a else a⁻¹))).normPullback h := by
    apply SmoothChar.ext
    apply MonoidHom.ext
    intro t
    let u := normUnitsHom h t
    let n := ordInt ground u
    let c := (if dual then D.θ⁻¹ else D.θ).toHom t
    change c * (χ.toHom u * Circle.toUnits a ^ n)⁻¹ *
        Circle.toUnits (if dual then z⁻¹ else z)^n =
      c * (χ.toHom u)⁻¹ * Circle.toUnits
        (if dual then (z * (if dual then a else a⁻¹))⁻¹
          else z * (if dual then a else a⁻¹))^n
    cases dual <;> simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, mul_zpow,
      inv_zpow, mul_inv_rev] <;> apply Units.ext <;> simp only [Units.val_mul] <;> ring
  unfold planeGamma inducingLine
  dsimp only
  rw [ht]

private lemma continuous_gamma {X : Type} [TopologicalSpace X]
    (D : InducingData) (dual : Bool) (χ : BaseChar) (z : X → Twists) (a : X → Circle)
    (hz : ∀ i, Continuous fun p => z p i) (ha : Continuous a) :
    Continuous fun p => gamma D (z p) dual (χ * unramChar ground (a p))⁻¹ (1/2) := by
  let w (p : X) (i : Fin 2) := z p i * (if dual then a p else (a p)⁻¹)
  have he (p : X) :
      gamma D (z p) dual (χ * unramChar ground (a p))⁻¹ (1/2) =
        gamma D (w p) dual χ⁻¹ (1/2) := by
    unfold gamma
    rw [shift_char,shift_char]
  obtain ⟨n,C,hC⟩ := gamma_prod D dual χ⁻¹ (1/2)
  simp_rw [he,hC]
  cases dual <;> simp only [w, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private lemma continuous_product {X : Type} [TopologicalSpace X]
    (D : InducingData) (χ : BaseChar) (z : X → Twists) (a b c : X → Circle)
    (hz : ∀ i, Continuous fun p => z p i) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    Continuous fun p => hankelMultiplier D (z p) (unramChar ground (a p))
      (unramChar ground (b p)) (χ * unramChar ground (c p)) := by
  have hu (u : Circle) : (1 : BaseChar) * unramChar ground u = unramChar ground u := by
    apply SmoothChar.ext
    apply MonoidHom.ext
    intro t
    exact one_mul ((unramChar ground u).toHom t)
  have H := ((continuous_gamma D true 1 z a hz ha).mul
    (continuous_gamma D true 1 z b hz hb)).mul (continuous_gamma D false χ z c hz hc)
  simp only [hu] at H
  exact H

variable {I : Type}

public theorem symbol_continuous (D : InducingData) (χ : I → BaseChar) (y : Mellin I) :
    Continuous fun p => symbol D χ p y := by
  apply continuous_product D (χ y.1) twists (fun p => p.2.2.1 * y.2.2)
    (fun p => p.2.2.2 * y.2.2) (fun _ => y.2.1) _ (by fun_prop) (by fun_prop) continuous_const
  intro i
  fin_cases i
  · exact continuous_fst
  · change Continuous (fun p : Label => p.2.1 / p.1)
    fun_prop

public theorem symbol_measurable [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (D : InducingData) (χ : I → BaseChar) (p : Label) : Measurable (symbol D χ p) := by
  apply measurable_from_prod_countable_right
  intro i
  exact (continuous_product D (χ i) (fun _ : Circle × Circle => twists p)
    (fun y => p.2.2.1 * y.2) (fun y => p.2.2.2 * y.2) (fun y => y.1)
    (fun _ => continuous_const) (by fun_prop) (by fun_prop) continuous_fst).measurable

end TruthMines.Results.TripleProductFiberObstruction
