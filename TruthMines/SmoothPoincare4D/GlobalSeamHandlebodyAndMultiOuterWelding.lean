import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TruthMines.SmoothPoincare4D.MarkedExteriorTopology
import TruthMines.SmoothPoincare4D.OuterR3WeldingAndIntegralDerivationSeamBridge

/-!
# Pillar XVII: Global `8`-Seam / `11`-Slot 4D Handlebody Calibration Verdict, Graph-Cycle vs. Bar-Parity Rigidity, `SL₂` Trace-Even vs. Orientation-Odd Dichotomy, and Arbitrary `r`-Crossing Iterated Outer-Tangle Welding

This module machine-checks the decisive geometric-algebraic bridge connecting the `8`-seam /
`11`-slot boundary `Y = ∂O` (`MarkedExteriorTopology.lean`, `WidthZeroAndExactTriangle.lean`) to the
4-dimensional exterior handlebody `Z = W ∪ (∐_{j=0}^3 T²_j × D²)` and the `m`-recipient glued cable
eigenspace `allPlusHorizontalSubmodule` (`OuterR3WeldingAndIntegralDerivationSeamBridge.lean`),
together with arbitrary `r`-crossing iterated outer-tangle Koszul welding across all cohomological
degrees:

1. **Section 1 — Complete `22`-Half-Slot / `11`-Bar-Annulus / `4`-Polygon 4D Handlebody Incidence
   & Unique Bar Fiber-Orientation Sign Forcing**:
   * Enumerates all `22 = 6 · 3 + 2 · 2` seam-slot incidences (`halfSlotData : Fin 22 → Fin 8 × Fin 11`),
     proving bijection with `{p : Fin 8 × Fin 11 | p.2 ∈ incidentSlots p.1}`, and constructs both
     fixed-point-free involutions: `capHalfSlotPartner` (`11` cap torus slots on `Y = ∂O`) and
     `barHalfSlotPartner` (`6` genus-`2` handlebody self-match compressing annuli + `5` cross-seam
     bar annuli across `Bar 03, Bar 12, Bar 45, Bar 67`).
   * Proves `halfSlot_polygon_orbit_decomposition`: the composite permutation
     `polygonWalkStep = capHalfSlotPartner ∘ barHalfSlotPartner` preserves `slotPolygon` and
     partitions the `11` slots into `4` exact closed orbits `{0, 1, 2, 3}`, `{4, 5}`, `{6, 7, 8}`,
     `{9, 10}` of lengths `(4, 2, 3, 2)` (`Polygon 2` having **odd** slot length `3`).
   * Proves `unique_bar_fiber_signs_forcing_polygon_monodromy`: among all `2^4 = 16` candidate bar
     fiber-orientation sign tuples `ε : Fin 4 → Bool` across `(Bar 03, Bar 12, Bar 45, Bar 67)`,
     `canonicalBarFiberSigns = ![true, false, false, false]` (`(+1, -1, -1, -1)`) is the **unique**
     tuple trivializing all four `SL₂(ℤ)` polygon return monodromies (`= +I₂`, whereas `(+1, +1, +1, +1)`
     gives `-I₂` on every polygon), and its 4-bar fiber-sign product is **`-1`**.

2. **Section 2 — Cap-Only `H₁(G_Y; ℤ/2ℤ)` Odd-Cycle Vacuum-Sign Ambiguity vs. `Bar 67` & `C⁰_{YM}`
   4D Bar-Parity Rigidity**:
   * Constructs an explicit `ZMod 2`-linear isomorphism
     `seamGraphCycleEquiv : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] SeamGraphCycleSubmodule` (`dim = 4`,
     `16` cycles) with exact cycle-length parity functional `∑ ℓ, c ℓ = c 1 + c 7` (controlled
     solely by traversal of the two cable seams `6, 7`), yielding `8` even cycles and `8` odd cycles.
   * Proves `cap_only_odd_cycle_preserves_squares_flips_seamSignInvolution`: twisting `t` by `-1`
     along any odd cycle of `G_Y` (such as the 5-cycle `{0, 1, 4, 6, 8}`) preserves **all 8** local
     quadratic seam-slot equations `(b i)^2 = ∏_{ℓ ∈ inc(i)} t' ℓ` with **unchanged `b`**, yet
     negates `seamSignInvolution` (`+1 ↦ -1`) and collapses `allPlusHorizontalSubmodule` on the
     concrete Bar-`45` cover from `finrank = 2^m` to `⊥`.
   * Proves `cableBar67_kills_odd_cycles_and_fourBars_trivialize_cycles`: the single cable-bar parity
     equation `c 7 = c 1` (`Bar 67`) already forces `∑ ℓ, c ℓ = 0` on every `G_Y`-cycle (killing all
     `8` odd cycles), and full 4-bar parity matching `C⁰_{YM} mod 2` forces `c = 0`.

3. **Section 3 — 4D Handlebody + 4-Polygon Exterior Seam Calibration Dichotomy (`SL₂` Trace
   Evenness `+1` vs. Orientation-Odd `-1`) & Fundamental-Cycle Poincaré–Lefschetz Lift Audit**:
   * Proves `sl2_adjugate_inv_trace_even_and_pants_lift_cancel`: for every `2 × 2` matrix `g` with
     `g.det = 1`, its inverse `g⁻¹` satisfies `Matrix.trace g⁻¹ = +Matrix.trace g`, and determinant-`1`
     cuff sign lifts `(s₁ p)(s₂ r)((s₁ s₂) w) = p r w` cancel identically on a pair of pants.
   * Proves `exterior_handlebody_polygon_seam_calibration_dichotomy`: across arbitrary 4-polygon cap
     units `T : Fin 4 → Aˣ` (no square roots of `T` assumed!), arbitrary 11-slot gauge units
     `η : Fin 11 → Aˣ`, all `2^4 = 16` handle/cable root-sheet choices `(±c₀₃, ±c₁₂, ±c₄₅, ±θ_c)`,
     and fiber-inversion character `χ_neg : Bool`, all 8 quadratic seam-slot equations hold and all
     continuous units & root sheets cancel to `seamSignInvolution θ t = boolSign χ_neg`:
     - Under `SL₂`-even trace transport (`χ_neg = true`), `seamSignInvolution = +1` unconditionally
       and `finrank k allPlusHorizontalSubmodule = 2^m` on concrete Bar-`45`;
     - Under orientation-odd fiber transport (`χ_neg = false`), the uniquely forced odd `-1` count
       of `canonicalBarFiberSigns = (+1, -1, -1, -1)` forces `seamSignInvolution = -1` and collapses
       `allPlusHorizontalSubmodule = ⊥`.
   * Proves `oriented_seam_boundaries_sum_zero_and_relative_lift_obstruction` (Ren Lemma 13.8 Steps
     5–6): the 8 oriented seam boundary 2-chains place one `(+1, -1)` torus pair on each of the 11
     slots and sum identically to `0` (`∂[Y] = 0`), while the relative `H¹(W₄, Y)` lift-change class
     `δ(1_Y)` vanishes on both `O` and `Z` iff the constant unit `1_Y` extends across `O` and `Z`.

4. **Section 4 — Arbitrary `r`-Crossing Iterated Outer-Tangle Koszul Welding (`NatCochainComplex`)
   & 4D Handle-Slide / Reidemeister Invariance on `allPlusHorizontalSubmodule`**:
   * Formalizes `NatCochainComplex R`, `NatChainEndo`, `NatChainHomotopyEquiv`, and
     `EquivariantNatChainHomotopyEquiv` with cast-free mapping-cone welding `weldedNatCone` and
     inductive `r`-crossing outer-tangle hypercube welding `iteratedOuterWelding_chainHomotopyEquiv`
     across **all** `r : ℕ` and **all** cohomological degrees `H⁰` and `H^{n+1}`.
   * Instantiates `r`-crossing outer-tangle welding simultaneously on 3-crossing Reidemeister III
     (`iteratedOuterTangle_reidemeister3_chainHomotopyEquiv`), Reidemeister I/II, and 4D 2-handle
     slide / framing-curl mapping cones (`iteratedOuterTangle_handleSlide_chainHomotopyEquiv`), and
     proves `k`-linear cohomology invariance after tensoring with `allPlusHorizontalSubmodule`.
-/

set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

attribute [local instance] mvQuadCoverAlgebra
attribute [local instance]
  ChainComplex4.add0 ChainComplex4.mod0
  ChainComplex4.add1 ChainComplex4.mod1
  ChainComplex4.add2 ChainComplex4.mod2
  ChainComplex4.add3 ChainComplex4.mod3

private theorem fin_sum_eleven {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    (∑ i : Fin 11, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem fin_prod_eleven {M : Type*} [CommMonoid M] (f : Fin 11 → M) :
    (∏ i : Fin 11, f i) =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 := by
  simp [Fin.prod_univ_succ, mul_assoc]

/-! ## Section 1: `22`-Half-Slot / `11`-Bar-Annulus / `4`-Polygon 4D Handlebody Incidence & Unique Bar Fiber-Orientation Sign Forcing -/

section HalfSlotPolygonAndFiberSigns

/-- Assignment of each of the `11` torus slots of `Y = ∂O` to its ambient polygon circuit
`j ∈ Fin 4` (`Polygon 0 = {0, 1, 2, 3}`, `Polygon 1 = {4, 5}`, `Polygon 2 = {6, 7, 8}`,
`Polygon 3 = {9, 10}`, matching `WidthZeroAndExactTriangle.slotEndpoints` & Ren Table 3). -/
def slotPolygon : Fin 11 → Fin 4
  | 0  => 0
  | 1  => 0
  | 2  => 0
  | 3  => 0
  | 4  => 1
  | 5  => 1
  | 6  => 2
  | 7  => 2
  | 8  => 2
  | 9  => 3
  | 10 => 3

/-- Slot set of each polygon `p ∈ Fin 4`. -/
def polygonSlots (p : Fin 4) : Finset (Fin 11) :=
  Finset.univ.filter (fun ℓ => slotPolygon ℓ = p)

/-- Slot cardinalities `(4, 2, 3, 2)` of the four polygon circuits (`4 + 2 + 3 + 2 = 11`, with
`Polygon 2` having **odd** slot length `3`). -/
theorem polygonSlots_card_table :
    (polygonSlots 0).card = 4 ∧
      (polygonSlots 1).card = 2 ∧
      (polygonSlots 2).card = 3 ∧
      (polygonSlots 3).card = 2 ∧
      ∑ p : Fin 4, (polygonSlots p).card = 11 := by
  decide

/-- Explicit enumeration of all `22 = 6 · 3 + 2 · 2` seam-slot incidences `(seam, slot)` on
`Y = ∂O`: indices `2 * ℓ.val` and `2 * ℓ.val + 1` record the lower and upper endpoint seams
`(slotEndpoints ℓ).1` and `(slotEndpoints ℓ).2` of slot `ℓ : Fin 11`. -/
def halfSlotData : Fin 22 → Fin 8 × Fin 11
  | 0  => (0, 0)
  | 1  => (3, 0)
  | 2  => (0, 1)
  | 3  => (6, 1)
  | 4  => (5, 2)
  | 5  => (7, 2)
  | 6  => (0, 3)
  | 7  => (5, 3)
  | 8  => (1, 4)
  | 9  => (3, 4)
  | 10 => (2, 5)
  | 11 => (3, 5)
  | 12 => (1, 6)
  | 13 => (4, 6)
  | 14 => (1, 7)
  | 15 => (7, 7)
  | 16 => (4, 8)
  | 17 => (6, 8)
  | 18 => (2, 9)
  | 19 => (4, 9)
  | 20 => (2, 10)
  | _  => (5, 10)

/-- Attaching bar index `0, 1, 2, 3 : Fin 4` (`Bar 03, Bar 12, Bar 45, Bar 67`) of each seam
`i ∈ Fin 8`. -/
def seamBarIndex : Fin 8 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | 7 => 3

/-- Cap-side half-slot partner involution on `Fin 22`: swaps the two seam incidences
`(s₁, ℓ) ↔ (s₂, ℓ)` of each of the `11` torus slots `ℓ ∈ Fin 11` on `Y = ∂O`. -/
def capHalfSlotPartner : Fin 22 → Fin 22
  | 0  => 1  | 1  => 0
  | 2  => 3  | 3  => 2
  | 4  => 5  | 5  => 4
  | 6  => 7  | 7  => 6
  | 8  => 9  | 9  => 8
  | 10 => 11 | 11 => 10
  | 12 => 13 | 13 => 12
  | 14 => 15 | 15 => 14
  | 16 => 17 | 17 => 16
  | 18 => 19 | 19 => 18
  | 20 => 21 | _  => 20

/-- 4D bar-side half-slot partner involution on `Fin 22`: pairs the `22` half-slots across the
`11` attaching bar annuli of `W = O ∪ Bar₀₃ ∪ Bar₁₂ ∪ Bar₄₅ ∪ Bar₆₇` (`6` same-seam genus-`2`
handlebody compressing annuli + `5` cross-seam bar annuli):
* `Bar 03`: `(0, 0) ↔ (0, 1)` (`self0`), `(0, 3) ↔ (3, 0)` (`cross03`), `(3, 4) ↔ (3, 5)` (`self3`);
* `Bar 12`: `(1, 4) ↔ (2, 5)` (`cross12`), `(1, 6) ↔ (1, 7)` (`self1`), `(2, 9) ↔ (2, 10)` (`self2`);
* `Bar 45`: `(4, 6) ↔ (4, 8)` (`self4`), `(5, 2) ↔ (5, 3)` (`self5`), `(4, 9) ↔ (5, 10)` (`cross45`);
* `Bar 67`: `(6, 1) ↔ (7, 2)` (`cross67_a`), `(6, 8) ↔ (7, 7)` (`cross67_b`). -/
def barHalfSlotPartner : Fin 22 → Fin 22
  | 0  => 2  | 2  => 0   -- Bar 03 self0:     (0, slot 0) <-> (0, slot 1)
  | 6  => 1  | 1  => 6   -- Bar 03 cross03:   (0, slot 3) <-> (3, slot 0)
  | 9  => 11 | 11 => 9   -- Bar 03 self3:     (3, slot 4) <-> (3, slot 5)
  | 8  => 10 | 10 => 8   -- Bar 12 cross12:   (1, slot 4) <-> (2, slot 5)
  | 12 => 14 | 14 => 12  -- Bar 12 self1:     (1, slot 6) <-> (1, slot 7)
  | 18 => 20 | 20 => 18  -- Bar 12 self2:     (2, slot 9) <-> (2, slot 10)
  | 13 => 16 | 16 => 13  -- Bar 45 self4:     (4, slot 6) <-> (4, slot 8)
  | 4  => 7  | 7  => 4   -- Bar 45 self5:     (5, slot 2) <-> (5, slot 3)
  | 3  => 5  | 5  => 3   -- Bar 67 cross67_a: (6, slot 1) <-> (7, slot 2)
  | 17 => 15 | 15 => 17  -- Bar 67 cross67_b: (6, slot 8) <-> (7, slot 7)
  | 19 => 21 | _  => 19  -- Bar 45 cross45:   (4, slot 9) <-> (5, slot 10)

/-- One oriented step `capHalfSlotPartner ∘ barHalfSlotPartner` along a polygon boundary circuit
of `∂W`. -/
def polygonWalkStep (h : Fin 22) : Fin 22 :=
  capHalfSlotPartner (barHalfSlotPartner h)

/-- **Complete `22`-Half-Slot Bijection & `4`-Polygon Circuit Orbit Decomposition Theorem**:
1. `halfSlotData` is injective and its image is **precisely** the seam-slot incidence relation
   `{(i, ℓ) : Fin 8 × Fin 11 | ℓ ∈ incidentSlots i}` (`22` incidences);
2. Both `capHalfSlotPartner` and `barHalfSlotPartner` are fixed-point-free involutions;
   `capHalfSlotPartner` preserves the slot `ℓ : Fin 11`, `barHalfSlotPartner` preserves the
   attaching bar `seamBarIndex` (`Bar 03, 12, 45, 67`), and **both** preserve `slotPolygon`;
3. Exactly `12` half-slots (`6` pairs) are same-seam handlebody self-matches and `10` half-slots
   (`5` pairs) are cross-seam bar matches;
4. Iterating `polygonWalkStep` from `(0, 0)`, `(1, 4)`, `(1, 6)`, `(2, 9)` traces closed orbits of
   exact slot periods `4, 2, 3, 2` covering `Polygon 0 = {0, 1, 2, 3}`, `Polygon 1 = {4, 5}`,
   `Polygon 2 = {6, 7, 8}`, and `Polygon 3 = {9, 10}` respectively. -/
theorem halfSlot_polygon_orbit_decomposition :
    Function.Injective halfSlotData ∧
      (∀ p : Fin 8 × Fin 11, (∃ h : Fin 22, halfSlotData h = p) ↔ p.2 ∈ incidentSlots p.1) ∧
      (∀ h : Fin 22,
        capHalfSlotPartner (capHalfSlotPartner h) = h ∧
          capHalfSlotPartner h ≠ h ∧
          (halfSlotData (capHalfSlotPartner h)).2 = (halfSlotData h).2) ∧
      (∀ h : Fin 22,
        barHalfSlotPartner (barHalfSlotPartner h) = h ∧
          barHalfSlotPartner h ≠ h ∧
          seamBarIndex (halfSlotData (barHalfSlotPartner h)).1 =
            seamBarIndex (halfSlotData h).1 ∧
          slotPolygon (halfSlotData (barHalfSlotPartner h)).2 =
            slotPolygon (halfSlotData h).2) ∧
      (Finset.univ.filter (fun h : Fin 22 =>
        (halfSlotData (barHalfSlotPartner h)).1 = (halfSlotData h).1)).card = 12 ∧
      (Finset.univ.filter (fun h : Fin 22 =>
        (halfSlotData (barHalfSlotPartner h)).1 ≠ (halfSlotData h).1)).card = 10 ∧
      ((polygonWalkStep^[4]) 0 = 0 ∧
        ({(halfSlotData ((polygonWalkStep^[0]) 0)).2,
          (halfSlotData ((polygonWalkStep^[1]) 0)).2,
          (halfSlotData ((polygonWalkStep^[2]) 0)).2,
          (halfSlotData ((polygonWalkStep^[3]) 0)).2} : Finset (Fin 11)) = polygonSlots 0) ∧
      ((polygonWalkStep^[2]) 8 = 8 ∧
        ({(halfSlotData ((polygonWalkStep^[0]) 8)).2,
          (halfSlotData ((polygonWalkStep^[1]) 8)).2} : Finset (Fin 11)) = polygonSlots 1) ∧
      ((polygonWalkStep^[3]) 12 = 12 ∧
        ({(halfSlotData ((polygonWalkStep^[0]) 12)).2,
          (halfSlotData ((polygonWalkStep^[1]) 12)).2,
          (halfSlotData ((polygonWalkStep^[2]) 12)).2} : Finset (Fin 11)) = polygonSlots 2) ∧
      ((polygonWalkStep^[2]) 18 = 18 ∧
        ({(halfSlotData ((polygonWalkStep^[0]) 18)).2,
          (halfSlotData ((polygonWalkStep^[1]) 18)).2} : Finset (Fin 11)) = polygonSlots 3) := by
  decide

/-- Parametric `SL₂(ℤ)` polygon return monodromy matrices across an arbitrary candidate 4-tuple
`ε : Fin 4 → Bool` of bar fiber-orientation signs `(ε₀₃, ε₁₂, ε₄₅, ε₆₇)` (`true ↦ +1`,
`false ↦ -1`), where the 6 same-seam handlebody self-matches carry fiber sign `+1` and each
cross-seam transition across bar `b ∈ Fin 4` carries `boolSign (ε b) : ℤ`:
* Polygon `0` (`self0`, `cross67_a`, `self5`, `cross03`): uses `ε 3` (`Bar 67`) and `ε 0` (`Bar 03`),
* Polygon `1` (`self3` midpoint double cover + `cross12`): uses `ε 1` (`Bar 12`),
* Polygon `2` (`self1`, `cross67_b`, `self4`): uses `ε 3` (`Bar 67`),
* Polygon `3` (`self2`, `cross45`): uses `ε 2` (`Bar 45`). -/
def polygonMonodromyParam (ε : Fin 4 → Bool) : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 =>
      matchMatrix 2 1 * matchMatrix 1 (boolSign (ε 3)) *
        matchMatrix 2 1 * matchMatrix 1 (boolSign (ε 0))
  | 1 =>
      matchMatrix 1 1 * matchMatrix 2 1 *
        matchMatrix 1 (boolSign (ε 1)) * matchMatrix 2 1
  | 2 =>
      matchMatrix 1 1 * matchMatrix 1 (boolSign (ε 3)) * matchMatrix 1 1
  | 3 =>
      matchMatrix 0 1 * matchMatrix 0 (boolSign (ε 2))

/-- Canonical 4-bar fiber-orientation sign tuple `(ε₀₃, ε₁₂, ε₄₅, ε₆₇) = (+1, -1, -1, -1)`
from `MarkedExteriorTopology.polygonMonodromy` and `fullMayerVietorisMatrix`. -/
def canonicalBarFiberSigns : Fin 4 → Bool
  | 0 => true   -- Bar 03: x₀ ↦ +x₃  (ε₀₃ = +1)
  | 1 => false  -- Bar 12: x₁ ↦ -x₂  (ε₁₂ = -1)
  | 2 => false  -- Bar 45: x₄ ↦ -x₅  (ε₄₅ = -1)
  | 3 => false  -- Bar 67: x₆ ↦ -x₇  (ε₆₇ = -1)

/-- **Unique Bar Fiber-Orientation Sign Forcing Theorem & Odd Negative-Sign Count (`∏ ε = -1`)**:
1. Evaluating `polygonMonodromyParam` at `canonicalBarFiberSigns = (+1, -1, -1, -1)` recovers
   `MarkedExteriorTopology.polygonMonodromy` identically;
2. Among **all `2^4 = 16`** sign tuples `ε : Fin 4 → Bool`, `canonicalBarFiberSigns` is the
   **unique** assignment for which all four polygon circuits have trivial `SL₂(ℤ)` return
   monodromy `+I₂` (so that the four `T² × D²` polygon caps can be glued onto `∂W`);
3. Naive all-positive fiber transport `fun _ => true` (`(+1, +1, +1, +1)`) yields **`-I₂`** on
   **every** polygon `j ∈ Fin 4`;
4. Because `canonicalBarFiberSigns` has **three** (an odd number!) `-1` entries, both the 4-bar
   fiber-orientation product `∏ b : Fin 4, boolSign (canonicalBarFiberSigns b)` and the 4-bar
   base-surface orientation product `∏ b : Fin 4, (-boolSign (canonicalBarFiberSigns b))` (under
   3D boundary reversal `δ_b · ε_b = -1`) equal **`-1 : ℤ`**, whereas the 4-bar total 3D boundary
   reversal product `∏ _b : Fin 4, (-1 : ℤ)` equals **`+1 : ℤ`**. -/
theorem unique_bar_fiber_signs_forcing_polygon_monodromy :
    (∀ j : Fin 4, polygonMonodromyParam canonicalBarFiberSigns j = polygonMonodromy j) ∧
      (∀ ε : Fin 4 → Bool,
        (∀ j : Fin 4, polygonMonodromyParam ε j = (1 : Matrix (Fin 2) (Fin 2) ℤ)) ↔
          ε = canonicalBarFiberSigns) ∧
      (∀ j : Fin 4,
        polygonMonodromyParam (fun _ => true) j = -(1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
      (∏ b : Fin 4, (boolSign (canonicalBarFiberSigns b) : ℤ)) = -1 ∧
      (∏ b : Fin 4, -(boolSign (canonicalBarFiberSigns b) : ℤ)) = -1 ∧
      (∏ _b : Fin 4, (-1 : ℤ)) = 1 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro j
    fin_cases j <;> rfl
  · intro ε
    constructor
    · intro hall
      have h0 := hall 0
      have h1 := hall 1
      have h2 := hall 2
      have h3 := hall 3
      revert h0 h1 h2 h3
      rcases hε0 : ε 0 <;> rcases hε1 : ε 1 <;> rcases hε2 : ε 2 <;> rcases hε3 : ε 3
      all_goals
        intro h3 h2 h1 h0
        have heq : ∀ b : Fin 4, ε b =
            (if b = 0 then ε 0 else if b = 1 then ε 1 else if b = 2 then ε 2 else ε 3) := by
          intro b; fin_cases b <;> rfl
        try
          (exfalso
           revert h0 h1 h2 h3
           simp only [polygonMonodromyParam, hε0, hε1, hε2, hε3]
           decide)
        try
          (funext b
           fin_cases b <;> simp [canonicalBarFiberSigns, hε0, hε1, hε2, hε3])
    · rintro rfl j
      rw [show polygonMonodromyParam canonicalBarFiberSigns j = polygonMonodromy j by
        fin_cases j <;> rfl]
      exact polygon_monodromy_trivial j
  · intro j
    fin_cases j <;> decide

end HalfSlotPolygonAndFiberSigns

/-! ## Section 2: Cap-Only `H₁(G_Y; ℤ/2ℤ)` Odd-Cycle Vacuum-Sign Ambiguity vs. `Bar 67` & `C⁰_{YM}` 4D Bar-Parity Rigidity -/

section CapCycleObstructionAndBarRigidity

/-- Explicit slot-incidence expansion table for all `8` seams of `Y = ∂O`: turns every
`∏ ℓ ∈ incidentSlots i` (and `∑ ℓ ∈ incidentSlots i`) into a closed `3`- or `2`-term product. -/
theorem incidentSlots_explicit_sets :
    incidentSlots 0 = ({0, 1, 3} : Finset (Fin 11)) ∧
      incidentSlots 1 = ({4, 6, 7} : Finset (Fin 11)) ∧
      incidentSlots 2 = ({5, 9, 10} : Finset (Fin 11)) ∧
      incidentSlots 3 = ({0, 4, 5} : Finset (Fin 11)) ∧
      incidentSlots 4 = ({6, 8, 9} : Finset (Fin 11)) ∧
      incidentSlots 5 = ({2, 3, 10} : Finset (Fin 11)) ∧
      incidentSlots 6 = ({1, 8} : Finset (Fin 11)) ∧
      incidentSlots 7 = ({2, 7} : Finset (Fin 11)) := by
  decide

theorem prod_incidentSlots_table {M : Type*} [CommMonoid M] (f : Fin 11 → M) :
    (∏ ℓ ∈ incidentSlots 0, f ℓ) = f 0 * f 1 * f 3 ∧
      (∏ ℓ ∈ incidentSlots 1, f ℓ) = f 4 * f 6 * f 7 ∧
      (∏ ℓ ∈ incidentSlots 2, f ℓ) = f 5 * f 9 * f 10 ∧
      (∏ ℓ ∈ incidentSlots 3, f ℓ) = f 0 * f 4 * f 5 ∧
      (∏ ℓ ∈ incidentSlots 4, f ℓ) = f 6 * f 8 * f 9 ∧
      (∏ ℓ ∈ incidentSlots 5, f ℓ) = f 2 * f 3 * f 10 ∧
      (∏ ℓ ∈ incidentSlots 6, f ℓ) = f 1 * f 8 ∧
      (∏ ℓ ∈ incidentSlots 7, f ℓ) = f 2 * f 7 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := incidentSlots_explicit_sets
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; simp [mul_assoc]
  · rw [h1]; simp [mul_assoc]
  · rw [h2]; simp [mul_assoc]
  · rw [h3]; simp [mul_assoc]
  · rw [h4]; simp [mul_assoc]
  · rw [h5]; simp [mul_assoc]
  · rw [h6]; simp
  · rw [h7]; simp

theorem sum_incidentSlots_table {G : Type*} [AddCommMonoid G] (f : Fin 11 → G) :
    (∑ ℓ ∈ incidentSlots 0, f ℓ) = f 0 + f 1 + f 3 ∧
      (∑ ℓ ∈ incidentSlots 1, f ℓ) = f 4 + f 6 + f 7 ∧
      (∑ ℓ ∈ incidentSlots 2, f ℓ) = f 5 + f 9 + f 10 ∧
      (∑ ℓ ∈ incidentSlots 3, f ℓ) = f 0 + f 4 + f 5 ∧
      (∑ ℓ ∈ incidentSlots 4, f ℓ) = f 6 + f 8 + f 9 ∧
      (∑ ℓ ∈ incidentSlots 5, f ℓ) = f 2 + f 3 + f 10 ∧
      (∑ ℓ ∈ incidentSlots 6, f ℓ) = f 1 + f 8 ∧
      (∑ ℓ ∈ incidentSlots 7, f ℓ) = f 2 + f 7 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := incidentSlots_explicit_sets
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; simp [add_assoc]
  · rw [h1]; simp [add_assoc]
  · rw [h2]; simp [add_assoc]
  · rw [h3]; simp [add_assoc]
  · rw [h4]; simp [add_assoc]
  · rw [h5]; simp [add_assoc]
  · rw [h6]; simp
  · rw [h7]; simp

/-- `ℤ/2ℤ`-cycle submodule `H₁(G_Y; ℤ/2ℤ) ≤ (Fin 11 → ZMod 2)` of the `8`-seam × `11`-slot
incidence graph `G_Y` (`∀ i : Fin 8, ∑ ℓ ∈ incidentSlots i, c ℓ = 0`). -/
def SeamGraphCycleSubmodule : Submodule (ZMod 2) (Fin 11 → ZMod 2) where
  carrier := {c | ∀ i : Fin 8, ∑ ℓ ∈ incidentSlots i, c ℓ = 0}
  zero_mem' := fun _ => by simp
  add_mem' {x y} hx hy i := by
    change ∑ ℓ ∈ incidentSlots i, (x ℓ + y ℓ) = 0
    rw [Finset.sum_add_distrib, hx i, hy i, add_zero]
  smul_mem' r {x} hx i := by
    change ∑ ℓ ∈ incidentSlots i, r * x ℓ = 0
    rw [← Finset.mul_sum, hx i, mul_zero]

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  calc
    x = x + (y + y) := by rw [zmod2_add_self, add_zero]
    _ = (x + y) + y := by ring
    _ = y := by rw [h, zero_add]

/-- Explicit spanning-tree cycle-vector map `(Fin 4 → ZMod 2) → (Fin 11 → ZMod 2)` in terms of
the `4` free chord coordinates `(c 1, c 2, c 3, c 9)`. -/
def seamGraphCycleVec (u : Fin 4 → ZMod 2) : Fin 11 → ZMod 2
  | 0 => u 0 + u 2
  | 1 => u 0
  | 2 => u 1
  | 3 => u 2
  | 4 => u 0 + u 1 + u 3
  | 5 => u 1 + u 2 + u 3
  | 6 => u 0 + u 3
  | 7 => u 1
  | 8 => u 0
  | 9 => u 3
  | _ => u 1 + u 2

/-- Spanning-tree chord parameterization `(Fin 4 → ZMod 2) ≃ₗ[ZMod 2] SeamGraphCycleSubmodule`
in terms of the `4` free chord coordinates `(c 1, c 2, c 3, c 9)` (`slots 1, 2` traversing cable
seams `6, 7`, plus `slots 3, 9`). -/
def seamGraphCycleEquiv : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] SeamGraphCycleSubmodule where
  toFun u :=
    ⟨seamGraphCycleVec u, by
      rcases sum_incidentSlots_table (seamGraphCycleVec u) with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
      intro i
      fin_cases i
      · change ∑ ℓ ∈ incidentSlots 0, seamGraphCycleVec u ℓ = 0
        rw [s0]; simp only [seamGraphCycleVec]
        have h : (u 0 + u 2) + u 0 + u 2 = (u 0 + u 0) + (u 2 + u 2) := by ring
        rw [h]; simp [zmod2_add_self]
      · change ∑ ℓ ∈ incidentSlots 1, seamGraphCycleVec u ℓ = 0
        rw [s1]; simp only [seamGraphCycleVec]
        have h : (u 0 + u 1 + u 3) + (u 0 + u 3) + u 1 =
          (u 0 + u 0) + (u 1 + u 1) + (u 3 + u 3) := by ring
        rw [h]; simp [zmod2_add_self]
      · change ∑ ℓ ∈ incidentSlots 2, seamGraphCycleVec u ℓ = 0
        rw [s2]; simp only [seamGraphCycleVec]
        have h : (u 1 + u 2 + u 3) + u 3 + (u 1 + u 2) =
          (u 1 + u 1) + (u 2 + u 2) + (u 3 + u 3) := by ring
        rw [h]; simp [zmod2_add_self]
      · change ∑ ℓ ∈ incidentSlots 3, seamGraphCycleVec u ℓ = 0
        rw [s3]; simp only [seamGraphCycleVec]
        have h : (u 0 + u 2) + (u 0 + u 1 + u 3) + (u 1 + u 2 + u 3) =
          (u 0 + u 0) + (u 1 + u 1) + (u 2 + u 2) + (u 3 + u 3) := by ring
        rw [h]; simp [zmod2_add_self]
      · change ∑ ℓ ∈ incidentSlots 4, seamGraphCycleVec u ℓ = 0
        rw [s4]; simp only [seamGraphCycleVec]
        have h : (u 0 + u 3) + u 0 + u 3 = (u 0 + u 0) + (u 3 + u 3) := by ring
        rw [h]; simp [zmod2_add_self]
      · change ∑ ℓ ∈ incidentSlots 5, seamGraphCycleVec u ℓ = 0
        rw [s5]; simp only [seamGraphCycleVec]
        have h : u 1 + u 2 + (u 1 + u 2) = (u 1 + u 1) + (u 2 + u 2) := by ring
        rw [h]; simp [zmod2_add_self]
      · change ∑ ℓ ∈ incidentSlots 6, seamGraphCycleVec u ℓ = 0
        rw [s6]; simp only [seamGraphCycleVec]; exact zmod2_add_self (u 0)
      · change ∑ ℓ ∈ incidentSlots 7, seamGraphCycleVec u ℓ = 0
        rw [s7]; simp only [seamGraphCycleVec]; exact zmod2_add_self (u 1)⟩
  map_add' u v := by
    apply Subtype.ext; funext ℓ
    change seamGraphCycleVec (u + v) ℓ = seamGraphCycleVec u ℓ + seamGraphCycleVec v ℓ
    fin_cases ℓ <;> (simp [seamGraphCycleVec]; try ring)
  map_smul' r u := by
    apply Subtype.ext; funext ℓ
    change seamGraphCycleVec (r • u) ℓ = r * seamGraphCycleVec u ℓ
    fin_cases ℓ <;> (simp [seamGraphCycleVec]; try ring)
  invFun c := ![c.1 1, c.1 2, c.1 3, c.1 9]
  left_inv u := by
    funext k; fin_cases k <;> rfl
  right_inv c := by
    rcases c with ⟨c, hc⟩
    obtain ⟨s0, s1, s2, _, s4, s5, s6, s7⟩ := sum_incidentSlots_table c
    have hc6 : c 8 = c 1 := (zmod2_eq_of_add_eq_zero ((s6.symm.trans (hc 6)))).symm
    have hc7 : c 7 = c 2 := (zmod2_eq_of_add_eq_zero ((s7.symm.trans (hc 7)))).symm
    have hc0 : c 0 = c 1 + c 3 := by
      have h := s0.symm.trans (hc 0)
      rw [add_assoc] at h
      exact zmod2_eq_of_add_eq_zero h
    have hc10 : c 10 = c 2 + c 3 := by
      have h := s5.symm.trans (hc 5)
      have h' : c 10 + (c 2 + c 3) = 0 := by linear_combination h
      exact zmod2_eq_of_add_eq_zero h'
    have hc6' : c 6 = c 1 + c 9 := by
      have h := s4.symm.trans (hc 4)
      rw [hc6] at h
      have h' : c 6 + (c 1 + c 9) = 0 := by linear_combination h
      exact zmod2_eq_of_add_eq_zero h'
    have hc4 : c 4 = c 1 + c 2 + c 9 := by
      have h := s1.symm.trans (hc 1)
      rw [hc6', hc7] at h
      have h' : c 4 + (c 1 + c 2 + c 9) = 0 := by linear_combination h
      exact zmod2_eq_of_add_eq_zero h'
    have hc5 : c 5 = c 2 + c 3 + c 9 := by
      have h := s2.symm.trans (hc 2)
      rw [hc10] at h
      have h' : c 5 + (c 2 + c 3 + c 9) = 0 := by linear_combination h
      exact zmod2_eq_of_add_eq_zero h'
    apply Subtype.ext; funext ℓ
    change seamGraphCycleVec ![c 1, c 2, c 3, c 9] ℓ = c ℓ
    fin_cases ℓ <;> simp [seamGraphCycleVec, hc0, hc4, hc5, hc6', hc7, hc6, hc10]

/-- **Dimension `4` (`16` Cycles) and Cable-Seam Cycle-Parity Theorem on `G_Y`**:
1. `Module.finrank (ZMod 2) SeamGraphCycleSubmodule = 4` (`16` `ℤ/2ℤ`-cycles on `Y = ∂O`);
2. Every cycle `c ∈ SeamGraphCycleSubmodule` has total slot-length parity
   **`∑ ℓ : Fin 11, c.1 ℓ = c.1 1 + c.1 7`** in `ZMod 2` (determined exclusively by whether `c`
   traverses an odd number of the two cable seams `6` and `7`!), splitting the `16` cycles into
   `8` even-length cycles (`c 1 = c 7`) and `8` odd-length cycles (`c 1 ≠ c 7`). -/
theorem seamGraphCycleSubmodule_finrank_and_cable_parity :
    Module.finrank (ZMod 2) SeamGraphCycleSubmodule = 4 ∧
      (∀ c : SeamGraphCycleSubmodule, (∑ ℓ : Fin 11, c.1 ℓ) = c.1 1 + c.1 7) := by
  refine ⟨?_, ?_⟩
  · rw [← seamGraphCycleEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · intro c
    have hc_eq : c = seamGraphCycleEquiv (seamGraphCycleEquiv.symm c) :=
      (seamGraphCycleEquiv.apply_symm_apply c).symm
    set u := seamGraphCycleEquiv.symm c
    rw [hc_eq]
    change (∑ ℓ : Fin 11, seamGraphCycleVec u ℓ) =
      seamGraphCycleVec u 1 + seamGraphCycleVec u 7
    rw [fin_sum_eleven]
    simp only [seamGraphCycleVec]
    have hrew :
        (u 0 + u 2) + u 0 + u 1 + u 2 + (u 0 + u 1 + u 3) + (u 1 + u 2 + u 3) +
          (u 0 + u 3) + u 1 + u 0 + u 3 + (u 1 + u 2) =
        ((u 0 + u 0) + (u 0 + u 0) + u 0) +
          ((u 1 + u 1) + (u 1 + u 1) + u 1) +
          ((u 2 + u 2) + (u 2 + u 2)) +
          ((u 3 + u 3) + (u 3 + u 3)) := by ring
    rw [hrew, zmod2_add_self, zmod2_add_self, zmod2_add_self, zmod2_add_self]
    simp

/-- Mod-`2` 4D bar-slot parity conservation predicate `C⁰_{YM} mod 2`
(`Reidemeister3AndPantsCurrents.C0_YM`: equal mod-`2` slot parity across `Bar 03: {0, 3, 4}`,
`Bar 12: {5, 6, 9}`, `Bar 45: {2, 8, 10}`, and `Bar 67: {1, 7}`). -/
def isBarParityMatchedMod2 (c : Fin 11 → ZMod 2) : Prop :=
  c 3 = c 0 ∧ c 4 = c 0 ∧
    c 6 = c 5 ∧ c 9 = c 5 ∧
    c 8 = c 2 ∧ c 10 = c 2 ∧
    c 7 = c 1

/-- **Cable-Bar Odd-Cycle Elimination & 4-Bar Cycle Trivialization Theorem**:
1. (**`Bar 67` Alone Kills All `8` Odd Cycles**): any `G_Y`-cycle `c ∈ SeamGraphCycleSubmodule`
   satisfying only the single cable-bar parity match `c.1 7 = c.1 1` has **even length**
   `∑ ℓ : Fin 11, c.1 ℓ = 0`;
2. (**Full 4-Bar Parity Rigidity `H₁(G_Y; ℤ/2ℤ) ∩ (C⁰_{YM} mod 2) = {0}`**): the only
   `c : Fin 11 → ZMod 2` satisfying both `c ∈ SeamGraphCycleSubmodule` and
   `isBarParityMatchedMod2 c` is `c = 0`. -/
theorem cableBar67_kills_odd_cycles_and_fourBars_trivialize_cycles :
    (∀ c : SeamGraphCycleSubmodule, c.1 7 = c.1 1 → (∑ ℓ : Fin 11, c.1 ℓ) = 0) ∧
      (∀ c : Fin 11 → ZMod 2,
        (c ∈ SeamGraphCycleSubmodule ∧ isBarParityMatchedMod2 c) ↔ c = 0) := by
  refine ⟨?_, ?_⟩
  · intro c h67
    rw [seamGraphCycleSubmodule_finrank_and_cable_parity.2 c, h67]
    exact zmod2_add_self (c.1 1)
  · intro c
    constructor
    · rintro ⟨hcyc, h30, h40, h65, h95, h82, h102, h71⟩
      obtain ⟨_, _, s2, s3, _, s5, s6, _⟩ := sum_incidentSlots_table c
      have hc5 : c 5 = 0 := by
        have h := s3.symm.trans (hcyc 3)
        rw [h40, zmod2_add_self, zero_add] at h
        exact h
      have hc2 : c 2 = 0 := by
        have h := s2.symm.trans (hcyc 2)
        rw [h95, h102, hc5, zero_add, zero_add] at h
        exact h
      have hc1 : c 1 = 0 := by
        have h := s6.symm.trans (hcyc 6)
        rw [h82, hc2, add_zero] at h
        exact h
      have hc0 : c 0 = 0 := by
        have h := s5.symm.trans (hcyc 5)
        rw [h30, h102, hc2, zero_add, add_zero] at h
        exact h
      funext ℓ
      fin_cases ℓ <;> simp [hc0, hc1, hc2, hc5, h30, h40, h65, h95, h82, h102, h71]
    · rintro rfl
      exact ⟨SeamGraphCycleSubmodule.zero_mem, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Unit `±1 ∈ Aˣ` (`true ↦ +1`, `false ↦ -1`; note our convention here uses `false` for untouched
slots and `true` for `-1`-flipped cycle slots so `false ↦ 1`, `true ↦ -1`). -/
def cycleFlipUnit {A : Type*} [CommRing A] (flip : Bool) : Aˣ :=
  if flip then -1 else 1

@[simp]
private theorem cycleFlipUnit_val {A : Type*} [CommRing A] (flip : Bool) :
    (↑(cycleFlipUnit flip : Aˣ) : A) = if flip then -1 else 1 := by
  cases flip <;> rfl

@[simp]
private theorem cycleFlipUnit_inv_val {A : Type*} [CommRing A] (flip : Bool) :
    (↑((cycleFlipUnit flip : Aˣ)⁻¹) : A) = if flip then -1 else 1 := by
  cases flip <;> simp [cycleFlipUnit]

/-- Twist an `11`-slot unit tuple `t : Fin 11 → Aˣ` by `-1` along a boolean slot-subset
`flip : Fin 11 → Bool`. -/
def twistSlotsByFlip {A : Type*} [CommRing A] (t : Fin 11 → Aˣ) (flip : Fin 11 → Bool)
    (ℓ : Fin 11) : Aˣ :=
  cycleFlipUnit (flip ℓ) * t ℓ

/-- Explicit odd `5`-cycle `{0, 1, 4, 6, 8}` on `G_Y` (traversing seams `3 - 0 - 6 - 4 - 1 - 3`,
with even degree `2` at those `5` seams and degree `0` at seams `2, 5, 7`). -/
def oddFiveCycleFlip : Fin 11 → Bool
  | 0 => true
  | 1 => true
  | 4 => true
  | 6 => true
  | 8 => true
  | _ => false

/-- **General `-1` Seam-Volume Collapse Lemma for `allPlusHorizontalSubmodule`**:
over *any* `[CommRing k] [CommRing A] [Algebra k A]` with `(2 : A) * half = 1` and `0 < m`, if
recipient `0` evaluates `seamSignInvolution (cablePairSeamLift (b 0) ε) (t 0) = -1` on both cable
branches `ε : Bool`, then `allPlusHorizontalSubmodule h2 dA m s b t = ⊥`. -/
theorem allPlusHorizontalSubmodule_eq_bot_of_neg_involution
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[k] (ι → A)) {m : ℕ} (hm : 0 < m) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ)
    (hneg : ∀ ε : Bool,
      seamSignInvolution (cablePairSeamLift (b ⟨0, hm⟩) ε) (t ⟨0, hm⟩) = -1) :
    allPlusHorizontalSubmodule (k := k) h2 dA m s b t = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  let r₀ : Fin m := ⟨0, hm⟩
  have hr₀ : cableSeamVolumeOp (k := k) h2 m s b t r₀ w = -w := by
    let Φ := multiRecipientCableSignLinearEquiv (k := k) h2 m s
    apply Φ.injective
    change Φ (Φ.symm (profileSeamVolumeOp b t r₀ (Φ w))) = Φ (-w)
    rw [Φ.apply_symm_apply, map_neg]
    funext ε
    change seamSignInvolution (cablePairSeamLift (b r₀) (ε r₀)) (t r₀) * Φ w ε = -(Φ w ε)
    rw [hneg (ε r₀), neg_one_mul]
  have hfix : cableSeamVolumeOp (k := k) h2 m s b t r₀ w = w := hw.2 r₀
  have hneg_eq : -w = w := hr₀.symm.trans hfix
  ext μ
  have hμ : -(w.coeff μ) = w.coeff μ := congrFun (congrArg MultiRecipientCable.coeff hneg_eq) μ
  have h2z : (2 : A) * w.coeff μ = 0 := by linear_combination -hμ
  calc
    w.coeff μ = (2 * half) * w.coeff μ := by rw [h2, one_mul]
    _ = half * ((2 : A) * w.coeff μ) := by ring
    _ = 0 := by rw [h2z, mul_zero]

theorem oddFiveCycleFlip_preserves_squares_and_negates_involution
    {A : Type*} [CommRing A] (b : Fin 8 → A) (t : Fin 11 → Aˣ) :
    (∀ i : Fin 8,
      (∏ ℓ ∈ incidentSlots i, (↑(twistSlotsByFlip t oddFiveCycleFlip ℓ) : A)) =
        ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A)) ∧
    seamSignInvolution b (twistSlotsByFlip t oddFiveCycleFlip) = -seamSignInvolution b t := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ :=
      prod_incidentSlots_table (fun ℓ => (↑(twistSlotsByFlip t oddFiveCycleFlip ℓ) : A))
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ :=
      prod_incidentSlots_table (fun ℓ => (↑(t ℓ) : A))
    intro i
    fin_cases i
    · exact p0.trans (by simp [q0, twistSlotsByFlip, oddFiveCycleFlip])
    · exact p1.trans (by simp [q1, twistSlotsByFlip, oddFiveCycleFlip])
    · exact p2.trans (by simp [q2, twistSlotsByFlip, oddFiveCycleFlip])
    · exact p3.trans (by simp [q3, twistSlotsByFlip, oddFiveCycleFlip])
    · exact p4.trans (by simp [q4, twistSlotsByFlip, oddFiveCycleFlip])
    · exact p5.trans (by simp [q5, twistSlotsByFlip, oddFiveCycleFlip])
    · exact p6.trans (by simp [q6, twistSlotsByFlip, oddFiveCycleFlip])
    · exact p7.trans (by simp [q7, twistSlotsByFlip, oddFiveCycleFlip])
  · unfold seamSignInvolution
    have hden : (∏ ℓ : Fin 11, (↑((twistSlotsByFlip t oddFiveCycleFlip ℓ)⁻¹) : A)) =
        -(∏ ℓ : Fin 11, (↑((t ℓ)⁻¹) : A)) := by
      have hfactor : ∀ ℓ : Fin 11,
          (↑((twistSlotsByFlip t oddFiveCycleFlip ℓ)⁻¹) : A) =
            (↑((cycleFlipUnit (oddFiveCycleFlip ℓ) : Aˣ)⁻¹) : A) * (↑((t ℓ)⁻¹) : A) := by
        intro ℓ; dsimp only [twistSlotsByFlip]; rw [mul_inv_rev, Units.val_mul, mul_comm]
      simp_rw [hfactor]; rw [Finset.prod_mul_distrib]
      have h5 : (∏ ℓ : Fin 11, (↑((cycleFlipUnit (oddFiveCycleFlip ℓ) : Aˣ)⁻¹) : A)) = -1 := by
        rw [fin_prod_eleven]; simp [oddFiveCycleFlip]
      rw [h5, neg_one_mul]
    rw [hden]; ring

/-- **Cap-Only Odd-Cycle Vacuum-Sign Flip & Concrete Bar-`45` Collapse Theorem**:
1. Twisting **any** calibrated `(b, t)` (`∀ i, (b i)^2 = ∏_{ℓ ∈ inc(i)} t ℓ` and `∏ b = ∏ t`)
   along `oddFiveCycleFlip` (`{0, 1, 4, 6, 8}`) keeps **all `8` local quadratic seam-slot equations
   identically satisfied with the exact same `b`**, yet **negates `seamSignInvolution`** from `+1`
   to **`-1`**!
2. On the concrete characteristic-zero bivariate Bar-`45` cover (`m > 0`), replacing a calibrated
   slot tuple `t` by `fun r => twistSlotsByFlip (t r) oddFiveCycleFlip` (with **unchanged `b`**!)
   collapses `allPlusHorizontalSubmodule` from `Module.finrank k = 2 ^ m` down to **`⊥` (`0`)**,
   proving that the local seam-slot algebra of `Y = ∂O` alone cannot calibrate the `+1` vacuum sign
   without the 4D exterior bars. -/
theorem cap_only_odd_cycle_preserves_squares_flips_seamSignInvolution :
    (∀ {A : Type*} [CommRing A] (b : Fin 8 → A) (t : Fin 11 → Aˣ),
      (∀ i : Fin 8, (b i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A)) →
      (let t' := twistSlotsByFlip t oddFiveCycleFlip
       (∀ i : Fin 8, (b i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t' ℓ) : A)) ∧
         seamSignInvolution b t' = -seamSignInvolution b t ∧
         ((∏ i : Fin 8, b i) = (∏ ℓ : Fin 11, (↑(t ℓ) : A)) →
           seamSignInvolution b t' = -1))) ∧
    (∀ {k : Type*} [Field k] [CharZero k] {m : ℕ} (_hm : 0 < m),
      let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
      let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45
      let half45 : A45 := QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k))
      let dBar45 := scaledQuadCoverFirstJetDifferential (k := k) (MvPolynomial.C (2⁻¹ : k)) F45
        (fun i : Fin 2 => (MvPolynomial.pderiv i).toLinearMap)
      ∀ (h2 : (2 : A45) * half45 = 1) (s : Fin m → A45ˣ)
        (b : Fin m → Fin 8 → A45) (t : Fin m → Fin 11 → A45ˣ),
        (∀ (r : Fin m) (i : Fin 8),
          (b r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A45)) →
        (∀ r : Fin m, (∏ i : Fin 8, b r i) = (∏ ℓ : Fin 11, (↑(t r ℓ) : A45))) →
        allPlusHorizontalSubmodule (k := k) h2 dBar45 m s b
          (fun r => twistSlotsByFlip (t r) oddFiveCycleFlip) = ⊥) := by
  refine ⟨?_, ?_⟩
  · intro A _ b t hb_sq
    obtain ⟨hinc, hinv⟩ := oddFiveCycleFlip_preserves_squares_and_negates_involution b t
    refine ⟨fun i => (hb_sq i).trans (hinc i).symm, hinv, fun hcal => ?_⟩
    rw [hinv, (seam_volume_operator_sq_and_positive_eigenvalue b t hb_sq).2 hcal]
  · intro k _ _ m hm F45 A45 half45 dBar45 h2 s b t hb_sq hcal
    refine allPlusHorizontalSubmodule_eq_bot_of_neg_involution h2 dBar45 hm s b
      (fun r => twistSlotsByFlip (t r) oddFiveCycleFlip) (fun ε => ?_)
    have hinv := (oddFiveCycleFlip_preserves_squares_and_negates_involution
      (cablePairSeamLift (b ⟨0, hm⟩) ε) (t ⟨0, hm⟩)).2
    have hpos : seamSignInvolution (cablePairSeamLift (b ⟨0, hm⟩) ε) (t ⟨0, hm⟩) = 1 :=
      (seam_single_flip_vs_cable_pair_allPlus_invariance.2 b t hb_sq hcal (fun _ => ε) ⟨0, hm⟩).2.2
    rw [hinv, hpos]

end CapCycleObstructionAndBarRigidity

/-! ## Section 3: 4D Handlebody + 4-Polygon Exterior Seam Calibration Dichotomy (`SL₂` Trace Evenness `+1` vs. Orientation-Odd `-1`) & Fundamental-Cycle Poincaré–Lefschetz Lift Vanishing -/

section ExteriorHandlebodyCalibrationDichotomy

/-- Explicit `2 × 2` adjugate inverse `!![g 1 1, -g 0 1; -g 1 0, g 0 0]` for `det g = 1`. -/
def sl2AdjugateInv {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![g 1 1, -g 0 1; -g 1 0, g 0 0]

/-- **`SL₂` Inverse-Trace Evenness & Pair-of-Pants Determinant-One Lift Cancellation
(Ren Lemma 4.5, Lemma 7.9, Lemma 7.15 Step 5, & Lemma 13.8 Step 1)**:
over *every* commutative ring `R`:
1. Every `g : Matrix (Fin 2) (Fin 2) R` with `g.det = 1` has exact two-sided inverse
   `g⁻¹ = sl2AdjugateInv g` satisfying **`Matrix.trace g⁻¹ = +Matrix.trace g`** (reversing circle
   fiber orientation `x_i ↦ -x_j`, which replaces holonomy `g` by `g⁻¹`, is **even** on `SL₂`
   traces!);
2. Negating an `SL₂` lift `g ↦ -g` preserves the paired-sweep squared trace
   `(Matrix.trace (-g)) ^ 2 = (Matrix.trace g) ^ 2`;
3. Across all three cuffs `(g₁, g₂, g₁ g₂)` of a pair of pants, changing the two independent
   determinant-one cuff sign lifts `(g₁, g₂) ↦ (s₁ g₁, s₂ g₂)` (`s₁² = 1`, `s₂² = 1`, so
   `(s₁ g₁)(s₂ g₂) = (s₁ s₂)(g₁ g₂)`) leaves the seam signed-trace product
   `θ_U = tr(g₁) · tr(g₂) · tr(g₁ g₂)` **identically invariant**:
   `(s₁ * p) * (s₂ * r) * ((s₁ * s₂) * w) = p * r * w`. -/
theorem sl2_adjugate_inv_trace_even_and_pants_lift_cancel {R : Type*} [CommRing R] :
    (∀ g : Matrix (Fin 2) (Fin 2) R, g.det = 1 →
      g * sl2AdjugateInv g = 1 ∧
        sl2AdjugateInv g * g = 1 ∧
        Matrix.trace (sl2AdjugateInv g) = Matrix.trace g ∧
        (Matrix.trace (-g)) ^ 2 = (Matrix.trace g) ^ 2) ∧
    (∀ (p r w s₁ s₂ : R), s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      (s₁ * p) * (s₂ * r) * ((s₁ * s₂) * w) = p * r * w) := by
  refine ⟨?_, ?_⟩
  · intro g hdet
    rw [Matrix.det_fin_two] at hdet
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2AdjugateInv, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet
      · ring
      · ring
      · linear_combination hdet
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2AdjugateInv, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet
      · ring
      · ring
      · linear_combination hdet
    · simp [sl2AdjugateInv, Matrix.trace, Matrix.diag, Fin.sum_univ_two, add_comm]
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  · intro p r w s₁ s₂ hs₁ hs₂
    linear_combination (p * r * w * s₂ ^ 2) * hs₁ + (p * r * w) * hs₂

/-- Exterior 11-slot unit tuple `t ℓ := (η ℓ)² · T (slotPolygon ℓ)` generated by the `4` polygon
`T² × D²` cap squared-trace units `T : Fin 4 → Aˣ` and arbitrary `11`-slot gauge units
`η : Fin 11 → Aˣ`. -/
def exteriorSlotUnits {A : Type*} [CommRing A]
    (T : Fin 4 → Aˣ) (η : Fin 11 → Aˣ) (ℓ : Fin 11) : Aˣ :=
  (η ℓ) ^ 2 * T (slotPolygon ℓ)

/-- Product `E_i := ∏_{ℓ ∈ incidentSlots i} η_ℓ` of incident slot-gauge units at seam `i ∈ Fin 8`. -/
def seamSlotGaugeFactor {A : Type*} [CommRing A] (η : Fin 11 → Aˣ) (i : Fin 8) : A :=
  ∏ ℓ ∈ incidentSlots i, (↑(η ℓ) : A)

/-- Explicit `8`-seam tuple `θ : Fin 8 → A` induced on `Y = -∂Z` by the 4-bar + 4-polygon 4D
exterior handlebody `Z` (`Bar 03, Bar 12, Bar 45` matching chart of Ren Lemma 4.2(2) + `Bar 67`
cable vacuum of Lemma 7.15), incorporating:
* arbitrary 4-polygon cap units `T : Fin 4 → Aˣ` (`c03² = T 0`, `c12² = T 1`, `c45² = T 3`,
  `θc² = T 0 · T 2`, **without** requiring `T 0..T 3` themselves to have square roots in `A`),
* arbitrary 11-slot gauge units `η : Fin 11 → Aˣ`,
* arbitrary per-bar root-sheet choices `sheet : Fin 4 → Bool` (`2^4 = 16` choices of
  `(±c03, ±c12, ±c45, ±θc)`), and
* fiber-inversion character `χ_neg : Bool` (`boolSign χ_neg ∈ {+1, -1}` acting on the three
  fiber-reversing bars `Bar 12, Bar 45, Bar 67` where `canonicalBarFiberSigns = (+1, -1, -1, -1)`
  has `-1`). -/
def exteriorHandlebodySeamTuple {A : Type*} [CommRing A]
    (T : Fin 4 → Aˣ) (η : Fin 11 → Aˣ)
    (c03 c12 c45 θc : A) (sheet : Fin 4 → Bool) (χ_neg : Bool) : Fin 8 → A
  | 0 => (boolSign (sheet 0) : A) * seamSlotGaugeFactor η 0 * (↑(T 0) : A) * c03
  | 1 => (boolSign (sheet 1) : A) * seamSlotGaugeFactor η 1 * (↑(T 2) : A) * c12
  | 2 => (boolSign χ_neg : A) * (boolSign (sheet 1) : A) *
            seamSlotGaugeFactor η 2 * (↑(T 3) : A) * c12
  | 3 => (boolSign (sheet 0) : A) * seamSlotGaugeFactor η 3 * (↑(T 1) : A) * c03
  | 4 => (boolSign (sheet 2) : A) * seamSlotGaugeFactor η 4 * (↑(T 2) : A) * c45
  | 5 => (boolSign χ_neg : A) * (boolSign (sheet 2) : A) *
            seamSlotGaugeFactor η 5 * (↑(T 0) : A) * c45
  | 6 => (boolSign (sheet 3) : A) * seamSlotGaugeFactor η 6 * θc
  | 7 => (boolSign χ_neg : A) * (boolSign (sheet 3) : A) * seamSlotGaugeFactor η 7 * θc

/-- **Universal Quadratic Compatibility & Gauge/Root Cancellation Lemma for
`exteriorHandlebodySeamTuple`**:
over *every* commutative ring `A` (at any universe), all `8` local quadratic seam-slot equations
hold and all `11` slot gauge units `η`, all `4` polygon units `T`, and all `16` bar root sheets
cancel to `seamSignInvolution θ (exteriorSlotUnits T η) = boolSign χ_neg`. -/
theorem exteriorHandlebodySeamTuple_calibration {A : Type*} [CommRing A]
    (T : Fin 4 → Aˣ) (η : Fin 11 → Aˣ) (c03 c12 c45 θc : A)
    (hc03 : c03 ^ 2 = (↑(T 0) : A))
    (hc12 : c12 ^ 2 = (↑(T 1) : A))
    (hc45 : c45 ^ 2 = (↑(T 3) : A))
    (hθc : θc ^ 2 = (↑(T 0) : A) * (↑(T 2) : A))
    (sheet : Fin 4 → Bool) (χ_neg : Bool) :
    let θ := exteriorHandlebodySeamTuple T η c03 c12 c45 θc sheet χ_neg
    let t := exteriorSlotUnits T η
    (∀ i : Fin 8, (θ i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A)) ∧
      (∏ i : Fin 8, θ i) = (boolSign χ_neg : A) * (∏ ℓ : Fin 11, (↑(t ℓ) : A)) ∧
      seamSignInvolution θ t = (boolSign χ_neg : A) := by
  intro θ t
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
    prod_incidentSlots_table (fun ℓ => (↑(η ℓ) : A))
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ :=
    prod_incidentSlots_table (fun ℓ => (↑(t ℓ) : A))
  have hs0 : (boolSign (sheet 0) : A) ^ 2 = 1 := boolSign_sq (sheet 0)
  have hs1 : (boolSign (sheet 1) : A) ^ 2 = 1 := boolSign_sq (sheet 1)
  have hs2 : (boolSign (sheet 2) : A) ^ 2 = 1 := boolSign_sq (sheet 2)
  have hs3 : (boolSign (sheet 3) : A) ^ 2 = 1 := boolSign_sq (sheet 3)
  have hχ : (boolSign χ_neg : A) ^ 2 = 1 := boolSign_sq χ_neg
  have htv : ∀ ℓ : Fin 11, (↑(t ℓ) : A) = (↑(η ℓ) : A) ^ 2 * (↑(T (slotPolygon ℓ)) : A) := by
    intro ℓ; simp [t, exteriorSlotUnits]
  have hsq : ∀ i : Fin 8, (θ i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A) := by
    intro i
    fin_cases i
    · change (θ 0) ^ 2 = ∏ ℓ ∈ incidentSlots 0, (↑(t ℓ) : A)
      dsimp only [θ, exteriorHandlebodySeamTuple, seamSlotGaugeFactor]
      rw [e0, t0, htv 0, htv 1, htv 3]; dsimp only [slotPolygon]
      calc
        ((boolSign (sheet 0) : A) * ((↑(η 0) : A) * ↑(η 1) * ↑(η 3)) * ↑(T 0) * c03) ^ 2
          = (boolSign (sheet 0) : A) ^ 2 *
              ((↑(η 0) : A) ^ 2 * (↑(η 1) : A) ^ 2 * (↑(η 3) : A) ^ 2) *
              (↑(T 0) : A) ^ 2 * c03 ^ 2 := by ring
        _ = ((↑(η 0) : A) ^ 2 * ↑(T 0)) * ((↑(η 1) : A) ^ 2 * ↑(T 0)) *
              ((↑(η 3) : A) ^ 2 * ↑(T 0)) := by rw [hs0, hc03]; ring
    · change (θ 1) ^ 2 = ∏ ℓ ∈ incidentSlots 1, (↑(t ℓ) : A)
      dsimp only [θ, exteriorHandlebodySeamTuple, seamSlotGaugeFactor]
      rw [e1, t1, htv 4, htv 6, htv 7]; dsimp only [slotPolygon]
      calc
        ((boolSign (sheet 1) : A) * ((↑(η 4) : A) * ↑(η 6) * ↑(η 7)) * ↑(T 2) * c12) ^ 2
          = (boolSign (sheet 1) : A) ^ 2 *
              ((↑(η 4) : A) ^ 2 * (↑(η 6) : A) ^ 2 * (↑(η 7) : A) ^ 2) *
              (↑(T 2) : A) ^ 2 * c12 ^ 2 := by ring
        _ = ((↑(η 4) : A) ^ 2 * ↑(T 1)) * ((↑(η 6) : A) ^ 2 * ↑(T 2)) *
              ((↑(η 7) : A) ^ 2 * ↑(T 2)) := by rw [hs1, hc12]; ring
    · change (θ 2) ^ 2 = ∏ ℓ ∈ incidentSlots 2, (↑(t ℓ) : A)
      dsimp only [θ, exteriorHandlebodySeamTuple, seamSlotGaugeFactor]
      rw [e2, t2, htv 5, htv 9, htv 10]; dsimp only [slotPolygon]
      calc
        ((boolSign χ_neg : A) * (boolSign (sheet 1) : A) *
            ((↑(η 5) : A) * ↑(η 9) * ↑(η 10)) * ↑(T 3) * c12) ^ 2
          = (boolSign χ_neg : A) ^ 2 * (boolSign (sheet 1) : A) ^ 2 *
              ((↑(η 5) : A) ^ 2 * (↑(η 9) : A) ^ 2 * (↑(η 10) : A) ^ 2) *
              (↑(T 3) : A) ^ 2 * c12 ^ 2 := by ring
        _ = ((↑(η 5) : A) ^ 2 * ↑(T 1)) * ((↑(η 9) : A) ^ 2 * ↑(T 3)) *
              ((↑(η 10) : A) ^ 2 * ↑(T 3)) := by rw [hχ, hs1, hc12]; ring
    · change (θ 3) ^ 2 = ∏ ℓ ∈ incidentSlots 3, (↑(t ℓ) : A)
      dsimp only [θ, exteriorHandlebodySeamTuple, seamSlotGaugeFactor]
      rw [e3, t3, htv 0, htv 4, htv 5]; dsimp only [slotPolygon]
      calc
        ((boolSign (sheet 0) : A) * ((↑(η 0) : A) * ↑(η 4) * ↑(η 5)) * ↑(T 1) * c03) ^ 2
          = (boolSign (sheet 0) : A) ^ 2 *
              ((↑(η 0) : A) ^ 2 * (↑(η 4) : A) ^ 2 * (↑(η 5) : A) ^ 2) *
              (↑(T 1) : A) ^ 2 * c03 ^ 2 := by ring
        _ = ((↑(η 0) : A) ^ 2 * ↑(T 0)) * ((↑(η 4) : A) ^ 2 * ↑(T 1)) *
              ((↑(η 5) : A) ^ 2 * ↑(T 1)) := by rw [hs0, hc03]; ring
    · change (θ 4) ^ 2 = ∏ ℓ ∈ incidentSlots 4, (↑(t ℓ) : A)
      dsimp only [θ, exteriorHandlebodySeamTuple, seamSlotGaugeFactor]
      rw [e4, t4, htv 6, htv 8, htv 9]; dsimp only [slotPolygon]
      calc
        ((boolSign (sheet 2) : A) * ((↑(η 6) : A) * ↑(η 8) * ↑(η 9)) * ↑(T 2) * c45) ^ 2
          = (boolSign (sheet 2) : A) ^ 2 *
              ((↑(η 6) : A) ^ 2 * (↑(η 8) : A) ^ 2 * (↑(η 9) : A) ^ 2) *
              (↑(T 2) : A) ^ 2 * c45 ^ 2 := by ring
        _ = ((↑(η 6) : A) ^ 2 * ↑(T 2)) * ((↑(η 8) : A) ^ 2 * ↑(T 2)) *
              ((↑(η 9) : A) ^ 2 * ↑(T 3)) := by rw [hs2, hc45]; ring
    · change (θ 5) ^ 2 = ∏ ℓ ∈ incidentSlots 5, (↑(t ℓ) : A)
      dsimp only [θ, exteriorHandlebodySeamTuple, seamSlotGaugeFactor]
      rw [e5, t5, htv 2, htv 3, htv 10]; dsimp only [slotPolygon]
      calc
        ((boolSign χ_neg : A) * (boolSign (sheet 2) : A) *
            ((↑(η 2) : A) * ↑(η 3) * ↑(η 10)) * ↑(T 0) * c45) ^ 2
          = (boolSign χ_neg : A) ^ 2 * (boolSign (sheet 2) : A) ^ 2 *
              ((↑(η 2) : A) ^ 2 * (↑(η 3) : A) ^ 2 * (↑(η 10) : A) ^ 2) *
              (↑(T 0) : A) ^ 2 * c45 ^ 2 := by ring
        _ = ((↑(η 2) : A) ^ 2 * ↑(T 0)) * ((↑(η 3) : A) ^ 2 * ↑(T 0)) *
              ((↑(η 10) : A) ^ 2 * ↑(T 3)) := by rw [hχ, hs2, hc45]; ring
    · change (θ 6) ^ 2 = ∏ ℓ ∈ incidentSlots 6, (↑(t ℓ) : A)
      dsimp only [θ, exteriorHandlebodySeamTuple, seamSlotGaugeFactor]
      rw [e6, t6, htv 1, htv 8]; dsimp only [slotPolygon]
      calc
        ((boolSign (sheet 3) : A) * ((↑(η 1) : A) * ↑(η 8)) * θc) ^ 2
          = (boolSign (sheet 3) : A) ^ 2 * ((↑(η 1) : A) ^ 2 * (↑(η 8) : A) ^ 2) * θc ^ 2 := by
              ring
        _ = ((↑(η 1) : A) ^ 2 * ↑(T 0)) * ((↑(η 8) : A) ^ 2 * ↑(T 2)) := by
              rw [hs3, hθc]; ring
    · change (θ 7) ^ 2 = ∏ ℓ ∈ incidentSlots 7, (↑(t ℓ) : A)
      dsimp only [θ, exteriorHandlebodySeamTuple, seamSlotGaugeFactor]
      rw [e7, t7, htv 2, htv 7]; dsimp only [slotPolygon]
      calc
        ((boolSign χ_neg : A) * (boolSign (sheet 3) : A) * ((↑(η 2) : A) * ↑(η 7)) * θc) ^ 2
          = (boolSign χ_neg : A) ^ 2 * (boolSign (sheet 3) : A) ^ 2 *
              ((↑(η 2) : A) ^ 2 * (↑(η 7) : A) ^ 2) * θc ^ 2 := by ring
        _ = ((↑(η 2) : A) ^ 2 * ↑(T 0)) * ((↑(η 7) : A) ^ 2 * ↑(T 2)) := by
              rw [hχ, hs3, hθc]; ring
  have hprod_E : (∏ i : Fin 8, seamSlotGaugeFactor η i) =
      ∏ ℓ : Fin 11, (↑(η ℓ) : A) ^ 2 :=
    prod_seams_prod_incidentSlots_eq_sq (fun ℓ => (↑(η ℓ) : A))
  have hprod_θ : (∏ i : Fin 8, θ i) =
      (boolSign χ_neg : A) * (∏ ℓ : Fin 11, (↑(t ℓ) : A)) := by
    have hE8 : seamSlotGaugeFactor η 0 * seamSlotGaugeFactor η 1 *
        seamSlotGaugeFactor η 2 * seamSlotGaugeFactor η 3 *
        seamSlotGaugeFactor η 4 * seamSlotGaugeFactor η 5 *
        seamSlotGaugeFactor η 6 * seamSlotGaugeFactor η 7 =
        ∏ ℓ : Fin 11, (↑(η ℓ) : A) ^ 2 := by
      simpa [Fin.prod_univ_eight, mul_assoc] using hprod_E
    rw [Fin.prod_univ_eight]
    dsimp only [θ, exteriorHandlebodySeamTuple]
    have hrearr :
        ((boolSign (sheet 0) : A) * seamSlotGaugeFactor η 0 * ↑(T 0) * c03) *
          ((boolSign (sheet 1) : A) * seamSlotGaugeFactor η 1 * ↑(T 2) * c12) *
          ((boolSign χ_neg : A) * (boolSign (sheet 1) : A) *
            seamSlotGaugeFactor η 2 * ↑(T 3) * c12) *
          ((boolSign (sheet 0) : A) * seamSlotGaugeFactor η 3 * ↑(T 1) * c03) *
          ((boolSign (sheet 2) : A) * seamSlotGaugeFactor η 4 * ↑(T 2) * c45) *
          ((boolSign χ_neg : A) * (boolSign (sheet 2) : A) *
            seamSlotGaugeFactor η 5 * ↑(T 0) * c45) *
          ((boolSign (sheet 3) : A) * seamSlotGaugeFactor η 6 * θc) *
          ((boolSign χ_neg : A) * (boolSign (sheet 3) : A) * seamSlotGaugeFactor η 7 * θc)
        = (boolSign χ_neg : A) * (boolSign χ_neg : A) ^ 2 *
            ((boolSign (sheet 0) : A) ^ 2 * (boolSign (sheet 1) : A) ^ 2 *
              (boolSign (sheet 2) : A) ^ 2 * (boolSign (sheet 3) : A) ^ 2) *
            (seamSlotGaugeFactor η 0 * seamSlotGaugeFactor η 1 *
              seamSlotGaugeFactor η 2 * seamSlotGaugeFactor η 3 *
              seamSlotGaugeFactor η 4 * seamSlotGaugeFactor η 5 *
              seamSlotGaugeFactor η 6 * seamSlotGaugeFactor η 7) *
            ((↑(T 0) : A) ^ 2 * ↑(T 1) * (↑(T 2) : A) ^ 2 * ↑(T 3) *
              c03 ^ 2 * c12 ^ 2 * c45 ^ 2 * θc ^ 2) := by ring
    rw [hrearr, hχ, hs0, hs1, hs2, hs3, hE8, hc03, hc12, hc45, hθc]
    rw [fin_prod_eleven, fin_prod_eleven]
    simp only [htv, slotPolygon, Fin.isValue]
    ring
  have hinv : seamSignInvolution θ t = (boolSign χ_neg : A) := by
    unfold seamSignInvolution
    rw [hprod_θ, mul_assoc]
    have hcancel : (∏ ℓ : Fin 11, (↑(t ℓ) : A)) * (∏ ℓ : Fin 11, (↑((t ℓ)⁻¹) : A)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun ℓ _ => ?_)
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hcancel, mul_one]
  exact ⟨hsq, hprod_θ, hinv⟩

theorem exterior_handlebody_polygon_seam_calibration_dichotomy :
    (∀ {A : Type*} [CommRing A]
      (T : Fin 4 → Aˣ) (η : Fin 11 → Aˣ) (c03 c12 c45 θc : A)
      (_hc03 : c03 ^ 2 = (↑(T 0) : A))
      (_hc12 : c12 ^ 2 = (↑(T 1) : A))
      (_hc45 : c45 ^ 2 = (↑(T 3) : A))
      (_hθc : θc ^ 2 = (↑(T 0) : A) * (↑(T 2) : A))
      (sheet : Fin 4 → Bool) (χ_neg : Bool),
      let θ := exteriorHandlebodySeamTuple T η c03 c12 c45 θc sheet χ_neg
      let t := exteriorSlotUnits T η
      (∀ i : Fin 8, (θ i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A)) ∧
        (∏ i : Fin 8, θ i) = (boolSign χ_neg : A) * (∏ ℓ : Fin 11, (↑(t ℓ) : A)) ∧
        seamSignInvolution θ t = (boolSign χ_neg : A)) ∧
    (∀ {k : Type*} [Field k] [CharZero k]
      (_hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ),
      let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
      let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45
      let half45 : A45 := QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k))
      let dBar45 := scaledQuadCoverFirstJetDifferential (k := k) (MvPolynomial.C (2⁻¹ : k)) F45
        (fun i : Fin 2 => (MvPolynomial.pderiv i).toLinearMap)
      ∀ (h2 : (2 : A45) * half45 = 1) (s : Fin m → A45ˣ)
        (T : Fin m → Fin 4 → A45ˣ) (η : Fin m → Fin 11 → A45ˣ)
        (c03 c12 c45 θc : Fin m → A45)
        (_hc03 : ∀ r, (c03 r) ^ 2 = (↑(T r 0) : A45))
        (_hc12 : ∀ r, (c12 r) ^ 2 = (↑(T r 1) : A45))
        (_hc45 : ∀ r, (c45 r) ^ 2 = (↑(T r 3) : A45))
        (_hθc : ∀ r, (θc r) ^ 2 = (↑(T r 0) : A45) * (↑(T r 2) : A45))
        (sheet : Fin m → Fin 4 → Bool),
        Module.finrank k (allPlusHorizontalSubmodule (k := k) h2 dBar45 m s
          (fun r => exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
            (sheet r) true)
          (fun r => exteriorSlotUnits (T r) (η r))) = 2 ^ m ∧
        (0 < m →
          allPlusHorizontalSubmodule (k := k) h2 dBar45 m s
            (fun r => exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
              (sheet r) false)
            (fun r => exteriorSlotUnits (T r) (η r)) = ⊥)) := by
  refine ⟨fun T η c03 c12 c45 θc hc03 hc12 hc45 hθc sheet χ_neg =>
    exteriorHandlebodySeamTuple_calibration T η c03 c12 c45 θc hc03 hc12 hc45 hθc sheet χ_neg, ?_⟩
  intro k _ _ hquad m F45 A45 half45 dBar45 h2 s T η c03 c12 c45 θc hc03 hc12 hc45 hθc sheet
  refine ⟨?_, ?_⟩
  · have htrue := fun r : Fin m =>
      exteriorHandlebodySeamTuple_calibration (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
        (hc03 r) (hc12 r) (hc45 r) (hθc r) (sheet r) true
    have hb_sq : ∀ (r : Fin m) (i : Fin 8),
        (exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
          (sheet r) true i) ^ 2 =
        ∏ ℓ ∈ incidentSlots i, (↑(exteriorSlotUnits (T r) (η r) ℓ) : A45) :=
      fun r => (htrue r).1
    have hcal : ∀ r : Fin m,
        (∏ i : Fin 8, exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
          (sheet r) true i) =
        (∏ ℓ : Fin 11, (↑(exteriorSlotUnits (T r) (η r) ℓ) : A45)) := by
      intro r
      have h := (htrue r).2.1
      simpa [boolSign] using h
    exact ((allPlusHorizontalSubmodule_calibrated_finrank_vs_unpaired_bot hquad m).1
      h2 s _ _ hb_sq hcal).2
  · intro hm
    let r₀ : Fin m := ⟨0, hm⟩
    let θ_odd := fun r : Fin m =>
      exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r) (sheet r) false
    let t_ext := fun r : Fin m => exteriorSlotUnits (T r) (η r)
    refine allPlusHorizontalSubmodule_eq_bot_of_neg_involution h2 dBar45 hm s θ_odd t_ext
      (fun ε => ?_)
    have hpair_prod :
        (∏ i : Fin 8, cablePairSeamLift (θ_odd r₀) ε i) = ∏ i : Fin 8, θ_odd r₀ i := by
      cases ε <;> (simp [Fin.prod_univ_eight, cablePairSeamLift, boolSign]; try ring)
    unfold seamSignInvolution
    rw [hpair_prod]
    change seamSignInvolution (θ_odd r₀) (t_ext r₀) = -1
    have h := (exteriorHandlebodySeamTuple_calibration (T r₀) (η r₀) (c03 r₀) (c12 r₀)
      (c45 r₀) (θc r₀) (hc03 r₀) (hc12 r₀) (hc45 r₀) (hθc r₀) (sheet r₀) false).2.2
    simpa [boolSign] using h

/-- Oriented boundary 2-chain `∂[S_i] ∈ ℤ^{11}` of trimmed 3D seam `S_i` (`i ∈ Fin 8`) across the
`11` separating slot tori `T²_0, …, T²_{10}` of `Y = ∂O` (`+1` at `(slotEndpoints ℓ).1 = i`,
`-1` at `(slotEndpoints ℓ).2 = i`, `0` otherwise; Ren Lemma 13.8 Step 5). -/
def seamOrientedBoundary2Chain (i : Fin 8) (ℓ : Fin 11) : ℤ :=
  if (slotEndpoints ℓ).1 = i then 1
  else if (slotEndpoints ℓ).2 = i then -1
  else 0

/-- **Oriented Fundamental-Cycle Seam-Boundary Cancellation & Relative Cohomology Lift-Change
Vanishing Theorem (Ren Lemma 13.8 Steps 5–6)**:
1. (**Opposite-Orientation Pairing & `∂[Y] = 0`**): at every slot `ℓ ∈ Fin 11`, across the `8`
   trimmed seams `S_0, …, S_7`, **exactly one** seam contributes `+[T²_ℓ]` and **exactly one**
   seam contributes `-[T²_ℓ]` (matching the oppositely oriented parallel torus pair `t_ℓ`), and the
   total boundary sum vanishes identically: `∑ i : Fin 8, seamOrientedBoundary2Chain i ℓ = 0`;
2. (**Relative Pair Exactness `H⁰(W₄) → H⁰(Y) → H¹(W₄, Y)` on `O` and `Z`**): for any two 4D pieces
   `O, Z` sharing boundary `Y` with exact relative cohomology sequences
   `H0_O →[resO] H0_Y →[δO] H1_OY` (`ker δO = range resO`) and
   `H0_Z →[resZ] H0_Y →[δZ] H1_ZY` (`ker δZ = range resZ`), the `[Y × {1/2}]` lift-change
   obstruction classes `δO uY` and `δZ uY` of `uY ∈ H0_Y` vanish on **both** `O` and `Z` **if and
   only if** `uY` extends to `H0_O` and to `H0_Z` (paired with an explicit disconnected/unbounded
   counterexample `ℤ →[0] ℤ →[id] ℤ` where `δ 1 = 1 ≠ 0`). -/
theorem oriented_seam_boundaries_sum_zero_and_relative_lift_obstruction :
    ((∀ ℓ : Fin 11,
        (Finset.univ.filter (fun i : Fin 8 => seamOrientedBoundary2Chain i ℓ = 1)).card = 1 ∧
        (Finset.univ.filter (fun i : Fin 8 => seamOrientedBoundary2Chain i ℓ = -1)).card = 1 ∧
        ∑ i : Fin 8, seamOrientedBoundary2Chain i ℓ = 0)) ∧
    (∀ {H0_O H0_Z H0_Y H1_OY H1_ZY : Type*}
      [AddCommGroup H0_O] [AddCommGroup H0_Z] [AddCommGroup H0_Y]
      [AddCommGroup H1_OY] [AddCommGroup H1_ZY]
      (resO : H0_O →+ H0_Y) (δO : H0_Y →+ H1_OY)
      (resZ : H0_Z →+ H0_Y) (δZ : H0_Y →+ H1_ZY)
      (_hexO : ∀ y : H0_Y, δO y = 0 ↔ ∃ x : H0_O, resO x = y)
      (_hexZ : ∀ y : H0_Y, δZ y = 0 ↔ ∃ z : H0_Z, resZ z = y)
      (uY : H0_Y),
      (δO uY = 0 ∧ δZ uY = 0) ↔
        ((∃ x : H0_O, resO x = uY) ∧ (∃ z : H0_Z, resZ z = uY))) ∧
    (let resBad : ℤ →+ ℤ := 0
     let δBad : ℤ →+ ℤ := AddMonoidHom.id ℤ
     (∀ y : ℤ, δBad y = 0 ↔ ∃ x : ℤ, resBad x = y) ∧ δBad 1 ≠ 0) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ resO δO resZ δZ hexO hexZ uY
    rw [hexO uY, hexZ uY]
  · refine ⟨fun y => ?_, one_ne_zero⟩
    simp [eq_comm]

end ExteriorHandlebodyCalibrationDichotomy

/-! ## Section 4: Arbitrary `r`-Crossing Iterated Outer-Tangle Koszul Welding (`NatCochainComplex`) & 4D Handle-Cobordism Invariance on `allPlusHorizontalSubmodule` -/

section IteratedMultiCrossingOuterWelding

universe u v

/-- Universe-polymorphic zero `R`-module used to embed bounded 3-term and 4-term complexes cleanly
into `ℕ`-graded cochain complexes without casts. -/
structure ZeroNatMod : Type v where
  mk ::

instance : AddCommGroup ZeroNatMod.{v} where
  add _ _ := ⟨⟩
  add_assoc _ _ _ := rfl
  zero := ⟨⟩
  zero_add _ := rfl
  add_zero _ := rfl
  nsmul _ _ := ⟨⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg _ := ⟨⟩
  sub _ _ := ⟨⟩
  sub_eq_add_neg _ _ := rfl
  zsmul _ _ := ⟨⟩
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl

instance {R : Type u} [CommRing R] : Module R ZeroNatMod.{v} where
  smul _ _ := ⟨⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- General `ℕ`-graded cochain complex `C⁰ →[d 0] C¹ →[d 1] C² → ⋯` over a commutative ring `R`,
supporting arbitrary `r`-crossing iterated outer-tangle Koszul welding with zero type casts. -/
structure NatCochainComplex (R : Type u) [CommRing R] where
  obj : ℕ → Type v
  [addGrp : ∀ n, AddCommGroup (obj n)]
  [mod : ∀ n, Module R (obj n)]
  d : ∀ n : ℕ, obj n →ₗ[R] obj (n + 1)
  d_sq : ∀ n : ℕ, (d (n + 1)).comp (d n) = 0

attribute [instance] NatCochainComplex.addGrp NatCochainComplex.mod

/-- Degree-`0` cohomology `H⁰(C) = ker(d 0)`. -/
abbrev NatCochainComplex.HZero {R : Type u} [CommRing R] (C : NatCochainComplex.{u, v} R) :=
  LinearMap.ker (C.d 0)

/-- Coboundary submodule `im(d n) ≤ ker(d (n + 1))` in degree `n + 1`. -/
def NatCochainComplex.BSuccSubmodule {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) (n : ℕ) :
    Submodule R (LinearMap.ker (C.d (n + 1))) :=
  (LinearMap.range (C.d n)).comap (LinearMap.ker (C.d (n + 1))).subtype

/-- Degree-`(n + 1)` cohomology `H^{n+1}(C) = ker(d (n + 1)) ⧸ im(d n)`. -/
abbrev NatCochainComplex.HSucc {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) (n : ℕ) :=
  (LinearMap.ker (C.d (n + 1))) ⧸ C.BSuccSubmodule n

/-- Degree-`0` cochain endomorphism `(α_n : C^n →ₗ[R] C^n)_{n : ℕ}` commuting with all differentials
(`d_n ∘ α_n = α_{n+1} ∘ d_n`), modeling an outer tangle crossing saddle operator. -/
structure NatChainEndo {R : Type u} [CommRing R] (C : NatCochainComplex.{u, v} R) where
  f : ∀ n : ℕ, C.obj n →ₗ[R] C.obj n
  comm : ∀ n : ℕ, (C.d n).comp (f n) = (f (n + 1)).comp (C.d n)

/-- Two-sided `R`-linear chain-homotopy equivalence between `ℕ`-graded cochain complexes `C` and `D`
across **all** cohomological degrees `0, 1, 2, …`. -/
structure NatChainHomotopyEquiv {R : Type u} [CommRing R]
    (C D : NatCochainComplex.{u, v} R) where
  f : ∀ n : ℕ, C.obj n →ₗ[R] D.obj n
  g : ∀ n : ℕ, D.obj n →ₗ[R] C.obj n
  f_comm : ∀ n : ℕ, (D.d n).comp (f n) = (f (n + 1)).comp (C.d n)
  g_comm : ∀ n : ℕ, (C.d n).comp (g n) = (g (n + 1)).comp (D.d n)
  hC : ∀ n : ℕ, C.obj (n + 1) →ₗ[R] C.obj n
  hD : ∀ n : ℕ, D.obj (n + 1) →ₗ[R] D.obj n
  gf_zero : (g 0).comp (f 0) + (hC 0).comp (C.d 0) = LinearMap.id
  gf_succ : ∀ n : ℕ,
    (g (n + 1)).comp (f (n + 1)) + (C.d n).comp (hC n) + (hC (n + 1)).comp (C.d (n + 1)) =
      LinearMap.id
  fg_zero : (f 0).comp (g 0) + (hD 0).comp (D.d 0) = LinearMap.id
  fg_succ : ∀ n : ℕ,
    (f (n + 1)).comp (g (n + 1)) + (D.d n).comp (hD n) + (hD (n + 1)).comp (D.d (n + 1)) =
      LinearMap.id

/-- Induced `R`-linear cohomology isomorphism `H⁰(C) ≃ₗ[R] H⁰(D)`. -/
def NatChainHomotopyEquiv.HZeroLinearEquiv {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatChainHomotopyEquiv C D) :
    C.HZero ≃ₗ[R] D.HZero where
  toFun z := ⟨E.f 0 z.1, by
    rw [LinearMap.mem_ker]
    have h := LinearMap.ext_iff.mp (E.f_comm 0) z.1
    dsimp only [LinearMap.comp_apply] at h
    rw [h, LinearMap.mem_ker.mp z.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (E.f 0) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (E.f 0) r x.1)
  invFun w := ⟨E.g 0 w.1, by
    rw [LinearMap.mem_ker]
    have h := LinearMap.ext_iff.mp (E.g_comm 0) w.1
    dsimp only [LinearMap.comp_apply] at h
    rw [h, LinearMap.mem_ker.mp w.2, map_zero]⟩
  left_inv z := by
    apply Subtype.ext
    have h := LinearMap.ext_iff.mp E.gf_zero z.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h
    exact h
  right_inv w := by
    apply Subtype.ext
    have h := LinearMap.ext_iff.mp E.fg_zero w.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp w.2, map_zero, add_zero] at h
    exact h

/-- Induced `R`-linear cohomology isomorphism `H^{n+1}(C) ≃ₗ[R] H^{n+1}(D)` for every `n : ℕ`. -/
def NatChainHomotopyEquiv.HSuccLinearEquiv {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatChainHomotopyEquiv C D) (n : ℕ) :
    C.HSucc n ≃ₗ[R] D.HSucc n := by
  let fKer : LinearMap.ker (C.d (n + 1)) →ₗ[R] LinearMap.ker (D.d (n + 1)) :=
    { toFun := fun z => ⟨E.f (n + 1) z.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp (E.f_comm (n + 1)) z.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (E.f (n + 1)) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (E.f (n + 1)) r x.1) }
  let gKer : LinearMap.ker (D.d (n + 1)) →ₗ[R] LinearMap.ker (C.d (n + 1)) :=
    { toFun := fun w => ⟨E.g (n + 1) w.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp (E.g_comm (n + 1)) w.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp w.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (E.g (n + 1)) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (E.g (n + 1)) r x.1) }
  have hfB : C.BSuccSubmodule n ≤ (D.BSuccSubmodule n).comap fKer := by
    rintro z ⟨u, hu⟩
    refine ⟨E.f n u, ?_⟩
    change D.d n (E.f n u) = E.f (n + 1) z.1
    have hc := LinearMap.ext_iff.mp (E.f_comm n) u
    dsimp only [LinearMap.comp_apply] at hc
    exact hc.trans (congrArg (E.f (n + 1)) hu)
  have hgB : D.BSuccSubmodule n ≤ (C.BSuccSubmodule n).comap gKer := by
    rintro w ⟨v, hv⟩
    refine ⟨E.g n v, ?_⟩
    change C.d n (E.g n v) = E.g (n + 1) w.1
    have hc := LinearMap.ext_iff.mp (E.g_comm n) v
    dsimp only [LinearMap.comp_apply] at hc
    exact hc.trans (congrArg (E.g (n + 1)) hv)
  let fH := Submodule.mapQ (C.BSuccSubmodule n) (D.BSuccSubmodule n) fKer hfB
  let gH := Submodule.mapQ (D.BSuccSubmodule n) (C.BSuccSubmodule n) gKer hgB
  exact
    { toFun := fH
      map_add' := fH.map_add
      map_smul' := fH.map_smul
      invFun := gH
      left_inv := fun q => by
        refine Quotient.inductionOn' q (fun z => ?_)
        change Submodule.Quotient.mk (gKer (fKer z)) = (Submodule.Quotient.mk z : C.HSucc n)
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        change E.g (n + 1) (E.f (n + 1) z.1) - z.1 ∈ LinearMap.range (C.d n)
        have h := LinearMap.ext_iff.mp (E.gf_succ n) z.1
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
        rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h
        refine ⟨-(E.hC n z.1), ?_⟩
        calc
          C.d n (-(E.hC n z.1))
            = E.g (n + 1) (E.f (n + 1) z.1) -
                (E.g (n + 1) (E.f (n + 1) z.1) + C.d n (E.hC n z.1)) := by
              rw [map_neg]; abel
          _ = E.g (n + 1) (E.f (n + 1) z.1) - z.1 := by rw [h]
      right_inv := fun q => by
        refine Quotient.inductionOn' q (fun w => ?_)
        change Submodule.Quotient.mk (fKer (gKer w)) = (Submodule.Quotient.mk w : D.HSucc n)
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        change E.f (n + 1) (E.g (n + 1) w.1) - w.1 ∈ LinearMap.range (D.d n)
        have h := LinearMap.ext_iff.mp (E.fg_succ n) w.1
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
        rw [LinearMap.mem_ker.mp w.2, map_zero, add_zero] at h
        refine ⟨-(E.hD n w.1), ?_⟩
        calc
          D.d n (-(E.hD n w.1))
            = E.f (n + 1) (E.g (n + 1) w.1) -
                (E.f (n + 1) (E.g (n + 1) w.1) + D.d n (E.hD n w.1)) := by
              rw [map_neg]; abel
          _ = E.f (n + 1) (E.g (n + 1) w.1) - w.1 := by rw [h] }

/-- Full all-degree equivariance predicate for `E : NatChainHomotopyEquiv C D` with respect to
outer-crossing endomorphisms `α : NatChainEndo C` and `β : NatChainEndo D`. -/
structure EquivariantNatChainHomotopyEquiv {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R}
    (α : NatChainEndo C) (β : NatChainEndo D)
    (E : NatChainHomotopyEquiv C D) : Prop where
  f_eq : ∀ n : ℕ, (E.f n).comp (α.f n) = (β.f n).comp (E.f n)
  g_eq : ∀ n : ℕ, (E.g n).comp (β.f n) = (α.f n).comp (E.g n)
  hC_eq : ∀ n : ℕ, (E.hC n).comp (α.f (n + 1)) = (α.f n).comp (E.hC n)
  hD_eq : ∀ n : ℕ, (E.hD n).comp (β.f (n + 1)) = (β.f n).comp (E.hD n)

/-- Cast-free Koszul mapping-cone complex `Cone(C, α)` welding an outer tangle crossing `α` onto an
arbitrary `ℕ`-graded cochain complex `C` (`obj 0 = C⁰`, `obj (n + 1) = C^{n+1} × C^n`). -/
def weldedNatConeObj {R : Type u} [CommRing R] (C : NatCochainComplex.{u, v} R) : ℕ → Type v
  | 0 => C.obj 0
  | n + 1 => C.obj (n + 1) × C.obj n

instance weldedNatConeObj_addCommGroup {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) : ∀ n : ℕ, AddCommGroup (weldedNatConeObj C n)
  | 0 => inferInstanceAs (AddCommGroup (C.obj 0))
  | n + 1 => inferInstanceAs (AddCommGroup (C.obj (n + 1) × C.obj n))

instance weldedNatConeObj_module {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) : ∀ n : ℕ, Module R (weldedNatConeObj C n)
  | 0 => inferInstanceAs (Module R (C.obj 0))
  | n + 1 => inferInstanceAs (Module R (C.obj (n + 1) × C.obj n))

def weldedNatConeDiff {R : Type u} [CommRing R] {C : NatCochainComplex.{u, v} R}
    (α : NatChainEndo C) : ∀ n : ℕ, weldedNatConeObj C n →ₗ[R] weldedNatConeObj C (n + 1)
  | 0 => (C.d 0).prod (α.f 0)
  | n + 1 =>
      let p1 := LinearMap.fst R (C.obj (n + 1)) (C.obj n)
      let p2 := LinearMap.snd R (C.obj (n + 1)) (C.obj n)
      ((C.d (n + 1)).comp p1).prod ((α.f (n + 1)).comp p1 - (C.d n).comp p2)

def weldedNatCone {R : Type u} [CommRing R] {C : NatCochainComplex.{u, v} R}
    (α : NatChainEndo C) : NatCochainComplex.{u, v} R where
  obj := weldedNatConeObj C
  d := weldedNatConeDiff α
  d_sq := fun n => by
    cases n with
    | zero =>
      apply LinearMap.ext; intro (x : C.obj 0)
      change (C.d 1 (C.d 0 x), α.f 1 (C.d 0 x) - C.d 0 (α.f 0 x)) = (0, 0)
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (C.d_sq 0) x
      · have hc : C.d 0 (α.f 0 x) = α.f 1 (C.d 0 x) := LinearMap.ext_iff.mp (α.comm 0) x
        exact sub_eq_zero.mpr hc.symm
    | succ k =>
      apply LinearMap.ext; rintro (⟨x, y⟩ : C.obj (k + 1) × C.obj k)
      change (C.d (k + 2) (C.d (k + 1) x),
        α.f (k + 2) (C.d (k + 1) x) - C.d (k + 1) (α.f (k + 1) x - C.d k y)) = (0, 0)
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (C.d_sq (k + 1)) x
      · have hc : C.d (k + 1) (α.f (k + 1) x) = α.f (k + 2) (C.d (k + 1) x) :=
          LinearMap.ext_iff.mp (α.comm (k + 1)) x
        have hd : C.d (k + 1) (C.d k y) = 0 := LinearMap.ext_iff.mp (C.d_sq k) y
        rw [map_sub, hc, hd, sub_zero, sub_self]

def weldedNatForwardMap {R : Type u} [CommRing R] {C D : NatCochainComplex.{u, v} R}
    (E : NatChainHomotopyEquiv C D) :
    ∀ n : ℕ, weldedNatConeObj C n →ₗ[R] weldedNatConeObj D n
  | 0 => E.f 0
  | n + 1 => LinearMap.prodMap (E.f (n + 1)) (E.f n)

def weldedNatBackwardMap {R : Type u} [CommRing R] {C D : NatCochainComplex.{u, v} R}
    (E : NatChainHomotopyEquiv C D) :
    ∀ n : ℕ, weldedNatConeObj D n →ₗ[R] weldedNatConeObj C n
  | 0 => E.g 0
  | n + 1 => LinearMap.prodMap (E.g (n + 1)) (E.g n)

def weldedNatHomotopyC {R : Type u} [CommRing R] {C D : NatCochainComplex.{u, v} R}
    (E : NatChainHomotopyEquiv C D) :
    ∀ n : ℕ, weldedNatConeObj C (n + 1) →ₗ[R] weldedNatConeObj C n
  | 0 => (E.hC 0).comp (LinearMap.fst R (C.obj 1) (C.obj 0))
  | k + 1 =>
      ((E.hC (k + 1)).comp (LinearMap.fst R (C.obj (k + 2)) (C.obj (k + 1)))).prod
        (-((E.hC k).comp (LinearMap.snd R (C.obj (k + 2)) (C.obj (k + 1)))))

def weldedNatHomotopyD {R : Type u} [CommRing R] {C D : NatCochainComplex.{u, v} R}
    (E : NatChainHomotopyEquiv C D) :
    ∀ n : ℕ, weldedNatConeObj D (n + 1) →ₗ[R] weldedNatConeObj D n
  | 0 => (E.hD 0).comp (LinearMap.fst R (D.obj 1) (D.obj 0))
  | k + 1 =>
      ((E.hD (k + 1)).comp (LinearMap.fst R (D.obj (k + 2)) (D.obj (k + 1)))).prod
        (-((E.hD k).comp (LinearMap.snd R (D.obj (k + 2)) (D.obj (k + 1)))))

/-- Single-step Koszul outer-crossing welding of `E : NatChainHomotopyEquiv C D` along `(α, β)`. -/
def weldedNatEquiv {R : Type u} [CommRing R] {C D : NatCochainComplex.{u, v} R}
    {α : NatChainEndo C} {β : NatChainEndo D}
    (E : NatChainHomotopyEquiv C D)
    (hEq : EquivariantNatChainHomotopyEquiv α β E) :
    NatChainHomotopyEquiv (weldedNatCone α) (weldedNatCone β) where
  f := weldedNatForwardMap E
  g := weldedNatBackwardMap E
  f_comm := fun n => by
    cases n with
    | zero =>
      apply LinearMap.ext; intro (x : C.obj 0)
      change (D.d 0 (E.f 0 x), β.f 0 (E.f 0 x)) = (E.f 1 (C.d 0 x), E.f 0 (α.f 0 x))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (E.f_comm 0) x
      · exact (LinearMap.ext_iff.mp (hEq.f_eq 0) x).symm
    | succ k =>
      apply LinearMap.ext; rintro (⟨x, y⟩ : C.obj (k + 1) × C.obj k)
      change (D.d (k + 1) (E.f (k + 1) x), β.f (k + 1) (E.f (k + 1) x) - D.d k (E.f k y)) =
        (E.f (k + 2) (C.d (k + 1) x), E.f (k + 1) (α.f (k + 1) x - C.d k y))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (E.f_comm (k + 1)) x
      · have h1 : β.f (k + 1) (E.f (k + 1) x) = E.f (k + 1) (α.f (k + 1) x) :=
          (LinearMap.ext_iff.mp (hEq.f_eq (k + 1)) x).symm
        have h2 : D.d k (E.f k y) = E.f (k + 1) (C.d k y) :=
          LinearMap.ext_iff.mp (E.f_comm k) y
        rw [map_sub, h1, h2]
  g_comm := fun n => by
    cases n with
    | zero =>
      apply LinearMap.ext; intro (w : D.obj 0)
      change (C.d 0 (E.g 0 w), α.f 0 (E.g 0 w)) = (E.g 1 (D.d 0 w), E.g 0 (β.f 0 w))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (E.g_comm 0) w
      · exact (LinearMap.ext_iff.mp (hEq.g_eq 0) w).symm
    | succ k =>
      apply LinearMap.ext; rintro (⟨w, z⟩ : D.obj (k + 1) × D.obj k)
      change (C.d (k + 1) (E.g (k + 1) w), α.f (k + 1) (E.g (k + 1) w) - C.d k (E.g k z)) =
        (E.g (k + 2) (D.d (k + 1) w), E.g (k + 1) (β.f (k + 1) w - D.d k z))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (E.g_comm (k + 1)) w
      · have h1 : α.f (k + 1) (E.g (k + 1) w) = E.g (k + 1) (β.f (k + 1) w) :=
          (LinearMap.ext_iff.mp (hEq.g_eq (k + 1)) w).symm
        have h2 : C.d k (E.g k z) = E.g (k + 1) (D.d k z) :=
          LinearMap.ext_iff.mp (E.g_comm k) z
        rw [map_sub, h1, h2]
  hC := weldedNatHomotopyC E
  hD := weldedNatHomotopyD E
  gf_zero := by
    apply LinearMap.ext; intro (x : C.obj 0)
    change E.g 0 (E.f 0 x) + E.hC 0 (C.d 0 x) = x
    exact LinearMap.ext_iff.mp E.gf_zero x
  gf_succ := fun n => by
    cases n with
    | zero =>
      apply LinearMap.ext; rintro (⟨x, y⟩ : C.obj 1 × C.obj 0)
      change ((E.g 1 (E.f 1 x) + C.d 0 (E.hC 0 x)) + E.hC 1 (C.d 1 x),
        (E.g 0 (E.f 0 y) + α.f 0 (E.hC 0 x)) + (-(E.hC 0 (α.f 1 x - C.d 0 y)))) = (x, y)
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (E.gf_succ 0) x
      · have hy : E.g 0 (E.f 0 y) + E.hC 0 (C.d 0 y) = y := LinearMap.ext_iff.mp E.gf_zero y
        have hh : E.hC 0 (α.f 1 x) = α.f 0 (E.hC 0 x) := LinearMap.ext_iff.mp (hEq.hC_eq 0) x
        calc
          (E.g 0 (E.f 0 y) + α.f 0 (E.hC 0 x)) + (-(E.hC 0 (α.f 1 x - C.d 0 y)))
            = E.g 0 (E.f 0 y) + E.hC 0 (C.d 0 y) := by rw [map_sub, hh]; abel
          _ = y := hy
    | succ k =>
      apply LinearMap.ext; rintro (⟨x, y⟩ : C.obj (k + 2) × C.obj (k + 1))
      change ((E.g (k + 2) (E.f (k + 2) x) + C.d (k + 1) (E.hC (k + 1) x)) + E.hC (k + 2) (C.d (k + 2) x),
        (E.g (k + 1) (E.f (k + 1) y) + (α.f (k + 1) (E.hC (k + 1) x) - C.d k (-(E.hC k y)))) +
          (-(E.hC (k + 1) (α.f (k + 2) x - C.d (k + 1) y)))) = (x, y)
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (E.gf_succ (k + 1)) x
      · have hy :
            (E.g (k + 1) (E.f (k + 1) y) + C.d k (E.hC k y)) + E.hC (k + 1) (C.d (k + 1) y) = y :=
          LinearMap.ext_iff.mp (E.gf_succ k) y
        have hh : E.hC (k + 1) (α.f (k + 2) x) = α.f (k + 1) (E.hC (k + 1) x) :=
          LinearMap.ext_iff.mp (hEq.hC_eq (k + 1)) x
        calc
          (E.g (k + 1) (E.f (k + 1) y) + (α.f (k + 1) (E.hC (k + 1) x) - C.d k (-(E.hC k y)))) +
              (-(E.hC (k + 1) (α.f (k + 2) x - C.d (k + 1) y)))
            = (E.g (k + 1) (E.f (k + 1) y) + C.d k (E.hC k y)) + E.hC (k + 1) (C.d (k + 1) y) := by
              rw [map_neg, map_sub, hh]; abel
          _ = y := hy
  fg_zero := by
    apply LinearMap.ext; intro (w : D.obj 0)
    change E.f 0 (E.g 0 w) + E.hD 0 (D.d 0 w) = w
    exact LinearMap.ext_iff.mp E.fg_zero w
  fg_succ := fun n => by
    cases n with
    | zero =>
      apply LinearMap.ext; rintro (⟨w, z⟩ : D.obj 1 × D.obj 0)
      change ((E.f 1 (E.g 1 w) + D.d 0 (E.hD 0 w)) + E.hD 1 (D.d 1 w),
        (E.f 0 (E.g 0 z) + β.f 0 (E.hD 0 w)) + (-(E.hD 0 (β.f 1 w - D.d 0 z)))) = (w, z)
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (E.fg_succ 0) w
      · have hz : E.f 0 (E.g 0 z) + E.hD 0 (D.d 0 z) = z := LinearMap.ext_iff.mp E.fg_zero z
        have hh : E.hD 0 (β.f 1 w) = β.f 0 (E.hD 0 w) := LinearMap.ext_iff.mp (hEq.hD_eq 0) w
        calc
          (E.f 0 (E.g 0 z) + β.f 0 (E.hD 0 w)) + (-(E.hD 0 (β.f 1 w - D.d 0 z)))
            = E.f 0 (E.g 0 z) + E.hD 0 (D.d 0 z) := by rw [map_sub, hh]; abel
          _ = z := hz
    | succ k =>
      apply LinearMap.ext; rintro (⟨w, z⟩ : D.obj (k + 2) × D.obj (k + 1))
      change ((E.f (k + 2) (E.g (k + 2) w) + D.d (k + 1) (E.hD (k + 1) w)) + E.hD (k + 2) (D.d (k + 2) w),
        (E.f (k + 1) (E.g (k + 1) z) + (β.f (k + 1) (E.hD (k + 1) w) - D.d k (-(E.hD k z)))) +
          (-(E.hD (k + 1) (β.f (k + 2) w - D.d (k + 1) z)))) = (w, z)
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (E.fg_succ (k + 1)) w
      · have hz :
            (E.f (k + 1) (E.g (k + 1) z) + D.d k (E.hD k z)) + E.hD (k + 1) (D.d (k + 1) z) = z :=
          LinearMap.ext_iff.mp (E.fg_succ k) z
        have hh : E.hD (k + 1) (β.f (k + 2) w) = β.f (k + 1) (E.hD (k + 1) w) :=
          LinearMap.ext_iff.mp (hEq.hD_eq (k + 1)) w
        calc
          (E.f (k + 1) (E.g (k + 1) z) + (β.f (k + 1) (E.hD (k + 1) w) - D.d k (-(E.hD k z)))) +
              (-(E.hD (k + 1) (β.f (k + 2) w - D.d (k + 1) z)))
            = (E.f (k + 1) (E.g (k + 1) z) + D.d k (E.hD k z)) + E.hD (k + 1) (D.d (k + 1) z) := by
              rw [map_neg, map_sub, hh]; abel
          _ = z := hz

def weldedNatEndoLiftFun {R : Type u} [CommRing R] {C : NatCochainComplex.{u, v} R}
    (u : NatChainEndo C) : ∀ n : ℕ, weldedNatConeObj C n →ₗ[R] weldedNatConeObj C n
  | 0 => u.f 0
  | n + 1 => LinearMap.prodMap (u.f (n + 1)) (u.f n)

/-- Diagonal lift of any commuting outer-crossing endomorphism `u : NatChainEndo C`
(`∀ n, u_n ∘ α_n = α_n ∘ u_n`) onto `weldedNatCone α`. -/
def weldedNatEndoLift {R : Type u} [CommRing R] {C : NatCochainComplex.{u, v} R}
    (α u : NatChainEndo C)
    (hcomm_α : ∀ n : ℕ, (u.f n).comp (α.f n) = (α.f n).comp (u.f n)) :
    NatChainEndo (weldedNatCone α) where
  f := weldedNatEndoLiftFun u
  comm := fun n => by
    cases n with
    | zero =>
      apply LinearMap.ext; intro (x : C.obj 0)
      change (C.d 0 (u.f 0 x), α.f 0 (u.f 0 x)) = (u.f 1 (C.d 0 x), u.f 0 (α.f 0 x))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (u.comm 0) x
      · exact (LinearMap.ext_iff.mp (hcomm_α 0) x).symm
    | succ k =>
      apply LinearMap.ext; rintro (⟨x, y⟩ : C.obj (k + 1) × C.obj k)
      change (C.d (k + 1) (u.f (k + 1) x), α.f (k + 1) (u.f (k + 1) x) - C.d k (u.f k y)) =
        (u.f (k + 2) (C.d (k + 1) x), u.f (k + 1) (α.f (k + 1) x - C.d k y))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (u.comm (k + 1)) x
      · have h1 : α.f (k + 1) (u.f (k + 1) x) = u.f (k + 1) (α.f (k + 1) x) :=
          (LinearMap.ext_iff.mp (hcomm_α (k + 1)) x).symm
        have h2 : C.d k (u.f k y) = u.f (k + 1) (C.d k y) :=
          LinearMap.ext_iff.mp (u.comm k) y
        rw [map_sub, h1, h2]

private theorem weldedNatEndoLift_comm {R : Type u} [CommRing R]
    {C : NatCochainComplex.{u, v} R} (α u₁ u₂ : NatChainEndo C)
    (h1 : ∀ n, (u₁.f n).comp (α.f n) = (α.f n).comp (u₁.f n))
    (h2 : ∀ n, (u₂.f n).comp (α.f n) = (α.f n).comp (u₂.f n))
    (h12 : ∀ n, (u₁.f n).comp (u₂.f n) = (u₂.f n).comp (u₁.f n)) (n : ℕ) :
    ((weldedNatEndoLift α u₁ h1).f n).comp ((weldedNatEndoLift α u₂ h2).f n) =
      ((weldedNatEndoLift α u₂ h2).f n).comp ((weldedNatEndoLift α u₁ h1).f n) := by
  cases n with
  | zero => exact h12 0
  | succ k =>
    apply LinearMap.ext; rintro (⟨x, y⟩ : C.obj (k + 1) × C.obj k)
    change (u₁.f (k + 1) (u₂.f (k + 1) x), u₁.f k (u₂.f k y)) =
      (u₂.f (k + 1) (u₁.f (k + 1) x), u₂.f k (u₁.f k y))
    apply Prod.ext
    · exact LinearMap.ext_iff.mp (h12 (k + 1)) x
    · exact LinearMap.ext_iff.mp (h12 k) y

private theorem weldedNatEquiv_preserves_equivariance {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R}
    {α u : NatChainEndo C} {β v : NatChainEndo D}
    {E : NatChainHomotopyEquiv C D}
    (hEq_α : EquivariantNatChainHomotopyEquiv α β E)
    (hEq_u : EquivariantNatChainHomotopyEquiv u v E)
    (huα : ∀ n, (u.f n).comp (α.f n) = (α.f n).comp (u.f n))
    (hvβ : ∀ n, (v.f n).comp (β.f n) = (β.f n).comp (v.f n)) :
    EquivariantNatChainHomotopyEquiv
      (weldedNatEndoLift α u huα) (weldedNatEndoLift β v hvβ)
      (weldedNatEquiv E hEq_α) where
  f_eq := fun n => by
    cases n with
    | zero => exact hEq_u.f_eq 0
    | succ k =>
      apply LinearMap.ext; rintro (⟨x, y⟩ : C.obj (k + 1) × C.obj k)
      change (E.f (k + 1) (u.f (k + 1) x), E.f k (u.f k y)) =
        (v.f (k + 1) (E.f (k + 1) x), v.f k (E.f k y))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (hEq_u.f_eq (k + 1)) x
      · exact LinearMap.ext_iff.mp (hEq_u.f_eq k) y
  g_eq := fun n => by
    cases n with
    | zero => exact hEq_u.g_eq 0
    | succ k =>
      apply LinearMap.ext; rintro (⟨w, z⟩ : D.obj (k + 1) × D.obj k)
      change (E.g (k + 1) (v.f (k + 1) w), E.g k (v.f k z)) =
        (u.f (k + 1) (E.g (k + 1) w), u.f k (E.g k z))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (hEq_u.g_eq (k + 1)) w
      · exact LinearMap.ext_iff.mp (hEq_u.g_eq k) z
  hC_eq := fun n => by
    cases n with
    | zero =>
      apply LinearMap.ext; rintro (⟨x, _⟩ : C.obj 1 × C.obj 0)
      change E.hC 0 (u.f 1 x) = u.f 0 (E.hC 0 x)
      exact LinearMap.ext_iff.mp (hEq_u.hC_eq 0) x
    | succ k =>
      apply LinearMap.ext; rintro (⟨x, y⟩ : C.obj (k + 2) × C.obj (k + 1))
      change (E.hC (k + 1) (u.f (k + 2) x), -(E.hC k (u.f (k + 1) y))) =
        (u.f (k + 1) (E.hC (k + 1) x), u.f k (-(E.hC k y)))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (hEq_u.hC_eq (k + 1)) x
      · have h : E.hC k (u.f (k + 1) y) = u.f k (E.hC k y) :=
          LinearMap.ext_iff.mp (hEq_u.hC_eq k) y
        rw [h, map_neg]
  hD_eq := fun n => by
    cases n with
    | zero =>
      apply LinearMap.ext; rintro (⟨w, _⟩ : D.obj 1 × D.obj 0)
      change E.hD 0 (v.f 1 w) = v.f 0 (E.hD 0 w)
      exact LinearMap.ext_iff.mp (hEq_u.hD_eq 0) w
    | succ k =>
      apply LinearMap.ext; rintro (⟨w, z⟩ : D.obj (k + 2) × D.obj (k + 1))
      change (E.hD (k + 1) (v.f (k + 2) w), -(E.hD k (v.f (k + 1) z))) =
        (v.f (k + 1) (E.hD (k + 1) w), v.f k (-(E.hD k z)))
      apply Prod.ext
      · exact LinearMap.ext_iff.mp (hEq_u.hD_eq (k + 1)) w
      · have h : E.hD k (v.f (k + 1) z) = v.f k (E.hD k z) :=
          LinearMap.ext_iff.mp (hEq_u.hD_eq k) z
        rw [h, map_neg]

/-- Iterated `r`-crossing Koszul outer-tangle hypercube complex built by welding `r` pairwise-
commuting outer crossing operators `(α 0, …, α (r - 1))` onto `C`. -/
def iteratedOuterWeldedComplex {R : Type u} [CommRing R] :
    ∀ (r : ℕ) (_C : NatCochainComplex.{u, v} R) (α : Fin r → NatChainEndo _C),
      (∀ i j : Fin r, ∀ n : ℕ, ((α i).f n).comp ((α j).f n) = ((α j).f n).comp ((α i).f n)) →
      NatCochainComplex.{u, v} R
  | 0, C, _, _ => C
  | r + 1, _, α, hcomm =>
      let C' := weldedNatCone (α 0)
      let α' : Fin r → NatChainEndo C' :=
        fun i => weldedNatEndoLift (α 0) (α i.succ) (hcomm i.succ 0)
      iteratedOuterWeldedComplex r C' α' (fun i j n =>
        weldedNatEndoLift_comm (α 0) (α i.succ) (α j.succ)
          (hcomm i.succ 0) (hcomm j.succ 0) (hcomm i.succ j.succ) n)

/-- **Arbitrary `r`-Crossing Iterated Outer-Tangle Koszul Welding Theorem**:
over *every* commutative ring `R` (completely division-free) and for **every** outer crossing count
`r : ℕ`, any chain-homotopy equivalence `E : NatChainHomotopyEquiv C D` intertwining `r` pairwise-
commuting outer crossing operators `(α 0..α (r-1))` on `C` and `(β 0..β (r-1))` on `D` lifts to an
explicit two-sided chain-homotopy equivalence between the `r`-crossing welded complexes, inducing
`R`-linear cohomology isomorphisms across **all** degrees `H⁰` and `H^{n+1}` (`n : ℕ`). -/
def iteratedOuterWelding_chainHomotopyEquiv {R : Type u} [CommRing R] :
    ∀ (r : ℕ) {C D : NatCochainComplex.{u, v} R}
      (α : Fin r → NatChainEndo C) (β : Fin r → NatChainEndo D)
      (hα : ∀ i j : Fin r, ∀ n : ℕ, ((α i).f n).comp ((α j).f n) = ((α j).f n).comp ((α i).f n))
      (hβ : ∀ i j : Fin r, ∀ n : ℕ, ((β i).f n).comp ((β j).f n) = ((β j).f n).comp ((β i).f n))
      (E : NatChainHomotopyEquiv C D)
      (_hEq : ∀ i : Fin r, EquivariantNatChainHomotopyEquiv (α i) (β i) E),
      NatChainHomotopyEquiv
        (iteratedOuterWeldedComplex r C α hα)
        (iteratedOuterWeldedComplex r D β hβ)
  | 0, _, _, _, _, _, _, E, _ => E
  | r + 1, _, _, α, β, hα, hβ, E, hEq =>
      iteratedOuterWelding_chainHomotopyEquiv r
        (fun i => weldedNatEndoLift (α 0) (α i.succ) (hα i.succ 0))
        (fun i => weldedNatEndoLift (β 0) (β i.succ) (hβ i.succ 0))
        (fun i j n => weldedNatEndoLift_comm (α 0) (α i.succ) (α j.succ)
          (hα i.succ 0) (hα j.succ 0) (hα i.succ j.succ) n)
        (fun i j n => weldedNatEndoLift_comm (β 0) (β i.succ) (β j.succ)
          (hβ i.succ 0) (hβ j.succ 0) (hβ i.succ j.succ) n)
        (weldedNatEquiv E (hEq 0))
        (fun i => weldedNatEquiv_preserves_equivariance (hEq 0) (hEq i.succ)
          (hα i.succ 0) (hβ i.succ 0))

/-- Cast-free embedding of any 4-term `ChainComplex4 R` (`C⁰ → C¹ → C² → C³ → 0 → ⋯`) into
`NatCochainComplex R`. -/
def chainComplex4ToNatObj {R : Type u} [CommRing R] (C : ChainComplex4.{u, v, v, v, v} R) :
    ℕ → Type v
  | 0 => C.C0
  | 1 => C.C1
  | 2 => C.C2
  | 3 => C.C3
  | _ + 4 => ZeroNatMod.{v}

instance chainComplex4ToNatObj_addGrp {R : Type u} [CommRing R]
    (C : ChainComplex4.{u, v, v, v, v} R) : ∀ n : ℕ, AddCommGroup (chainComplex4ToNatObj C n)
  | 0 => C.add0
  | 1 => C.add1
  | 2 => C.add2
  | 3 => C.add3
  | _ + 4 => inferInstanceAs (AddCommGroup ZeroNatMod.{v})

instance chainComplex4ToNatObj_mod {R : Type u} [CommRing R]
    (C : ChainComplex4.{u, v, v, v, v} R) : ∀ n : ℕ, Module R (chainComplex4ToNatObj C n)
  | 0 => C.mod0
  | 1 => C.mod1
  | 2 => C.mod2
  | 3 => C.mod3
  | _ + 4 => inferInstanceAs (Module R ZeroNatMod.{v})

def chainComplex4ToNatDiff {R : Type u} [CommRing R] (C : ChainComplex4.{u, v, v, v, v} R) :
    ∀ n : ℕ, chainComplex4ToNatObj C n →ₗ[R] chainComplex4ToNatObj C (n + 1)
  | 0 => C.d0
  | 1 => C.d1
  | 2 => C.d2
  | 3 => 0
  | _ + 4 => 0

def chainComplex4ToNat {R : Type u} [CommRing R] (C : ChainComplex4.{u, v, v, v, v} R) :
    NatCochainComplex.{u, v} R where
  obj := chainComplex4ToNatObj C
  d := chainComplex4ToNatDiff C
  d_sq
    | 0 => C.d1_comp_d0
    | 1 => C.d2_comp_d1
    | 2 => by apply LinearMap.ext; intro _; rfl
    | 3 => by apply LinearMap.ext; intro _; rfl
    | _ + 4 => by apply LinearMap.ext; intro _; rfl

def chainEndo4ToNatFun {R : Type u} [CommRing R] {C : ChainComplex4.{u, v, v, v, v} R}
    (α : ChainEndo4 C) : ∀ n : ℕ, chainComplex4ToNatObj C n →ₗ[R] chainComplex4ToNatObj C n
  | 0 => α.α0
  | 1 => α.α1
  | 2 => α.α2
  | 3 => α.α3
  | _ + 4 => 0

def chainEndo4ToNat {R : Type u} [CommRing R] {C : ChainComplex4.{u, v, v, v, v} R}
    (α : ChainEndo4 C) : NatChainEndo (chainComplex4ToNat C) where
  f := chainEndo4ToNatFun α
  comm
    | 0 => α.comm0
    | 1 => α.comm1
    | 2 => α.comm2
    | 3 => by apply LinearMap.ext; intro _; rfl
    | _ + 4 => by apply LinearMap.ext; intro _; rfl

def chainHomotopyEquiv4ToNatF {R : Type u} [CommRing R]
    {C D : ChainComplex4.{u, v, v, v, v} R} (E : ChainHomotopyEquiv4 C D) :
    ∀ n : ℕ, chainComplex4ToNatObj C n →ₗ[R] chainComplex4ToNatObj D n
  | 0 => E.f0
  | 1 => E.f1
  | 2 => E.f2
  | 3 => E.f3
  | _ + 4 => 0

def chainHomotopyEquiv4ToNatG {R : Type u} [CommRing R]
    {C D : ChainComplex4.{u, v, v, v, v} R} (E : ChainHomotopyEquiv4 C D) :
    ∀ n : ℕ, chainComplex4ToNatObj D n →ₗ[R] chainComplex4ToNatObj C n
  | 0 => E.g0
  | 1 => E.g1
  | 2 => E.g2
  | 3 => E.g3
  | _ + 4 => 0

def chainHomotopyEquiv4ToNatHC {R : Type u} [CommRing R]
    {C D : ChainComplex4.{u, v, v, v, v} R} (E : ChainHomotopyEquiv4 C D) :
    ∀ n : ℕ, chainComplex4ToNatObj C (n + 1) →ₗ[R] chainComplex4ToNatObj C n
  | 0 => E.hC1
  | 1 => E.hC2
  | 2 => E.hC3
  | 3 => 0
  | _ + 4 => 0

def chainHomotopyEquiv4ToNatHD {R : Type u} [CommRing R]
    {C D : ChainComplex4.{u, v, v, v, v} R} (E : ChainHomotopyEquiv4 C D) :
    ∀ n : ℕ, chainComplex4ToNatObj D (n + 1) →ₗ[R] chainComplex4ToNatObj D n
  | 0 => E.hD1
  | 1 => E.hD2
  | 2 => E.hD3
  | 3 => 0
  | _ + 4 => 0

def chainHomotopyEquiv4ToNat {R : Type u} [CommRing R]
    {C D : ChainComplex4.{u, v, v, v, v} R}
    (E : ChainHomotopyEquiv4 C D) :
    NatChainHomotopyEquiv (chainComplex4ToNat C) (chainComplex4ToNat D) where
  f := chainHomotopyEquiv4ToNatF E
  g := chainHomotopyEquiv4ToNatG E
  f_comm
    | 0 => E.f_comm0
    | 1 => E.f_comm1
    | 2 => E.f_comm2
    | 3 => by apply LinearMap.ext; intro _; rfl
    | _ + 4 => by apply LinearMap.ext; intro _; rfl
  g_comm
    | 0 => E.g_comm0
    | 1 => E.g_comm1
    | 2 => E.g_comm2
    | 3 => by apply LinearMap.ext; intro _; rfl
    | _ + 4 => by apply LinearMap.ext; intro _; rfl
  hC := chainHomotopyEquiv4ToNatHC E
  hD := chainHomotopyEquiv4ToNatHD E
  gf_zero := E.gf0
  gf_succ
    | 0 => by
        apply LinearMap.ext; intro (x : C.C1)
        have h : E.g1 (E.f1 x) + (C.d0 (E.hC1 x) + E.hC2 (C.d1 x)) = x :=
          LinearMap.ext_iff.mp E.gf1 x
        change (E.g1 (E.f1 x) + C.d0 (E.hC1 x)) + E.hC2 (C.d1 x) = x
        rw [add_assoc]
        exact h
    | 1 => by
        apply LinearMap.ext; intro (x : C.C2)
        have h : E.g2 (E.f2 x) + (C.d1 (E.hC2 x) + E.hC3 (C.d2 x)) = x :=
          LinearMap.ext_iff.mp E.gf2 x
        change (E.g2 (E.f2 x) + C.d1 (E.hC2 x)) + E.hC3 (C.d2 x) = x
        rw [add_assoc]
        exact h
    | 2 => by
        apply LinearMap.ext; intro (x : C.C3)
        have h : E.g3 (E.f3 x) + C.d2 (E.hC3 x) = x := LinearMap.ext_iff.mp E.gf3 x
        change (E.g3 (E.f3 x) + C.d2 (E.hC3 x)) + 0 = x
        rw [add_zero]
        exact h
    | 3 => by apply LinearMap.ext; rintro ⟨⟩; rfl
    | _ + 4 => by apply LinearMap.ext; rintro ⟨⟩; rfl
  fg_zero := E.fg0
  fg_succ
    | 0 => by
        apply LinearMap.ext; intro (w : D.C1)
        have h : E.f1 (E.g1 w) + (D.d0 (E.hD1 w) + E.hD2 (D.d1 w)) = w :=
          LinearMap.ext_iff.mp E.fg1 w
        change (E.f1 (E.g1 w) + D.d0 (E.hD1 w)) + E.hD2 (D.d1 w) = w
        rw [add_assoc]
        exact h
    | 1 => by
        apply LinearMap.ext; intro (w : D.C2)
        have h : E.f2 (E.g2 w) + (D.d1 (E.hD2 w) + E.hD3 (D.d2 w)) = w :=
          LinearMap.ext_iff.mp E.fg2 w
        change (E.f2 (E.g2 w) + D.d1 (E.hD2 w)) + E.hD3 (D.d2 w) = w
        rw [add_assoc]
        exact h
    | 2 => by
        apply LinearMap.ext; intro (w : D.C3)
        have h : E.f3 (E.g3 w) + D.d2 (E.hD3 w) = w := LinearMap.ext_iff.mp E.fg3 w
        change (E.f3 (E.g3 w) + D.d2 (E.hD3 w)) + 0 = w
        rw [add_zero]
        exact h
    | 3 => by apply LinearMap.ext; rintro ⟨⟩; rfl
    | _ + 4 => by apply LinearMap.ext; rintro ⟨⟩; rfl

theorem equivariantChainHomotopyEquiv4ToNat {R : Type u} [CommRing R]
    {C D : ChainComplex4.{u, v, v, v, v} R}
    {α : ChainEndo4 C} {β : ChainEndo4 D} {E : ChainHomotopyEquiv4 C D}
    (hE : EquivariantChainHomotopyEquiv4 α β E) :
    EquivariantNatChainHomotopyEquiv
      (chainEndo4ToNat α) (chainEndo4ToNat β) (chainHomotopyEquiv4ToNat E) where
  f_eq
    | 0 => hE.f0_eq | 1 => hE.f1_eq | 2 => hE.f2_eq | 3 => hE.f3_eq
    | _ + 4 => by apply LinearMap.ext; intro _; rfl
  g_eq
    | 0 => hE.g0_eq | 1 => hE.g1_eq | 2 => hE.g2_eq | 3 => hE.g3_eq
    | _ + 4 => by apply LinearMap.ext; intro _; rfl
  hC_eq
    | 0 => hE.hC1_eq | 1 => hE.hC2_eq | 2 => hE.hC3_eq
    | 3 => by
        apply LinearMap.ext; intro (_ : ZeroNatMod.{v})
        change (0 : C.C3) = α.α3 0
        exact (map_zero α.α3).symm
    | _ + 4 => by apply LinearMap.ext; intro _; rfl
  hD_eq
    | 0 => hE.hD1_eq | 1 => hE.hD2_eq | 2 => hE.hD3_eq
    | 3 => by
        apply LinearMap.ext; intro (_ : ZeroNatMod.{v})
        change (0 : D.C3) = β.α3 0
        exact (map_zero β.α3).symm
    | _ + 4 => by apply LinearMap.ext; intro _; rfl

private theorem planarActOuter3_comm {R : Type u} [CommRing R] (h t : R)
    (a₁ b₁ a₂ b₂ : QuadExt R h t) :
    (planarActOuter3 h t a₁ b₁).comp (planarActOuter3 h t a₂ b₂) =
      (planarActOuter3 h t a₂ b₂).comp (planarActOuter3 h t a₁ b₁) := by
  apply LinearMap.ext; intro W; funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (simp [planarActOuter3, quadCoordMap]; ring)

private theorem planarActTwo_comm {R : Type u} [CommRing R] (h t : R)
    (a₁ b₁ a₂ b₂ : QuadExt R h t) :
    ((planarActLeft2 h t a₁).comp (planarActRight2 h t b₁)).comp
        ((planarActLeft2 h t a₂).comp (planarActRight2 h t b₂)) =
      ((planarActLeft2 h t a₂).comp (planarActRight2 h t b₂)).comp
        ((planarActLeft2 h t a₁).comp (planarActRight2 h t b₁)) := by
  apply LinearMap.ext; intro T; funext i j
  fin_cases i <;> fin_cases j <;>
    (simp [planarActLeft2, planarActRight2, quadCoordMap]; ring)

/-- Pairwise commutativity of two-boundary-arc outer operators `reidemeister3LeftOuterEndo4` and
`reidemeister3RightOuterEndo4` across arbitrary outer crossing parameters. -/
theorem reidemeister3LeftOuterEndo4_comm {R : Type u} [CommRing R] (h t : R)
    (a₁ b₁ a₂ b₂ : QuadExt R h t) (n : ℕ) :
    ((chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t a₁ b₁)).f n).comp
        ((chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t a₂ b₂)).f n) =
      ((chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t a₂ b₂)).f n).comp
        ((chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t a₁ b₁)).f n) := by
  have h3 := planarActOuter3_comm h t a₁ b₁ a₂ b₂
  have h2 := planarActTwo_comm h t a₁ b₁ a₂ b₂
  cases n with
  | zero => exact h3
  | succ n1 =>
    cases n1 with
    | zero =>
      apply LinearMap.ext; rintro ⟨u1, u2, u3⟩
      apply Prod.ext
      · exact LinearMap.ext_iff.mp h2 u1
      · apply Prod.ext
        · exact LinearMap.ext_iff.mp h2 u2
        · exact LinearMap.ext_iff.mp h2 u3
    | succ n2 =>
      cases n2 with
      | zero =>
        apply LinearMap.ext; rintro ⟨y1, w, y2⟩
        apply Prod.ext
        · change (a₁ * b₁) * ((a₂ * b₂) * y1) = (a₂ * b₂) * ((a₁ * b₁) * y1)
          exact mul_left_comm (a₁ * b₁) (a₂ * b₂) y1
        · apply Prod.ext
          · exact LinearMap.ext_iff.mp h3 w
          · change (a₁ * b₁) * ((a₂ * b₂) * y2) = (a₂ * b₂) * ((a₁ * b₁) * y2)
            exact mul_left_comm (a₁ * b₁) (a₂ * b₂) y2
      | succ n3 =>
        cases n3 with
        | zero => exact h2
        | succ _ => apply LinearMap.ext; intro _; rfl

theorem reidemeister3RightOuterEndo4_comm {R : Type u} [CommRing R] (h t : R)
    (a₁ b₁ a₂ b₂ : QuadExt R h t) (n : ℕ) :
    ((chainEndo4ToNat (reidemeister3RightOuterEndo4 h t a₁ b₁)).f n).comp
        ((chainEndo4ToNat (reidemeister3RightOuterEndo4 h t a₂ b₂)).f n) =
      ((chainEndo4ToNat (reidemeister3RightOuterEndo4 h t a₂ b₂)).f n).comp
        ((chainEndo4ToNat (reidemeister3RightOuterEndo4 h t a₁ b₁)).f n) :=
  reidemeister3LeftOuterEndo4_comm h t a₁ b₁ a₂ b₂ n

/-- **`r`-Crossing Outer-Tangle Welded Deformed `(h, t)` Reidemeister III Chain-Homotopy
Equivalence (For Arbitrary `r : ℕ`)**:
welds any `r` outer boundary-arc saddle operators `(a i, b i)` (`i : Fin r`) onto the 3-crossing
deformed `(h, t)` Reidemeister III equivalence `reidemeister3_chainHomotopyEquiv h t`, yielding
two-sided chain-homotopy equivalences and `R`-linear cohomology isomorphisms across **all**
`(r + 4)` cochain degrees (`H⁰` and `H^{n+1}` for all `n : ℕ`). -/
def iteratedOuterTangle_reidemeister3_chainHomotopyEquiv
    {R : Type u} [CommRing R] (h t : R) (r : ℕ)
    (a b : Fin r → QuadExt R h t) :
    NatChainHomotopyEquiv
      (iteratedOuterWeldedComplex r
        (chainComplex4ToNat (reidemeister3LeftComplex4 R h t))
        (fun i => chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t (a i) (b i)))
        (fun i j n => reidemeister3LeftOuterEndo4_comm h t (a i) (b i) (a j) (b j) n))
      (iteratedOuterWeldedComplex r
        (chainComplex4ToNat (reidemeister3RightComplex4 R h t))
        (fun i => chainEndo4ToNat (reidemeister3RightOuterEndo4 h t (a i) (b i)))
        (fun i j n => reidemeister3RightOuterEndo4_comm h t (a i) (b i) (a j) (b j) n)) :=
  iteratedOuterWelding_chainHomotopyEquiv r
    (fun i => chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t (a i) (b i)))
    (fun i => chainEndo4ToNat (reidemeister3RightOuterEndo4 h t (a i) (b i)))
    (fun i j n => reidemeister3LeftOuterEndo4_comm h t (a i) (b i) (a j) (b j) n)
    (fun i j n => reidemeister3RightOuterEndo4_comm h t (a i) (b i) (a j) (b j) n)
    (chainHomotopyEquiv4ToNat (reidemeister3_chainHomotopyEquiv h t))
    (fun i => equivariantChainHomotopyEquiv4ToNat
      (reidemeister3_allDegree_twoArc_biequivariant h t (a i) (b i)))

/-- Scalar `R`-action outer endomorphism `c • id` on any `ChainComplex4 R` (commuting with all
linear differentials, chain maps, and homotopies, modeling scalar/handle-collar outer saddle factors
on 4D 2-handle slide mapping cones). -/
def scalarChainEndo4 {R : Type u} [CommRing R]
    (C : ChainComplex4.{u, v, v, v, v} R) (c : R) :
    ChainEndo4 C where
  α0 := c • LinearMap.id
  α1 := c • LinearMap.id
  α2 := c • LinearMap.id
  α3 := c • LinearMap.id
  comm0 := by apply LinearMap.ext; intro x; simp
  comm1 := by apply LinearMap.ext; intro x; simp
  comm2 := by apply LinearMap.ext; intro x; simp

private theorem scalarChainEndo4_equivariant {R : Type u} [CommRing R]
    {C D : ChainComplex4.{u, v, v, v, v} R} (E : ChainHomotopyEquiv4 C D) (c : R) :
    EquivariantChainHomotopyEquiv4 (scalarChainEndo4 C c) (scalarChainEndo4 D c) E :=
  { f0_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    f1_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    f2_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    f3_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    g0_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    g1_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    g2_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    g3_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    hC1_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    hC2_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    hC3_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    hD1_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    hD2_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4]
    hD3_eq := by apply LinearMap.ext; intro x; simp [scalarChainEndo4] }

theorem scalarChainEndo4_nat_comm {R : Type u} [CommRing R]
    (C : ChainComplex4.{u, v, v, v, v} R) (c₁ c₂ : R) (n : ℕ) :
    ((chainEndo4ToNat (scalarChainEndo4 C c₁)).f n).comp
        ((chainEndo4ToNat (scalarChainEndo4 C c₂)).f n) =
      ((chainEndo4ToNat (scalarChainEndo4 C c₂)).f n).comp
        ((chainEndo4ToNat (scalarChainEndo4 C c₁)).f n) := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro (x : C.C0)
    change c₁ • (c₂ • x) = c₂ • (c₁ • x)
    rw [smul_smul, mul_comm, smul_smul]
  | succ n1 =>
    cases n1 with
    | zero =>
      apply LinearMap.ext; intro (x : C.C1)
      change c₁ • (c₂ • x) = c₂ • (c₁ • x)
      rw [smul_smul, mul_comm, smul_smul]
    | succ n2 =>
      cases n2 with
      | zero =>
        apply LinearMap.ext; intro (x : C.C2)
        change c₁ • (c₂ • x) = c₂ • (c₁ • x)
        rw [smul_smul, mul_comm, smul_smul]
      | succ n3 =>
        cases n3 with
        | zero =>
          apply LinearMap.ext; intro (x : C.C3)
          change c₁ • (c₂ • x) = c₂ • (c₁ • x)
          rw [smul_smul, mul_comm, smul_smul]
        | succ _ => apply LinearMap.ext; intro _; rfl

/-- **`r`-Crossing Outer-Collar Welded 4D 2-Handle Slide Chain-Homotopy Equivalence**:
lifts the deformed `(h, t)` 4D 2-handle slide mapping-cone equivalence
`(handleSlide_twoHandleCone_chainHomotopyEquiv h t).1` across an arbitrary `r`-crossing tower of
collar operators `c : Fin r → R`. -/
def iteratedOuterTangle_handleSlide_chainHomotopyEquiv
    {R : Type} [CommRing R] (h t : R) (r : ℕ) (c : Fin r → R) :
    NatChainHomotopyEquiv
      (iteratedOuterWeldedComplex r
        (chainComplex4ToNat (mappingConeComplex4 (slidBandMergeChainMap h t)))
        (fun i => chainEndo4ToNat (scalarChainEndo4 _ (c i)))
        (fun i j n => scalarChainEndo4_nat_comm _ (c i) (c j) n))
      (iteratedOuterWeldedComplex r
        (chainComplex4ToNat (mappingConeComplex4 (directBandMergeChainMap h t)))
        (fun i => chainEndo4ToNat (scalarChainEndo4 _ (c i)))
        (fun i j n => scalarChainEndo4_nat_comm _ (c i) (c j) n)) :=
  iteratedOuterWelding_chainHomotopyEquiv r
    (fun i => chainEndo4ToNat (scalarChainEndo4 _ (c i)))
    (fun i => chainEndo4ToNat (scalarChainEndo4 _ (c i)))
    (fun i j n => scalarChainEndo4_nat_comm _ (c i) (c j) n)
    (fun i j n => scalarChainEndo4_nat_comm _ (c i) (c j) n)
    (chainHomotopyEquiv4ToNat (handleSlide_twoHandleCone_chainHomotopyEquiv h t).1)
    (fun i => equivariantChainHomotopyEquiv4ToNat
      (scalarChainEndo4_equivariant (handleSlide_twoHandleCone_chainHomotopyEquiv h t).1 (c i)))

/-- Hom-tensor pairing `(I → M)` of an `ℕ`-graded cochain complex `C` with an index set `I`
(modeling tensoring with a `2^m`-dimensional basis of `allPlusHorizontalSubmodule`). -/
abbrev indexedTensorNatComplex {R : Type u} [CommRing R] (I : Type v)
    (C : NatCochainComplex.{u, v} R) : NatCochainComplex.{u, v} R where
  obj n := I → C.obj n
  d n :=
    { toFun := fun φ idx => C.d n (φ idx)
      map_add' := fun φ ψ => by funext idx; exact map_add (C.d n) (φ idx) (ψ idx)
      map_smul' := fun r φ => by funext idx; exact map_smul (C.d n) r (φ idx) }
  d_sq n := by
    apply LinearMap.ext; intro φ; funext idx
    exact LinearMap.ext_iff.mp (C.d_sq n) (φ idx)

/-- **Functorial Cohomology Invariance of `r`-Crossing Welded Reidemeister III & 4D Handle-Slide
Equivalences Paired With the `2^m` `allPlus` Sign-Profile Sector**:
every `E : NatChainHomotopyEquiv C D` lifts componentwise across `(Fin m → Bool) → C.obj n`
(`2^m` `allPlus` horizontal recipient profiles), inducing `R`-linear cohomology isomorphisms across
all degrees `H⁰` and `H^{n+1}` (`n : ℕ`). -/
def allPlusIndexed_natChainHomotopyEquiv {R : Type u} [CommRing R] (I : Type v)
    {C D : NatCochainComplex.{u, v} R} (E : NatChainHomotopyEquiv C D) :
    NatChainHomotopyEquiv (indexedTensorNatComplex I C) (indexedTensorNatComplex I D) where
  f n :=
    { toFun := fun φ idx => E.f n (φ idx)
      map_add' := fun φ ψ => by funext idx; exact map_add (E.f n) (φ idx) (ψ idx)
      map_smul' := fun r φ => by funext idx; exact map_smul (E.f n) r (φ idx) }
  g n :=
    { toFun := fun ψ idx => E.g n (ψ idx)
      map_add' := fun φ ψ => by funext idx; exact map_add (E.g n) (φ idx) (ψ idx)
      map_smul' := fun r φ => by funext idx; exact map_smul (E.g n) r (φ idx) }
  f_comm n := by
    apply LinearMap.ext; intro φ; funext idx
    exact LinearMap.ext_iff.mp (E.f_comm n) (φ idx)
  g_comm n := by
    apply LinearMap.ext; intro ψ; funext idx
    exact LinearMap.ext_iff.mp (E.g_comm n) (ψ idx)
  hC n :=
    { toFun := fun φ idx => E.hC n (φ idx)
      map_add' := fun φ ψ => by funext idx; exact map_add (E.hC n) (φ idx) (ψ idx)
      map_smul' := fun r φ => by funext idx; exact map_smul (E.hC n) r (φ idx) }
  hD n :=
    { toFun := fun ψ idx => E.hD n (ψ idx)
      map_add' := fun φ ψ => by funext idx; exact map_add (E.hD n) (φ idx) (ψ idx)
      map_smul' := fun r φ => by funext idx; exact map_smul (E.hD n) r (φ idx) }
  gf_zero := by
    apply LinearMap.ext; intro φ; funext idx
    exact LinearMap.ext_iff.mp E.gf_zero (φ idx)
  gf_succ n := by
    apply LinearMap.ext; intro φ; funext idx
    exact LinearMap.ext_iff.mp (E.gf_succ n) (φ idx)
  fg_zero := by
    apply LinearMap.ext; intro ψ; funext idx
    exact LinearMap.ext_iff.mp E.fg_zero (ψ idx)
  fg_succ n := by
    apply LinearMap.ext; intro ψ; funext idx
    exact LinearMap.ext_iff.mp (E.fg_succ n) (ψ idx)

end IteratedMultiCrossingOuterWelding

/-!
## Section 5: Validated Circle-Bijection Saddle Edges, Circle-Changing Outer Merge/Split R3 Welding,
Non-Split `H⁻¹ = 0` Cochain-SES Sewing, and Nonzero-Differential DVR Cable Gauss–Manin Reduction

Addresses the structural sharpness and connection points from Early Draft Feedback #10:
1. `ValidPlanarSaddleEdge` enforces input-circle distinctness (`c₁ ≠ c₂`) and exact spectator-circle
   bijections (`{x : I₁ // x ≠ c₂} ≃ I₂` for `2 → 1` merge, `I₁ ≃ {y : I₂ // y ≠ d₂}` for `1 → 2`
   split), proving `|I₁| = |I₂| + 1` or `|I₂| = |I₁| + 1` (`ValidPlanarSaddleEdge.card_step_and_fibers`)
   and ruling out degenerate `k → k` self-merges (`validPlanarSaddleEdge_self_isEmpty`).
2. `twoStateOuterCone` and `weldedTwoStateOuterCone_natChainHomotopyEquiv` weld local equivalences
   across circle-changing two-state outer crossings `(C₀ →[S_C] C₁) ≃ (D₀ →[S_D] D₁)`, instantiated
   via `reidemeister3_allDegree_twoArc_biequivariant` on concrete 1-outer-crossing planar merge
   (`k + 1 → k` circles) and planar split (`k → k + 1` circles) saddles acting on boundary arc `0`
   of the 3-crossing deformed `(h, t)` Reidemeister-III complex.
3. `hNegOneZeroLayer` explicitly separates `H⁻¹(L) = 0` from `H⁰(L) ≅ k ≠ 0`, and
   `nonSplitSewedExtension` constructs a twisted cochain short exact sequence
   `0 → F →[ι] E →[π] L → 0` that admits **no cochain splitting** (`¬ ∃ σ : ChainMap4 L E, ...`)
   whenever `w₃ ∉ im(F.d2)`, while `cochainSESConnectingHom = 0` injects `H⁰(F) ↪ H⁰(E)`.
4. `cableGaussManinComplex4` builds the cochain complex directly on `MultiRecipientCable` with
   **both** nonzero coboundaries (`d1 ≠ 0`, `B2Submodule ≠ ⊥`) **and** nonzero Gauss–Manin
   connection (`d2 ≠ 0`), proving `C.H2 ≃ₗ[R] ker ∇_m`, exact mod-`π` `DVRModPiCochainReduction`
   over `DVRPolyAtZero k` with `cap_V (c_V ε) = E_V ε` and `resCable (cap_V z) = cap_k (R_gm.h2Map z)`
   in the final theorem, bijective `h2QuotMap` (`δ_Bock = 0`), and `Module.finrank k E_sew.H2 = 2^m`
   inside the non-split extension `E_sew`.
-/

section ValidatedSaddlesCircleWeldingAndGaussManinDVR



universe u v

private theorem units_map_sq_eq' {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    (f : A₁ →+* A₂) (u : A₁ˣ) :
    f (u.1 ^ 2) = (Units.map f.toMonoidHom u).1 ^ 2 :=
  map_pow f u.1 2

private theorem card_ne_add_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  let e : {x : α // x ≠ a} ⊕ Unit ≃ α :=
    { toFun := fun s => Sum.elim Subtype.val (fun _ => a) s
      invFun := fun x => if h : x = a then Sum.inr () else Sum.inl ⟨x, h⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨⟩)
        · dsimp; simp [hx]
        · dsimp; simp
      right_inv := fun x => by
        by_cases h : x = a
        · subst h; simp
        · simp [h] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_unit] at hc
  exact hc

/-- Validated planar saddle edge (`2 → 1` `merge` or `1 → 2` `split`) enforcing distinct merged/split
circles and an explicit spectator-circle bijection. -/
inductive ValidPlanarSaddleEdge (I₁ I₂ : Type*)
  | merge (fwd : I₁ → I₂) (c₁ c₂ : I₁) (c_out : I₂)
      (hc_ne : c₁ ≠ c₂) (hfwd₁ : fwd c₁ = c_out) (hfwd₂ : fwd c₂ = c_out)
      (equiv : {x : I₁ // x ≠ c₂} ≃ I₂)
      (hequiv : ∀ u : {x : I₁ // x ≠ c₂}, equiv u = fwd u.1)
  | split (fwd : I₁ → I₂) (c_in : I₁) (d₁ d₂ : I₂)
      (hd_ne : d₁ ≠ d₂) (hfwd_in : fwd c_in = d₁)
      (equiv : I₁ ≃ {y : I₂ // y ≠ d₂})
      (hequiv : ∀ x : I₁, (equiv x).1 = fwd x)

/-- Erasure from `ValidPlanarSaddleEdge` to the underlying `PlanarSaddleEdge`. -/
def ValidPlanarSaddleEdge.toPlanarSaddleEdge {I₁ I₂ : Type*} :
    ValidPlanarSaddleEdge I₁ I₂ → PlanarSaddleEdge I₁ I₂
  | .merge fwd c₁ c₂ c_out _ _ _ _ _ => .merge fwd c₁ c₂ c_out
  | .split fwd c_in d₁ d₂ _ _ _ _ => .split fwd c_in d₁ d₂

/-- Exact circle-count step law and fiber characterization for `ValidPlanarSaddleEdge`:
every `merge` decreases circle count by `1` (`|I₁| = |I₂| + 1`, with `fwd x = c_out ↔ x = c₁ ∨ x = c₂`),
and every `split` increases circle count by `1` (`|I₂| = |I₁| + 1`, with `Function.Injective fwd`). -/
theorem ValidPlanarSaddleEdge.card_step_and_fibers {I₁ I₂ : Type*}
    [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂]
    (e : ValidPlanarSaddleEdge I₁ I₂) :
    match e with
    | .merge fwd c₁ c₂ c_out _ _ _ _ _ =>
        Fintype.card I₁ = Fintype.card I₂ + 1 ∧
          Function.Surjective fwd ∧
          (∀ x : I₁, fwd x = c_out ↔ x = c₁ ∨ x = c₂)
    | .split fwd _ _ d₂ _ _ _ _ =>
        Fintype.card I₂ = Fintype.card I₁ + 1 ∧
          Function.Injective fwd ∧
          (∀ x : I₁, fwd x ≠ d₂) := by
  cases e with
  | merge fwd c₁ c₂ c_out hc_ne hfwd₁ hfwd₂ equiv hequiv =>
      have hcard_sub := card_ne_add_one c₂
      refine ⟨?_, ?_, ?_⟩
      · have heq := Fintype.card_congr equiv
        omega
      · intro y
        refine ⟨(equiv.symm y).1, ?_⟩
        rw [← hequiv (equiv.symm y), Equiv.apply_symm_apply]
      · intro x
        constructor
        · intro hx
          by_cases hxc₂ : x = c₂
          · exact Or.inr hxc₂
          · left
            have h_eq : equiv ⟨x, hxc₂⟩ = equiv ⟨c₁, hc_ne⟩ := by
              rw [hequiv, hequiv, hx, hfwd₁]
            exact congrArg Subtype.val (equiv.injective h_eq)
        · rintro (rfl | rfl)
          · exact hfwd₁
          · exact hfwd₂
  | split fwd c_in d₁ d₂ hd_ne hfwd_in equiv hequiv =>
      have hcard_sub := card_ne_add_one d₂
      refine ⟨?_, ?_, ?_⟩
      · have heq := Fintype.card_congr equiv
        omega
      · intro x₁ x₂ hfx
        apply equiv.injective
        apply Subtype.ext
        rw [hequiv, hequiv, hfx]
      · intro x
        rw [← hequiv x]
        exact (equiv x).2

/-- **No Degenerate `k → k` Self-Merge or Self-Split**:
for every finite circle index type `I`, `ValidPlanarSaddleEdge I I` is empty (in particular ruling
out `n = 1` single-circle `1 → 1` self-merges). -/
theorem validPlanarSaddleEdge_self_isEmpty (I : Type*) [Fintype I] :
    IsEmpty (ValidPlanarSaddleEdge I I) := by
  classical
  refine ⟨fun e => ?_⟩
  have h := ValidPlanarSaddleEdge.card_step_and_fibers e
  cases e <;> dsimp only at h <;> omega

/-- Concrete validated `2 → 1` planar merge (`Fin 2 → Fin 1`) and `1 → 2` planar split
(`Fin 1 → Fin 2`) edges witnessing non-vacuity of `ValidPlanarSaddleEdge`. -/
def concreteValidMergeFin2ToFin1 : ValidPlanarSaddleEdge (Fin 2) (Fin 1) :=
  .merge (fun _ => 0) 0 1 0 (by decide) rfl rfl
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, by decide⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        fin_cases x
        · rfl
        · exact absurd rfl hx
      right_inv := fun y => by fin_cases y; rfl }
    (fun _ => rfl)

def concreteValidSplitFin1ToFin2 : ValidPlanarSaddleEdge (Fin 1) (Fin 2) :=
  .split (fun _ => 0) 0 0 1 (by decide) rfl
    { toFun := fun _ => ⟨0, by decide⟩
      invFun := fun _ => 0
      left_inv := fun x => by fin_cases x; rfl
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        fin_cases y
        · rfl
        · exact absurd rfl hy }
    (fun _ => rfl)

/-- Cochain map `S : C₀ → C₁` between two `ℕ`-graded cochain complexes over `R` (allowing `C₀` and
`C₁` to have distinct circle counts, such as `C_{R3} ⊗ A` vs. `C_{R3}`). -/
structure NatChainMap {R : Type u} [CommRing R]
    (C₀ C₁ : NatCochainComplex.{u, v} R) where
  f : ∀ n : ℕ, C₀.obj n →ₗ[R] C₁.obj n
  comm : ∀ n : ℕ, (C₁.d n).comp (f n) = (f (n + 1)).comp (C₀.d n)

/-- Two-state outer-crossing mapping cone `Cone(S : C₀ → C₁)` in `NatCochainComplex R`. -/
def twoStateOuterCone {R : Type u} [CommRing R]
    {C₀ C₁ : NatCochainComplex.{u, v} R} (S : NatChainMap C₀ C₁) :
    NatCochainComplex.{u, v} R where
  obj
    | 0 => C₀.obj 0
    | n + 1 => C₀.obj (n + 1) × C₁.obj n
  addGrp
    | 0 => C₀.addGrp 0
    | n + 1 => inferInstance
  mod
    | 0 => C₀.mod 0
    | n + 1 => inferInstance
  d
    | 0 => (C₀.d 0).prod (S.f 0)
    | n + 1 =>
        ((C₀.d (n + 1)).comp (LinearMap.fst R (C₀.obj (n + 1)) (C₁.obj n))).prod
          ((S.f (n + 1)).comp (LinearMap.fst R (C₀.obj (n + 1)) (C₁.obj n)) -
            (C₁.d n).comp (LinearMap.snd R (C₀.obj (n + 1)) (C₁.obj n)))
  d_sq
    | 0 => by
        apply LinearMap.ext; intro x
        apply Prod.ext
        · exact LinearMap.congr_fun (C₀.d_sq 0) x
        · have hs : C₁.d 0 (S.f 0 x) = S.f 1 (C₀.d 0 x) :=
            LinearMap.congr_fun (S.comm 0) x
          change S.f 1 (C₀.d 0 x) - C₁.d 0 (S.f 0 x) = 0
          rw [hs, sub_self]
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (C₀.d_sq (n + 1)) x
        · have hs : C₁.d (n + 1) (S.f (n + 1) x) = S.f (n + 2) (C₀.d (n + 1) x) :=
            LinearMap.congr_fun (S.comm (n + 1)) x
          have hd : C₁.d (n + 1) (C₁.d n y) = 0 :=
            LinearMap.congr_fun (C₁.d_sq n) y
          change S.f (n + 2) (C₀.d (n + 1) x) - C₁.d (n + 1) (S.f (n + 1) x - C₁.d n y) = 0
          rw [map_sub, hd, sub_zero, hs, sub_self]

/-- **Two-State Circle-Changing Outer-Crossing Welding Theorem**:
whenever `E₀ : C₀ ≃ D₀` and `E₁ : C₁ ≃ D₁` strictly intertwine outer saddle chain maps
`S_C : C₀ → C₁` and `S_D : D₀ → D₁` across all forward maps, backward maps, and chain homotopies,
`twoStateOuterCone S_C` and `twoStateOuterCone S_D` are chain-homotopy equivalent. -/
def weldedTwoStateOuterCone_natChainHomotopyEquiv {R : Type u} [CommRing R]
    {C₀ C₁ D₀ D₁ : NatCochainComplex.{u, v} R}
    (E₀ : NatChainHomotopyEquiv C₀ D₀) (E₁ : NatChainHomotopyEquiv C₁ D₁)
    (S_C : NatChainMap C₀ C₁) (S_D : NatChainMap D₀ D₁)
    (hf : ∀ n : ℕ, (E₁.f n).comp (S_C.f n) = (S_D.f n).comp (E₀.f n))
    (hg : ∀ n : ℕ, (E₁.g n).comp (S_D.f n) = (S_C.f n).comp (E₀.g n))
    (hhC : ∀ n : ℕ, (E₁.hC n).comp (S_C.f (n + 1)) = (S_C.f n).comp (E₀.hC n))
    (hhD : ∀ n : ℕ, (E₁.hD n).comp (S_D.f (n + 1)) = (S_D.f n).comp (E₀.hD n)) :
    NatChainHomotopyEquiv (twoStateOuterCone S_C) (twoStateOuterCone S_D) where
  f
    | 0 => E₀.f 0
    | n + 1 =>
        ((E₀.f (n + 1)).comp (LinearMap.fst R _ _)).prod
          ((E₁.f n).comp (LinearMap.snd R _ _))
  g
    | 0 => E₀.g 0
    | n + 1 =>
        ((E₀.g (n + 1)).comp (LinearMap.fst R _ _)).prod
          ((E₁.g n).comp (LinearMap.snd R _ _))
  f_comm
    | 0 => by
        apply LinearMap.ext; intro x
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.f_comm 0) x
        · exact (LinearMap.congr_fun (hf 0) x).symm
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.f_comm (n + 1)) x
        · have h1 : E₁.f (n + 1) (S_C.f (n + 1) x) = S_D.f (n + 1) (E₀.f (n + 1) x) :=
            LinearMap.congr_fun (hf (n + 1)) x
          have h2 : D₁.d n (E₁.f n y) = E₁.f (n + 1) (C₁.d n y) :=
            LinearMap.congr_fun (E₁.f_comm n) y
          change S_D.f (n + 1) (E₀.f (n + 1) x) - D₁.d n (E₁.f n y) =
            E₁.f (n + 1) (S_C.f (n + 1) x - C₁.d n y)
          rw [map_sub, h1, h2]
  g_comm
    | 0 => by
        apply LinearMap.ext; intro x
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.g_comm 0) x
        · exact (LinearMap.congr_fun (hg 0) x).symm
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.g_comm (n + 1)) x
        · have h1 : E₁.g (n + 1) (S_D.f (n + 1) x) = S_C.f (n + 1) (E₀.g (n + 1) x) :=
            LinearMap.congr_fun (hg (n + 1)) x
          have h2 : C₁.d n (E₁.g n y) = E₁.g (n + 1) (D₁.d n y) :=
            LinearMap.congr_fun (E₁.g_comm n) y
          change S_C.f (n + 1) (E₀.g (n + 1) x) - C₁.d n (E₁.g n y) =
            E₁.g (n + 1) (S_D.f (n + 1) x - D₁.d n y)
          rw [map_sub, h1, h2]
  hC
    | 0 => (E₀.hC 0).comp (LinearMap.fst R _ _)
    | n + 1 =>
        ((E₀.hC (n + 1)).comp (LinearMap.fst R _ _)).prod
          (-(E₁.hC n).comp (LinearMap.snd R _ _))
  hD
    | 0 => (E₀.hD 0).comp (LinearMap.fst R _ _)
    | n + 1 =>
        ((E₀.hD (n + 1)).comp (LinearMap.fst R _ _)).prod
          (-(E₁.hD n).comp (LinearMap.snd R _ _))
  gf_zero := by
    apply LinearMap.ext; intro x
    exact LinearMap.congr_fun E₀.gf_zero x
  gf_succ
    | 0 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.gf_succ 0) x
        · have h1 : E₁.hC 0 (S_C.f 1 x) = S_C.f 0 (E₀.hC 0 x) :=
            LinearMap.congr_fun (hhC 0) x
          have hy : E₁.g 0 (E₁.f 0 y) + E₁.hC 0 (C₁.d 0 y) = y :=
            LinearMap.congr_fun E₁.gf_zero y
          change E₁.g 0 (E₁.f 0 y) + S_C.f 0 (E₀.hC 0 x) +
              (-E₁.hC 0 (S_C.f 1 x - C₁.d 0 y)) = y
          rw [map_sub, neg_sub, h1]
          have hc : E₁.g 0 (E₁.f 0 y) + S_C.f 0 (E₀.hC 0 x) +
              (E₁.hC 0 (C₁.d 0 y) - S_C.f 0 (E₀.hC 0 x)) =
              E₁.g 0 (E₁.f 0 y) + E₁.hC 0 (C₁.d 0 y) := by abel
          rw [hc, hy]
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.gf_succ (n + 1)) x
        · have h1 : E₁.hC (n + 1) (S_C.f (n + 2) x) = S_C.f (n + 1) (E₀.hC (n + 1) x) :=
            LinearMap.congr_fun (hhC (n + 1)) x
          have hy : E₁.g (n + 1) (E₁.f (n + 1) y) + C₁.d n (E₁.hC n y) +
              E₁.hC (n + 1) (C₁.d (n + 1) y) = y :=
            LinearMap.congr_fun (E₁.gf_succ n) y
          change E₁.g (n + 1) (E₁.f (n + 1) y) +
              (S_C.f (n + 1) (E₀.hC (n + 1) x) - C₁.d n (-E₁.hC n y)) +
              (-E₁.hC (n + 1) (S_C.f (n + 2) x - C₁.d (n + 1) y)) = y
          rw [map_neg, sub_neg_eq_add, map_sub, neg_sub, h1]
          have hc : E₁.g (n + 1) (E₁.f (n + 1) y) +
              (S_C.f (n + 1) (E₀.hC (n + 1) x) + C₁.d n (E₁.hC n y)) +
              (E₁.hC (n + 1) (C₁.d (n + 1) y) - S_C.f (n + 1) (E₀.hC (n + 1) x)) =
              E₁.g (n + 1) (E₁.f (n + 1) y) + C₁.d n (E₁.hC n y) +
                E₁.hC (n + 1) (C₁.d (n + 1) y) := by abel
          rw [hc, hy]
  fg_zero := by
    apply LinearMap.ext; intro x
    exact LinearMap.congr_fun E₀.fg_zero x
  fg_succ
    | 0 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.fg_succ 0) x
        · have h1 : E₁.hD 0 (S_D.f 1 x) = S_D.f 0 (E₀.hD 0 x) :=
            LinearMap.congr_fun (hhD 0) x
          have hy : E₁.f 0 (E₁.g 0 y) + E₁.hD 0 (D₁.d 0 y) = y :=
            LinearMap.congr_fun E₁.fg_zero y
          change E₁.f 0 (E₁.g 0 y) + S_D.f 0 (E₀.hD 0 x) +
              (-E₁.hD 0 (S_D.f 1 x - D₁.d 0 y)) = y
          rw [map_sub, neg_sub, h1]
          have hc : E₁.f 0 (E₁.g 0 y) + S_D.f 0 (E₀.hD 0 x) +
              (E₁.hD 0 (D₁.d 0 y) - S_D.f 0 (E₀.hD 0 x)) =
              E₁.f 0 (E₁.g 0 y) + E₁.hD 0 (D₁.d 0 y) := by abel
          rw [hc, hy]
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (E₀.fg_succ (n + 1)) x
        · have h1 : E₁.hD (n + 1) (S_D.f (n + 2) x) = S_D.f (n + 1) (E₀.hD (n + 1) x) :=
            LinearMap.congr_fun (hhD (n + 1)) x
          have hy : E₁.f (n + 1) (E₁.g (n + 1) y) + D₁.d n (E₁.hD n y) +
              E₁.hD (n + 1) (D₁.d (n + 1) y) = y :=
            LinearMap.congr_fun (E₁.fg_succ n) y
          change E₁.f (n + 1) (E₁.g (n + 1) y) +
              (S_D.f (n + 1) (E₀.hD (n + 1) x) - D₁.d n (-E₁.hD n y)) +
              (-E₁.hD (n + 1) (S_D.f (n + 2) x - D₁.d (n + 1) y)) = y
          rw [map_neg, sub_neg_eq_add, map_sub, neg_sub, h1]
          have hc : E₁.f (n + 1) (E₁.g (n + 1) y) +
              (S_D.f (n + 1) (E₀.hD (n + 1) x) + D₁.d n (E₁.hD n y)) +
              (E₁.hD (n + 1) (D₁.d (n + 1) y) - S_D.f (n + 1) (E₀.hD (n + 1) x)) =
              E₁.f (n + 1) (E₁.g (n + 1) y) + D₁.d n (E₁.hD n y) +
                E₁.hD (n + 1) (D₁.d (n + 1) y) := by abel
          rw [hc, hy]

/-- Concrete circle-merging outer planar saddle `(C ⊗ QuadExt R h t) → C` (`k + 1 → k` circles in
basis `{1, X}` of `QuadExt R h t`) merging an outer spectator circle into boundary arc `0` via
`(φ 0, φ 1) ↦ φ 0 + α_X (φ 1)` where `α_X` is multiplication by `X = QuadExt.gen` on boundary arc `0`. -/
def outerCircleMergeNatMap {R : Type u} [CommRing R]
    {C : NatCochainComplex.{u, v} R} (αX : NatChainEndo C) :
    NatChainMap (indexedTensorNatComplex (ULift.{v} (Fin 2)) C) C where
  f n :=
    { toFun := fun φ => φ (ULift.up 0) + αX.f n (φ (ULift.up 1))
      map_add' := fun φ ψ => by
        dsimp only [indexedTensorNatComplex] at φ ψ
        change (φ (ULift.up 0) + ψ (ULift.up 0)) + αX.f n (φ (ULift.up 1) + ψ (ULift.up 1)) =
          (φ (ULift.up 0) + αX.f n (φ (ULift.up 1))) + (ψ (ULift.up 0) + αX.f n (ψ (ULift.up 1)))
        rw [map_add]; abel
      map_smul' := fun r φ => by
        dsimp only [indexedTensorNatComplex, RingHom.id_apply] at φ ⊢
        change r • φ (ULift.up 0) + αX.f n (r • φ (ULift.up 1)) =
          r • (φ (ULift.up 0) + αX.f n (φ (ULift.up 1)))
        rw [map_smul, smul_add] }
  comm n := by
    apply LinearMap.ext; intro φ
    dsimp only [indexedTensorNatComplex, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at φ ⊢
    have h1 : (C.d n) ((αX.f n) (φ (ULift.up 1))) = (αX.f (n + 1)) ((C.d n) (φ (ULift.up 1))) :=
      LinearMap.congr_fun (αX.comm n) (φ (ULift.up 1))
    rw [map_add, h1]

/-- Concrete circle-splitting outer planar saddle `C → (C ⊗ QuadExt R h t)` (`k → k + 1` circles in
basis `{1, X}` of `QuadExt R h t`, matching `planarSplitMap h t (z) = 1 ⊗ (X - h) z + X ⊗ z`)
splitting boundary arc `0` into an outer spectator circle. -/
def outerCircleSplitNatMap {R : Type u} [CommRing R]
    {C : NatCochainComplex.{u, v} R} (αXh : NatChainEndo C) :
    NatChainMap C (indexedTensorNatComplex (ULift.{v} (Fin 2)) C) where
  f n :=
    { toFun := fun x idx => if idx.down = 0 then αXh.f n x else x
      map_add' := fun x y => by
        funext idx
        change (if idx.down = 0 then αXh.f n (x + y) else x + y) =
          (if idx.down = 0 then αXh.f n x else x) + (if idx.down = 0 then αXh.f n y else y)
        split_ifs
        · exact map_add (αXh.f n) x y
        · rfl
      map_smul' := fun r x => by
        funext idx
        change (if idx.down = 0 then αXh.f n (r • x) else r • x) =
          r • (if idx.down = 0 then αXh.f n x else x)
        split_ifs
        · exact map_smul (αXh.f n) r x
        · rfl }
  comm n := by
    apply LinearMap.ext; intro x; funext idx
    dsimp only [indexedTensorNatComplex, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact LinearMap.congr_fun (αXh.comm n) x
    · rfl

/-- **Concrete Circle-Changing Outer Merge (`k + 1 → k`) and Outer Split (`k → k + 1`) Saddle
Welding Across 3-Crossing Deformed `(h, t)` Reidemeister III**:
uses `reidemeister3_allDegree_twoArc_biequivariant` at `(a, b) = (X, 1)` and `(a, b) = (X - h, 1)`
to weld both the circle-merging and circle-splitting outer saddles onto `reidemeister3LeftComplex4`
and `reidemeister3RightComplex4` over *every* commutative ring `R`. -/
def outerCircleMergeSaddle_reidemeister3_chainHomotopyEquiv
    {R : Type u} [CommRing R] (h t : R) :
    NatChainHomotopyEquiv
      (twoStateOuterCone
        (outerCircleMergeNatMap
          (C := chainComplex4ToNat (reidemeister3LeftComplex4 R h t))
          (chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t QuadExt.gen 1))))
      (twoStateOuterCone
        (outerCircleMergeNatMap
          (C := chainComplex4ToNat (reidemeister3RightComplex4 R h t))
          (chainEndo4ToNat (reidemeister3RightOuterEndo4 h t QuadExt.gen 1)))) := by
  let CL := chainComplex4ToNat (reidemeister3LeftComplex4 R h t)
  let CR := chainComplex4ToNat (reidemeister3RightComplex4 R h t)
  let αL := chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t QuadExt.gen 1)
  let αR := chainEndo4ToNat (reidemeister3RightOuterEndo4 h t QuadExt.gen 1)
  let E_base := chainHomotopyEquiv4ToNat (reidemeister3_chainHomotopyEquiv h t)
  have hEq := equivariantChainHomotopyEquiv4ToNat
    (reidemeister3_allDegree_twoArc_biequivariant h t (QuadExt.gen : QuadExt R h t) 1)
  let E_spec := allPlusIndexed_natChainHomotopyEquiv (ULift.{u} (Fin 2)) E_base
  refine weldedTwoStateOuterCone_natChainHomotopyEquiv E_spec E_base
    (outerCircleMergeNatMap (C := CL) αL) (outerCircleMergeNatMap (C := CR) αR) ?_ ?_ ?_ ?_
  · intro n; apply LinearMap.ext; intro φ
    dsimp only [E_spec, outerCircleMergeNatMap, indexedTensorNatComplex, allPlusIndexed_natChainHomotopyEquiv,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at φ ⊢
    rw [map_add]
    have h1 : E_base.f n (αL.f n (φ (ULift.up 1))) = αR.f n (E_base.f n (φ (ULift.up 1))) :=
      LinearMap.congr_fun (hEq.f_eq n) (φ (ULift.up 1))
    rw [h1]
  · intro n; apply LinearMap.ext; intro ψ
    dsimp only [E_spec, outerCircleMergeNatMap, indexedTensorNatComplex, allPlusIndexed_natChainHomotopyEquiv,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at ψ ⊢
    rw [map_add]
    have h1 : E_base.g n (αR.f n (ψ (ULift.up 1))) = αL.f n (E_base.g n (ψ (ULift.up 1))) :=
      LinearMap.congr_fun (hEq.g_eq n) (ψ (ULift.up 1))
    rw [h1]
  · intro n; apply LinearMap.ext; intro φ
    dsimp only [E_spec, outerCircleMergeNatMap, indexedTensorNatComplex, allPlusIndexed_natChainHomotopyEquiv,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at φ ⊢
    rw [map_add]
    have h1 : E_base.hC n (αL.f (n + 1) (φ (ULift.up 1))) = αL.f n (E_base.hC n (φ (ULift.up 1))) :=
      LinearMap.congr_fun (hEq.hC_eq n) (φ (ULift.up 1))
    rw [h1]
  · intro n; apply LinearMap.ext; intro ψ
    dsimp only [E_spec, outerCircleMergeNatMap, indexedTensorNatComplex, allPlusIndexed_natChainHomotopyEquiv,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at ψ ⊢
    rw [map_add]
    have h1 : E_base.hD n (αR.f (n + 1) (ψ (ULift.up 1))) = αR.f n (E_base.hD n (ψ (ULift.up 1))) :=
      LinearMap.congr_fun (hEq.hD_eq n) (ψ (ULift.up 1))
    rw [h1]

def outerCircleSplitSaddle_reidemeister3_chainHomotopyEquiv
    {R : Type u} [CommRing R] (h t : R) :
    NatChainHomotopyEquiv
      (twoStateOuterCone
        (outerCircleSplitNatMap
          (C := chainComplex4ToNat (reidemeister3LeftComplex4 R h t))
          (chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t
            (QuadExt.gen - QuadExt.ofBase h) 1))))
      (twoStateOuterCone
        (outerCircleSplitNatMap
          (C := chainComplex4ToNat (reidemeister3RightComplex4 R h t))
          (chainEndo4ToNat (reidemeister3RightOuterEndo4 h t
            (QuadExt.gen - QuadExt.ofBase h) 1)))) := by
  let CL := chainComplex4ToNat (reidemeister3LeftComplex4 R h t)
  let CR := chainComplex4ToNat (reidemeister3RightComplex4 R h t)
  let xh : QuadExt R h t := QuadExt.gen - QuadExt.ofBase h
  let αL := chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t xh 1)
  let αR := chainEndo4ToNat (reidemeister3RightOuterEndo4 h t xh 1)
  let E_base := chainHomotopyEquiv4ToNat (reidemeister3_chainHomotopyEquiv h t)
  have hEq := equivariantChainHomotopyEquiv4ToNat
    (reidemeister3_allDegree_twoArc_biequivariant h t xh 1)
  let E_spec := allPlusIndexed_natChainHomotopyEquiv (ULift.{u} (Fin 2)) E_base
  refine weldedTwoStateOuterCone_natChainHomotopyEquiv E_base E_spec
    (outerCircleSplitNatMap (C := CL) αL) (outerCircleSplitNatMap (C := CR) αR) ?_ ?_ ?_ ?_
  · intro n; apply LinearMap.ext; intro x; funext idx
    dsimp only [E_spec, outerCircleSplitNatMap, indexedTensorNatComplex, allPlusIndexed_natChainHomotopyEquiv,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact (LinearMap.congr_fun (hEq.f_eq n) x : E_base.f n (αL.f n x) = αR.f n (E_base.f n x))
    · rfl
  · intro n; apply LinearMap.ext; intro y; funext idx
    dsimp only [E_spec, outerCircleSplitNatMap, indexedTensorNatComplex, allPlusIndexed_natChainHomotopyEquiv,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact (LinearMap.congr_fun (hEq.g_eq n) y : E_base.g n (αR.f n y) = αL.f n (E_base.g n y))
    · rfl
  · intro n; apply LinearMap.ext; intro x; funext idx
    dsimp only [E_spec, outerCircleSplitNatMap, indexedTensorNatComplex, allPlusIndexed_natChainHomotopyEquiv,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact (LinearMap.congr_fun (hEq.hC_eq n) x : E_base.hC n (αL.f (n + 1) x) = αL.f n (E_base.hC n x))
    · rfl
  · intro n; apply LinearMap.ext; intro y; funext idx
    dsimp only [E_spec, outerCircleSplitNatMap, indexedTensorNatComplex, allPlusIndexed_natChainHomotopyEquiv,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact (LinearMap.congr_fun (hEq.hD_eq n) y : E_base.hD n (αR.f (n + 1) y) = αR.f n (E_base.hD n y))
    · rfl

/-- `H⁻¹`-vanishing quotient layer `k →[id] k →[0] k →[0] PUnit`:
has `H⁻¹ = H¹ = 0` (`∀ z : C1, d1 z = 0 → ∃ w : C0, d0 w = z`), while `H⁰ = H² ≅ k` is nontrivial
whenever `Nontrivial k` (explicitly separating `H⁻¹(L) = 0` from full acyclicity of `L`). -/
abbrev hNegOneZeroLayer (k : Type u) [CommRing k] :
    ChainComplex4.{u, u, u, u, u} k :=
  acyclicQuotientLayer k

/-- **Non-Split Twisted Cochain-SES Extension** `0 → F →[ι] E →[π] hNegOneZeroLayer k → 0`:
twists `d0`, `d1`, and `d2` by `τ : k →ₗ[k] F.C1` and `w₃ : F.C3`:
`E.d0 (x₀, a) = (F.d0 x₀ + τ a, a)`, `E.d1 (x₁, b) = (F.d1 x₁ - F.d1 (τ b), 0)`,
`E.d2 (x₂, c) = F.d2 x₂ + c • w₃`. Whenever `w₃ ∉ LinearMap.range F.d2`, no cochain map
`σ : ChainMap4 (hNegOneZeroLayer k) E` can split `π` in degree `0` (`π.f2 (σ.f2 1) = 1`). -/
def nonSplitSewedExtension {k : Type u} [CommRing k]
    (F : ChainComplex4.{u, u, u, u, u} k) (τ : k →ₗ[k] F.C1) (w₃ : F.C3) :
    ChainComplex4.{u, u, u, u, u} k where
  C0 := F.C0 × k
  C1 := F.C1 × k
  C2 := F.C2 × k
  C3 := F.C3
  d0 :=
    ((F.d0.comp (LinearMap.fst k F.C0 k)) + (τ.comp (LinearMap.snd k F.C0 k))).prod
      (LinearMap.snd k F.C0 k)
  d1 :=
    ((F.d1.comp (LinearMap.fst k F.C1 k)) - ((F.d1.comp τ).comp (LinearMap.snd k F.C1 k))).prod 0
  d2 :=
    (F.d2.comp (LinearMap.fst k F.C2 k)) +
      ((LinearMap.ringLmapEquivSelf k k F.C3).symm w₃).comp (LinearMap.snd k F.C2 k)
  d1_comp_d0 := by
    apply LinearMap.ext; intro ⟨x0, a⟩
    apply Prod.ext
    · have h0 : F.d1 (F.d0 x0) = 0 := LinearMap.congr_fun F.d1_comp_d0 x0
      change F.d1 (F.d0 x0 + τ a) - F.d1 (τ a) = 0
      rw [map_add, h0, zero_add, sub_self]
    · rfl
  d2_comp_d1 := by
    apply LinearMap.ext; intro ⟨x1, b⟩
    have h1 : F.d2 (F.d1 x1) = 0 := LinearMap.congr_fun F.d2_comp_d1 x1
    have h2 : F.d2 (F.d1 (τ b)) = 0 := LinearMap.congr_fun F.d2_comp_d1 (τ b)
    change F.d2 (F.d1 x1 - F.d1 (τ b)) + (0 : k) • w₃ = 0
    rw [map_sub, h1, h2, sub_self, zero_smul, add_zero]

def nonSplitSewedIncl {k : Type u} [CommRing k]
    (F : ChainComplex4.{u, u, u, u, u} k) (τ : k →ₗ[k] F.C1) (w₃ : F.C3) :
    ChainMap4 F (nonSplitSewedExtension F τ w₃) where
  f0 := LinearMap.inl k F.C0 k
  f1 := LinearMap.inl k F.C1 k
  f2 := LinearMap.inl k F.C2 k
  f3 := LinearMap.id
  comm0 := by
    apply LinearMap.ext; intro x0
    apply Prod.ext
    · change F.d0 x0 + τ 0 = F.d0 x0; rw [map_zero, add_zero]
    · rfl
  comm1 := by
    apply LinearMap.ext; intro x1
    apply Prod.ext
    · change F.d1 x1 - F.d1 (τ 0) = F.d1 x1; rw [map_zero, map_zero, sub_zero]
    · rfl
  comm2 := by
    apply LinearMap.ext; intro x2
    change F.d2 x2 + (0 : k) • w₃ = F.d2 x2
    rw [zero_smul, add_zero]

def nonSplitSewedProj {k : Type u} [CommRing k]
    (F : ChainComplex4.{u, u, u, u, u} k) (τ : k →ₗ[k] F.C1) (w₃ : F.C3) :
    ChainMap4 (nonSplitSewedExtension F τ w₃) (hNegOneZeroLayer k) where
  f0 := LinearMap.snd k F.C0 k
  f1 := LinearMap.snd k F.C1 k
  f2 := LinearMap.snd k F.C2 k
  f3 := 0
  comm0 := by apply LinearMap.ext; intro _; rfl
  comm1 := by apply LinearMap.ext; intro _; rfl
  comm2 := by apply LinearMap.ext; intro _; rfl

/-- **Non-Split `H⁻¹(L) = 0` Cochain-SES Theorem**:
1. `hNegOneZeroLayer k` has `H⁻¹ = 0` (`∀ z, L.d1 z = 0 → ∃ w, L.d0 w = z`) yet `Nontrivial L.H2`
   (`H⁰(L) ≠ 0` when `[Nontrivial k]`), distinguishing `H⁻¹(L) = 0` from total acyclicity.
2. Whenever `w₃ ∉ LinearMap.range F.d2`, `0 → F →[ι] nonSplitSewedExtension F τ w₃ →[π] L → 0`
   admits **no cochain-map splitting** (`¬ ∃ σ : ChainMap4 L E, π.f2 (σ.f2 1) = 1`).
3. Despite non-splitness, `cochainSESConnectingHom` vanishes identically (`δ = 0`), forcing
   `Function.Injective ι.H2Map`. -/
theorem nonSplitSewedExtension_no_splitting_and_H2_injective {k : Type u} [CommRing k] [Nontrivial k]
    (F : ChainComplex4.{u, u, u, u, u} k) (τ : k →ₗ[k] F.C1) (w₃ : F.C3)
    (hw₃ : w₃ ∉ LinearMap.range F.d2) :
    let L := hNegOneZeroLayer k
    let E := nonSplitSewedExtension F τ w₃
    let ι := nonSplitSewedIncl F τ w₃
    let π := nonSplitSewedProj F τ w₃
    (∀ z : L.C1, L.d1 z = 0 → ∃ w : L.C0, L.d0 w = z) ∧
      Nontrivial L.H2 ∧
      (¬ ∃ σ : ChainMap4 L E, π.f2 (σ.f2 1) = 1) ∧
      ∃ (hι2 : Function.Injective ι.f2) (hι3 : Function.Injective ι.f3)
        (hπ0 : Function.Surjective π.f0) (hπ1 : Function.Surjective π.f1)
        (hex1 : ∀ y : E.C1, π.f1 y = 0 → ∃ u : F.C1, ι.f1 u = y)
        (hex2 : ∀ v : E.C2, π.f2 v = 0 → ∃ x : F.C2, ι.f2 x = v),
        cochainSESConnectingHom ι π hι2 hι3 hπ0 hπ1 hex1 hex2 = 0 ∧
          Function.Injective ι.H2Map := by
  intro L E ι π
  have hL_Hneg1 : ∀ z : L.C1, L.d1 z = 0 → ∃ w : L.C0, L.d0 w = z := fun z _ => ⟨z, rfl⟩
  have hL_H2_nontriv : Nontrivial L.H2 := by
    refine ⟨⟨Submodule.Quotient.mk ⟨(0 : k), rfl⟩, Submodule.Quotient.mk ⟨(1 : k), rfl⟩, ?_⟩⟩
    intro h_eq
    have hsub : (⟨(1 : k), rfl⟩ : LinearMap.ker L.d2) - ⟨(0 : k), rfl⟩ ∈ L.B2Submodule := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, h_eq, sub_self]
    simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range] at hsub
    rcases hsub with ⟨u, hu⟩
    change (0 : k) = 1 - 0 at hu
    exact one_ne_zero (by linear_combination -hu)
  have hno_split : ¬ ∃ σ : ChainMap4 L E, π.f2 (σ.f2 1) = 1 := by
    rintro ⟨σ, hσ1⟩
    have hc2 := LinearMap.congr_fun σ.comm2 (1 : k)
    dsimp only [LinearMap.comp_apply] at hc2
    have hLd2 : L.d2 (1 : k) = PUnit.unit := rfl
    have hσf3 : σ.f3 PUnit.unit = 0 := by
      have hp : PUnit.unit = (0 : PUnit) := rfl
      rw [hp, map_zero]
    rw [hLd2, hσf3] at hc2
    let p : F.C2 × k := σ.f2 1
    have hp_d2 : F.d2 p.1 + p.2 • w₃ = 0 := hc2
    have hp2 : p.2 = 1 := hσ1
    rw [hp2, one_smul] at hp_d2
    apply hw₃
    refine ⟨-p.1, ?_⟩
    rw [map_neg]
    exact neg_eq_iff_add_eq_zero.mpr hp_d2
  have hι2 : Function.Injective ι.f2 := fun _ _ h => (Prod.ext_iff.mp h).1
  have hι3 : Function.Injective ι.f3 := Function.injective_id
  have hπ0 : Function.Surjective π.f0 := fun a => ⟨(0, a), rfl⟩
  have hπ1 : Function.Surjective π.f1 := fun b => ⟨(0, b), rfl⟩
  have hex1 : ∀ y : E.C1, π.f1 y = 0 → ∃ u : F.C1, ι.f1 u = y := fun ⟨u, b⟩ hb =>
    ⟨u, Prod.ext rfl hb.symm⟩
  have hex2 : ∀ v : E.C2, π.f2 v = 0 → ∃ x : F.C2, ι.f2 x = v := fun ⟨x, c⟩ hc =>
    ⟨x, Prod.ext rfl hc.symm⟩
  have hδ0 : cochainSESConnectingHom ι π hι2 hι3 hπ0 hπ1 hex1 hex2 = 0 :=
    cochainSES_connecting_vanishes_of_H_neg_one_zero ι π hι2 hι3 hπ0 hπ1 hex1 hex2 hL_Hneg1
  have hinj : Function.Injective ι.H2Map :=
    ((cochainSES_ker_H2Map_eq_range_connecting ι π hι2 hι3 hπ0 hπ1 hex1 hex2 (fun _ => rfl)).2).mp
      hδ0
  exact ⟨hL_Hneg1, hL_H2_nontriv, hno_split, hι2, hι3, hπ0, hπ1, hex1, hex2, hδ0, hinj⟩

/-- **Genuine Nonzero-Differential + Nontrivial-Coboundary Cable Gauss–Manin Cochain Complex**:
`0 → R →[r ↦ (r, 0)] R × MultiRecipientCable A m (s²) →[(r, w) ↦ (0, ∇_m w)] R × (ι → MultiRecipientCable A m (s²))`.
Has nontrivial coboundaries `B² = R × {0}` (`d1 ≠ 0`), nonzero Gauss–Manin connection `d2` whenever
`dA ≠ 0`, an extra `R`-factor `(1, 0) ∉ im(d2)` supporting non-split cochain-SES extensions, and
canonical cohomology isomorphism `H² ≃ₗ[R] ker(∇_m)`. -/
def cableGaussManinComplex4 {R A : Type u} {ι : Type} [CommRing R] [CommRing A] [Algebra R A]
    (dA : A →ₗ[R] (ι → A)) (m : ℕ) (s : Fin m → Aˣ) :
    ChainComplex4.{u, u, u, u, u} R where
  C0 := PUnit
  C1 := R
  C2 := R × MultiRecipientCable A m (fun r => (s r).1 ^ 2)
  C3 := R × (ι → MultiRecipientCable A m (fun r => (s r).1 ^ 2))
  d0 := 0
  d1 := LinearMap.inl R R (MultiRecipientCable A m (fun r => (s r).1 ^ 2))
  d2 :=
    (0 : (R × MultiRecipientCable A m (fun r => (s r).1 ^ 2)) →ₗ[R] R).prod
      ((multiRecipientCableDifferential dA m s).comp
        (LinearMap.snd R R (MultiRecipientCable A m (fun r => (s r).1 ^ 2))))
  d1_comp_d0 := rfl
  d2_comp_d1 := by
    apply LinearMap.ext; intro r
    apply Prod.ext
    · rfl
    · change multiRecipientCableDifferential dA m s 0 = 0
      exact map_zero _

/-- Canonical `R`-linear equivalence `H²(cableGaussManinComplex4 dA m s) ≃ₗ[R] ker(∇_m)` killing
the nontrivial coboundary summand `R × {0} = im(d1)`. -/
def cableGaussManinH2EquivKer {R A : Type u} {ι : Type} [CommRing R] [CommRing A] [Algebra R A]
    (dA : A →ₗ[R] (ι → A)) (m : ℕ) (s : Fin m → Aˣ) :
    (cableGaussManinComplex4 dA m s).H2 ≃ₗ[R]
      LinearMap.ker (multiRecipientCableDifferential dA m s) :=
  let C := cableGaussManinComplex4 dA m s
  let toKer : LinearMap.ker C.d2 →ₗ[R] LinearMap.ker (multiRecipientCableDifferential dA m s) :=
    { toFun := fun z =>
        ⟨z.1.2, by
          have hz : ((0 : R), multiRecipientCableDifferential dA m s z.1.2) = (0, 0) :=
            LinearMap.mem_ker.mp z.2
          exact (Prod.ext_iff.mp hz).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hB2 : C.B2Submodule ≤ LinearMap.ker toKer := by
    intro z hz
    simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range] at hz
    rcases hz with ⟨r, hr⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hr' : (r, (0 : MultiRecipientCable A m _)) = z.1 := hr
    exact (Prod.ext_iff.mp hr').2.symm
  let fwd : C.H2 →ₗ[R] LinearMap.ker (multiRecipientCableDifferential dA m s) :=
    Submodule.liftQ C.B2Submodule toKer hB2
  let bwd : LinearMap.ker (multiRecipientCableDifferential dA m s) →ₗ[R] C.H2 :=
    { toFun := fun w =>
        Submodule.Quotient.mk ⟨(0, w.1), LinearMap.mem_ker.mpr (Prod.ext rfl w.2)⟩
      map_add' := fun w₁ w₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact Prod.ext (zero_add (0 : R)).symm rfl
      map_smul' := fun r w => by
        dsimp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact Prod.ext (smul_zero r).symm rfl }
  { fwd with
    invFun := bwd
    left_inv := fun q => Quotient.inductionOn' q (fun z => by
      change Submodule.Quotient.mk ⟨(0, z.1.2), _⟩ = Submodule.Quotient.mk z
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨-z.1.1, ?_⟩
      change (-z.1.1, (0 : MultiRecipientCable A m _)) = (0 - z.1.1, z.1.2 - z.1.2)
      rw [zero_sub, sub_self])
    right_inv := fun _ => rfl }

/-- Explicit `R`-linear evaluation map `cap : H²(cableGaussManinComplex4 dA m s) →ₗ[R] MultiRecipientCable`
composing `cableGaussManinH2EquivKer` with the kernel inclusion. -/
def cableGaussManinCapMap {R A : Type u} {ι : Type} [CommRing R] [CommRing A] [Algebra R A]
    (dA : A →ₗ[R] (ι → A)) (m : ℕ) (s : Fin m → Aˣ) :
    (cableGaussManinComplex4 dA m s).H2 →ₗ[R]
      MultiRecipientCable A m (fun r => (s r).1 ^ 2) :=
  (LinearMap.ker (multiRecipientCableDifferential dA m s)).subtype.comp
    (cableGaussManinH2EquivKer dA m s).toLinearMap

private theorem mvPoly_map_surj_ker_and_tf {V k σ : Type*} [CommRing V] [CommRing k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0) :
    Function.Surjective (MvPolynomial.map resV : MvPolynomial σ V →+* MvPolynomial σ k) ∧
      (∀ P : MvPolynomial σ V,
        MvPolynomial.map resV P = 0 ↔ ∃ Q : MvPolynomial σ V, P = π • Q) ∧
      (∀ P : MvPolynomial σ V, π • P = 0 → P = 0) := by
  classical
  have hres_ι : resV.comp ι_kV = RingHom.id k := RingHom.ext hsec
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨MvPolynomial.map ι_kV p, ?_⟩
    rw [MvPolynomial.map_map, hres_ι, MvPolynomial.map_id]
  · intro P
    constructor
    · intro hP0
      have hcoeff0 : ∀ μ : σ →₀ ℕ, ∃ w : V, P.coeff μ = π * w := by
        intro μ
        apply (hker (P.coeff μ)).mp
        have hc := congrArg (fun R : MvPolynomial σ k => R.coeff μ) hP0
        rwa [MvPolynomial.coeff_map] at hc
      let Q : MvPolynomial σ V :=
        ∑ μ ∈ P.support, MvPolynomial.monomial μ (Classical.choose (hcoeff0 μ))
      refine ⟨Q, MvPolynomial.ext _ _ (fun μ => ?_)⟩
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      by_cases hμ : μ ∈ P.support
      · rw [Finset.sum_eq_single μ]
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
          exact Classical.choose_spec (hcoeff0 μ)
        · intro ν _ hν
          simp only [MvPolynomial.coeff_monomial, hν, ↓reduceIte]
        · intro hnot; exact absurd hμ hnot
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hμ, mul_zero]
        · intro ν hν
          have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
          simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
    · rintro ⟨Q, rfl⟩
      apply MvPolynomial.ext; intro μ
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul,
        map_mul, hres_π, zero_mul]
      rfl
  · intro P hP
    apply MvPolynomial.ext; intro μ
    change P.coeff μ = 0
    apply htf
    have hc : (π • P).coeff μ = 0 := congrArg (fun R : MvPolynomial σ V => R.coeff μ) hP
    rwa [MvPolynomial.coeff_smul, smul_eq_mul] at hc

/-- Over any `[CommRing V] [CommRing A] [Algebra V A]` with calibrated seam/slot data
`b² = ∏ t` and `∏ b = ∏ t`, every cable sign projector `multiRecipientCableIdempotent h2 s ε`
lies in both `LinearMap.ker (multiRecipientCableDifferential dA m s)` and
`allPlusHorizontalSubmodule h2 dA m s b t`. -/
private theorem multiRecipientCableIdempotent_mem_ker_and_allPlus
    {V A ι : Type*} [CommRing V] [CommRing A] [Algebra V A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[V] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i)
    (m : ℕ) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ)
    (hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (b r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A))
    (hcal : ∀ r : Fin m, (∏ i : Fin 8, b r i) = (∏ ℓ : Fin 11, (↑(t r ℓ) : A)))
    (ε : Fin m → Bool) :
    multiRecipientCableIdempotent h2 s ε ∈
        LinearMap.ker (multiRecipientCableDifferential dA m s) ∧
      multiRecipientCableIdempotent h2 s ε ∈
        allPlusHorizontalSubmodule (k := V) h2 dA m s b t := by
  have hker : multiRecipientCableIdempotent h2 s ε ∈
      LinearMap.ker (multiRecipientCableDifferential dA m s) := by
    rw [LinearMap.mem_ker]
    funext i
    apply (multiRecipientCableSignLinearEquiv (k := V) h2 m s).injective
    rw [Pi.zero_apply, map_zero]
    funext ε'
    rw [multiRecipientCable_intertwines_differential (k := V) h2 dA hLeib m s _ i ε']
    change dA (multiRecipientCableSignRingEquiv h2 m s
      (multiRecipientCableIdempotent h2 s ε) ε') i = 0
    dsimp only [multiRecipientCableIdempotent]
    rw [(multiRecipientCableSignRingEquiv h2 m s).apply_symm_apply]
    split_ifs
    · have h1 := hLeib i 1 1; rw [one_mul] at h1; linear_combination -h1
    · rw [map_zero, Pi.zero_apply]
  have hall : multiRecipientCableIdempotent h2 s ε ∈
      allPlusHorizontalSubmodule (k := V) h2 dA m s b t := by
    rw [allPlusHorizontalSubmodule_eq_ker_of_calibrated (k := V) h2 dA m s b t hb_sq hcal]
    exact hker
  exact ⟨hker, hall⟩

/-- Quadratic cover algebra `R[S, T][y] / (y² - F)` used in the Gauss–Manin DVR package. -/
abbrev GMQuadAlgebra.{w} (R : Type w) [CommRing R] (F : MvPolynomial (Fin 2) R) : Type w :=
  QuadExt (MvPolynomial (Fin 2) R) 0 F

/-- Residue ring homomorphism `V[S,T][y]/(y² - F_V) →+* k[S,T][y]/(y² - F_k)`. -/
noncomputable def gmQuadResRingHom.{w}
    {V k : Type w} [CommRing V] [CommRing k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k) :
    GMQuadAlgebra V F_V →+* GMQuadAlgebra k F_k :=
  quadExtZeroMapEqRingHom (R₁ := MvPolynomial (Fin 2) V) (R₂ := MvPolynomial (Fin 2) k)
    (t₁ := F_V) (t₂ := F_k) (MvPolynomial.map resV) hFV_red

/-- Scaled quadratic-cover first-jet differential on `R[S,T][y]/(y² - F)`. -/
noncomputable def gmQuadFirstJetDiff.{w}
    {R : Type w} [CommRing R] (half_base : R) (F : MvPolynomial (Fin 2) R) :
    GMQuadAlgebra R F →ₗ[R] (Fin 2 → GMQuadAlgebra R F) :=
  scaledQuadCoverFirstJetDifferential (k := R)
    (MvPolynomial.C half_base) F (fun i : Fin 2 => (MvPolynomial.pderiv i).toLinearMap)

/-- Bar-45 unit family `s_V(r) = u_V^(r + 1)` over `V`. -/
noncomputable def gmBarUnits.{w}
    {V : Type w} [CommRing V] (F_V : MvPolynomial (Fin 2) V) (w_V : Vˣ) (m : ℕ) :
    Fin m → (GMQuadAlgebra V F_V)ˣ :=
  fun r => (Units.map (algebraMap V (GMQuadAlgebra V F_V)).toMonoidHom w_V) ^ (r.1 + 1)

/-- Calibrated 8-seam branch weights `b_V(r, i) = u_V^{|incidentSlots(i)|}` over `V`. -/
noncomputable def gmSlotBranches.{w}
    {V : Type w} [CommRing V] (F_V : MvPolynomial (Fin 2) V) (w_V : Vˣ) (m : ℕ) :
    Fin m → Fin 8 → GMQuadAlgebra V F_V :=
  fun _ i => ((Units.map (algebraMap V (GMQuadAlgebra V F_V)).toMonoidHom w_V).1) ^
    (incidentSlots i).card

/-- Calibrated 11-slot units `t_V(r, ℓ) = u_V²` over `V`. -/
noncomputable def gmSlotUnits.{w}
    {V : Type w} [CommRing V] (F_V : MvPolynomial (Fin 2) V) (w_V : Vˣ) (m : ℕ) :
    Fin m → Fin 11 → (GMQuadAlgebra V F_V)ˣ :=
  fun _ _ => (Units.map (algebraMap V (GMQuadAlgebra V F_V)).toMonoidHom w_V) ^ 2

/-- Special-fiber reduced Bar-45 unit family `s_k(r)` over `k`. -/
noncomputable def gmReducedBarUnits.{w}
    {V k : Type w} [CommRing V] [CommRing k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    Fin m → (GMQuadAlgebra k F_k)ˣ :=
  fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmBarUnits F_V w_V m r)

/-- Residue ring homomorphism on `m`-recipient cable algebras from `V` to `k`. -/
noncomputable def gmCableResRingHom.{w}
    {V k : Type w} [CommRing V] [CommRing k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    MultiRecipientCable (GMQuadAlgebra V F_V) m (fun r => (gmBarUnits F_V w_V m r).1 ^ 2) →+*
      MultiRecipientCable (GMQuadAlgebra k F_k) m
        (fun r => (gmReducedBarUnits resV hFV_red w_V m r).1 ^ 2) :=
  multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
    (fun r : Fin m => units_map_sq_eq' (gmQuadResRingHom resV hFV_red) (gmBarUnits F_V w_V m r))

/-- DVR-valued 4-term Gauss–Manin cochain complex `C_V` with nonzero `d¹`, nontrivial `B²`,
and nonzero `d²`. -/
noncomputable def gmComplexV.{w}
    {V k : Type w} [CommRing V] [Field k]
    (ι_kV : k →+* V) (F_V : MvPolynomial (Fin 2) V) (w_V : Vˣ) (m : ℕ) :
    ChainComplex4 V :=
  cableGaussManinComplex4 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m (gmBarUnits F_V w_V m)

/-- Residue-field 4-term Gauss–Manin cochain complex `C_k = C_V ⊗_V k`. -/
noncomputable def gmComplexK.{w}
    {V k : Type w} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    ChainComplex4 k :=
  cableGaussManinComplex4 (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
    (gmReducedBarUnits resV hFV_red w_V m)

/-- Non-split sewed cochain extension `0 → C_k → E_sew → hNegOneZeroLayer k → 0`. -/
noncomputable def gmSewedExtK.{w}
    {V k : Type w} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    ChainComplex4 k :=
  nonSplitSewedExtension (gmComplexK resV hFV_red w_V m) (LinearMap.id : k →ₗ[k] k) ((1 : k), 0)

/-- Canonical inclusion `ι_sew : C_k → E_sew` into the non-split sewed extension. -/
noncomputable def gmSewedInclK.{w}
    {V k : Type w} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    ChainMap4 (gmComplexK resV hFV_red w_V m) (gmSewedExtK resV hFV_red w_V m) :=
  nonSplitSewedIncl (gmComplexK resV hFV_red w_V m) (LinearMap.id : k →ₗ[k] k) ((1 : k), 0)

/-- Canonical projection `π_sew : E_sew → hNegOneZeroLayer k` of the non-split sewed extension. -/
noncomputable def gmSewedProjK.{w}
    {V k : Type w} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    ChainMap4 (gmSewedExtK resV hFV_red w_V m) (hNegOneZeroLayer k) :=
  nonSplitSewedProj (gmComplexK resV hFV_red w_V m) (LinearMap.id : k →ₗ[k] k) ((1 : k), 0)

/-- Complete witness bundle for the nonzero-differential + nontrivial-coboundary Gauss–Manin DVR
reduction, commutative residue-cap diagram, Bockstein vanishing, and non-split cochain-SES sewing
`2^m` theorem. -/
structure GaussManinNonSplitDVRPackage.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (m : ℕ) where
  d1_ne_zero : (gmComplexV ι_kV F_V w_V m).d1 ≠ 0
  B2_ne_bot : (gmComplexV ι_kV F_V w_V m).B2Submodule ≠ ⊥
  d2_ne_zero : (gmComplexV ι_kV F_V w_V m).d2 ≠ 0
  h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1
  h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1
  htf_C3 : ∀ y : (gmComplexV ι_kV F_V w_V m).C3, π • y = 0 → y = 0
  R_gm : DVRModPiCochainReduction resV π (gmComplexV ι_kV F_V w_V m)
    (gmComplexK resV hFV_red w_V m)
  c_V : (Fin m → Bool) → (gmComplexV ι_kV F_V w_V m).H2
  cap_cV_eq : ∀ ε : Fin m → Bool,
    cableGaussManinCapMap (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
      (gmBarUnits F_V w_V m) (c_V ε) =
      multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε
  cap_cV_mem_allPlus : ∀ ε : Fin m → Bool,
    cableGaussManinCapMap (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
      (gmBarUnits F_V w_V m) (c_V ε) ∈
      allPlusHorizontalSubmodule (k := V) h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m) (gmSlotBranches F_V w_V m) (gmSlotUnits F_V w_V m)
  comm_cap : ∀ z : (gmComplexV ι_kV F_V w_V m).H2,
    gmCableResRingHom resV hFV_red w_V m
      (cableGaussManinCapMap (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m) z) =
      cableGaussManinCapMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m) (R_gm.h2Map z)
  cap_ck_eq : ∀ ε : Fin m → Bool,
    cableGaussManinCapMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
      (gmReducedBarUnits resV hFV_red w_V m) (R_gm.h2Map (c_V ε)) =
      multiRecipientCableIdempotent h2_k (gmReducedBarUnits resV hFV_red w_V m) ε
  bockstein_eq_zero : R_gm.bocksteinAddHom htf_C3 = 0
  h2QuotMap_bijective : Function.Bijective R_gm.h2QuotMap
  sewed_no_splitting : ¬ ∃ σ : ChainMap4 (hNegOneZeroLayer k) (gmSewedExtK resV hFV_red w_V m),
    (gmSewedProjK resV hFV_red w_V m).f2 (σ.f2 1) = 1
  sewed_idempotents_linearIndependent : LinearIndependent k
    (fun ε : Fin m → Bool => (gmSewedInclK resV hFV_red w_V m).H2Map (R_gm.h2Map (c_V ε)))
  sewed_finrank_eq : Module.finrank k (gmSewedExtK resV hFV_red w_V m).H2 = 2 ^ m

private theorem multiRecipientCableMapRingHom_idempotent
    {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    {half₁ : A₁} (h2₁ : (2 : A₁) * half₁ = 1)
    (res : A₁ →+* A₂) {half₂ : A₂} (h2₂ : (2 : A₂) * half₂ = 1)
    (m : ℕ) (s₁ : Fin m → A₁ˣ)
    (hsq : ∀ r : Fin m, res ((s₁ r).1 ^ 2) = (Units.map res.toMonoidHom (s₁ r)).1 ^ 2)
    (ε : Fin m → Bool) :
    multiRecipientCableMapRingHom res hsq (multiRecipientCableIdempotent h2₁ s₁ ε) =
      multiRecipientCableIdempotent h2₂ (fun r => Units.map res.toMonoidHom (s₁ r)) ε := by
  let s₂ : Fin m → A₂ˣ := fun r => Units.map res.toMonoidHom (s₁ r)
  apply (multiRecipientCableSignRingEquiv h2₂ m s₂).injective
  funext ε'
  have hh : hsq = (fun r => map_pow res (s₁ r).1 2) := Subsingleton.elim _ _
  rw [hh]
  change multiRecipientCableSignRingEquiv h2₂ m s₂
      (multiRecipientCableMapRingHom res (fun r => map_pow res (s₁ r).1 2)
        (multiRecipientCableIdempotent h2₁ s₁ ε)) ε' =
    multiRecipientCableSignRingEquiv h2₂ m s₂ (multiRecipientCableIdempotent h2₂ s₂ ε) ε'
  rw [multiRecipientCableSignRingEquiv_natural h2₁ res h2₂ m s₁ _ ε']
  dsimp only [multiRecipientCableIdempotent]
  rw [(multiRecipientCableSignRingEquiv h2₁ m s₁).apply_symm_apply,
    (multiRecipientCableSignRingEquiv h2₂ m s₂).apply_symm_apply]
  split_ifs <;> simp

private noncomputable def cableGaussManinDVRReductionStruct.{w}
    {V k : Type w} [CommRing V] [CommRing k] [Nontrivial k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsurj : Function.Surjective resV)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (dA_V : GMQuadAlgebra V F_V →ₗ[V] (Fin 2 → GMQuadAlgebra V F_V))
    (dA_k : GMQuadAlgebra k F_k →ₗ[k] (Fin 2 → GMQuadAlgebra k F_k))
    (m : ℕ) (s_V : Fin m → (GMQuadAlgebra V F_V)ˣ)
    (hcomm_cable : ∀ (w : MultiRecipientCable (GMQuadAlgebra V F_V) m
        (fun r => (s_V r).1 ^ 2)) (i : Fin 2),
      multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
        (fun r => units_map_sq_eq' (gmQuadResRingHom resV hFV_red) (s_V r))
        (multiRecipientCableDifferential dA_V m s_V w i) =
      multiRecipientCableDifferential dA_k m
        (fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (s_V r))
        (multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
          (fun r => units_map_sq_eq' (gmQuadResRingHom resV hFV_red) (s_V r)) w) i) :
    DVRModPiCochainReduction resV π
      (cableGaussManinComplex4 dA_V m s_V)
      (cableGaussManinComplex4 dA_k m
        (fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (s_V r))) :=
  let A_V := GMQuadAlgebra V F_V
  let A_k := GMQuadAlgebra k F_k
  let resA := gmQuadResRingHom resV hFV_red
  let resCable := multiRecipientCableMapRingHom resA
    (fun r => units_map_sq_eq' resA (s_V r))
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  have cab_ext : ∀ {A : Type w} {sq : Fin m → A} {x y : MultiRecipientCable A m sq},
      (∀ μ, x.coeff μ = y.coeff μ) → x = y := by
    intro A sq x y h
    cases x; cases y; congr; exact funext h
  have hmv := mvPoly_map_surj_ker_and_tf (σ := Fin 2) resV π ι_kV hsec hker htf
  have hsmul_A : ∀ (v : V) (x : A_V), v • x = ⟨v • x.re, v • x.im⟩ := fun v x => by
    have heq : v • x = (MvPolynomial.C v : MvPolynomial (Fin 2) V) • x := by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [heq]
    apply QuadExt.ext
    · dsimp only; rw [QuadExt.smul_re, Algebra.smul_def]; rfl
    · dsimp only; rw [QuadExt.smul_im, Algebra.smul_def]; rfl
  have hresA_surj : Function.Surjective resA := by
    intro ⟨a, b⟩
    obtain ⟨a', ha'⟩ := hmv.1 a
    obtain ⟨b', hb'⟩ := hmv.1 b
    exact ⟨⟨a', b'⟩, QuadExt.ext ha' hb'⟩
  have hresA_ker : ∀ x : A_V, resA x = 0 ↔ ∃ y : A_V, x = π • y := by
    intro ⟨a, b⟩
    constructor
    · intro hx
      obtain ⟨qa, hqa⟩ := (hmv.2.1 a).mp (congrArg QuadExt.re hx)
      obtain ⟨qb, hqb⟩ := (hmv.2.1 b).mp (congrArg QuadExt.im hx)
      refine ⟨⟨qa, qb⟩, ?_⟩
      rw [hsmul_A]; exact QuadExt.ext hqa hqb
    · rintro ⟨⟨qa, qb⟩, hπq⟩
      rw [hsmul_A] at hπq
      apply QuadExt.ext
      · exact (hmv.2.1 a).mpr ⟨qa, congrArg QuadExt.re hπq⟩
      · exact (hmv.2.1 b).mpr ⟨qb, congrArg QuadExt.im hπq⟩
  have hcab_surj : Function.Surjective resCable := by
    intro g
    refine ⟨⟨fun μ => Classical.choose (hresA_surj (g.coeff μ))⟩, cab_ext (fun μ => ?_)⟩
    exact Classical.choose_spec (hresA_surj (g.coeff μ))
  have hcab_ker : ∀ w : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2),
      resCable w = 0 ↔ ∃ w' : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2), w = π • w' := by
    intro w
    constructor
    · intro hw0
      have hμ : ∀ μ, ∃ y : A_V, w.coeff μ = π • y := fun μ =>
        (hresA_ker (w.coeff μ)).mp (congrArg (fun z => z.coeff μ) hw0)
      refine ⟨⟨fun μ => Classical.choose (hμ μ)⟩, cab_ext (fun μ => ?_)⟩
      rw [multiRecipientCable_smul_coeff]; exact Classical.choose_spec (hμ μ)
    · rintro ⟨w', rfl⟩
      refine cab_ext (fun μ => ?_)
      change resA ((π • w').coeff μ) = 0
      rw [multiRecipientCable_smul_coeff]
      exact (hresA_ker (π • (w'.coeff μ))).mpr ⟨w'.coeff μ, rfl⟩
  have hresA_alg : ∀ v : V, resA (algebraMap V A_V v) = algebraMap k A_k (resV v) := by
    intro v; apply QuadExt.ext
    · change MvPolynomial.map resV (MvPolynomial.C v) = MvPolynomial.C (resV v)
      exact MvPolynomial.map_C resV v
    · change MvPolynomial.map resV 0 = 0
      exact map_zero (MvPolynomial.map resV)
  have hresCable_smul : ∀ (v : V) (w : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2)),
      resCable (v • w) = resV v • resCable w := by
    intro v w; refine cab_ext (fun μ => ?_)
    change resA ((v • w).coeff μ) = ((resV v) • (resCable w)).coeff μ
    rw [multiRecipientCable_smul_coeff, multiRecipientCable_smul_coeff,
      Algebra.smul_def, Algebra.smul_def, map_mul, hresA_alg]
    rfl
  { hres_pi := hres_π
    r1 := { toFun := resV, map_add' := map_add resV, map_smul' := map_mul resV }
    r2 :=
      { toFun := fun p => (resV p.1, resCable p.2)
        map_add' := fun p q => Prod.ext (map_add resV p.1 q.1) (map_add resCable p.2 q.2)
        map_smul' := fun v p => Prod.ext (map_mul resV v p.1) (hresCable_smul v p.2) }
    r3 :=
      { toFun := fun p => (resV p.1, fun i => resCable (p.2 i))
        map_add' := fun p q => Prod.ext (map_add resV p.1 q.1)
          (funext (fun i => map_add resCable (p.2 i) (q.2 i)))
        map_smul' := fun v p => Prod.ext (map_mul resV v p.1)
          (funext (fun i => hresCable_smul v (p.2 i))) }
    comm1 := fun _ => Prod.ext rfl (map_zero resCable).symm
    comm2 := fun ⟨_, w⟩ => Prod.ext (map_zero resV).symm
      (funext (fun i => (hcomm_cable w i).symm))
    r1_surj := hsurj
    r2_surj := fun ⟨a, g⟩ =>
      ⟨(Classical.choose (hsurj a), Classical.choose (hcab_surj g)),
        Prod.ext (Classical.choose_spec (hsurj a)) (Classical.choose_spec (hcab_surj g))⟩
    r2_ker := fun ⟨v, w⟩ =>
      ⟨fun h0 => by
        obtain ⟨v', hv'⟩ := (hker v).mp (congrArg Prod.fst h0)
        obtain ⟨w', hw'⟩ := (hcab_ker w).mp (congrArg Prod.snd h0)
        exact ⟨(v', w'), Prod.ext hv' hw'⟩,
       by
        rintro ⟨⟨v', w'⟩, hp⟩
        have hv : v = π * v' := congrArg Prod.fst hp
        have hw : w = π • w' := congrArg Prod.snd hp
        apply Prod.ext
        · change resV v = 0; rw [hv, map_mul, hres_π, zero_mul]
        · change resCable w = 0; exact (hcab_ker w).mpr ⟨w', hw⟩⟩
    r3_ker := fun ⟨v, f⟩ =>
      ⟨fun h0 => by
        obtain ⟨v', hv'⟩ := (hker v).mp (congrArg Prod.fst h0)
        have hf0 : ∀ i : Fin 2, ∃ w' : _, f i = π • w' := fun i =>
          (hcab_ker (f i)).mp (congrFun (congrArg Prod.snd h0) i)
        exact ⟨(v', fun i => Classical.choose (hf0 i)),
          Prod.ext hv' (funext (fun i => Classical.choose_spec (hf0 i)))⟩,
       by
        rintro ⟨⟨v', f'⟩, hp⟩
        have hv : v = π * v' := congrArg Prod.fst hp
        have hf : ∀ i, f i = π • f' i := fun i => congrFun (congrArg Prod.snd hp) i
        apply Prod.ext
        · change resV v = 0; rw [hv, map_mul, hres_π, zero_mul]
        · funext i; change resCable (f i) = 0; exact (hcab_ker (f i)).mpr ⟨f' i, hf i⟩⟩ }

private theorem cableGaussManinNontrivialAndTorsionFree.{w}
    {V k : Type w} [CommRing V] [CommRing k] [Nontrivial k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (F_V : MvPolynomial (Fin 2) V)
    (dA_V : GMQuadAlgebra V F_V →ₗ[V] (Fin 2 → GMQuadAlgebra V F_V))
    (hdA_X0 : dA_V ⟨MvPolynomial.X 0, 0⟩ 0 ≠ 0)
    (m : ℕ) (s_V : Fin m → (GMQuadAlgebra V F_V)ˣ) :
    let C_V := cableGaussManinComplex4 dA_V m s_V
    C_V.d1 ≠ 0 ∧
      C_V.B2Submodule ≠ ⊥ ∧
      C_V.d2 ≠ 0 ∧
      (∀ y : C_V.C3, π • y = 0 → y = 0) := by
  intro C_V
  let A_V := GMQuadAlgebra V F_V
  have h1_ne_V : (1 : V) ≠ 0 := by
    intro h10
    have h1k : (1 : k) = 0 := by rw [← map_one resV, h10, map_zero]
    exact one_ne_zero h1k
  have hd1_ne : C_V.d1 ≠ 0 := by
    intro h0
    exact h1_ne_V (congrArg Prod.fst (LinearMap.congr_fun h0 (1 : V)))
  have hB2_ne : C_V.B2Submodule ≠ ⊥ := by
    intro hbot
    let z1 : LinearMap.ker C_V.d2 := ⟨(1, 0),
      LinearMap.mem_ker.mpr (Prod.ext rfl (map_zero (multiRecipientCableDifferential dA_V m s_V)))⟩
    have hz1_mem : z1 ∈ C_V.B2Submodule := by
      simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range]
      exact ⟨(1 : V), rfl⟩
    rw [hbot, Submodule.mem_bot] at hz1_mem
    exact h1_ne_V (congrArg (fun z : LinearMap.ker C_V.d2 => z.1.1) hz1_mem)
  have hd2_ne : C_V.d2 ≠ 0 := by
    intro h0
    let x0 : A_V := ⟨MvPolynomial.X 0, 0⟩
    let w0 : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) :=
      ⟨fun μ => if μ = (fun _ => false) then x0 else 0⟩
    have hw0 := congrArg (fun p : C_V.C3 => (p.2 0).coeff (fun _ => false))
      (LinearMap.congr_fun h0 ((0 : V), w0))
    have hw0' : dA_V (w0.coeff (fun _ => false)) 0 +
        w0.coeff (fun _ => false) *
          ∑ r : Fin m, (if (false : Bool) then (↑((s_V r)⁻¹) : A_V) * dA_V (s_V r).1 0 else 0) = 0 :=
      hw0
    dsimp only [w0] at hw0'
    simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, mul_zero, add_zero] at hw0'
    exact hdA_X0 hw0'
  obtain ⟨_, _, hmv_tf⟩ := mvPoly_map_surj_ker_and_tf (σ := Fin 2) resV π ι_kV hsec hker htf
  have hsmul_A : ∀ (v : V) (x : A_V), v • x = ⟨v • x.re, v • x.im⟩ := fun v x => by
    have heq : v • x = (MvPolynomial.C v : MvPolynomial (Fin 2) V) • x := by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [heq]
    apply QuadExt.ext
    · dsimp only; rw [QuadExt.smul_re, Algebra.smul_def]; rfl
    · dsimp only; rw [QuadExt.smul_im, Algebra.smul_def]; rfl
  have hA_tf : ∀ x : A_V, π • x = 0 → x = 0 := by
    intro ⟨a, b⟩ hx
    rw [hsmul_A] at hx
    exact QuadExt.ext (hmv_tf a (congrArg QuadExt.re hx)) (hmv_tf b (congrArg QuadExt.im hx))
  have hcab_tf : ∀ w : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2),
      π • w = 0 → w = 0 := by
    intro ⟨coeff⟩ hw
    congr; funext μ
    exact hA_tf (coeff μ) (by
      have hμ := congrArg (fun z => z.coeff μ) hw
      rw [multiRecipientCable_smul_coeff] at hμ
      exact hμ)
  have htf_C3 : ∀ y : C_V.C3, π • y = 0 → y = 0 := by
    intro ⟨v, f⟩ hy
    have hy' : (π * v, fun i => π • f i) = (0, 0) := hy
    apply Prod.ext
    · exact htf v (congrArg Prod.fst hy')
    · funext i
      exact hcab_tf (f i) (congrFun (congrArg Prod.snd hy') i)
  exact ⟨hd1_ne, hB2_ne, hd2_ne, htf_C3⟩

private theorem gmH2_two_units.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (ι_kV : k →+* V)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k) :
    ((2 : MvPolynomial (Fin 2) V) * MvPolynomial.C (ι_kV (2⁻¹ : k)) = 1) ∧
    ((2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1) ∧
    ((2 : MvPolynomial (Fin 2) k) * MvPolynomial.C (2⁻¹ : k) = 1) ∧
    ((2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1) := by
  have h2_base : (2 : V) * ι_kV (2⁻¹ : k) = 1 := by
    rw [← map_ofNat ι_kV 2, ← map_mul, mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  have h2_mv : (2 : MvPolynomial (Fin 2) V) * MvPolynomial.C (ι_kV (2⁻¹ : k)) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, h2_base, map_one]
  have h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1 := by
    rw [← map_ofNat QuadExt.ofBase 2, ← map_mul, h2_mv, map_one]
  have h2R_k : (2 : MvPolynomial (Fin 2) k) * MvPolynomial.C (2⁻¹ : k) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  have h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1 := by
    rw [← map_ofNat QuadExt.ofBase 2, ← map_mul, h2R_k, map_one]
  exact ⟨h2_mv, h2_V, h2R_k, h2_k⟩

private theorem gmDVRReduction_build.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsurj : Function.Surjective resV)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFk_ne : F_k ≠ 0)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (m : ℕ) :
    (gmComplexV ι_kV F_V w_V m).d1 ≠ 0 ∧
      (gmComplexV ι_kV F_V w_V m).B2Submodule ≠ ⊥ ∧
      (gmComplexV ι_kV F_V w_V m).d2 ≠ 0 ∧
      (∀ y : (gmComplexV ι_kV F_V w_V m).C3, π • y = 0 → y = 0) ∧
      ∃ R_gm : DVRModPiCochainReduction resV π
          (gmComplexV ι_kV F_V w_V m) (gmComplexK resV hFV_red w_V m),
        ∀ z : (gmComplexV ι_kV F_V w_V m).H2,
          gmCableResRingHom resV hFV_red w_V m
            (cableGaussManinCapMap (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
              (gmBarUnits F_V w_V m) z) =
          cableGaussManinCapMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
            (gmReducedBarUnits resV hFV_red w_V m) (R_gm.h2Map z) := by
  have hcomm_dA : ∀ (x : GMQuadAlgebra V F_V) (i : Fin 2),
      gmQuadResRingHom resV hFV_red (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V x i) =
        gmQuadFirstJetDiff (2⁻¹ : k) F_k (gmQuadResRingHom resV hFV_red x) i :=
    scaledQuadCoverFirstJetDifferential_map_comm resV (hsec (2⁻¹ : k)) hFV_red
  have hdA_X0 : gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V ⟨MvPolynomial.X 0, 0⟩ 0 ≠ 0 := by
    intro h0
    have hred := congrArg QuadExt.re ((hcomm_dA ⟨MvPolynomial.X 0, 0⟩ 0).symm.trans
      (by rw [h0, map_zero]))
    change F_k * MvPolynomial.pderiv (0 : Fin 2)
      (MvPolynomial.map resV (MvPolynomial.X (0 : Fin 2))) = 0 at hred
    simp only [MvPolynomial.map_X, MvPolynomial.pderiv_X_self, mul_one] at hred
    exact hFk_ne hred
  obtain ⟨hd1_ne, hB2_ne, hd2_ne, htf_C3⟩ :=
    cableGaussManinNontrivialAndTorsionFree resV π ι_kV hker htf hsec F_V
      (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) hdA_X0 m (gmBarUnits F_V w_V m)
  have hcomm_cable :=
    multiRecipientCableDifferential_map_comm
      (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V)
      (gmQuadFirstJetDiff (2⁻¹ : k) F_k)
      (gmQuadResRingHom resV hFV_red) hcomm_dA m (gmBarUnits F_V w_V m)
  let R_gm : DVRModPiCochainReduction resV π
      (gmComplexV ι_kV F_V w_V m) (gmComplexK resV hFV_red w_V m) :=
    cableGaussManinDVRReductionStruct resV π ι_kV hsurj hker htf hsec F_V F_k hFV_red
      (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V)
      (gmQuadFirstJetDiff (2⁻¹ : k) F_k)
      m (gmBarUnits F_V w_V m) hcomm_cable
  refine ⟨hd1_ne, hB2_ne, hd2_ne, htf_C3, R_gm, fun z => ?_⟩
  exact Quotient.inductionOn' z (fun _ => rfl)

private theorem gmCapClasses_build.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (m : ℕ)
    (h2_mv : (2 : MvPolynomial (Fin 2) V) * MvPolynomial.C (ι_kV (2⁻¹ : k)) = 1)
    (h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (R_gm : DVRModPiCochainReduction resV π
      (gmComplexV ι_kV F_V w_V m) (gmComplexK resV hFV_red w_V m))
    (hcomm_cap : ∀ z : (gmComplexV ι_kV F_V w_V m).H2,
      gmCableResRingHom resV hFV_red w_V m
        (cableGaussManinCapMap (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
          (gmBarUnits F_V w_V m) z) =
      cableGaussManinCapMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m) (R_gm.h2Map z)) :
    ∃ c_V : (Fin m → Bool) → (gmComplexV ι_kV F_V w_V m).H2,
      (∀ ε : Fin m → Bool,
        cableGaussManinCapMap (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
          (gmBarUnits F_V w_V m) (c_V ε) =
          multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε) ∧
      (∀ ε : Fin m → Bool,
        cableGaussManinCapMap (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
          (gmBarUnits F_V w_V m) (c_V ε) ∈
          allPlusHorizontalSubmodule (k := V) h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
            (gmBarUnits F_V w_V m) (gmSlotBranches F_V w_V m) (gmSlotUnits F_V w_V m)) ∧
      (∀ ε : Fin m → Bool,
        cableGaussManinCapMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
          (gmReducedBarUnits resV hFV_red w_V m) (R_gm.h2Map (c_V ε)) =
          multiRecipientCableIdempotent h2_k (gmReducedBarUnits resV hFV_red w_V m) ε) := by
  have hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (gmSlotBranches F_V w_V m r i) ^ 2 =
        ∏ ℓ ∈ incidentSlots i, (↑(gmSlotUnits F_V w_V m r ℓ) : GMQuadAlgebra V F_V) := by
    intro r i
    dsimp only [gmSlotBranches, gmSlotUnits]
    rw [Finset.prod_const, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm _ 2, pow_mul]
  have hcal : ∀ r : Fin m,
      (∏ i : Fin 8, gmSlotBranches F_V w_V m r i) =
        (∏ ℓ : Fin 11, (↑(gmSlotUnits F_V w_V m r ℓ) : GMQuadAlgebra V F_V)) := by
    intro r
    dsimp only [gmSlotBranches, gmSlotUnits]
    have hsum : (∑ i : Fin 8, (incidentSlots i).card) = 11 * 2 := by decide
    rw [Finset.prod_pow_eq_pow_sum, hsum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2 11]
  have hLeib_V : ∀ (i : Fin 2) (x y : GMQuadAlgebra V F_V),
      gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V (x * y) i =
        gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V x i * y +
          x * gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V y i :=
    scaledQuadCoverFirstJetDifferential_leibniz h2_mv F_V
      (fun j => (MvPolynomial.pderiv j).toLinearMap)
      (fun j a b => by
        have h := Derivation.leibniz (MvPolynomial.pderiv j) a b
        rw [smul_eq_mul, smul_eq_mul] at h; exact h)
  have hE_mem : ∀ ε : Fin m → Bool,
      multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε ∈
        LinearMap.ker (multiRecipientCableDifferential
          (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m (gmBarUnits F_V w_V m)) ∧
      multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε ∈
        allPlusHorizontalSubmodule (k := V) h2_V
          (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
          (gmBarUnits F_V w_V m) (gmSlotBranches F_V w_V m) (gmSlotUnits F_V w_V m) :=
    fun ε => multiRecipientCableIdempotent_mem_ker_and_allPlus
      h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) hLeib_V m
      (gmBarUnits F_V w_V m) (gmSlotBranches F_V w_V m) (gmSlotUnits F_V w_V m) hb_sq hcal ε
  let c_V : (Fin m → Bool) → (gmComplexV ι_kV F_V w_V m).H2 := fun ε =>
    (cableGaussManinH2EquivKer (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
      (gmBarUnits F_V w_V m)).symm ⟨_, (hE_mem ε).1⟩
  have hcap_eq : ∀ ε : Fin m → Bool,
      cableGaussManinCapMap (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m) (c_V ε) =
        multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε := by
    intro ε
    change ((cableGaussManinH2EquivKer (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
      (gmBarUnits F_V w_V m))
        ((cableGaussManinH2EquivKer (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
          (gmBarUnits F_V w_V m)).symm ⟨_, (hE_mem ε).1⟩)).1 = _
    rw [LinearEquiv.apply_symm_apply]
  have hcap_allPlus : ∀ ε : Fin m → Bool,
      cableGaussManinCapMap (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m) (c_V ε) ∈
        allPlusHorizontalSubmodule (k := V) h2_V
          (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
          (gmBarUnits F_V w_V m) (gmSlotBranches F_V w_V m) (gmSlotUnits F_V w_V m) :=
    fun ε => (hcap_eq ε) ▸ (hE_mem ε).2
  have hcap_ck : ∀ ε : Fin m → Bool,
      cableGaussManinCapMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m) (R_gm.h2Map (c_V ε)) =
        multiRecipientCableIdempotent h2_k (gmReducedBarUnits resV hFV_red w_V m) ε := by
    intro ε
    rw [← hcomm_cap (c_V ε), hcap_eq ε]
    exact multiRecipientCableMapRingHom_idempotent h2_V (gmQuadResRingHom resV hFV_red)
      h2_k m (gmBarUnits F_V w_V m) _ ε
  exact ⟨c_V, hcap_eq, hcap_allPlus, hcap_ck⟩

private theorem cableGaussManinNonSplitSewed_H2_bijective.{w}
    {k A : Type w} {ι : Type} [CommRing k] [Nontrivial k] [CommRing A] [Algebra k A]
    (dA : A →ₗ[k] (ι → A)) (m : ℕ) (s : Fin m → Aˣ) :
    let C_k := cableGaussManinComplex4 dA m s
    let w3_k : C_k.C3 := ((1 : k), (0 : ι → MultiRecipientCable A m (fun r => (s r).1 ^ 2)))
    let E_sew := nonSplitSewedExtension C_k (LinearMap.id : k →ₗ[k] k) w3_k
    let ι_sew := nonSplitSewedIncl C_k (LinearMap.id : k →ₗ[k] k) w3_k
    let π_sew := nonSplitSewedProj C_k (LinearMap.id : k →ₗ[k] k) w3_k
    (¬ ∃ σ : ChainMap4 (hNegOneZeroLayer k) E_sew, π_sew.f2 (σ.f2 1) = 1) ∧
      Function.Bijective ι_sew.H2Map := by
  intro C_k w3_k E_sew ι_sew π_sew
  have hw3_not_mem : w3_k ∉ LinearMap.range C_k.d2 := by
    rintro ⟨y, hy⟩
    exact one_ne_zero (congrArg Prod.fst hy).symm
  obtain ⟨_, _, hno_split, _, _, _, _, _, _, _hδ0, hι_inj⟩ :=
    nonSplitSewedExtension_no_splitting_and_H2_injective C_k (LinearMap.id : k →ₗ[k] k)
      w3_k hw3_not_mem
  have hι_surj : Function.Surjective ι_sew.H2Map := by
    intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    let pz : C_k.C2 × k := z.1
    have hz : C_k.d2 pz.1 + pz.2 • w3_k = 0 := LinearMap.mem_ker.mp z.2
    have hc0 : pz.2 = 0 := by
      have h1 : (0 : k) + pz.2 * 1 = 0 := congrArg Prod.fst hz
      simpa using h1
    have hx_ker : pz.1 ∈ LinearMap.ker C_k.d2 := by
      rw [LinearMap.mem_ker]
      have h2 := hz
      rw [hc0, zero_smul, add_zero] at h2
      exact h2
    refine ⟨Submodule.Quotient.mk ⟨pz.1, hx_ker⟩, ?_⟩
    change Submodule.Quotient.mk ⟨(pz.1, (0 : k)), _⟩ = Submodule.Quotient.mk z
    congr 1
    apply Subtype.ext
    exact Prod.ext rfl hc0.symm
  exact ⟨hno_split, hι_inj, hι_surj⟩

private theorem abstract_bockstein_and_sewed_from_cap_idempotents.{w}
    {V k A_k : Type w} [CommRing V] [Field k] [CommRing A_k] [Algebra k A_k] [Nontrivial A_k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    {half_k : A_k} (h2_k : (2 : A_k) * half_k = 1)
    (m : ℕ) (s_k : Fin m → A_kˣ)
    {C_V : ChainComplex4.{w, w, w, w, w} V}
    {C_k E_sew : ChainComplex4.{w, w, w, w, w} k}
    (htf_C3 : ∀ y : C_V.C3, π • y = 0 → y = 0)
    (R_gm : DVRModPiCochainReduction resV π C_V C_k)
    (cap_k : C_k.H2 →ₗ[k] MultiRecipientCable A_k m (fun r => (s_k r).1 ^ 2))
    (c_V : (Fin m → Bool) → C_V.H2)
    (hcap_ck : ∀ ε : Fin m → Bool,
      cap_k (R_gm.h2Map (c_V ε)) = multiRecipientCableIdempotent h2_k s_k ε)
    (Ψ_H2 : C_k.H2 ≃ₗ[k] ((Fin m → Bool) → k))
    (ι_sew : ChainMap4 C_k E_sew)
    (hι_bij : Function.Bijective ι_sew.H2Map) :
    R_gm.bocksteinAddHom htf_C3 = 0 ∧
      Function.Bijective R_gm.h2QuotMap ∧
      LinearIndependent k (fun ε : Fin m → Bool => ι_sew.H2Map (R_gm.h2Map (c_V ε))) ∧
      Module.finrank k E_sew.H2 = 2 ^ m := by
  have hEk_indep : LinearIndependent k (multiRecipientCableIdempotent h2_k s_k) := by
    rw [linearIndependent_iff']
    intro s g hg ε hε
    have h0 := congrFun (congrArg (multiRecipientCableSignLinearEquiv (k := k) h2_k m s_k) hg) ε
    rw [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply] at h0
    have hterm : ∀ σ : Fin m → Bool,
        (multiRecipientCableSignLinearEquiv (k := k) h2_k m s_k
          (g σ • multiRecipientCableIdempotent h2_k s_k σ)) ε =
          algebraMap k A_k (if ε = σ then g σ else 0) := by
      intro σ
      rw [map_smul, Pi.smul_apply]
      change g σ • multiRecipientCableSignRingEquiv h2_k m s_k
        (multiRecipientCableIdempotent h2_k s_k σ) ε = _
      dsimp only [multiRecipientCableIdempotent]
      rw [(multiRecipientCableSignRingEquiv h2_k m s_k).apply_symm_apply, Algebra.smul_def]
      split_ifs <;> simp
    simp_rw [hterm, ← map_sum] at h0
    have hsum0 : (∑ σ ∈ s, if ε = σ then g σ else 0) = 0 :=
      (RingHom.injective (algebraMap k A_k)) (h0.trans (map_zero (algebraMap k A_k)).symm)
    simpa [Finset.sum_ite_eq, hε] using hsum0
  have hCk_indep : LinearIndependent k (fun ε : Fin m → Bool => R_gm.h2Map (c_V ε)) := by
    have hcomp : (cap_k ∘ fun ε : Fin m → Bool => R_gm.h2Map (c_V ε)) =
        multiRecipientCableIdempotent h2_k s_k := by
      funext ε; exact hcap_ck ε
    exact LinearIndependent.of_comp cap_k (hcomp ▸ hEk_indep)
  let Φ : ((Fin m → Bool) → k) →ₗ[k] C_k.H2 :=
    { toFun := fun g => ∑ ε : Fin m → Bool, g ε • R_gm.h2Map (c_V ε)
      map_add' := fun g₁ g₂ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        dsimp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun ε _ => ?_)
        rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    rw [LinearMap.mem_ker] at hg
    funext ε
    exact linearIndependent_iff'.mp hCk_indep Finset.univ g hg ε (Finset.mem_univ ε)
  let L : ((Fin m → Bool) → k) →ₗ[k] ((Fin m → Bool) → k) := Ψ_H2.toLinearMap.comp Φ
  have hL_inj : Function.Injective L := Ψ_H2.injective.comp hΦ_inj
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  have hh2_surj : Function.Surjective R_gm.h2Map := by
    intro q
    obtain ⟨g, hg⟩ := hL_surj (Ψ_H2 q)
    have hΦg : Φ g = q := Ψ_H2.injective hg
    refine ⟨∑ ε : Fin m → Bool, ι_kV (g ε) • c_V ε, ?_⟩
    rw [map_sum]
    have h1 : (∑ ε : Fin m → Bool, R_gm.h2Map (ι_kV (g ε) • c_V ε)) = Φ g := by
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [R_gm.h2Map.map_smulₛₗ, hsec]
    exact h1.trans hΦg
  have hquot_surj : Function.Surjective R_gm.h2QuotMap := by
    intro q
    obtain ⟨z, rfl⟩ := hh2_surj q
    exact ⟨Submodule.Quotient.mk z, rfl⟩
  have hquot_inj : Function.Injective R_gm.h2QuotMap :=
    dvrModPiH2QuotMap_injective R_gm htf_C3
  have hquot_bij : Function.Bijective R_gm.h2QuotMap := ⟨hquot_inj, hquot_surj⟩
  have hbock0 : R_gm.bocksteinAddHom htf_C3 = 0 :=
    (dvrModPi_bijective_iff_bockstein_eq_zero R_gm htf_C3).1.mp hquot_bij
  let eSewH2 : C_k.H2 ≃ₗ[k] E_sew.H2 := LinearEquiv.ofBijective ι_sew.H2Map hι_bij
  have hSew_indep : LinearIndependent k
      (fun ε : Fin m → Bool => ι_sew.H2Map (R_gm.h2Map (c_V ε))) :=
    hCk_indep.map' ι_sew.H2Map (LinearMap.ker_eq_bot.mpr hι_bij.1)
  have hfinrank_sew : Module.finrank k E_sew.H2 = 2 ^ m := by
    rw [← eSewH2.finrank_eq, Ψ_H2.finrank_eq,
      Module.finrank_fintype_fun_eq_card, card_signProfiles_eq_two_pow]
  exact ⟨hbock0, hquot_bij, hSew_indep, hfinrank_sew⟩

private theorem gmBocksteinAndSewed_build.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (m : ℕ)
    (h2R_k : (2 : MvPolynomial (Fin 2) k) * MvPolynomial.C (2⁻¹ : k) = 1)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (htf_C3 : ∀ y : (gmComplexV ι_kV F_V w_V m).C3, π • y = 0 → y = 0)
    (R_gm : DVRModPiCochainReduction resV π
      (gmComplexV ι_kV F_V w_V m) (gmComplexK resV hFV_red w_V m))
    (c_V : (Fin m → Bool) → (gmComplexV ι_kV F_V w_V m).H2)
    (hcap_ck : ∀ ε : Fin m → Bool,
      cableGaussManinCapMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m) (R_gm.h2Map (c_V ε)) =
        multiRecipientCableIdempotent h2_k (gmReducedBarUnits resV hFV_red w_V m) ε)
    (eSign0 : ((Fin m → Bool) → k) ≃ₗ[k]
      LinearMap.ker (profileCoordMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m)) :
    R_gm.bocksteinAddHom htf_C3 = 0 ∧
      Function.Bijective R_gm.h2QuotMap ∧
      (¬ ∃ σ : ChainMap4 (hNegOneZeroLayer k) (gmSewedExtK resV hFV_red w_V m),
        (gmSewedProjK resV hFV_red w_V m).f2 (σ.f2 1) = 1) ∧
      LinearIndependent k
        (fun ε : Fin m → Bool => (gmSewedInclK resV hFV_red w_V m).H2Map (R_gm.h2Map (c_V ε))) ∧
      Module.finrank k (gmSewedExtK resV hFV_red w_V m).H2 = 2 ^ m := by
  have hLeib_k : ∀ (i : Fin 2) (x y : GMQuadAlgebra k F_k),
      gmQuadFirstJetDiff (2⁻¹ : k) F_k (x * y) i =
        gmQuadFirstJetDiff (2⁻¹ : k) F_k x i * y + x * gmQuadFirstJetDiff (2⁻¹ : k) F_k y i :=
    scaledQuadCoverFirstJetDifferential_leibniz h2R_k F_k
      (fun j => (MvPolynomial.pderiv j).toLinearMap)
      (fun j a b => by
        have h := Derivation.leibniz (MvPolynomial.pderiv j) a b
        rw [smul_eq_mul, smul_eq_mul] at h; exact h)
  let Ψ_H2 : (gmComplexK resV hFV_red w_V m).H2 ≃ₗ[k] ((Fin m → Bool) → k) :=
    ((cableGaussManinH2EquivKer (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
      (gmReducedBarUnits resV hFV_red w_V m)).trans
        (multiRecipientCableKernelEquiv (k := k) h2_k (gmQuadFirstJetDiff (2⁻¹ : k) F_k)
          hLeib_k m (gmReducedBarUnits resV hFV_red w_V m))).trans eSign0.symm
  obtain ⟨hno_split, hι_bij⟩ := cableGaussManinNonSplitSewed_H2_bijective
    (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m (gmReducedBarUnits resV hFV_red w_V m)
  obtain ⟨hbock0, hquot_bij, hSew_indep, hfinrank_sew⟩ :=
    abstract_bockstein_and_sewed_from_cap_idempotents resV π ι_kV hsec h2_k m
      (gmReducedBarUnits resV hFV_red w_V m) htf_C3 R_gm
      (cableGaussManinCapMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m))
      c_V hcap_ck Ψ_H2 (gmSewedInclK resV hFV_red w_V m) hι_bij
  exact ⟨hbock0, hquot_bij, hno_split, hSew_indep, hfinrank_sew⟩

/-- Abstract Gauss–Manin DVR reduction and non-split sewing package constructor over any DVR-like
homomorphism `resV : V →+* k` with section `ι_kV`. -/
theorem abstract_gaussManin_nonSplit_sewed_package.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsurj : Function.Surjective resV)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFk_ne : F_k ≠ 0)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (m : ℕ)
    (eSign0 : ((Fin m → Bool) → k) ≃ₗ[k]
      LinearMap.ker (profileCoordMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m)) :
    Nonempty (GaussManinNonSplitDVRPackage resV π ι_kV w_V F_V F_k hFV_red m) := by
  obtain ⟨h2_mv, h2_V, h2R_k, h2_k⟩ := gmH2_two_units ι_kV F_V F_k
  obtain ⟨hd1_ne, hB2_ne, hd2_ne, htf_C3, R_gm, hcomm_cap⟩ :=
    gmDVRReduction_build resV π ι_kV hsurj hker htf hsec w_V F_V F_k hFk_ne hFV_red m
  obtain ⟨c_V, hcap_eq, hcap_allPlus, hcap_ck⟩ :=
    gmCapClasses_build resV π ι_kV w_V F_V F_k hFV_red m h2_mv h2_V h2_k R_gm hcomm_cap
  obtain ⟨hbock0, hquot_bij, hno_split, hSew_indep, hfinrank_sew⟩ :=
    gmBocksteinAndSewed_build resV π ι_kV hsec w_V F_V F_k hFV_red m
      h2R_k h2_k htf_C3 R_gm c_V hcap_ck eSign0
  exact ⟨
    { d1_ne_zero := hd1_ne
      B2_ne_bot := hB2_ne
      d2_ne_zero := hd2_ne
      h2_V := h2_V
      h2_k := h2_k
      htf_C3 := htf_C3
      R_gm := R_gm
      c_V := c_V
      cap_cV_eq := hcap_eq
      cap_cV_mem_allPlus := hcap_allPlus
      comm_cap := hcomm_cap
      cap_ck_eq := hcap_ck
      bockstein_eq_zero := hbock0
      h2QuotMap_bijective := hquot_bij
      sewed_no_splitting := hno_split
      sewed_idempotents_linearIndependent := hSew_indep
      sewed_finrank_eq := hfinrank_sew }⟩

/-- **Concrete `DVRPolyAtZero k` Realization of the Nonzero-Differential + Nontrivial-Coboundary
Cable Gauss–Manin & Non-Split Sewing `2^m` Theorem**:
instantiates `abstract_gaussManin_nonSplit_sewed_package` over `V = DVRPolyAtZero k = k[π]_{(π)}`
(`F45_V = F45_k + π T`, `w_V = 2 + π ∈ Vˣ`). -/
theorem concrete_dvr_gaussManin_nonSplit_sewed_2pow_lower_bound.{w}
    {k : Type w} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ) :
    let V := DVRPolyAtZero k
    let resV := dvrEvalZeroRingHom k
    let π : V := algebraMap (Polynomial k) V Polynomial.X
    let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
    let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
    let F45_V : MvPolynomial (Fin 2) V :=
      MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
    π ≠ 0 ∧
      resV π = 0 ∧
      ¬ IsUnit π ∧
      ∃ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k),
        w_V.1 = ι_kV 2 + π ∧
          resV w_V.1 = 2 ∧
          Nonempty (GaussManinNonSplitDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red m) := by
  intro V resV π ι_kV F45_k F45_V
  obtain ⟨hπ_ne, hres_π, hnot_unit, w_V, _htf, hFV_red, hw_val, hw_res, _⟩ :=
    concrete_dvr_nonzero_derivation_nontrivial_units_sewed_bockstein_2pow_lower_bound
      hquad_closed m
  obtain ⟨hsurj, hker, htf⟩ := dvrPolyAtZero_kernel_and_torsionFree k
  have hsec : ∀ c : k, resV (ι_kV c) = c := fun c =>
    (dvrEvalZeroRingHom_algebraMap (Polynomial.C c)).trans Polynomial.eval_C
  exact ⟨hπ_ne, hres_π, hnot_unit, w_V, hFV_red, hw_val, hw_res,
    abstract_gaussManin_nonSplit_sewed_package resV π ι_kV
      hsurj hker htf hsec w_V F45_V F45_k
      (knotBar45Bivariate_domain_and_nonsquare k).1 hFV_red m
      (knotBar45_concrete_bivariate_horizontalKernelSignEquiv hquad_closed m)⟩

end ValidatedSaddlesCircleWeldingAndGaussManinDVR

end TruthMines.SmoothPoincare4D
