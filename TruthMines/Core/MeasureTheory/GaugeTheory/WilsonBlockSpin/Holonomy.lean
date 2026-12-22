module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Discrete non-Abelian Stokes for the native Wilson torus

A rectangular lattice holonomy is the ordered product of the
elementary plaquette occurrences conjugated back to a common base point.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

noncomputable section

/-- Shift by a fixed number of unit steps in one direction. -/
def shiftSiteN {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (n : ℕ) : Site4D L :=
  ((fun y : Site4D L => shiftSite y μ)^[n]) x

theorem shiftSiteN_zero {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : shiftSiteN x μ 0 = x := rfl

theorem shiftSiteN_succ {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (n : ℕ) :
    shiftSiteN x μ (n+1) = shiftSiteN (shiftSite x μ) μ n := by
  exact Function.iterate_succ_apply _ n x

theorem shiftSiteN_add {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (n m : ℕ) :
    shiftSiteN x μ (n+m) = shiftSiteN (shiftSiteN x μ n) μ m := by
  rw [Nat.add_comm n m]
  exact Function.iterate_add_apply _ m n x

theorem shiftSiteN_comm {L : Fin 4 → ℕ} (x : Site4D L) (μ ν : Fin 4) (n m : ℕ) :
    shiftSiteN (shiftSiteN x μ n) ν m = shiftSiteN (shiftSiteN x ν m) μ n := by
  have hc : Function.Commute (fun y : Site4D L => shiftSite y ν) (fun y => shiftSite y μ) :=
    fun y => shiftSite_comm y μ ν
  exact (hc.iterate_iterate m n) x

theorem shiftSiteN_coord {L : Fin 4 → ℕ} (x : Site4D L) (μ i : Fin 4) (n : ℕ) :
    shiftSiteN x μ n i = if i = μ then x i + (n : ZMod (L i)) else x i := by
  induction n generalizing x with
  | zero => by_cases h : i = μ <;> simp [shiftSiteN_zero, h]
  | succ n ih =>
    rw [shiftSiteN_succ, ih]
    by_cases h : i = μ
    · subst i
      simp [shiftSite, Nat.cast_succ]
      ring
    · simp [shiftSite, h]

/-- Ordered holonomy from a site along a straight coarse link. -/
def straightHolonomy {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) (μ : Fin 4) :
    ℕ → Site4D L → SUN N
  | 0, _ => 1
  | n+1, x => U (x,μ) * straightHolonomy U μ n (shiftSite x μ)

theorem continuous_straightHolonomy {N : ℕ} {L : Fin 4 → ℕ} (μ : Fin 4)
    (n : ℕ) (x : Site4D L) : Continuous (fun U : GaugeConfig N L => straightHolonomy U μ n x) := by
  induction n generalizing x with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_apply (x,μ)).mul (ih (shiftSite x μ))

theorem straightHolonomy_add {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) (μ : Fin 4)
    (n m : ℕ) (x : Site4D L) :
    straightHolonomy U μ (n+m) x =
      straightHolonomy U μ n x * straightHolonomy U μ m (shiftSiteN x μ n) := by
  induction n generalizing x with
  | zero => simp [straightHolonomy, shiftSiteN_zero]
  | succ n ih =>
    simp only [Nat.succ_add, straightHolonomy, shiftSiteN_succ]
    rw [ih (shiftSite x μ), mul_assoc]

theorem straightHolonomy_congr_slots {N : ℕ} {L : Fin 4 → ℕ}
    {U V : GaugeConfig N L} {μ : Fin 4} {n : ℕ} {x : Site4D L}
    (h : ∀ j < n, U (shiftSiteN x μ j, μ) = V (shiftSiteN x μ j, μ)) :
    straightHolonomy U μ n x = straightHolonomy V μ n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h₀ := h 0 (Nat.zero_lt_succ _)
    rw [shiftSiteN_zero] at h₀
    rw [straightHolonomy, straightHolonomy, h₀, ih]
    intro j hj
    simpa only [shiftSiteN_succ] using h (j+1) (Nat.succ_lt_succ hj)

theorem straightHolonomy_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} (g : Site4D L → SUN N)
    (U : GaugeConfig N L) (μ : Fin 4) (n : ℕ) (x : Site4D L) :
    straightHolonomy (gaugeTransform g U) μ n x =
      g x * straightHolonomy U μ n x * (g (shiftSiteN x μ n))⁻¹ := by
  induction n generalizing x with
  | zero => simp [straightHolonomy, shiftSiteN_zero]
  | succ n ih =>
    simp only [straightHolonomy, ih, shiftSiteN_succ, gaugeTransform]
    group

/-- Gauge-covariant rectangular loop, oriented first along `μ` and then
along `ν`. Boundary paths may wrap the periodic fine torus. -/
def rectangleHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) : SUN N :=
  straightHolonomy U μ a x *
    straightHolonomy U ν b (shiftSiteN x μ a) *
    (straightHolonomy U μ a (shiftSiteN x ν b))⁻¹ *
    (straightHolonomy U ν b x)⁻¹

/-- Continuity of the native four-edge rectangle holonomy in the link field. -/
theorem continuous_rectangleHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    Continuous (fun U : GaugeConfig N L => rectangleHolonomy U x μ ν a b) := by
  exact (((continuous_straightHolonomy μ a x).mul
    (continuous_straightHolonomy ν b (shiftSiteN x μ a))).mul
    (continuous_straightHolonomy μ a (shiftSiteN x ν b)).inv).mul
    (continuous_straightHolonomy ν b x).inv

theorem rectangleHolonomy_width_zero {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (b : ℕ) :
    rectangleHolonomy U x μ ν 0 b = 1 := by simp [rectangleHolonomy, straightHolonomy, shiftSiteN_zero]

theorem rectangleHolonomy_height_zero {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (a : ℕ) :
    rectangleHolonomy U x μ ν a 0 = 1 := by simp [rectangleHolonomy, straightHolonomy, shiftSiteN_zero]

theorem rectangleHolonomy_one_one {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (hμν : μ < ν) :
    rectangleHolonomy U x μ ν 1 1 = plaquetteHolonomy U ⟨(x,μ,ν),hμν⟩ := by
  simp [rectangleHolonomy, straightHolonomy, shiftSiteN, plaquetteHolonomy]

/-- Horizontal gluing: the right rectangle is conjugated back to the base. -/
theorem rectangleHolonomy_split_width {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (a a' b : ℕ) :
    rectangleHolonomy U x μ ν (a+a') b =
      straightHolonomy U μ a x * rectangleHolonomy U (shiftSiteN x μ a) μ ν a' b *
        (straightHolonomy U μ a x)⁻¹ * rectangleHolonomy U x μ ν a b := by
  unfold rectangleHolonomy
  rw [straightHolonomy_add, straightHolonomy_add, shiftSiteN_add,
    shiftSiteN_comm x ν μ b a]
  group

/-- Vertical gluing: the upper rectangle is conjugated back to the base. -/
theorem rectangleHolonomy_split_height {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (a b b' : ℕ) :
    rectangleHolonomy U x μ ν a (b+b') =
      rectangleHolonomy U x μ ν a b * straightHolonomy U ν b x *
        rectangleHolonomy U (shiftSiteN x ν b) μ ν a b' * (straightHolonomy U ν b x)⁻¹ := by
  unfold rectangleHolonomy
  rw [straightHolonomy_add, straightHolonomy_add, shiftSiteN_add,
    shiftSiteN_comm x μ ν a b]
  group


private abbrev PlaquetteFactor (N : ℕ) (L : Fin 4 → ℕ) := SUN N × Plaquette4D L

private def evalPlaquetteFactor {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (F : PlaquetteFactor N L) : SUN N :=
  F.1 * plaquetteHolonomy U F.2 * F.1⁻¹

private def prefixPlaquetteFactor {N : ℕ} {L : Fin 4 → ℕ}
    (a : SUN N) (F : PlaquetteFactor N L) : PlaquetteFactor N L := (a*F.1, F.2)

private theorem eval_prefixPlaquetteFactor {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (a : SUN N) (F : PlaquetteFactor N L) :
    evalPlaquetteFactor U (prefixPlaquetteFactor a F) =
      a * evalPlaquetteFactor U F * a⁻¹ := by
  unfold evalPlaquetteFactor prefixPlaquetteFactor
  group

private theorem prod_eval_prefixPlaquetteFactor {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (a : SUN N) (F : List (PlaquetteFactor N L)) :
    ((F.map (prefixPlaquetteFactor a)).map (evalPlaquetteFactor U)).prod =
      a * (F.map (evalPlaquetteFactor U)).prod * a⁻¹ := by
  induction F with
  | nil => simp
  | cons F tail ih =>
    simp only [List.map_cons, List.prod_cons, ih, eval_prefixPlaquetteFactor]
    group

private def stripPlaquetteFactors {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (hμν : μ < ν) :
    ℕ → List (PlaquetteFactor N L)
  | 0 => []
  | b+1 => stripPlaquetteFactors U x hμν b ++
      [(straightHolonomy U ν b x, ⟨(shiftSiteN x ν b,μ,ν),hμν⟩)]

private def rectanglePlaquetteFactors {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (hμν : μ < ν)
    (b : ℕ) : ℕ → List (PlaquetteFactor N L)
  | 0 => []
  | a+1 => (stripPlaquetteFactors U (shiftSiteN x μ a) hμν b).map
      (prefixPlaquetteFactor (straightHolonomy U μ a x)) ++ rectanglePlaquetteFactors U x hμν b a

private theorem prod_stripPlaquetteFactors {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (hμν : μ < ν) (b : ℕ) :
    ((stripPlaquetteFactors U x hμν b).map (evalPlaquetteFactor U)).prod =
      rectangleHolonomy U x μ ν 1 b := by
  induction b with
  | zero => simp [stripPlaquetteFactors, rectangleHolonomy_height_zero]
  | succ b ih =>
    simp only [stripPlaquetteFactors, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, ih]
    rw [rectangleHolonomy_split_height U x μ ν 1 b 1, rectangleHolonomy_one_one U _ hμν]
    unfold evalPlaquetteFactor
    group

private theorem prod_rectanglePlaquetteFactors {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (hμν : μ < ν) (a b : ℕ) :
    ((rectanglePlaquetteFactors U x hμν b a).map (evalPlaquetteFactor U)).prod =
      rectangleHolonomy U x μ ν a b := by
  induction a with
  | zero => simp [rectanglePlaquetteFactors, rectangleHolonomy_width_zero]
  | succ a ih =>
    simp only [rectanglePlaquetteFactors, List.map_append, List.prod_append,
      prod_eval_prefixPlaquetteFactor, prod_stripPlaquetteFactors, ih]
    rw [rectangleHolonomy_split_width U x μ ν a 1 b]

private theorem stripPlaquetteFactors_eq_range {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (h : μ < ν) (b : ℕ) :
    stripPlaquetteFactors U x h b =
      (List.range b).map (fun j =>
        (straightHolonomy U ν j x, ⟨(shiftSiteN x ν j,μ,ν), h⟩)) := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [stripPlaquetteFactors, ih, List.range_succ, List.map_append,
      List.map_cons, List.map_nil]

private theorem rectanglePlaquetteFactors_eq_range {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (h : μ < ν) (a b : ℕ) :
    rectanglePlaquetteFactors U x h b a = ((List.range a).reverse).flatMap (fun i =>
      (List.range b).map (fun j =>
        (straightHolonomy U μ i x * straightHolonomy U ν j (shiftSiteN x μ i),
         ⟨(shiftSiteN (shiftSiteN x μ i) ν j,μ,ν), h⟩))) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [rectanglePlaquetteFactors, ih, stripPlaquetteFactors_eq_range,
      List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_map, Function.comp_def, prefixPlaquetteFactor]

/-- Discrete non-Abelian Stokes theorem. Columns are visited from right
to left, rows from bottom to top. The conjugating transporter goes first
along the bottom edge and then vertically to the cell's base. All
occurrences are retained on wrapping or thin periodic lattices. -/
theorem rectangleHolonomy_eq_ordered_surface_product {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (h : μ < ν) (a b : ℕ) :
    rectangleHolonomy U x μ ν a b =
      (((List.range a).reverse).flatMap (fun i =>
        (List.range b).map (fun j =>
          let z := shiftSiteN x μ i
          let G := straightHolonomy U μ i x * straightHolonomy U ν j z
          G * plaquetteHolonomy U ⟨(shiftSiteN z ν j, μ, ν), h⟩ * G⁻¹))).prod := by
  have hp := prod_rectanglePlaquetteFactors U x h a b
  rw [rectanglePlaquetteFactors_eq_range, List.map_flatMap] at hp
  simpa only [List.map_map, Function.comp_def, evalPlaquetteFactor] using hp.symm


end

end TruthMines.Core.MeasureTheory.GaugeTheory

end
