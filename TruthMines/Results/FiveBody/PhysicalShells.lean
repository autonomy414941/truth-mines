module

public import TruthMines.Results.FiveBody.PhaseGeometry

/-!
# Physical Phase Bounds, Shells, and Phase Cost

Physical incoming/aimed/direct/double volume bounds, shells, cell measurability/factorization/bounds, shell grids/decay/rounding, normalized cells, phase cost, and cost payment.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Incoming-slab estimates in the original thirty variables

The energy and angular constraints here refer to the physical state.
Within each exterior fiber the aiming test, when used, must have a
fixed line. All constants for coordinate conversion are scale independent.
-/

section

namespace PhaseChange
open Real

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)

def limitEnergy (E : ℝ) (w : PairPhase) :=
  let m := labelMasses M hm p
  energyStart m h (firstOuter m h e) (lastOuter m h e) e w E

def width (E : ℝ) := 4 * (labelMasses M hm p).pair.μ * E

omit [Fintype ι] in
lemma width_nonneg {E : ℝ} (he : 0 ≤ E) : 0 ≤ width hm p E := by
  have := (labelMasses M hm p).pair.μ_pos
  unfold width
  positivity

lemma inner_test {s : FullPhase ι} {w : PairPhase} {o : Exterior} {y u x z : Space}
    {E r N L : ℝ} (hc : jacobi hm p h e s = (w,o,(y,u),x,z))
    (he : |totalEnergy M s.1 s.2| ≤ E) (hr : ‖x‖ ≤ r) (hn : ‖x‖*‖z‖ ≤ N)
    (hl : ‖spin x z + spin y u‖ ≤ L) :
    internalWindow r N L (width hm p E) (limitEnergy hm p h e E w o y u) y u x z :=
  ⟨hr,hn,hl,energy_window hm p h (firstOuter _ _ _) (lastOuter _ _ _) e hc he⟩

lemma outer_test {s : FullPhase ι} {w : PairPhase} {o : Exterior} {y u x z : Space}
    {H L : ℝ} (hc : jacobi hm p h e s = (w,o,(y,u),x,z))
    (he : ‖totalSpin M s.1 s.2 - spinTerm (labelMasses M hm p).total w‖ ≤ H)
    (hl : ‖spin x z + spin y u‖ ≤ L) : ‖outerSpin o - 0‖ ≤ H + L := by
  have ha := angular_coordinates hm p h e s
  dsimp only at ha
  rw [hc] at ha
  rw [ha,add_sub_cancel_left] at he
  exact spin_tolerance he hl

def jacFactor (Z : Set PairPhase) := jacobian (jacobi hm p h e) * volume Z

theorem physical_incoming {V Q R B H r N L E D U : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hr : 0 < r) (hN : 0 ≤ N) (hL : 0 ≤ L) (hE : 0 ≤ E) (hD : 0 < D) (hU : 0 ≤ U)
    {Z : Set PairPhase} (hZ : MeasurableSet Z) {s : Set (FullPhase ι)} (hs : MeasurableSet s)
    (hz : ∀ a ∈ s, (jacobi hm p h e a).1 ∈ Z)
    (ht : ∀ a ∈ s, ∀ w o y u x z, jacobi hm p h e a = (w,o,(y,u),x,z) →
      |totalEnergy M a.1 a.2| ≤ E ∧
      ‖totalSpin M a.1 a.2 - spinTerm (labelMasses M hm p).total w‖ ≤ H ∧
      ‖o.1‖ ≤ R ∧ ‖o.2.1.1‖ ≤ Q ∧ ‖o.2.1.2‖ ≤ V ∧ ‖o.2.2‖ ≤ V ∧
      ‖spin o.2.1.1 o.2.1.2‖ ≤ B ∧ D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D ∧ ‖u‖ ≤ U ∧
      ‖x‖ ≤ r ∧ ‖x‖*‖z‖ ≤ N ∧ ‖spin x z + spin y u‖ ≤ L) :
    volume s ≤ jacFactor hm p h e Z *
      ENNReal.ofReal (524288 * V^2 * (H+L)^3 * B * Q * R *
        (256*D*U*(L+N)^2 * (64 * min N L * width hm p E * π * r^2))) := by
  let j := jacobi hm p h e
  apply slice_volume j hZ hs hz
  intro w _
  refine incoming_volume hV hQ hR hB (add_nonneg hH hL) hr hN hL
    (width_nonneg hm p hE) hD hU (measurable_fiber j hs w) (limitEnergy hm p h e E w) ?_ ?_
  · rintro o ⟨⟨y,u⟩,x,z⟩ ha
    have hc := j.apply_symm_apply (w,o,(y,u),x,z)
    obtain ⟨_,hg,h₁,h₂,h₃,h₄,h₅,_,_,_,_,_,hl⟩ := ht _ ha _ _ _ _ _ _ hc
    exact ⟨h₁,h₂,h₃,h₄,h₅,outer_test hm p h e hc hg hl⟩
  · intro o y u x z ha
    have hc := j.apply_symm_apply (w,o,(y,u),x,z)
    obtain ⟨he,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,hl⟩ := ht _ ha _ _ _ _ _ _ hc
    exact ⟨h₁,h₂,h₃,inner_test hm p h e hc he h₄ h₅ hl⟩

end PhaseChange

end

/-!
## The aiming alternative in the original thirty variables
-/

section

namespace PhaseChange
open Real NormedSpace

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)

theorem physical_aimed {V Q R H r N L E D U J lam : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hN : 0 ≤ N) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hU : 0 < U) (hJ : 0 ≤ J)
    {Z : Set PairPhase} (hZ : MeasurableSet Z) {s : Set (FullPhase ι)} (hs : MeasurableSet s)
    (hz : ∀ a ∈ s, (jacobi hm p h e a).1 ∈ Z) (X W : Exterior → Space)
    (ht : ∀ a ∈ s, ∀ w o y u x z, jacobi hm p h e a = (w,o,(y,u),x,z) →
      |totalEnergy M a.1 a.2| ≤ E ∧
      ‖totalSpin M a.1 a.2 - spinTerm (labelMasses M hm p).total w‖ ≤ H ∧
      ‖o.1‖ ≤ R ∧ ‖o.2.1.1‖ ≤ Q ∧ ‖o.2.1.2‖ ≤ V ∧ ‖o.2.2‖ ≤ V ∧
      X o ≠ 0 ∧ aimed (X o) (W o) u lam J ∧ y ≠ 0 ∧ ‖y‖ ≤ D ∧ U/2 ≤ ‖u‖ ∧ ‖u‖ ≤ U ∧
      ‖x‖ ≤ r ∧ ‖x‖*‖z‖ ≤ N ∧ ‖spin x z + spin y u‖ ≤ L) :
    volume s ≤ jacFactor hm p h e Z *
      ENNReal.ofReal (524288 * V^3 * (H+L)^3 * Q^2 * R *
        (256*D*(L+N)^2*J^2/U * (64 * min N L * width hm p E * π * r^2))) := by
  let j := jacobi hm p h e
  apply slice_volume j hZ hs hz
  intro w _
  refine aimed_incoming_volume hV hQ hR (add_nonneg hH hL) hr hN hL
    (width_nonneg hm p hE) hD hU hJ (measurable_fiber j hs w) (limitEnergy hm p h e E w) ?_ ?_
  · rintro o ⟨⟨y,u⟩,x,z⟩ ha
    have hc := j.apply_symm_apply (w,o,(y,u),x,z)
    obtain ⟨_,hg,h₁,h₂,h₃,h₄,_,_,_,_,_,_,_,_,hl⟩ := ht _ ha _ _ _ _ _ _ hc
    exact ⟨h₁,h₂,h₃,h₄,(norm_spin_le _ _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) hQ.le),
      outer_test hm p h e hc hg hl⟩
  · intro o
    by_cases hX : X o = 0
    · obtain ⟨v,hv⟩ := exists_ne (0 : Space)
      refine ⟨normalize v,0,norm_normalize_eq_one_iff.mpr hv,?_⟩
      intro y u x z ha
      have hc := j.apply_symm_apply (w,o,(y,u),x,z)
      obtain ⟨_,_,_,_,_,_,hn,_⟩ := ht _ ha _ _ _ _ _ _ hc
      exact (hn hX).elim
    · refine ⟨normalize (X o),spin (normalize (X o)) ((-lam⁻¹) • W o),
        norm_normalize_eq_one_iff.mpr hX,?_⟩
      intro y u x z ha
      have hc := j.apply_symm_apply (w,o,(y,u),x,z)
      obtain ⟨he,_,_,_,_,_,_,htube,h₁,h₂,h₃,h₄,h₅,h₆,hl⟩ := ht _ ha _ _ _ _ _ _ hc
      exact ⟨h₁,h₂,h₃,h₄,htube,inner_test hm p h e hc he h₅ h₆ hl⟩

end PhaseChange

end

/-!
## Direct costs with full phase coordinates

Both the angular shift and the kinetic window are deduced from conserved
quantities of the physical state.
-/

section

namespace PhaseChange

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)

def directJacobi :=
  (jacobi hm p h e).trans ((LinearEquiv.refl ℝ PairPhase).prodCongr directOrder)

def physicalTest (V Q R H r N E : ℝ) (s : FullPhase ι) (w : PairPhase) (o : Exterior)
    (x z : Space) : Prop :=
  |totalEnergy M s.1 s.2| ≤ E ∧
  ‖totalSpin M s.1 s.2 - spinTerm (labelMasses M hm p).total w‖ ≤ H ∧
  ‖o.1‖ ≤ R ∧ ‖o.2.1.1‖ ≤ Q ∧ ‖o.2.1.2‖ ≤ V ∧ ‖o.2.2‖ ≤ V ∧ ‖x‖ ≤ r ∧ ‖x‖*‖z‖ ≤ N

lemma direct_test {V Q R H r N E : ℝ} (hQ : 0 < Q)
    {s : FullPhase ι} {w : PairPhase} {o : Exterior} {y u x z : Space}
    (hc : directJacobi hm p h e s = (w,(y,u),o,x,z))
    (ht : physicalTest hm p V Q R H r N E s w o x z) :
    directWindow V Q R (H+N) r N (width hm p E)
      (fun a => limitEnergy hm p h e E w a y u) y u o x z := by
  have hh : jacobi hm p h e s = (w,o,(y,u),x,z) :=
    congrArg (fun b : PairPhase × DirectPhase => (b.1,b.2.2.1,b.2.1,b.2.2.2)) hc
  obtain ⟨he,hg,hr,hq,h₁,h₂,h₃,h₄⟩ := ht
  have ha := angular_coordinates hm p h e s
  dsimp only at ha
  rw [hh] at ha
  rw [ha,add_sub_cancel_left] at hg
  exact ⟨⟨hr,hq,h₁,h₂,(norm_spin_le _ _).trans (mul_le_mul hq h₁ (norm_nonneg _) hQ.le),
    direct_tolerance hg h₄⟩,h₃,h₄,
    energy_window hm p h (firstOuter _ _ _) (lastOuter _ _ _) e hh he⟩

theorem physical_direct {V Q R H r N E D U : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hN : 0 ≤ N) (hE : 0 ≤ E) (hD : 0 ≤ D) (hU : 0 ≤ U)
    {Z : Set PairPhase} (hZ : MeasurableSet Z) {s : Set (FullPhase ι)} (hs : MeasurableSet s)
    (hz : ∀ a ∈ s, (directJacobi hm p h e a).1 ∈ Z)
    (ht : ∀ a ∈ s, ∀ w y u o x z, directJacobi hm p h e a = (w,(y,u),o,x,z) →
      ‖y‖ ≤ D ∧ ‖u‖ ≤ U ∧ physicalTest hm p V Q R H r N E a w o x z) :
    volume s ≤ jacobian (directJacobi hm p h e) * volume Z *
      ENNReal.ofReal (64*D^3*U^3*directFactor V Q R (H+N) r N (width hm p E)) := by
  let j := directJacobi hm p h e
  apply slice_volume j hZ hs hz
  intro w _
  refine direct_volume hV hQ hR (add_nonneg hH hN) hr hN (width_nonneg hm p hE) hD hU
    (measurable_fiber j hs w) (fun y u a => limitEnergy hm p h e E w a y u) ?_
  intro y u o x z ha
  have hc := j.apply_symm_apply (w,(y,u),o,x,z)
  obtain ⟨hy,hu,he⟩ := ht _ ha _ _ _ _ _ _ hc
  exact ⟨hy,hu,direct_test hm p h e hQ hc he⟩

end PhaseChange

end

/-!
## Lifting the weighted double-binary estimate
-/

section

namespace PhaseChange

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A] [Measure.IsAddHaarMeasure (volume : Measure A)]

lemma weighted_slice (e : E ≃ₗ[ℝ] PairPhase × A) {Z : Set PairPhase} (hZ : MeasurableSet Z)
    {G : A → ENNReal} (hG : Measurable G) {s : Set E} (hs : MeasurableSet s) {C : ENNReal}
    (hz : ∀ x ∈ s, (e x).1 ∈ Z) (hf : ∀ w ∈ Z, (∫⁻ y in fiber e s w, G y) ≤ C) :
    (∫⁻ x in s, G (e x).2) ≤ jacobian e * volume Z * C := by
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  let f (x : E) := G (e x).2
  rw [← lintegral_indicator hs]
  apply slice_integral e hZ ((hG.comp he.snd).indicator hs)
  · intro x hn
    exact hz x (by by_contra h; simp [h] at hn)
  · intro w hw
    have hu : (fun y => s.indicator f (e.symm (w,y))) = (fiber e s w).indicator G := by
      funext y
      by_cases hy : e.symm (w,y) ∈ s <;> simp [fiber,f,hy]
    change (∫⁻ y, s.indicator f (e.symm (w,y))) ≤ C
    rw [hu,lintegral_indicator (measurable_fiber e hs w)]
    exact hf w hw

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

theorem physical_double {V Q R H r N E v C : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hN : 0 ≤ N) (hE : 0 ≤ E) (hv : 0 < v) (hC : 0 < C)
    {Z : Set PairPhase} (hZ : MeasurableSet Z) {s : Set (FullPhase ι)} (hs : MeasurableSet s)
    (hz : ∀ a ∈ s, (directJacobi hm p .two e a).1 ∈ Z)
    (ht : ∀ a ∈ s, ∀ w y u o x z, directJacobi hm p .two e a = (w,(y,u),o,x,z) →
      0 < ‖y‖ ∧ v^2*‖y‖ ≤ C ∧ ‖u‖^2 * ‖y‖ ≤ C ∧ physicalTest hm p V Q R H r N E a w o x z) :
    (∫⁻ a in s, ENNReal.ofReal (1 + ‖(directJacobi hm p .two e a).2.1.2‖/v)) ≤
      jacobian (directJacobi hm p .two e) * volume Z *
      ENNReal.ofReal (8192*C^3/v^3*directFactor V Q R (H+N) r N (width hm p E)) := by
  let j := directJacobi hm p .two e
  apply weighted_slice j hZ (G := fun y => ENNReal.ofReal (1 + ‖y.1.2‖/v)) (by fun_prop) hs hz
  intro w _
  refine double_binary_volume hV hQ hR (add_nonneg hH hN) hr hN (width_nonneg hm p hE) hv hC
    (measurable_fiber j hs w) (fun y u a => limitEnergy hm p .two e E w a y u) ?_
  intro y u o x z ha
  have hc := j.apply_symm_apply (w,(y,u),o,x,z)
  obtain ⟨hy,hu,hp,he⟩ := ht _ ha _ _ _ _ _ _ hc
  exact ⟨hy,hu,hp,direct_test hm p .two e hQ hc he⟩

end PhaseChange

end

/-!
## Four families of phase windows

The ten lengths are bounds on exterior momentum, two exterior distances,
binary separation, binary separation times momentum, the two messenger
variables, triple spin, exterior pair spin and transverse aiming error.
The price of a window omits only scale-independent factors.
-/

section

namespace PhaseChange
open Real

inductive Test
  | incoming
  | tube (i : Fin 3) (b : Bool)
  | direct
  | double
  deriving Fintype

def Test.group : Test → Grouping
  | .double => .two
  | _ => .triple

structure Shell where
  V : ℝ
  Q : ℝ
  R : ℝ
  r : ℝ
  N : ℝ
  D : ℝ
  W : ℝ
  L : ℝ
  B : ℝ
  J : ℝ

namespace Shell

def Pos (s : Shell) :=
  0 < s.V ∧ 0 < s.Q ∧ 0 < s.R ∧ 0 < s.r ∧ 0 < s.N ∧ 0 < s.D ∧ 0 < s.W ∧ 0 < s.L ∧ 0 < s.B ∧ 0 < s.J

def Price (s : Shell) (F v : ℝ) : Test → ℝ
  | .incoming =>
    s.V^2 * (F+s.L)^3 * s.B * s.Q * s.R * s.D * s.W * (s.L+s.N)^2 *
      min s.N s.L * s.r^2
  | .tube _ _ =>
    s.V^3 * (F+s.L)^3 * s.Q^2 * s.R * s.D * (s.L+s.N)^2 * s.J^2 / s.W *
      min s.N s.L * s.r^2
  | .direct => s.D^3 * s.W^3 * s.V^3 * (F+s.N)^3 * s.Q^2 * s.R * s.N * s.r^2
  | .double => 1/v^3 * s.V^3 * (F+s.N)^3 * s.Q^2 * s.R * s.N * s.r^2

lemma Pos.price {s : Shell} {F v : ℝ} (hs : s.Pos) (hF : 0 < F)
    (hv : 0 < v) (j : Test) : 0 < s.Price F v j := by
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := hs
  cases j <;> unfold Price <;> positivity

end Shell

/-- Only the displacement and velocity relative to center zero enter
the tube. The reconstruction here uses a zero free center. -/
def axis (m : Masses) (e : Arrangement) (i : Fin 3) (o : Exterior) : PairPhase :=
  let z := (exterior (firstOuter m .triple e) (lastOuter m .triple e) e).symm (0,o)
  z i - z 0

def slope (m : Masses) (b : Bool) : ℝ :=
  if b then 1/m.pair.total else -(1/m.third)

def detail (m : Masses) (e : Arrangement) (s : Shell) (F v : ℝ)
    (o : Exterior) (y u x z : Space) : Test → Prop
  | .incoming =>
    ‖spin o.2.1.1 o.2.1.2‖ ≤ s.B ∧ s.D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ s.D ∧ ‖u‖ ≤ s.W ∧
    ‖spin x z + spin y u‖ ≤ s.L
  | .tube i b =>
    (axis m e i o).1 ≠ 0 ∧ aimed (axis m e i o).1 (axis m e i o).2 u (slope m b) s.J ∧
    y ≠ 0 ∧ ‖y‖ ≤ s.D ∧ s.W/2 ≤ ‖u‖ ∧ ‖u‖ ≤ s.W ∧ ‖spin x z + spin y u‖ ≤ s.L
  | .direct => ‖y‖ ≤ s.D ∧ ‖u‖ ≤ s.W
  | .double => 0 < ‖y‖ ∧ v^2*‖y‖ ≤ F ∧ ‖u‖^2 * ‖y‖ ≤ F

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

def cell (s : Shell) (F v : ℝ) (j : Test) : Set (FullPhase ι) :=
  {a | let d := jacobi hm p j.group e a
       let w := d.1
       let o := d.2.1
       let y := d.2.2.1
       let x := d.2.2.2
       ‖w‖ ≤ F ∧ physicalTest hm p s.V s.Q s.R F s.r s.N F a w o x.1 x.2 ∧
       detail (labelMasses M hm p) e s F v o y.1 y.2 x.1 x.2 j}

def weight (v : ℝ) (j : Test) (a : FullPhase ι) : ℝ :=
  match j with
  | .double => 1 + ‖(jacobi hm p .two e a).2.2.1.2‖/v
  | _ => 1

omit [Fintype ι] in
lemma weight_nonneg {v : ℝ} (hv : 0 < v) (j : Test) (a : FullPhase ι) :
    0 ≤ weight hm p e v j a := by
  cases j <;> simp only [weight] <;> positivity

end PhaseChange

end

/-!
## Measurability of instantaneous tests

The definitions at collisions and at a vanishing tube axis use the
totalized inverse. All tests are Borel on the full phase space.
-/

section

namespace PhaseChange
open Real

@[fun_prop]
lemma meas_spin {α : Type*} [MeasurableSpace α] {x y : α → Space}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => spin (x a) (y a) :=
  continuous_spin.measurable.comp (hx.prodMk hy)

@[fun_prop]
lemma meas_axis (m : Masses) (e : Arrangement) (i : Fin 3) :
    Measurable (axis m e i) := by
  let l := (exterior (firstOuter m .triple e) (lastOuter m .triple e) e).symm
  have he : Measurable l := l.toContinuousLinearEquiv.continuous.measurable
  change Measurable fun o => l (0,o) i - l (0,o) 0
  fun_prop

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

set_option synthInstance.maxSize 4096

@[fun_prop]
lemma meas_jacobi (h : Grouping) : Measurable (jacobi hm p h e) :=
  (jacobi hm p h e).toContinuousLinearEquiv.continuous.measurable

lemma meas_weight (v : ℝ) (j : Test) : Measurable (weight hm p e v j) := by
  cases j <;> unfold weight <;> fun_prop

lemma meas_base : Measurable (fun z : FullPhase ι => totalEnergy M z.1 z.2) ∧
    Measurable (fun z : FullPhase ι => totalSpin M z.1 z.2) := by
  unfold totalEnergy kinetic potential newton totalSpin
  constructor <;> fun_prop

lemma meas_detail (m : Masses) (s : Shell) (F v : ℝ) (j : Test) :
    MeasurableSet {z : Phase | detail m e s F v z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2 j} := by
  apply measurableSet_setOfPred.mpr
  cases j <;> simp only [detail,aimed,NormedSpace.normalize,← norm_pos_iff] <;> fun_prop

lemma meas_cell (s : Shell) (F v : ℝ) (j : Test) :
    MeasurableSet (cell hm p e s F v j) := by
  obtain ⟨he,hg⟩ := meas_base (M := M)
  let d := jacobi hm p j.group e
  have hd : Measurable d := meas_jacobi hm p e _
  refine MeasurableSet.inter (measurableSet_le hd.fst.norm measurable_const) ?_
  refine MeasurableSet.inter ?_ ((meas_detail e (labelMasses M hm p) s F v j).preimage hd.snd)
  apply measurableSet_setOfPred.mpr
  unfold spinTerm
  fun_prop

end PhaseChange

end

/-!
## Scale-independent factors and support of the phase tests
-/

section

namespace PhaseChange
open Real

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

def centerSet (F : ℝ) : Set PairPhase := Metric.closedBall 0 F

lemma center_meas (F : ℝ) : MeasurableSet (centerSet F) := measurableSet_closedBall

lemma center_finite (F : ℝ) : volume (centerSet F) ≠ ⊤ := measure_closedBall_lt_top.ne

def unitCost (F : ℝ) : Test → ℝ
  | .incoming | .tube _ _ => 524288 * (256 * (64 * width hm p F * π))
  | .direct => 64 * 524288 * (64 * width hm p F * π)
  | .double => 8192*F^3 * 524288 * (64 * width hm p F * π)

omit [Fintype ι] in
lemma unit_nonneg {F : ℝ} (hF : 0 < F) (j : Test) : 0 ≤ unitCost hm p F j := by
  have hw := width_nonneg hm p hF.le
  cases j <;> unfold unitCost <;> positivity

def freeFactor (F : ℝ) : Test → ENNReal
  | .incoming | .tube _ _ => jacFactor hm p .triple e (centerSet F)
  | .direct => jacobian (directJacobi hm p .triple e) * volume (centerSet F)
  | .double => jacobian (directJacobi hm p .two e) * volume (centerSet F)

def factor (F : ℝ) (j : Test) := freeFactor hm p e F j * ENNReal.ofReal (unitCost hm p F j)

lemma factor_finite (F : ℝ) (j : Test) : factor hm p e F j ≠ ⊤ := by
  apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
  cases j <;> exact ENNReal.mul_ne_top (jacobian_finite _) (center_finite F)

variable {s : Shell} {F v : ℝ} {a : FullPhase ι} {j : Test}
    {w : PairPhase} {o : Exterior} {y u x z : Space}

lemma cell_center (ha : a ∈ cell hm p e s F v j) :
    (jacobi hm p j.group e a).1 ∈ centerSet F := by
  rw [centerSet,Metric.mem_closedBall,dist_zero_right]
  exact ha.1

lemma coords_test (ha : a ∈ cell hm p e s F v j)
    (hc : jacobi hm p j.group e a = (w,o,(y,u),x,z)) :
    physicalTest hm p s.V s.Q s.R F s.r s.N F a w o x z ∧
    detail (labelMasses M hm p) e s F v o y u x z j := by
  simp only [cell,mem_ofPred_eq,hc] at ha
  exact ha.2

lemma coords_direct (ha : a ∈ cell hm p e s F v j)
    (hc : directJacobi hm p j.group e a = (w,(y,u),o,x,z)) :
    physicalTest hm p s.V s.Q s.R F s.r s.N F a w o x z ∧
    detail (labelMasses M hm p) e s F v o y u x z j :=
  coords_test hm p e ha
    (congrArg (fun r : PairPhase × DirectPhase => (r.1,r.2.2.1,r.2.1,r.2.2.2)) hc)

end PhaseChange

end

/-!
## Integral bounds for the four types of cells
-/

section

namespace PhaseChange
open Real

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

theorem cell_bound {s : Shell} (hs : s.Pos) {F v : ℝ} (hF : 0 < F)
    (hv : 0 < v) (j : Test) :
    (∫⁻ a in cell hm p e s F v j, ENNReal.ofReal (weight hm p e v j a)) ≤
      factor hm p e F j * ENNReal.ofReal (s.Price F v j) := by
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := hs
  have hc := meas_cell hm p e s F v j
  have hz {a} (ha : a ∈ cell hm p e s F v j) := cell_center hm p e ha
  rw [factor,mul_assoc,← ENNReal.ofReal_mul (unit_nonneg hm p hF j)]
  cases j with
  | incoming =>
    simp only [weight,ENNReal.ofReal_one,setLIntegral_const,one_mul]
    refine le_trans (physical_incoming hm p .triple e hV.le hQ hR hB.le hF.le hr hN.le
      hL.le hF.le hD hW.le (center_meas F) hc (fun _ ha => hz ha) ?_) ?_
    · intro a ha w o y u x z ht
      obtain ⟨⟨he,hg,hy,hx,hp,ht',h₁,h₂⟩,hb,hd,hd',hw,hl⟩ := coords_test hm p e ha ht
      exact ⟨he,hg,hy,hx,hp,ht',hb,hd,hd',hw,h₁,h₂,hl⟩
    · simp only [freeFactor,unitCost,Shell.Price]
      apply le_of_eq
      congr 2
      ring
  | tube i b =>
    simp only [weight,ENNReal.ofReal_one,setLIntegral_const,one_mul]
    let m := labelMasses M hm p
    refine le_trans (physical_aimed hm p .triple e (lam := slope m b)
      hV.le hQ hR hF.le hr hN.le hL.le hF.le hD.le hW hJ.le
      (center_meas F) hc (fun _ ha => hz ha)
      (fun o => (axis m e i o).1) (fun o => (axis m e i o).2) ?_) ?_
    · intro a ha w o y u x z ht
      obtain ⟨⟨he,hg,hy,hx,hp,ht',h₁,h₂⟩,hb,ha',hn,hd,hw,hw',hl⟩ := coords_test hm p e ha ht
      exact ⟨he,hg,hy,hx,hp,ht',hb,ha',hn,hd,hw,hw',h₁,h₂,hl⟩
    · simp only [freeFactor,unitCost,Shell.Price]
      apply le_of_eq
      congr 2
      ring
  | direct =>
    simp only [weight,ENNReal.ofReal_one,setLIntegral_const,one_mul]
    refine le_trans (physical_direct hm p .triple e hV.le hQ hR hF.le hr hN.le
      hF.le hD.le hW.le (center_meas F) hc (fun _ ha => hz ha) ?_) ?_
    · intro a ha w y u o x z ht
      obtain ⟨hp,hy,hu⟩ := coords_direct hm p e ha ht
      exact ⟨hy,hu,hp⟩
    · simp only [freeFactor,unitCost,Shell.Price,directFactor]
      apply le_of_eq
      congr 2
      ring
  | double =>
    refine le_trans (physical_double hm p e hV.le hQ hR hF.le hr hN.le
      hF.le hv hF (center_meas F) hc (fun _ ha => hz ha) ?_) ?_
    · intro a ha w y u o x z ht
      obtain ⟨hp,hy,hu,hx⟩ := coords_direct hm p e ha ht
      exact ⟨hy,hu,hx,hp⟩
    · simp only [freeFactor,unitCost,Shell.Price,directFactor]
      apply le_of_eq
      congr 2
      ring

end PhaseChange

end

/-!
## A finite dyadic cover in ten variables

At scale k = 2^n, round each length between k^(-10000) and k^10000 up
to a dyadic length. The grid has polynomial size in n.
-/

section

namespace PhaseChange
open Real

def scale (n : ℕ) := (2 : ℝ)^n

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma scale_top : Tendsto scale atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)

def InRange (k x : ℝ) : Prop := 1/k^10000 ≤ x ∧ x ≤ k^10000

abbrev Level (n : ℕ) := Fin (n*10000 + n*10000 + 1)
abbrev Grid (n : ℕ) := Fin 10 → Level n

def radius {n : ℕ} (i : Level n) : ℝ := 2^i.val / (2 : ℝ)^(n*10000)

lemma radius_pos {n : ℕ} (i : Level n) : 0 < radius i := by unfold radius; positivity

lemma round_up {n : ℕ} {x : ℝ} (h : InRange (scale n) x) :
    ∃ i : Level n, x ≤ radius i ∧ radius i ≤ 2*x := by
  let d := n*10000
  let f (i : ℕ) := (2:ℝ)^i/2^d
  have he : scale n ^ 10000 = 2^d := (pow_mul _ n 10000).symm
  have hl : f 0 ≤ x := by rw [← show 1 / scale n ^ 10000 = f 0 by simp [he,f]]; exact h.1
  have hu : x ≤ f (d+d) := by
    refine h.2.trans_eq ?_
    rw [he,show f (d+d) = (2:ℝ)^(d+d)/2^d by rfl,pow_add,mul_div_cancel_right₀ _ (by positivity)]
  have he' : ∃ i, x ≤ f i := ⟨_,hu⟩
  let j := Nat.find he'
  have hj : j ≤ d+d := Nat.find_min' he' hu
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,Nat.find_spec he',?_⟩
  change f j ≤ 2*x
  have hp : 0 < f 0 := by unfold f; positivity
  by_cases hz : j = 0
  · rw [hz]; linarith
  have hprev : ¬ x ≤ f (j-1) := Nat.find_min he' (show j-1 < j by omega)
  rw [show f j = 2*f (j-1) by
        unfold f
        rw [← mul_div_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ j)]]
  linarith

def gridShell {n : ℕ} (i : Grid n) : Shell :=
  ⟨radius (i 0),radius (i 1),radius (i 2),radius (i 3),radius (i 4),radius (i 5),radius (i 6),radius (i 7),radius (i 8),radius (i 9)⟩

lemma grid_pos {n : ℕ} (i : Grid n) : (gridShell i).Pos :=
  ⟨radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _,radius_pos _⟩

def Shell.Bounded (s : Shell) (k : ℝ) :=
  InRange k s.V ∧
  InRange k s.Q ∧
  InRange k s.R ∧
  InRange k s.r ∧
  InRange k s.N ∧
  InRange k s.D ∧
  InRange k s.W ∧
  InRange k s.L ∧
  InRange k s.B ∧
  InRange k s.J

def Shell.Rounds (s t : Shell) :=
  (s.V ≤ t.V ∧ t.V ≤ 2*s.V) ∧
  (s.Q ≤ t.Q ∧ t.Q ≤ 2*s.Q) ∧
  (s.R ≤ t.R ∧ t.R ≤ 2*s.R) ∧
  (s.r ≤ t.r ∧ t.r ≤ 2*s.r) ∧
  (s.N ≤ t.N ∧ t.N ≤ 2*s.N) ∧
  (s.D ≤ t.D ∧ t.D ≤ 2*s.D) ∧
  (s.W ≤ t.W ∧ t.W ≤ 2*s.W) ∧
  (s.L ≤ t.L ∧ t.L ≤ 2*s.L) ∧
  (s.B ≤ t.B ∧ t.B ≤ 2*s.B) ∧
  (s.J ≤ t.J ∧ t.J ≤ 2*s.J)

lemma Shell.Bounded.round {s : Shell} {n : ℕ} (h : s.Bounded (scale n)) :
    ∃ i : Grid n, s.Rounds (gridShell i) := by
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := h
  obtain ⟨iV,gV⟩ := round_up hV
  obtain ⟨iQ,gQ⟩ := round_up hQ
  obtain ⟨iR,gR⟩ := round_up hR
  obtain ⟨ir,gr⟩ := round_up hr
  obtain ⟨iN,gN⟩ := round_up hN
  obtain ⟨iD,gD⟩ := round_up hD
  obtain ⟨iW,gW⟩ := round_up hW
  obtain ⟨iL,gL⟩ := round_up hL
  obtain ⟨iB,gB⟩ := round_up hB
  obtain ⟨iJ,gJ⟩ := round_up hJ
  exact ⟨![iV,iQ,iR,ir,iN,iD,iW,iL,iB,iJ],gV,gQ,gR,gr,gN,gD,gW,gL,gB,gJ⟩

end PhaseChange

end

/-!
## The polynomial shell count is absorbed by one power of the scale
-/

section

namespace PhaseChange
open Real

theorem grid_decay :
    Tendsto (fun n => (Fintype.card (Grid n) : ℝ) / scale n) atTop (𝓝 0) := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 10
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have he : Tendsto (fun n : ℕ => 20001^10*((n:ℝ)^10 * (1/2)^n)) atTop (𝓝 0) := by
    simpa using ht.const_mul (20001^10 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun n => by
    have := scale_pos n
    positivity) ?_ he
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
  dsimp only [Grid,Level,scale]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,div_eq_mul_inv,
    one_div,inv_pow,← mul_assoc,← mul_pow]
  push_cast
  gcongr
  linarith

lemma grid_decay_ennreal :
    Tendsto (fun n => (Fintype.card (Grid n) : ENNReal) * ENNReal.ofReal (1 / scale n))
      atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal grid_decay
  simp only [ENNReal.ofReal_zero] at h
  convert h using 1
  funext n
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),mul_one_div]

end PhaseChange

end

/-!
## Normalizing each weighted occupation test by its volume bound

This distributes an equal integral allowance to every choice of lengths,
with a prefactor depending only on the fixed parameters and the labels.
-/

section

namespace PhaseChange
open Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

def contribution (s : Shell) (F v k : ℝ) (j : Test) (a : FullPhase ι) :=
  ENNReal.ofReal (1 / (k * s.Price F v j)) *
    (cell hm p e s F v j).indicator (fun z => ENNReal.ofReal (weight hm p e v j z)) a

lemma meas_contribution (s : Shell) (F v k : ℝ) (j : Test) :
    Measurable (contribution hm p e s F v k j) :=
  measurable_const.mul ((meas_weight hm p e v j).ennreal_ofReal.indicator
    (meas_cell hm p e s F v j))

lemma contribution_bound {s : Shell} (hs : s.Pos) {F v k : ℝ}
    (hF : 0 < F) (hv : 0 < v) (hk : 0 < k) (j : Test) :
    (∫⁻ a, contribution hm p e s F v k j a) ≤
      factor hm p e F j * ENNReal.ofReal (1/k) := by
  have hp := hs.price hF hv j
  unfold contribution
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator (meas_cell hm p e s F v j)]
  apply (mul_le_mul_right (cell_bound hm p e hs hF hv j) _).trans
  rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity),
    show 1 / (k*s.Price F v j) * s.Price F v j = 1/k by field_simp]

lemma contribution_pays {s : Shell} (hs : s.Pos) {F v k : ℝ}
    (hF : 0 < F) (hv : 0 < v) (hk : 0 < k) {j : Test}
    {a : FullPhase ι} (ha : a ∈ cell hm p e s F v j) {r : ℝ}
    (hr : r * s.Price F v j * k ≤ weight hm p e v j a) :
    ENNReal.ofReal r ≤ contribution hm p e s F v k j a := by
  have hp := hs.price hF hv j
  rw [contribution,indicator_of_mem ha,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm k,← mul_assoc]
  exact hr

def gridCost (F v : ℝ) (j : Test) (n : ℕ) (a : FullPhase ι) :=
  ∑ i : Grid n, contribution hm p e (gridShell i) F v (scale n) j a

lemma meas_grid (F v : ℝ) (j : Test) (n : ℕ) : Measurable (gridCost hm p e F v j n) :=
  Finset.measurable_fun_sum _ fun _ _ => meas_contribution hm p e _ _ _ _ _

lemma grid_bound {F v : ℝ} (hF : 0 < F) (hv : 0 < v) (j : Test) (n : ℕ) :
    (∫⁻ a, gridCost hm p e F v j n a) ≤
      factor hm p e F j * ((Fintype.card (Grid n) : ENNReal) * ENNReal.ofReal (1 / scale n)) := by
  unfold gridCost
  rw [lintegral_finsetSum _ (fun i _ => meas_contribution hm p e (gridShell i) F v (scale n) j)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    contribution_bound hm p e (grid_pos i) hF hv (scale_pos n) j).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]

end PhaseChange

end

/-!
## A single measurable occupation cost on the full phase space

Include every labeling, every choice of outer pair and every test.
At each n the same cost is used for all trajectories in the box.
-/

section

namespace PhaseChange
open Real

abbrev Layout (ι : Type*) := (Fin 5 ≃ ι) × Arrangement × Test

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)

def cost (F v : ℝ) (n : ℕ) (a : FullPhase ι) :=
  ∑ l : Layout ι, gridCost hm l.1 l.2.1 F v l.2.2 n a

theorem meas_cost (F v : ℝ) (n : ℕ) : Measurable (cost hm F v n) :=
  Finset.measurable_fun_sum _ fun l _ => meas_grid hm l.1 l.2.1 F v l.2.2 n

theorem cost_decay {F : ℝ} (hF : 0 < F) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n) :
    Tendsto (fun n => ∫⁻ a, cost hm F (v n) n a) atTop (𝓝 0) := by
  let c := ∑ l : Layout ι, factor hm l.1 l.2.1 F l.2.2
  have hc : c ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => factor_finite hm _ _ F _
  have ht := ENNReal.Tendsto.const_mul grid_decay_ennreal (Or.inr hc)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro n
  dsimp only [cost,c]
  rw [lintegral_finsetSum (Finset.univ : Finset (Layout ι)) (fun l _ => meas_grid hm l.1 l.2.1 F (v n) l.2.2 n),Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => grid_bound hm l.1 l.2.1 hF (hv n) l.2.2 n

lemma finite_member {A : Type*} [Fintype A] (f : A → ENNReal) (a : A) :
    f a ≤ ∑ b, f b :=
  Finset.single_le_sum (f := f) (fun _ _ => bot_le) (Finset.mem_univ a)

lemma contribution_le (p : Fin 5 ≃ ι) (e : Arrangement) (F v : ℝ)
    (j : Test) {n : ℕ} (i : Grid n) (a : FullPhase ι) :
    contribution hm p e (gridShell i) F v (scale n) j a ≤ cost hm F v n a := by
  refine le_trans (b := gridCost hm p e F v j n a) ?_ ?_
  · exact Finset.single_le_sum (f := fun b =>
      contribution hm p e (gridShell b) F v (scale n) j a)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  · unfold cost
    exact finite_member (fun l : Layout ι =>
      gridCost hm l.1 l.2.1 F v l.2.2 n a) (p,e,j)

end PhaseChange

end

/-!
## Stability under dyadic rounding

In the tube estimate the momentum in the denominator increases, which
helps. All remaining scale-dependent factors have total degree at most 18.
-/

section

namespace PhaseChange
open Real

namespace Shell

variable {s t : Shell} {F v : ℝ}

lemma Rounds.price (h : s.Rounds t) (hs : s.Pos) (ht : t.Pos)
    (hF : 0 < F) (hv : 0 < v) (j : Test) :
    t.Price F v j ≤ 2^18 * s.Price F v j := by
  obtain ⟨aV,aQ,aR,ar,aN,aD,aW,aL,aB,aJ⟩ := h
  have hp := hs.price hF hv j
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := hs
  obtain ⟨gV,gQ,gR,gr,gN,gD,gW,gL,gB,gJ⟩ := ht
  have hl : F+t.L ≤ 2*(F+s.L) := by linarith only [aL.2,hF]
  have hn : F+t.N ≤ 2*(F+s.N) := by linarith only [aN.2,hF]
  have ha : t.L+t.N ≤ 2*(s.L+s.N) := by linarith only [aL.2,aN.2]
  have hm : min t.N t.L ≤ 2*min s.N s.L := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact min_le_min aN.2 aL.2
  have ⟨lV,uV⟩ := aV
  have ⟨lQ,uQ⟩ := aQ
  have ⟨lR,uR⟩ := aR
  have ⟨lr,ur⟩ := ar
  have ⟨lN,uN⟩ := aN
  have ⟨lD,uD⟩ := aD
  have ⟨lW,uW⟩ := aW
  have ⟨lL,uL⟩ := aL
  have ⟨lB,uB⟩ := aB
  have ⟨lJ,uJ⟩ := aJ
  cases j with
  | incoming =>
    refine le_trans (b := 2^15*s.Price F v .incoming) ?_
      (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
    simp only [Price]
    calc
      _ ≤ (2*s.V)^2 * (2*(F+s.L))^3 * (2*s.B) * (2*s.Q) * (2*s.R) *
          (2*s.D) * (2*s.W) * (2*(s.L+s.N))^2 * (2*min s.N s.L) * (2*s.r)^2 := by
        gcongr
      _ = _ := by ring
  | tube i b =>
    refine le_trans (b := 2^17*s.Price F v (.tube i b)) ?_
      (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
    simp only [Price]
    calc
      _ ≤ (2*s.V)^3 * (2*(F+s.L))^3 * (2*s.Q)^2 * (2*s.R) * (2*s.D) *
          (2*(s.L+s.N))^2 * (2*s.J)^2 / s.W * (2*min s.N s.L) * (2*s.r)^2 := by
        gcongr
      _ = _ := by ring
  | direct =>
    simp only [Price]
    calc
      _ ≤ (2*s.D)^3 * (2*s.W)^3 * (2*s.V)^3 * (2*(F+s.N))^3 * (2*s.Q)^2 *
          (2*s.R) * (2*s.N) * (2*s.r)^2 := by
        gcongr
      _ = _ := by ring
  | double =>
    refine le_trans (b := 2^12*s.Price F v .double) ?_
      (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
    simp only [Price]
    calc
      _ ≤ 1/v^3 * (2*s.V)^3 * (2*(F+s.N))^3 * (2*s.Q)^2 *
          (2*s.R) * (2*s.N) * (2*s.r)^2 := by
        gcongr
      _ = _ := by ring

end Shell

end PhaseChange

end

/-!
## Unrounded tests imply membership in the rounded cells
-/

section

namespace PhaseChange
open Real

def aligned (s : Shell) (y u : Space) : Test → Prop
  | .incoming => s.D = ‖y‖
  | .tube _ _ => s.W = ‖u‖
  | _ => True

lemma detail_round {m : Masses} {e : Arrangement} {s t : Shell} {F v : ℝ}
    {o : Exterior} {y u x z : Space} {j : Test} (h : s.Rounds t)
    (hd : detail m e s F v o y u x z j) (ha : aligned s y u j) :
    detail m e t F v o y u x z j := by
  obtain ⟨_,_,_,_,_,hd',hw,hl,hb,hj⟩ := h
  cases j with
  | incoming =>
    obtain ⟨h₁,_,h₃,h₄,h₅⟩ := hd
    change s.D = ‖y‖ at ha
    exact ⟨h₁.trans hb.1,by linarith only [ha,hd'.2],h₃.trans hd'.1,h₄.trans hw.1,h₅.trans hl.1⟩
  | tube i b =>
    obtain ⟨h₁,h₂,h₃,h₄,_,h₆,h₇⟩ := hd
    change s.W = ‖u‖ at ha
    exact ⟨h₁,le_trans h₂ hj.1,h₃,h₄.trans hd'.1,by linarith only [ha,hw.2],
      h₆.trans hw.1,h₇.trans hl.1⟩
  | direct => exact ⟨hd.1.trans hd'.1,hd.2.trans hw.1⟩
  | double => exact hd

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

lemma cell_round {s t : Shell} {F v : ℝ} {a : FullPhase ι} {j : Test}
    (h : s.Rounds t) (ha : a ∈ cell hm p e s F v j)
    (hb : let d := jacobi hm p j.group e a
          aligned s d.2.2.1.1 d.2.2.1.2 j) :
    a ∈ cell hm p e t F v j := by
  obtain ⟨hc,⟨he,hg,hr,hq,h₁,h₂,hx,hz⟩,hd⟩ := ha
  have hd' := detail_round h hd hb
  obtain ⟨hv,hQ,hR,hr',hn,_⟩ := h
  exact ⟨hc,⟨he,hg,hr.trans hR.1,hq.trans hQ.1,h₁.trans hv.1,h₂.trans hv.1,
    hx.trans hr'.1,hz.trans hn.1⟩,hd'⟩

end PhaseChange

end

/-!
## Paying arbitrary instantaneous rates by unrounded phase tests
-/

section

namespace PhaseChange
open Real

lemma InRange.pos {x k : ℝ} (h : InRange k x) (hk : 0 < k) : 0 < x :=
  lt_of_lt_of_le (by positivity) h.1

lemma Shell.Bounded.pos {s : Shell} {k : ℝ} (h : s.Bounded k) (hk : 0 < k) :
    s.Pos := by
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := h
  exact ⟨hV.pos hk,hQ.pos hk,hR.pos hk,hr.pos hk,hN.pos hk,hD.pos hk,hW.pos hk,hL.pos hk,hB.pos hk,hJ.pos hk⟩

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

variable [DecidableEq ι]

theorem cost_pays {s : Shell} {F v : ℝ} {a : FullPhase ι} {j : Test} {n : ℕ}
    (hF : 0 < F) (hv : 0 < v) (hs : s.Bounded (scale n))
    (ha : a ∈ cell hm p e s F v j)
    (hb : let d := jacobi hm p j.group e a
          aligned s d.2.2.1.1 d.2.2.1.2 j)
    {r : ℝ} (hr : 0 ≤ r)
    (hp : r * s.Price F v j * (2^18 * scale n) ≤ weight hm p e v j a) :
    ENNReal.ofReal r ≤ cost hm F v n a := by
  obtain ⟨i,hi⟩ := hs.round
  have hk := scale_pos n
  apply le_trans _ (contribution_le hm p e F v j i a)
  apply contribution_pays hm p e (grid_pos i) hF hv hk (cell_round hm p e hi ha hb)
  refine le_trans ?_ hp
  have hh := hi.price (hs.pos hk) (grid_pos i) hF hv j
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hr) hk.le) ?_
  exact le_of_eq (by ring)

end PhaseChange

end

end TruthMines.FiveBody
