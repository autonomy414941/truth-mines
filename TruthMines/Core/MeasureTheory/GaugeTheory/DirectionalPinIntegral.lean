module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DirectionalPin
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Integrating an arbitrary selection of hidden links

Each free link is assigned two distinct incidences from the directional
pin triples. A reserve δ of the classical action pays for the independent
one-link integrals even when the two preferred centers are antipodal.
Only the remaining fraction of the action is used in the infimum estimate.
No independence of the triples or of the actions on adjacent links is required.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DirectionalPin

open _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι P X : Type*} [Fintype ι] [Fintype P]

/-- The three inputs and fixed coarse output in a common unit-sphere frame. -/
structure Triple (E : Type*) [NormedAddCommGroup E] where
  a : E
  u : E
  v : E
  V : E
  ha : ‖a‖ = 1
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  hV : ‖V‖ = 1

def Triple.value (T : Triple E) (η : ℝ) : ℝ := energy η T.a T.u T.v T.V

/-- True in the first coordinate selects one of the two even incidences. -/
def Triple.incidence (T : Triple E) (d : Bool × Bool) : ℝ :=
  loss T.V (if d.1 then T.a else if d.2 then T.u else T.v)

theorem Triple.incidence_nonneg (T : Triple E) (d : Bool × Bool) :
    0 ≤ T.incidence d := by
  apply loss_nonneg T.hV
  split_ifs <;> first | exact T.ha | exact T.hu | exact T.hv

theorem Triple.incidence_sum (T : Triple E) {η : ℝ} (hη : 4 ≤ η) :
    ∑ d, T.incidence d ≤ T.value η := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, incidence, Bool.false_eq_true, ↓reduceIte, value]
  linarith [local_floor (u := T.u) (v := T.v) hη T.ha T.hV]

/-- The assigned costs may be evaluated in different frames as long as their
scalar Wilson costs agree. Unassigned incidences are discarded. -/
theorem assigned_le (z : P → Triple E) (e : ι × Bool ↪ P × Bool × Bool)
    (C : ι → Bool → E) (x : ι → E) {η : ℝ} (hη : 4 ≤ η)
    (matchCost : ∀ i d, loss (C i d) (x i) =
      (z (e (i,d)).1).incidence (e (i,d)).2) :
    ∑ i, (loss (C i true) (x i) + loss (C i false) (x i)) ≤
      ∑ p, (z p).value η := by
  let g := fun a : P × Bool × Bool => (z a.1).incidence a.2
  calc
    _ = ∑ k : ι × Bool, g (e k) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, matchCost, g]
    _ = ∑ k ∈ Finset.univ.map e, g k := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ k, g k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => Triple.incidence_nonneg _ _)
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun p _ => (z p).incidence_sum hη

/-- A one-link weight with two coincident preferred centers. -/
def weight (t : ℝ) (U : X → E) (V : E) (x : X) : ℝ :=
  Real.exp (-2*t*loss V (U x))

/-- The envelope also works if the midpoint has norm zero. -/
def envelope (t : ℝ) (U : X → E) (C : Bool → E) (x : X) : ℝ :=
  (weight t U (C true) x + weight t U (C false) x) / 2

theorem envelope_le (t : ℝ) (U : X → E) (C : Bool → E) (x : X) :
    Real.exp (-(t)*(loss (C true) (U x) + loss (C false) (U x))) ≤
      envelope t U C x := by
  let a := -t*loss (C true) (U x)
  let b := -t*loss (C false) (U x)
  unfold envelope weight
  rw [mul_add, Real.exp_add,
    show -2*t*loss (C true) (U x) = a+a by unfold a; ring,
    show -2*t*loss (C false) (U x) = b+b by unfold b; ring,
    Real.exp_add, Real.exp_add]
  change Real.exp a * Real.exp b ≤ _
  nlinarith [sq_nonneg (Real.exp a - Real.exp b)]

variable [MeasurableSpace X] {μ : Measure X}

/-- A uniform integral bound is enough. On a sphere with Haar probability
the coincident-center integral is actually constant in V. -/
structure SingleLink (μ : Measure X) (U : X → E) (t J : ℝ) : Prop where
  int : ∀ V, ‖V‖ = 1 → Integrable (weight t U V) μ
  mass : ∀ V, ‖V‖ = 1 → ∫ x, weight t U V x ∂μ ≤ J

theorem SingleLink.pair {t J : ℝ} {U : X → E} (h : SingleLink μ U t J)
    {C : Bool → E} (hc : ∀ d, ‖C d‖ = 1) :
    Integrable (envelope t U C) μ ∧
      (∫ x, envelope t U C x ∂μ) ≤ J := by
  have p := h.int _ (hc true)
  have q := h.int _ (hc false)
  refine ⟨(p.add q).div_const _, ?_⟩
  simp only [envelope]
  rw [integral_div, integral_add p q]
  linarith [h.mass _ (hc true), h.mass _ (hc false)]

/-- Uniform local integral bound with a free choice of the slope reserve.
The free spins are indexed by ι.  The nonnegative factor W can include an
event indicator, exact pin normalizers divided by their flat value, and
arbitrary further suppressions.  The hypotheses on its support only use
two local costs per selected link and an energy lower bound there. -/
theorem patch_integral [SigmaFinite μ] {U : X → E} (C : ι → Bool → E)
    (W H : (ι → X) → ℝ) {b δ L J : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hc : ∀ i d, ‖C i d‖ = 1) (h1 : SingleLink μ U (δ*b) J)
    (hW : ∀ x, 0 ≤ W x) (hact : ∀ x, W x ≤ Real.exp (-b*H x))
    (hL : ∀ x, 0 < W x → L ≤ H x)
    (hcost : ∀ x, 0 < W x →
      ∑ i, (loss (C i true) (U (x i)) + loss (C i false) (U (x i))) ≤ H x) :
    (∫ x, W x ∂Measure.pi (fun _ : ι => μ)) ≤
      Real.exp (-(1-δ)*b*L) * J ^ Fintype.card ι := by
  let M := Measure.pi (fun _ : ι => μ)
  let k := Real.exp (-(1-δ)*b*L)
  let g := fun i => envelope (δ*b) U (C i)
  have hk : 0 ≤ k := (Real.exp_pos _).le
  have hg (i : ι) : Integrable (g i) μ := (h1.pair (hc i)).1
  have hn (i : ι) (x : X) : 0 ≤ g i x :=
    (Real.exp_pos _).le.trans (envelope_le _ _ _ _)
  have hi : Integrable (fun x : ι → X => ∏ i, g i (x i)) M :=
    Integrable.fintype_prod (μ := fun _ => μ) hg
  have bound (x : ι → X) : W x ≤ k * ∏ i, g i (x i) := by
    by_cases hx : 0 < W x
    · let f := fun i => loss (C i true) (U (x i)) + loss (C i false) (U (x i))
      calc
        _ ≤ Real.exp (-b * H x) := hact x
        _ ≤ k * ∏ i, Real.exp (-(δ*b) * f i) := by
          unfold k
          rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, Real.exp_le_exp]
          have h : ∑ i, f i ≤ H x := hcost x hx
          linarith [mul_le_mul_of_nonneg_left (hL x hx)
            (mul_nonneg (sub_nonneg.mpr hd') hb),
            mul_le_mul_of_nonneg_left h (mul_nonneg hd hb)]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
            (fun i _ => envelope_le (δ*b) U (C i) (x i))) hk
    · exact (not_lt.mp hx).trans (mul_nonneg hk (Finset.prod_nonneg fun i _ => hn i _))
  calc
    _ ≤ ∫ x : ι → X, k * ∏ i, g i (x i) ∂M := integral_mono_of_nonneg
      (Filter.Eventually.of_forall hW) (hi.const_mul k) (Filter.Eventually.of_forall bound)
    _ = k * ∏ i, ∫ x, g i x ∂μ := by
      unfold M
      rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => X) g]
    _ ≤ k * ∏ _i : ι, J := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => integral_nonneg (fun x => hn i x))
        (fun i _ => (h1.pair (hc i)).2)) hk
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end TruthMines.Core.MeasureTheory.GaugeTheory.DirectionalPin
