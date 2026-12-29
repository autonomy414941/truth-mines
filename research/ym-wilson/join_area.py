"""Combine the checked thermal, Gaussian and continuum modules.

From the checkout root, run:
    python3 -B research/ym-wilson/join_area.py > .lake/WilsonArea.lean
    lake lean .lake/WilsonArea.lean

The inserted bridge uses the same underlying box sequence in its upper
and lower bounds. Only the five source files are read.
"""

from pathlib import Path


def combined_source() -> str:
    root = Path(__file__).resolve().parent
    headers = {}
    bodies = []
    for name in ("Dyadic.lean", "SmallBox.lean", "GaussianKernel.lean", "Continuum.lean",
                 "StaticFree.lean"):
        head, body = (root / name).read_text(encoding="utf-8").split("/-!", 1)
        for line in head.splitlines():
            if not line or line == "module":
                continue
            public = line.startswith("public ")
            key = line.removeprefix("public ")
            if not key.startswith("import "):
                raise ValueError(f"Unexpected import in {name}")
            headers[key] = public or headers.get(key, False)
        close = "" if name in ("Dyadic.lean", "StaticFree.lean") else "\nend\nend"
        bodies.append("/-!" + body.rstrip() + close + "\n")
    imports = "\n".join(("public " if flag else "") + key for key, flag in headers.items())
    return "module\n\n" + imports + "\n\n" + "\n".join(bodies) + BRIDGE


BRIDGE = r"""
/-!
# From an untwisted thermal test to a continuum-first area rate

The only lower test is a ratio of ordinary partition functions. An
independent upper test is needed for renormalized loop compactness.
No uniform interchange of limits or convergence of cutoff states is used. The bridge also covers a strong-coupling example
and the ordered static free-energy differences.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

namespace WilsonScreening

open WilsonScreening.Dyadic

section BoxBounds

variable {Q : Fin 4 → ℕ} [∀ i, NeZero (Q i)] {β : ℝ}

private theorem rect_box (m n : ℕ) :
    boxMean 2 Q β 1 0 m n = rectangleMean (L := Q) β 0 1 0 m n := by
  unfold boxMean rectangleMean SU2WilsonBessel.halfTrace wilsonExpectation
  simp only [Nat.cast_ofNat, div_mul_eq_mul_div, integral_div]
  ring

private theorem cheap_unit (hw : 8 ≤ β) (he : Even (Q 1)) (h4 : 4 ≤ Q 1) :
    boxCost 2 Q β 1 0 1 1 ≤ 8/β := by
  have hb : 0 < β := by linarith
  have hf : 1 - (↑(2:ℕ):ℝ)^2 / β ≤ boxMean 2 Q β 1 0 1 1 :=
    Gaussian.plaquette_floor hb (by decide : (1:Fin 4) ≠ 0) he h4 0
  refine (log_cost_bound (by positivity) ((div_le_iff₀ hb).mpr (by push_cast; linarith)) hf).trans ?_
  push_cast
  rw [← mul_div_assoc]
  norm_num

variable {n : ℕ} [NeZero n]

private theorem torus_lower (he : Even n) (hβ : 0 < β)
    (hs : small (ordinary 2 n β)) {k m l : ℕ}
    (h4 : 4 ≤ tori n k 1) (hm : 2*m ≤ tori n k 1) (hl : 2*l ≤ tori n k 0) :
    rate n * (m*l) - Real.log 4 * m / tori n k 1 ≤
      boxCost 2 (tori n k) β 1 0 m l := by
  have hp := boxMean_pos (N := 2) (by decide : (1:Fin 4) ≠ 0) hβ
    (tori_even he k 1) (tori_even he k 0) h4
    (show m < tori n k 1 by omega)
    (show l < tori n k 0 by have := NeZero.pos (tori n k 0); omega)
  have hr := one_box_rectangle he hβ.le hs k 0 m l hm hl
  rw [← rect_box, abs_of_pos hp] at hr
  have hi := Real.log_le_log hp hr
  rw [Real.log_exp] at hi
  unfold boxCost
  linarith only [hi]

/-- A fixed base box cannot pass the small test as beta diverges. -/
theorem pressure_obstruction (he : Even n) (hw : 8 ≤ β)
    (hs : small (ordinary 2 n β)) : rate n ≤ 8/β := by
  have hl := tori_large n 1
  have hz : Tendsto (fun k => Real.log 4 * (↑(1:ℕ) : ℝ) / tori n k 1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hl)
  have ht := hz.const_sub (rate n * ((↑(1:ℕ) : ℝ)*↑(1:ℕ)))
  simp only [Nat.cast_one, mul_one, sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [hl.eventually_ge_atTop 4, (tori_large n 0).eventually_ge_atTop 2] with k hk ht'
  have hb := torus_lower (m := 1) (l := 1) he (by linarith : 0 < β) hs hk
    (by omega) (by omega)
  simpa only [Nat.cast_one, mul_one] using hb.trans (cheap_unit hw (tori_even he k 1) hk)

theorem wide_obstruction (hw : 8 ≤ β) (hs : passes (ordinary 2 n β)) :
    Real.log 8 * β ≤ 32 * (WilsonScreening.Dyadic.side n 18 : ℝ)^2 := by
  have hi := pressure_obstruction (side18_even n) hw (shift_seed 2 (by linarith) hs)
  have hp : (0:ℝ) < WilsonScreening.Dyadic.side n 18 := by exact_mod_cast NeZero.pos _
  rw [rate, div_le_div_iff₀ (by positivity) (by linarith)] at hi
  linarith only [hi]

/-- In the one-box theorem the outer square can be chosen well beyond
the reference scale. The crude linear losses then fit inside half the
proved area rate. -/
theorem outer_test (he : Even n) (hw : 8 ≤ β) (hs : small (ordinary 2 n β))
    {k p l : ℕ} {s a : ℝ} (hp : 0 < p) (hl : 2*p ≤ l) (hr : 2*s*a^2 ≤ rate n)
    (hm : 2*(p+l) ≤ tori n k 1) (hn : 2*(p+l) ≤ tori n k 0)
    (hd : Real.log 4 + 2 * (p:ℝ) * (p+l) ≤ s * (a*l)^2) :
    s*(a*l)^2 ≤ mixedCost (boxCost 2 (tori n k) β 1 0) p l := by
  let Q := tori n k
  let A := boxCost 2 Q β 1 0
  have hb : 0 < β := by linarith
  have h4 : 4 ≤ Q 1 := by dsimp [Q]; omega
  have h1 := tori_even he k 1
  have h0 := tori_even he k 0
  have hu : A 1 1 ≤ 1 := (cheap_unit hw h1 h4).trans ((div_le_one hb).mpr hw)
  have hi : p+l < Q 1 := by dsimp [Q]; omega
  have hj : p+l < Q 0 := by dsimp [Q]; omega
  have hc : ConcaveTo A (p+l) :=
    boxCost_concave 2 (by decide : (1:Fin 4) ≠ 0) hb h1 h0 h4 hi hj
  have hc0 (j : ℕ) : A 0 j = 0 := by
    unfold A
    rw [boxCost, boxMean_axis, Real.log_one, neg_zero]
  have hc1 (j : ℕ) : A j 0 = 0 := by
    unfold A
    rw [boxCost, boxMean_swap, boxMean_axis, Real.log_one, neg_zero]
  have hf : 0 ≤ A p p := neg_nonneg.mpr (Real.log_nonpos
    (boxMean_pos (by decide : (1:Fin 4) ≠ 0) hb h1 h0 h4
      (show p < Q 1 by omega) (show p < Q 0 by omega)).le (boxMean_le_one _ _))
  have hb1 : A (p+l) p ≤ ((p:ℝ)+l) * p := by
    apply (cost_from_unit hc hc0 hc1 (by omega) hp le_rfl (by omega)).trans
    rw [Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hu) (by positivity)
  have hb2 : A p (p+l) ≤ p * ((p:ℝ)+l) := by
    apply (cost_from_unit hc hc0 hc1 hp (by omega) (by omega) le_rfl).trans
    rw [Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hu) (by positivity)
  have ht : Real.log 4 * (↑(p+l) : ℝ) / (Q 1:ℝ) ≤ Real.log 4 := by
    apply (div_le_iff₀ (show (0:ℝ) < Q 1 by exact_mod_cast NeZero.pos _)).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) (Real.log_nonneg (by norm_num))
  have ha : rate n * ((l:ℝ)*l) ≤ rate n * ((↑(p+l):ℝ)*↑(p+l)) := by
    have := rate_pos n
    gcongr <;> omega
  have ht' : rate n * ((↑(p+l):ℝ)*↑(p+l)) -
      Real.log 4 * (↑(p+l):ℝ) / (Q 1:ℝ) ≤ A (p+l) (p+l) := torus_lower he hb hs h4 hm hn
  change _ ≤ mixedCost A p l
  unfold mixedCost
  linarith only [ht,ht',ha,hb1,hb2,hf,hd,mul_le_mul_of_nonneg_right hr (sq_nonneg (l:ℝ))]

end BoxBounds

/-- A continuum area criterion using only ordinary finite-volume
integrals. No test of the twist or lower bound for a Wilson mixed cost
is in the hypotheses. The spacings can be prescribed externally.
The cutoff couplings need only be at least 8 here. -/
theorem finite_thermal_area
    {β a : ℕ → ℝ} {n k p l : ℕ → ℕ} [∀ j, NeZero (n j)] {s C : ℝ}
    (he : ∀ j, Even (n j)) (hw : ∀ j, 8 ≤ β j)
    (ht : ∀ j, small (ordinary 2 (n j) (β j)))
    (hs : 0 < s) (hr : ∀ j, 2*s*(a j)^2 ≤ rate (n j))
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j*p j = 1)
    (hl : ∀ j, 2*p j ≤ l j)
    (hm : ∀ j, 2*(p j + l j) ≤ tori (n j) (k j) 1)
    (hd : ∀ j, Real.log 4 + 2 * (p j:ℝ) * (p j + l j) ≤ s * (a j*l j)^2)
    (hC : 0 ≤ C) (hup : ∀ j q, 0 < q → q ≤ p j →
      innerCost (boxCost 2 (tori (n j) (k j)) (β j) 1 0) q (p j-q+l j) ≤ C) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      Beyond (fun j => boxCost 2 (tori (n (φ j)) (k (φ j))) (β (φ j)) 1 0)
        (a ∘ φ) (p ∘ φ) (l ∘ φ) 0 A ∧
      0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 0 τ ∧ PhysicalRate (fun x y => A y x) 0 τ ∧
      ∀ x y, 1 < x → 1 < y → s*(x-1)*(y-1) ≤ A x y := by
  have hpos (j : ℕ) : 0 < p j := by
    have h1 := hp j
    by_contra! h
    have h0 : p j = 0 := by omega
    simp [h0] at h1
  have hn (j : ℕ) : 2*(p j + l j) ≤ tori (n j) (k j) 0 := hm j
  have hmax : Tendsto (fun j => a j * l j) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    have hs' : 0 < s+1 := by positivity
    have hx : 0 < max r 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hz.eventually_le_const (show 0 < 1/(max r 1 * (s+1)) by positivity)]
      with j hj
    have h0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h1 : 1 ≤ (p j:ℝ) := by exact_mod_cast hpos j
    have h2 : (0:ℝ) < l j := by exact_mod_cast (show 0 < l j by have := hl j; have := hpos j; omega)
    have h4 := ha j
    have h5 : a j ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_left h1 h4.le,hp j]
    have h3 : r*(s+1) ≤ (p j:ℝ) := by
      apply le_of_mul_le_mul_left _ h4
      rw [hp]
      linarith only [mul_le_mul_of_nonneg_right (le_max_left r 1) (mul_pos h4 hs').le,
        (le_div_iff₀ (by positivity : 0 < max r 1 * (s+1))).mp hj]
    have h6 : a j * l j ≤ (l j:ℝ) := mul_le_of_le_one_left h2.le h5
    refine ((le_div_iff₀ hs').mpr h3).trans ?_
    rw [div_le_iff₀ hs']
    apply le_of_mul_le_mul_right _ (show 0 < a j * l j by positivity)
    linarith only [hd j,h0,mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (p j) : (0:ℝ) ≤ p j),
      sq_nonneg (p j:ℝ),sq_nonneg (a j * l j),
      mul_nonneg h2.le (Nat.cast_nonneg (p j) : (0:ℝ) ≤ p j)]

  refine all_sizes_torus 2 (by decide : (1:Fin 4) ≠ 0)
    (Q := fun j => tori (n j) (k j)) (fun j => tori_even (he j) _ _)
    (fun j => tori_even (he j) _ _) ?_ ?_ (fun j => by linarith [hw j])
    ha hz hp hl hmax hs hC ?_ hup
  · intro j
    exact lt_of_lt_of_le (by have := hpos j; omega) (hm j)
  · intro j
    exact lt_of_lt_of_le (by have := hpos j; omega) (hn j)
  · exact fun j => outer_test (he j) (hw j) (ht j) (hpos j) (hl j) (hr j)
      (hm j) (hn j) (hd j)

/-- For a prescribed physical limit after the thermodynamic limit, the
ordinary test need only succeed on a subsequence. The state at each
cutoff in that subsequence must be a limit along the corresponding tori.
The bound on the physical size of the passing box is explicit. -/
theorem thermal_limit
    {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig 2)} {β a d e c : ℕ → ℝ}
    {p q : ℕ → ℕ} {A : ℝ → ℝ → ℝ} {r M B : ℝ}
    (hP : ∀ j, IsEvenPeriodicLimit 2 (β j) (P j)) (hβ : ∀ j, 0 < β j)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : Tendsto (fun j => a j * p j) atTop (𝓝 r))
    (hq : Tendsto (fun j => a j * q j) atTop (𝓝 r))
    (hd : ∀ j, d j - M*a j ≤ staticPotential (P j) 1 0 (q j))
    (he : ∀ j, e j - M*a j ≤ staticPotential (P j) 0 1 (p j))
    (hA : PhysicalLimit P 1 0 a d e c r A)
    (hB : 0 < B) (ht : ∃ᶠ j in atTop, ∃ (n : ℕ) (_hn : NeZero n), Even n ∧
      a j*n ≤ B ∧ small (ordinary 2 n (β j)) ∧ OnTori n (β j) (P j)) :
    ∃ τ, 0 < τ ∧ Real.log 8 / (4*B^2) ≤ τ ∧ PhysicalRate A r τ := by
  obtain ⟨τ,_,hR,hf⟩ := physical_rate_dominates_lattice
    (by decide : (1:Fin 4) ≠ 0) hP hβ ha hz hp hq hd he hA
  have hs : 0 < Real.log 8 / (4*B^2) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hi : Real.log 8 / (4*B^2) ≤ τ := by
    by_contra! hu
    obtain ⟨j,⟨n,hn,he',hx,hs',ho⟩,hj⟩ := (ht.and_eventually (hf _ hu)).exists
    have h1 := (div_lt_iff₀ (pow_pos (ha j) 2)).mp hj
    have h2 := (ho.tension he' (hβ j) hs').trans_lt h1
    unfold rate at h2
    have h3 : (0:ℝ) < n := by exact_mod_cast (NeZero.pos n)
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)] at h2
    have hl := pow_le_pow_left₀ (mul_nonneg (ha j).le h3.le) hx 2
    linarith only [h2,mul_le_mul_of_nonneg_left hl
      (Real.log_pos (by norm_num : (1:ℝ) < 8)).le]
  exact ⟨τ,hs.trans_le hi,hi,hR⟩

open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

/-- In the SU(2) theory the pressure hypothesis can be verified on an
explicit interval. This uses only one- and two-step cyclic integrals. -/
theorem small_box_passes {β : ℝ} (hb : 0 ≤ β) (ht : β ≤ 1/40) :
    passes (ordinary 2 1 β) := by
  have h := SmallBox.small_box_ratio hb ht (Twist.realK SmallBox.S β) (Twist.realK_apply β)
  have he (a : ℕ) : box 1 a 1 1 1 = Twist.Tile (WilsonScreening.Dyadic.side 1 a) SmallBox.S := by
    funext i
    fin_cases i <;> rfl
  have hz (a : ℕ) : ordinary 2 1 β a 1 1 1 =
      Cycles.tr (Twist.μS SmallBox.S) (Twist.realK SmallBox.S β)
        (WilsonScreening.Dyadic.side 1 a) :=
    (WilsonTransfer.partitionFunction_congr (he a) β).trans (Twist.ordinary_tr _ _ _)
  rw [passes, D_le_iff (ordinary_law 2 1 hb), hz, hz]
  change Cycles.tr (Twist.μS SmallBox.S) (Twist.realK SmallBox.S β) 1 ^ 2 ≤
    (1 + 47/2000)*Cycles.tr (Twist.μS SmallBox.S) (Twist.realK SmallBox.S β) (2*1)
  rw [Cycles.tr_double _ (Twist.realK_sym SmallBox.S β) (by decide : 0 < 1),
    Cycles.tr, Cycles.steps_one]
  exact h

/-- Nonvacuity of the ordinary test as a fixed-coupling area theorem. -/
theorem strong_example {β : ℝ} (hb : 0 < β) (ht : β ≤ 1/40) :
    ∃ P : ProbabilityMeasure (InfiniteGaugeConfig 2), IsEvenPeriodicLimit 2 β P ∧
      (∀ x i j, |wilsonLoopMean P x 1 0 i j| ≤ Real.exp (-(rate (WilsonScreening.Dyadic.side 1 18)*(i*j)))) ∧
      0 < rate (WilsonScreening.Dyadic.side 1 18) ∧ rate (WilsonScreening.Dyadic.side 1 18) ≤ stringTension P 1 0 :=
  one_box_wide (n := 1) hb (small_box_passes hb.le ht)

namespace Polyakov

variable {n : ℕ} [NeZero n] {β : ℝ}

/-- Hold time fixed and send all three spatial lengths to infinity. -/
theorem cylinder_bounds (he : Even n) (hβ : 0 < β) (hs : small (ordinary 2 n β))
    (k : ℕ) : SpatialBounds (fun m => poly n k m β) β (rate n) (circumference n k) := by
  have hl := cylinder_large n k (by decide : (0 : Fin 4) ≠ 1)
  have h2 (m : ℕ) (i : Fin 4) : 2 ≤ cylinder n k m i := by
    obtain ⟨j,hj⟩ := cylinder_even he k m i
    have := NeZero.pos (cylinder n k m i)
    omega
  constructor
  · intro r
    filter_upwards [hl.eventually (eventually_ge_atTop (r+4))] with m hm
    exact poly_floor (h2 m) hβ (cylinder_even he k m 0) (by omega)
      (cylinder_even he k m 1) r (by omega)
  · intro r
    filter_upwards [hl.eventually (eventually_ge_atTop (2*r))] with m hm
    exact (le_abs_self _).trans (poly_upper he hβ.le hs k m r hm)
  · intro r
    filter_upwards [hl.eventually (eventually_ge_atTop (2*(r+2)))] with m hm
    obtain ⟨M,hM⟩ := cylinder_even he k m 0
    rw [← two_mul] at hM
    exact correlation_logConvex hM (by omega) hβ.le 1 (by decide) 0 r (by omega)

/-- At any passing cutoff and dyadic circumference there exists a spatial
limit. In every such limit, every finite difference is bounded below by
the same linear force, with no additive loss. -/
theorem fixed_time (he : Even n) (hβ : 0 < β) (hs : small (ordinary 2 n β))
    (k : ℕ) :
    (∃ g, SpatialLimit (fun m => poly n k m β) g) ∧
      ∀ g, SpatialLimit (fun m => poly n k m β) g →
        (∀ p, 0 < g p) ∧ ∀ p r, g (p+r) ≤
          Real.exp (-(rate n * (circumference n k:ℝ))) ^ r * g p := by
  have h := cylinder_bounds he hβ hs k
  exact ⟨h.exists_limit hβ, fun g hg => ⟨(h.profile hβ hg).pos,(h.profile hβ hg).ratio⟩⟩

structure Run where
  a : ℕ → ℝ
  β : ℕ → ℝ
  n : ℕ → ℕ
  k : ℕ → ℕ
  p : ℕ → ℕ
  ne : ∀ j, NeZero (n j)

instance (d : Run) (j : ℕ) : NeZero (d.n j) := d.ne j

def Run.time (d : Run) (j : ℕ) := circumference (d.n j) (d.k j)
def Run.W (d : Run) (j m : ℕ) := poly (d.n j) (d.k j) m (d.β j)

/-- All tests before taking any limit of observables. -/
structure Tests (d : Run) (t s C : ℝ) : Prop where
  even : ∀ j, Even (d.n j)
  beta : ∀ j, 0 < d.β j
  pos : ∀ j, 0 < d.a j
  zero : Tendsto d.a atTop (𝓝 0)
  ref : ∀ j, d.a j * d.p j = 1
  length : Tendsto (fun j => d.a j * d.time j) atTop (𝓝 t)
  pressure : ∀ j, small (ordinary 2 (d.n j) (d.β j))
  bounded : ∀ j, s * d.a j ^ 2 ≤ rate (d.n j)
  comparison : ∀ j, ∃ᶠ m in atTop,
    Real.exp (-(C * (d.a j * d.time j))) * d.W j m (d.p j) ≤ d.W j m (d.p j + d.p j)

theorem Tests.spacing {d : Run} {t s C : ℝ} (h : Tests d t s C) (hs : 0 ≤ s) :
    ∃ A, AtSpacingLimit d.W d.a d.time d.p A ∧ Curve s C id A :=
  spacing_limit (fun j => cylinder_bounds (h.even j) (h.beta j) (h.pressure j) (d.k j))
    h.beta (fun j => circumference_pos (d.n j) (d.k j)) h.pos h.zero h.ref hs h.bounded h.comparison

/-- Spatial volume first, spacing second, inverse temperature third,
separation last. This is a conditional statement on static differences.
Identifying a continuum Yang--Mills state is a separate problem. -/
theorem static_ordered {d : ℕ → Run} {t : ℕ → ℝ} {s C : ℝ} (hs : 0 < s)
    (h : ∀ i, Tests (d i) (t i) s C) (ht : Tendsto t atTop atTop) :
    ∃ (A : ℕ → ℝ → ℝ) (ψ : ℕ → ℕ) (V : ℝ → ℝ) (τ : ℝ),
      (∀ i, AtSpacingLimit (d i).W (d i).a (d i).time (d i).p (A i)) ∧
      StrictMono ψ ∧ Tendsto (t ∘ ψ) atTop atTop ∧ Converges (A ∘ ψ) V ∧
      Curve s C id V ∧ s ≤ τ ∧ τ ≤ C ∧
      Tendsto (fun x => V x / x) atTop (𝓝 τ) := by
  choose A hlim hc using fun i => (h i).spacing hs.le
  obtain ⟨ψ,V,τ,hψ,ht',hv,hv',h1,h2,h3⟩ := cool hs.le hc ht
  exact ⟨A,ψ,V,τ,hlim,hψ,ht',hv,hv',h1,h2,h3⟩

end Polyakov

end WilsonScreening
"""


if __name__ == "__main__":
    print(combined_source(), end="")
