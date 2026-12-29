module
public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.ElectricRectangles
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.SingleLink
import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopReflection
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive Polyakov correlations and their static slopes

The mean of two normalized SU(2) winding characters at a fixed distance
has a positive lower bound independent of all three spatial box sizes.
We remove one plaquette coupling, then average over one link. The six
incident plaquettes bound the change in the full weight. The one-step
Tomboulis--Yaffe inequality and log convexity do the rest.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

namespace WilsonScreening.Polyakov

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {β : ℝ}

private theorem intC {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem half_abs (g : SUN 2) : |halfTrace g| ≤ 1 := by
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
    (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  rw [halfTrace, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num at h
  linarith

def gain (β : ℝ) (g : SUN 2) : ℝ :=
  halfTrace g - halfTrace g * Real.exp (-(β * halfTrace g))

private theorem gain_cont (β : ℝ) : Continuous (gain β) :=
  continuous_halfTrace.sub (continuous_halfTrace.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_halfTrace).neg))

private theorem gain_nonneg (hb : 0 ≤ β) (g : SUN 2) : 0 ≤ gain β g := by
  apply sub_nonneg.mpr
  rcases le_total (halfTrace g) 0 with hg | hg
  · exact (mul_le_mul_of_nonpos_left (Real.one_le_exp
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hb hg))) hg).trans_eq (mul_one _)
  · exact mul_le_of_le_one_right hg (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb hg)))

def unitFloor (β : ℝ) : ℝ := Real.exp (-(12*β)) * ∫ g, gain β g ∂sunHaar 2

theorem unitFloor_pos (hb : 0 < β) : 0 < unitFloor β := by
  have h1 : halfTrace 1 = 1 := by norm_num [halfTrace, Matrix.trace, Fin.sum_univ_two]
  have hx : 0 < gain β 1 := by
    rw [gain, h1, one_mul, mul_one]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact mul_pos (Real.exp_pos _) ((gain_cont β).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (.of_compactSpace _) (gain_nonneg hb.le) (x := 1) hx.ne')

theorem update_lower (hh : ∀ i, 2 ≤ L i) (hb : 0 ≤ β)
    (e : Link4D L) (U : GaugeConfig 2 L) (g : SUN 2) :
    Real.exp (-(12*β)) * boltzmannWeight β U ≤ boltzmannWeight β (Function.update U e g) := by
  obtain ⟨κ,V,hk,hk',hp⟩ := su2_linkStapleMatrix_polar e U
  have h1 := singleton_update_boltzmann hh β e U (U e)
  rw [Function.update_eq_self] at h1
  rw [h1, singleton_update_boltzmann hh β e U g, stapleWeight_polar hp,
    stapleWeight_polar hp, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← Real.exp_add, Real.exp_le_exp]
  have h2 := mul_nonneg hb hk
  linarith only [mul_le_mul_of_nonneg_left hk' hb,
    mul_le_mul_of_nonneg_left (abs_le.mp (half_abs (U e * V⁻¹))).2 h2,
    mul_le_mul_of_nonneg_left (abs_le.mp (half_abs (g * V⁻¹))).1 h2]

private def sqLoop (U : GaugeConfig 2 L) : SUN 2 :=
  rectangleHolonomy U 0 0 1 1 1

omit [∀ i, NeZero (L i)] in
private theorem cont_sq : Continuous (sqLoop (L := L)) := by
  unfold sqLoop
  simp_rw [rectangleHolonomy_one_one _ _ (show (0 : Fin 4) < 1 by decide)]
  exact continuous_plaquetteHolonomy _

private def rotate (g : SUN 2) : GaugeConfig 2 L :=
  Function.update 1 (0,0) g

omit [∀ i, NeZero (L i)] in
private theorem rotate_update (g : SUN 2) (U : GaugeConfig 2 L) :
    rotate g * U = Function.update U (0,0) (g * U (0,0)) := by
  funext e
  by_cases he : e = (0,0)
  · subst e
    simp [rotate]
  · simp [rotate, Function.update_of_ne he]

private theorem rotate_sq (hh : ∀ i, 2 ≤ L i) (g : SUN 2) (U : GaugeConfig 2 L) :
    sqLoop (rotate g * U) = g * sqLoop U := by
  have h2 : ((shiftSite 0 0,1) : Link4D L) ≠ (0,0) :=
    fun h => (by decide : (1 : Fin 4) ≠ 0) (Prod.mk.inj h).2
  have h3 : ((shiftSite 0 1,0) : Link4D L) ≠ (0,0) :=
    fun h => shiftSite_ne_self_of_ge2 hh 0 1 (Prod.mk.inj h).1
  have h4 : ((0,1) : Link4D L) ≠ (0,0) :=
    fun h => (by decide : (1 : Fin 4) ≠ 0) (Prod.mk.inj h).2
  simp only [rotate_update, sqLoop, rectangleHolonomy_one_one _ _
    (show (0 : Fin 4) < 1 by decide), plaquetteHolonomy, Function.update_self,
    Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4, mul_assoc]

set_option maxHeartbeats 800000 in
private theorem gain_mean (hh : ∀ i, 2 ≤ L i) (hb : 0 ≤ β) :
    unitFloor β ≤ wilsonExpectation 2 L β (fun U => gain β (sqLoop U)) := by
  let f (g : SUN 2) (U : GaugeConfig 2 L) :=
    gain β (g * sqLoop U) * (Real.exp (-(12*β)) * boltzmannWeight β U)
  have fc : Continuous (Function.uncurry f) := by
    exact ((gain_cont β).comp (continuous_fst.mul (cont_sq.comp continuous_snd))).mul
      (continuous_const.mul ((continuous_boltzmannWeight β).comp continuous_snd))
  let z (U : GaugeConfig 2 L) := gain β (sqLoop U) * boltzmannWeight β U
  have zc : Continuous z :=
    ((gain_cont β).comp cont_sq).mul (continuous_boltzmannWeight β)
  let H := configHaar 2 L
  have hf : Integrable (Function.uncurry f) ((sunHaar 2).prod H) := intC fc
  have h (g : SUN 2) : (∫ U, f g U ∂H) ≤ ∫ U, z U ∂H := by
    rw [← integral_mul_left_eq_self z (rotate g)]
    have hz : Continuous (fun U => z (rotate g * U)) := zc.comp (continuous_const.mul continuous_id)
    have hg : Continuous (f g) :=
      ((gain_cont β).comp (continuous_const.mul cont_sq)).mul
        (continuous_const.mul (continuous_boltzmannWeight β))
    apply integral_mono (intC hg) (intC hz)
    intro U
    dsimp only [z,f]
    rw [rotate_sq hh, rotate_update]
    exact mul_le_mul_of_nonneg_left (update_lower hh hb _ U _) (gain_nonneg hb _)
  have low := integral_mono (μ := sunHaar 2) hf.integral_prod_left
    (integrable_const (∫ U, z U ∂H)) h
  simp only [Function.uncurry] at low
  rw [integral_const, probReal_univ, one_smul, integral_integral_swap hf] at low
  unfold wilsonExpectation
  apply (le_div_iff₀ (partitionFunction_pos 2 L β)).mpr
  refine le_trans (le_of_eq ?_) low
  unfold f unitFloor partitionFunction
  simp_rw [integral_mul_const, integral_mul_right_eq_self, integral_const_mul]
  ring

theorem plaquette_floor (hh : ∀ i, 2 ≤ L i) (hb : 0 < β)
    (he : Even (L 0)) (h4 : 4 ≤ L 0) :
    unitFloor β ≤ rectangleMean β (0 : Site4D L) 0 1 1 1 := by
  let f (U : GaugeConfig 2 L) := halfTrace (sqLoop U)
  let k (U : GaugeConfig 2 L) := f U * Real.exp (-(β * f U))
  have cf : Continuous f := continuous_halfTrace.comp cont_sq
  have ck : Continuous k := cf.mul (Real.continuous_exp.comp (continuous_const.mul cf).neg)
  have hz := wilsonExpectation_plaquette_mul_exp_nonneg (N := 2) hb.le
    (by decide : (0 : Fin 4) ≠ 1) he h4 0
  have hk : 0 ≤ wilsonExpectation 2 L β k := by
    rw [← integral_wilsonMeasure] at hz ⊢
    convert div_nonneg hz (by norm_num : (0:ℝ) ≤ 2) using 1
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards with U
    simp only [k,f,sqLoop,halfTrace,Nat.cast_ofNat]
    ring_nf
  refine (gain_mean hh hb.le).trans ?_
  change wilsonExpectation 2 L β (fun U => f U - k U) ≤ wilsonExpectation 2 L β f
  rw [← integral_wilsonMeasure] at hk
  rw [← integral_wilsonMeasure, ← integral_wilsonMeasure, integral_sub (intC cf) (intC ck)]
  exact sub_le_self _ hk

private theorem strip_raw (n : ℕ) :
    rectangleMean β (0 : Site4D L) 0 1 n 1 =
      (wilsonExpectation 2 L β fun U => (rectangleHolonomy U 0 0 1 n 1).1.trace.re) / 2 := by
  unfold rectangleMean halfTrace
  rw [← integral_wilsonMeasure, ← integral_wilsonMeasure, integral_div]

theorem grow {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {R : ℕ}
    (h0 : 0 < g 0) (h1 : c * g 0 ≤ g 1)
    (hs : ∀ k, k + 2 ≤ R → g (k+1)^2 ≤ g k * g (k+2)) (r : ℕ) (hr : r ≤ R) :
    c^r * g 0 ≤ g r ∧ (r+1 ≤ R → c * g r ≤ g (r+1)) := by
  induction r with
  | zero => exact ⟨by simp, fun _ => h1⟩
  | succ r ih =>
    obtain ⟨h,h'⟩ := ih (by omega)
    have h2 := h' hr
    have h3 : c^(r+1) * g 0 ≤ g (r+1) := by
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left h hc.le).trans h2
    refine ⟨h3, fun hr' => ?_⟩
    have hp := lt_of_lt_of_le (mul_pos (pow_pos hc r) h0) h
    have hp' := lt_of_lt_of_le (mul_pos hc hp) h2
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = c * g r * g (r+1) := by ring
      _ ≤ g (r+1)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h2 hp'.le
      _ ≤ _ := hs r hr'

private theorem strip_floor (hh : ∀ i, 2 ≤ L i) (hb : 0 < β)
    (he : Even (L 0)) (h4 : 4 ≤ L 0) (r : ℕ) (hr : r < L 0) :
    unitFloor β ^ r ≤ |rectangleMean β (0 : Site4D L) 1 0 1 r| := by
  let f (k : ℕ) := rectangleMean β (0 : Site4D L) 0 1 k 1
  have hz : f 0 = 1 := by
    unfold f rectangleMean
    simp only [rectangleHolonomy_width_zero]
    rw [← integral_wilsonMeasure]
    norm_num [halfTrace, Matrix.trace, Fin.sum_univ_two]
  have h1 : unitFloor β * f 0 ≤ f 1 := by
    rw [hz,mul_one]
    exact plaquette_floor hh hb he h4
  have hl (k : ℕ) (hk : k+2 ≤ L 0 - 1) : f (k+1)^2 ≤ f k * f (k+2) := by
    have hk' := wilsonExpectation_rectangle_sq_le (N := 2) hb.le
      (by decide : (0 : Fin 4) ≠ 1) he 0 1 (a := k) (by omega)
    simp only [f,strip_raw]
    nlinarith only [hk']
  have lo := (grow (g := f) (unitFloor_pos hb) (by rw [hz]; norm_num) h1 hl r
    (by omega)).1
  have swap (U : GaugeConfig 2 L) :
      rectangleHolonomy U 0 0 1 r 1 = (rectangleHolonomy U 0 1 0 1 r)⁻¹ := by
    unfold rectangleHolonomy
    group
  rw [hz,mul_one] at lo
  refine le_trans ?_ (le_abs_self _)
  simpa only [f,rectangleMean,halfTrace,swap,re_trace_sun_inv] using lo

/-- A lower bound at every fixed separation on the actual cylinder,
uniform in the three spatial periods. -/
theorem poly_floor (hh : ∀ i, 2 ≤ L i) (hb : 0 < β) (he : Even (L 0))
    (h4 : 4 ≤ L 0) (ht : Even (L 1)) (r : ℕ) (hr : r < L 0) :
    (unitFloor β ^ r) ^ (L 1) / 4 ≤ correlation β 1 (0 : Site4D L) (r : ZMod (L 0)) := by
  obtain ⟨H,hH⟩ := ht
  have he' : L 1 = 2*H := by omega
  have h := wilsonRectangle_staticCharge_axes (by decide : (0:Fin 4) ≠ 1)
    he' hb.le 1 r (by have := hh 1; omega)
  have h0 : slice (0 : Site4D L) 0 = 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [slice,hi]
  have hr' : slice (0 : Site4D L) (r : ZMod (L 0)) = shiftSiteN 0 0 r := by
    funext i
    by_cases hi : i = 0
    · subst i; simp [slice, shiftSiteN_coord]
    · simp [slice, shiftSiteN_coord,hi]
  rw [← he', pow_one] at h
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4), mul_comm _ 4]
  simp only [correlation,h0,hr']
  exact le_trans (pow_le_pow_left₀ (pow_nonneg (unitFloor_pos hb).le _)
    (strip_floor hh hb he h4 r hr) _) h

/-- Fixed-circle families. All estimates hold on expanding windows in the
separation coordinate. The base quality test will enter via the number b. -/
structure SpatialBounds (f : ℕ → ℕ → ℝ) (β b : ℝ) (T : ℕ) : Prop where
  low : ∀ r, ∀ᶠ m in atTop, (unitFloor β ^ r) ^ T / 4 ≤ f m r
  high : ∀ r, ∀ᶠ m in atTop, f m r ≤ Real.exp (-(b * T)) ^ r
  convex : ∀ r, ∀ᶠ m in atTop, f m (r+1)^2 ≤ f m r * f m (r+2)

/-- Spatial thermodynamic subsequence. -/
def SpatialLimit (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r, Tendsto (fun m => f (φ m) r) atTop (𝓝 (g r))

structure Profile (g : ℕ → ℝ) (b : ℝ) (T : ℕ) : Prop where
  pos : ∀ r, 0 < g r
  high : ∀ r, g r ≤ Real.exp (-(b*T)) ^ r
  convex : ∀ r, g (r+1)^2 ≤ g r * g (r+2)

variable {b : ℝ} {T : ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}

theorem SpatialBounds.profile (h : SpatialBounds f β b T) (hb : 0 < β)
    (hl : SpatialLimit f g) : Profile g b T := by
  obtain ⟨φ,hφ,ht⟩ := hl
  constructor
  · intro r
    have h0 := unitFloor_pos hb
    exact lt_of_lt_of_le (by positivity : 0 < (unitFloor β ^ r) ^ T / 4)
      (ge_of_tendsto (ht r) (hφ.tendsto_atTop.eventually (h.low r)))
  · exact fun r => le_of_tendsto (ht r) (hφ.tendsto_atTop.eventually (h.high r))
  · exact fun r => le_of_tendsto_of_tendsto ((ht (r+1)).pow 2) ((ht r).mul (ht (r+2)))
      (hφ.tendsto_atTop.eventually (h.convex r))

/-- The subsequence may be taken through any infinite set of spatial
boxes, for instance those passing a reference free-energy test. -/
theorem SpatialBounds.select (h : SpatialBounds f β b T) (hb : 0 < β)
    {A : ℕ → Prop} (ha : ∃ᶠ m in atTop, A m) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → ℝ), StrictMono φ ∧ (∀ m, A (φ m)) ∧
      ∀ r, Tendsto (fun m => f (φ m) r) atTop (𝓝 (g r)) := by
  obtain ⟨a,ha,haa⟩ := extraction_of_frequently_atTop ha
  let B (r : ℕ) := Real.exp (-(b * T)) ^ r
  let z (m r : ℕ) := min (B r) (max 0 (f (a m) r))
  have hh (m : ℕ) : z m ∈ Set.univ.pi (fun r => Set.Icc 0 (B r)) :=
    fun r _ => ⟨le_min (by unfold B; positivity) (le_max_left _ _), min_le_left _ _⟩
  have hs : IsCompact (Set.univ.pi (fun r => Set.Icc 0 (B r))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g,_,φ,hφ,ht⟩ := hs.tendsto_subseq hh
  refine ⟨a ∘ φ,g,ha.comp hφ,fun m => haa _,fun r => (tendsto_pi_nhds.mp ht r).congr' ?_⟩
  have hi := (ha.comp hφ).tendsto_atTop
  filter_upwards [hi.eventually (h.high r),hi.eventually (h.low r)] with m hm hm'
  have hp : 0 ≤ f ((a ∘ φ) m) r := (by
    have := unitFloor_pos hb
    positivity : 0 ≤ (unitFloor β ^ r) ^ T / 4).trans hm'
  exact (congrArg (min (B r)) (max_eq_right hp)).trans (min_eq_right hm)

theorem SpatialBounds.exists_limit (h : SpatialBounds f β b T) (hb : 0 < β) :
    ∃ g, SpatialLimit f g := by
  obtain ⟨φ,g,hφ,_,ht⟩ := h.select hb (A := fun _ => True) (Eventually.frequently
    (Eventually.of_forall fun _ => trivial))
  exact ⟨g,φ,hφ,ht⟩

/-- With the separation allowed to range over all integers, a bound from
the origin becomes a bound on every ratio. No uniformity in T is needed. -/
theorem Profile.ratio (h : Profile g b T) (p r : ℕ) :
    g (p+r) ≤ Real.exp (-(b * T)) ^ r * g p := by
  let d := Real.exp (-(b*T))
  have hd : 0 < d := Real.exp_pos _
  have step (j : ℕ) : g (j+1) ≤ d * g j := by
    by_contra! hr
    let c := g (j+1) / g j
    have hp := h.pos j
    have hc : d < c := (lt_div_iff₀ hp).mpr hr
    have hc0 := hd.trans hc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d^j / g j) ((one_lt_div hd).mpr hc)
    have hl (k : ℕ) (_ : k+2 ≤ n) :
        g (j+(k+1))^2 ≤ g (j+k) * g (j+(k+2)) := by
      simpa only [Nat.add_assoc] using h.convex (j+k)
    have he : c * g (j+0) ≤ g (j+1) := by
      simp only [c,Nat.add_zero,div_mul_cancel₀ _ hp.ne',le_refl]
    have hw := (grow (g := fun k => g (j+k)) hc0 hp he hl n le_rfl).1.trans (h.high (j+n))
    change c^n * g j ≤ d^(j+n) at hw
    rw [pow_add] at hw
    rw [div_pow, div_lt_div_iff₀ hp (pow_pos hd n)] at hn
    exact hn.not_ge hw
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc p r 1,pow_succ',mul_assoc]
    exact (step (p+r)).trans (mul_le_mul_of_nonneg_left ih hd.le)

def cost (g : ℕ → ℝ) (r : ℕ) := -Real.log (g r)

theorem Profile.concave (h : Profile g b T) (r : ℕ) :
    cost g r + cost g (r+2) ≤ 2 * cost g (r+1) := by
  have hl := Real.log_le_log (pow_pos (h.pos (r+1)) 2) (h.convex r)
  rw [Real.log_mul (h.pos _).ne' (h.pos _).ne', Real.log_pow] at hl
  norm_num at hl
  unfold cost
  linarith

theorem Profile.increment (h : Profile g b T) (p r : ℕ) :
    b * T * r ≤ cost g (p+r) - cost g p := by
  have hl := Real.log_le_log (h.pos _) (h.ratio p r)
  rw [Real.log_mul (pow_pos (Real.exp_pos _) r).ne' (h.pos _).ne',
    Real.log_pow, Real.log_exp] at hl
  unfold cost
  linarith

/-- Difference from the static-pair free energy at the reference distance p.
Here r denotes the *additional* separation in lattice units. -/
def free (g : ℕ → ℝ) (a : ℝ) (T p r : ℕ) :=
  (cost g (p+r) - cost g p) / (a*T)

theorem free_zero (g : ℕ → ℝ) (a : ℝ) (T p : ℕ) : free g a T p 0 = 0 := by
  simp [free]

theorem Profile.free_concave (h : Profile g b T) {a : ℝ} (ha : 0 < a) (p r : ℕ) :
    free g a T p r + free g a T p (r+2) ≤ 2 * free g a T p (r+1) := by
  unfold free
  rw [← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [← Nat.add_assoc p r]
  linarith [h.concave (p+r)]

theorem Profile.free_increment (h : Profile g b T) (ht : 0 < T) {a s : ℝ}
    (ha : 0 < a) (hb : s*a^2 ≤ b) (p i r : ℕ) :
    s * (a*r) ≤ free g a T p (i+r) - free g a T p i := by
  unfold free
  rw [← sub_div,← Nat.add_assoc,le_div_iff₀ (by positivity)]
  linarith only [h.increment (p+i) r,
    mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ T * (r:ℝ))]

/-- Select a spatial limit using a single two-distance test, entirely
on finite-volume winding correlators. -/
theorem SpatialBounds.select_one (h : SpatialBounds f β b T) (hb : 0 < β) (ht : 0 < T)
    {p : ℕ} {a C : ℝ} (ha : 0 < a)
    (htest : ∃ᶠ m in atTop, Real.exp (-(C*(a*T))) * f m p ≤ f m (p+p)) :
    ∃ g, SpatialLimit f g ∧ Profile g b T ∧ free g a T p p ≤ C := by
  obtain ⟨φ,g,hφ,hc,hl⟩ := h.select hb htest
  have hlim : SpatialLimit f g := ⟨φ,hφ,hl⟩
  have hg := h.profile hb hlim
  refine ⟨g,hlim,hg,?_⟩
  have hle : Real.exp (-(C*(a*T))) * g p ≤ g (p+p) :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hl p)) (hl (p+p)) (.of_forall hc)
  have hw := Real.log_le_log (mul_pos (Real.exp_pos _) (hg.pos _)) hle
  rw [Real.log_mul (Real.exp_pos _).ne' (hg.pos _).ne',Real.log_exp] at hw
  unfold free cost
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Removing the lattice spacing, and then the temperature

Only the one comparison at physical separation two is used. The argument
allows a second application with the mesh identically zero. -/

structure Curve (s C : ℝ) (q F : ℝ → ℝ) : Prop where
  mono : Monotone q
  origin : q 0 = 0
  unit : q 1 = 1
  below : ∀ x, 0 ≤ x → q x ≤ x
  zero : F 0 = 0
  cap : F 1 ≤ C
  inc : ∀ x y, 0 ≤ x → x ≤ y → s * (q y - q x) ≤ F y - F x
  bend : ∀ x y z, 0 ≤ x → x ≤ y → y ≤ z →
    (F z - F x)*(q y - q x) ≤ (F y - F x)*(q z - q x)

def Converges (F : ℕ → ℝ → ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) →
    Tendsto (fun j => F j (y j)) atTop (𝓝 (A x))

variable {s C : ℝ} {q F : ℝ → ℝ}

theorem Curve.increasing (h : Curve s C q F) (hs : 0 ≤ s) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) : F x ≤ F y :=
  sub_nonneg.mp ((mul_nonneg hs (sub_nonneg.mpr (h.mono hxy))).trans (h.inc x y hx hxy))

theorem Curve.cross (h : Curve s C q F) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    F y * q x ≤ F x * q y := by
  simpa only [h.zero,h.origin,sub_zero] using h.bend 0 x y le_rfl hx hxy

theorem Curve.range (h : Curve s C q F) (hs : 0 ≤ s) (x : ℝ) (hx : 0 ≤ x) :
    F x ∈ Set.Icc 0 (C * (1+x)) := by
  have hn : 0 ≤ F 1 := h.zero ▸ h.increasing hs le_rfl zero_le_one
  refine ⟨h.zero ▸ h.increasing hs le_rfl hx, ?_⟩
  have hh := h.cross zero_le_one (by linarith : 1 ≤ 1+x)
  rw [h.unit,mul_one] at hh
  exact (h.increasing hs hx (by linarith : x ≤ 1+x)).trans
    (hh.trans ((mul_le_mul_of_nonneg_left (h.below _ (by linarith)) hn).trans
      (mul_le_mul_of_nonneg_right h.cap (by linarith))))

theorem Curve.rate (h : Curve s C id F) :
    ∃ τ : ℝ, s ≤ τ ∧ τ ≤ C ∧ Tendsto (fun x => F x / x) atTop (𝓝 τ) := by
  let r (x : ℝ) := F (max 1 x) / max 1 x
  have hm (x : ℝ) : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd : Antitone r := fun x y hxy =>
    (div_le_div_iff₀ (hm y) (hm x)).mpr
      (h.cross (hm x).le (max_le_max le_rfl hxy))
  have hl (x : ℝ) : s ≤ r x := by
    apply (le_div_iff₀ (hm x)).mpr
    simpa only [id_eq,h.zero,sub_zero] using h.inc _ _ le_rfl (hm x).le
  have hb : BddBelow (Set.range r) := ⟨s, Set.forall_mem_range.mpr hl⟩
  refine ⟨⨅ x, r x, le_ciInf hl, (ciInf_le hb (1:ℝ)).trans ?_,
    (tendsto_atTop_ciInf hd hb).congr' ?_⟩
  · simpa [r] using h.cap
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simp [r, max_eq_right hx]

def mesh (a x : ℝ) := a * (⌊x/a⌋₊ : ℝ)

def sampled (g : ℕ → ℝ) (a : ℝ) (T p : ℕ) (x : ℝ) := free g a T p ⌊x/a⌋₊

theorem mesh_at {a : ℝ} (ha : 0 < a) (r : ℕ) :
    ⌊a * (r:ℝ) / a⌋₊ = r := by
  rw [mul_div_cancel_left₀ _ ha.ne', Nat.floor_natCast]

private theorem bend_nat {A : ℕ → ℝ} (hc : ∀ i, A i + A (i+2) ≤ 2*A (i+1))
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (A k - A i) * ((j:ℝ) - i) ≤ (A j - A i) * ((k:ℝ) - i) := by
  have ha : Antitone (fun l : ℕ => A (l+1) - A l) := by
    apply antitone_nat_of_succ_le
    intro l
    linarith [hc l]
  let d := A (j+1) - A j
  have hleft (m : ℕ) (hm : i+m ≤ j) : d * m ≤ A (i+m) - A i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hi : d ≤ A (i+m+1) - A (i+m) := ha (by omega : i+m ≤ j)
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith [ih (by omega)]
  have hright (m : ℕ) : A (j+m) - A j ≤ d * m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hi : A (j+m+1) - A (j+m) ≤ d := ha (Nat.le_add_right j m)
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith
  have hl := hleft (j-i) (by omega)
  have hr := hright (k-j)
  rw [Nat.add_sub_of_le hij, Nat.cast_sub hij] at hl
  rw [Nat.add_sub_of_le hjk, Nat.cast_sub hjk] at hr
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (Nat.cast_le.mpr hjk)),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (Nat.cast_le.mpr hij))]

theorem Profile.curve (h : Profile g b T) (ht : 0 < T) {a : ℝ} (ha : 0 < a)
    (hb : s*a^2 ≤ b) {p : ℕ} (hp : a*p = 1) (hc : free g a T p p ≤ C) :
    Curve s C (mesh a) (sampled g a T p) := by
  have hu : ⌊1/a⌋₊ = p := by rw [← hp]; exact mesh_at ha p
  have hm {x y : ℝ} (hxy : x ≤ y) : ⌊x/a⌋₊ ≤ ⌊y/a⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right hxy ha.le)
  constructor
  · exact fun _ _ hxy => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm hxy)) ha.le
  · simp [mesh]
  · simp only [mesh,hu,hp]
  · intro x hx
    unfold mesh
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hx ha.le))
  · simp [sampled,free_zero]
  · simpa only [sampled,hu] using hc
  · intro x y _ hxy
    have hw := h.free_increment ht ha hb p ⌊x/a⌋₊ (⌊y/a⌋₊ - ⌊x/a⌋₊)
    rw [Nat.add_sub_of_le (hm hxy), Nat.cast_sub (hm hxy),mul_sub] at hw
    exact hw
  · intro x y z _ hxy hyz
    have hw := bend_nat (h.free_concave ha p) (hm hxy) (hm hyz)
    unfold sampled mesh
    linarith only [mul_le_mul_of_nonneg_left hw ha.le]

theorem mesh_tendsto {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun j => mesh (a j) x) atTop (𝓝 x) := by
  have hh : Tendsto (fun j => x - a j) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds (fun j => ?_)
    (fun j => ?_)
  · have hh' := (div_lt_iff₀ (ha j)).mp (Nat.lt_floor_add_one (x/a j))
    unfold mesh
    linarith
  · unfold mesh
    rw [mul_comm]
    exact (le_div_iff₀ (ha j)).mp (Nat.floor_le (div_nonneg hx (ha j).le))

private abbrev RationalSide := {u : ℚ // 0 < u}

private def side (u : RationalSide) : ℝ := u.val

private theorem side_pos (u : RationalSide) : 0 < side u := Rat.cast_pos.mpr u.property

private theorem find_left {x b w : ℝ} (hx : 0 < x) (hb : 0 < b) (hw : w < b * x) :
    ∃ u : RationalSide, side u < x ∧ w < b * side u := by
  obtain ⟨q,hq,hqx⟩ := exists_rat_btwn
    (max_lt hx ((div_lt_iff₀ hb).mpr (by rwa [mul_comm])))
  obtain ⟨hq0,hq'⟩ := max_lt_iff.mp hq
  refine ⟨⟨q,Rat.cast_pos.mp hq0⟩,hqx,?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ hb).mp hq'

private theorem close_curve {Q F : ℕ → ℝ → ℝ} {A : ℝ → ℝ}
    (h : ∀ j, Curve s C (Q j) (F j))
    (hq : ∀ x, 0 ≤ x → Tendsto (fun j => Q j x) atTop (𝓝 x))
    (h0 : A 0 = 0) (hl : Converges F A) : Curve s C id A := by
  have hc (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun j => F j x) atTop (𝓝 (A x)) := by
    rcases eq_or_lt_of_le hx with rfl|hp
    · simp only [fun j => (h j).zero,h0]
      exact tendsto_const_nhds
    · exact hl x hp _ tendsto_const_nhds
  refine ⟨monotone_id,rfl,rfl,fun _ _ => le_rfl,h0,
    le_of_tendsto (hc 1 zero_le_one) (.of_forall fun j => (h j).cap),?_,?_⟩
  · intro x y hx hxy
    have hy := hx.trans hxy
    exact le_of_tendsto_of_tendsto (((hq y hy).sub (hq x hx)).const_mul s)
      ((hc y hy).sub (hc x hx)) (.of_forall fun j => (h j).inc x y hx hxy)
  · intro x y z hx hxy hyz
    have hy := hx.trans hxy
    have hz := hy.trans hyz
    exact le_of_tendsto_of_tendsto
      (((hc z hz).sub (hc x hx)).mul ((hq y hy).sub (hq x hx)))
      (((hc y hy).sub (hc x hx)).mul ((hq z hz).sub (hq x hx)))
      (.of_forall fun j => (h j).bend x y z hx hxy hyz)

/-- One extraction lemma handles both limits. During the first limit Q
rounds physical distances. During the second Q is the identity. -/
theorem compact_curves {Q F : ℕ → ℝ → ℝ} (hs : 0 ≤ s)
    (h : ∀ j, Curve s C (Q j) (F j))
    (hq : ∀ x, 0 ≤ x → Tendsto (fun j => Q j x) atTop (𝓝 x)) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ), StrictMono φ ∧ Converges (F ∘ φ) A ∧
      Curve s C id A := by
  let z (j : ℕ) (u : RationalSide) := F j (side u)
  let B (u : RationalSide) := C * (1 + side u)
  have hm (j : ℕ) : z j ∈ Set.univ.pi (fun u => Set.Icc 0 (B u)) :=
    fun u _ => (h j).range hs _ (side_pos u).le
  have hc : IsCompact (Set.univ.pi (fun u => Set.Icc 0 (B u))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g,hg,φ,hφ,ht⟩ := hc.tendsto_subseq hm
  have ht' (u : RationalSide) : Tendsto (fun j => F (φ j) (side u)) atTop (𝓝 (g u)) :=
    tendsto_pi_nhds.mp ht u
  have hq' (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun j => Q (φ j) x) atTop (𝓝 x) :=
    (hq x hx).comp hφ.tendsto_atTop
  have hg' (u : RationalSide) : 0 ≤ g u ∧ g u ≤ B u := hg u (Set.mem_univ u)
  let values (x : ℝ) := {v : ℝ | ∃ u : RationalSide, side u < x ∧ g u = v}
  let A (x : ℝ) := if 0 < x then sSup (values x) else 0
  have hA : Converges (F ∘ φ) A := by
    intro x hx y hy
    have hC : 0 ≤ C := ((h 0).range hs 1 zero_le_one).1.trans (h 0).cap
    have hb : BddAbove (values x) := by
      refine ⟨C * (1+x),?_⟩
      rintro v ⟨u,hu,rfl⟩
      exact (hg' u).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hu.le _) hC)
    have hn : (values x).Nonempty := by
      obtain ⟨u,hu,_⟩ := find_left hx zero_lt_one (by simpa using hx : (0:ℝ)<1*x)
      exact ⟨_,u,hu,rfl⟩
    have hz : 0 ≤ sSup (values x) := by
      obtain ⟨v,hv⟩ := hn
      have hsup := le_csSup hb hv
      obtain ⟨u,_,rfl⟩ := hv
      exact (hg' u).1.trans hsup
    simp only [A,ite_eq_left hx]
    apply tendsto_order.mpr
    constructor
    · intro v hv
      obtain ⟨_,⟨u,hu,rfl⟩,hw⟩ := exists_lt_of_lt_csSup hn hv
      filter_upwards [(ht' u).eventually_const_lt hw,hy.eventually_const_lt hu]
        with j hj hj'
      exact hj.trans_le ((h (φ j)).increasing hs (side_pos u).le hj'.le)
    · intro v hv
      have hp := hz.trans_lt hv
      obtain ⟨u,hu,hu'⟩ := find_left hx hp (mul_lt_mul_of_pos_right hv hx)
      have hgx : g u * x < v * side u :=
        (mul_le_mul_of_nonneg_right (le_csSup hb ⟨u,hu,rfl⟩) hx.le).trans_lt hu'
      have hq0 := hq' _ (side_pos u).le
      filter_upwards [hy.eventually_const_lt hu,hq0.eventually_const_lt (side_pos u),
        ((ht' u).mul hy).eventually_lt (hq0.const_mul v) hgx] with j hj hj' hj''
      have hstep := h (φ j)
      have hl := hstep.cross (side_pos u).le hj.le
      have hu0 := (hstep.range hs _ (side_pos u).le).1
      have hy0 := (side_pos u).trans hj
      apply lt_of_mul_lt_mul_right _ hj'.le
      exact (hl.trans (mul_le_mul_of_nonneg_left (hstep.below _ hy0.le) hu0)).trans_lt hj''
  refine ⟨φ,A,hφ,hA,close_curve (fun j => h (φ j)) hq' ?_ hA⟩
  simp [A]

/-- A continuum limit built after spatial thermodynamic limits. The
argument x is additional physical separation above one. -/
def AtSpacingLimit (W : ℕ → ℕ → ℕ → ℝ) (a : ℕ → ℝ) (T p : ℕ → ℕ)
    (A : ℝ → ℝ) : Prop :=
  ∃ (φ : ℕ → ℕ) (G : ℕ → ℕ → ℝ), StrictMono φ ∧
    (∀ j, SpatialLimit (W (φ j)) (G j)) ∧
    ∀ x, 0 < x → ∀ r : ℕ → ℕ, Tendsto (fun j => a (φ j) * r j) atTop (𝓝 x) →
      Tendsto (fun j => free (G j) (a (φ j)) (T (φ j)) (p (φ j)) (r j)) atTop (𝓝 (A x))

theorem spacing_limit {W : ℕ → ℕ → ℕ → ℝ} {β a b : ℕ → ℝ} {T p : ℕ → ℕ}
    (h : ∀ j, SpatialBounds (W j) (β j) (b j) (T j))
    (hb : ∀ j, 0 < β j) (ht : ∀ j, 0 < T j)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1)
    (hs : 0 ≤ s) (hr : ∀ j, s * a j^2 ≤ b j)
    (hC : ∀ j, ∃ᶠ m in atTop,
      Real.exp (-(C * (a j * T j))) * W j m (p j) ≤ W j m (p j + p j)) :
    ∃ A, AtSpacingLimit W a T p A ∧ Curve s C id A := by
  choose g hlim hg hcap using fun j =>
    (h j).select_one (hb j) (ht j) (ha j) (hC j)
  have hcurve (j : ℕ) := (hg j).curve (ht j) (ha j) (hr j) (hp j) (hcap j)
  obtain ⟨φ,A,hφ,hA,hsharp⟩ := compact_curves hs hcurve (mesh_tendsto ha hz)
  refine ⟨A,⟨φ,g ∘ φ,hφ,fun j => hlim _,?_⟩,hsharp⟩
  intro x hx r hxr
  apply (hA x hx _ hxr).congr'
  exact Eventually.of_forall fun j => by simp only [Function.comp_apply, sampled, mesh_at (ha _)]

/-- A sequence of continuum limits, followed by a subsequential
zero-temperature limit and only then the asymptotic slope. -/
theorem cool {A : ℕ → ℝ → ℝ} {t : ℕ → ℝ} (hs : 0 ≤ s)
    (hA : ∀ i, Curve s C id (A i)) (ht : Tendsto t atTop atTop) :
    ∃ (ψ : ℕ → ℕ) (V : ℝ → ℝ) (τ : ℝ), StrictMono ψ ∧
      Tendsto (t ∘ ψ) atTop atTop ∧ Converges (A ∘ ψ) V ∧ Curve s C id V ∧
      s ≤ τ ∧ τ ≤ C ∧ Tendsto (fun x => V x / x) atTop (𝓝 τ) := by
  obtain ⟨ψ,V,hψ,hv,h⟩ := compact_curves hs hA (fun _ _ => tendsto_const_nhds)
  obtain ⟨τ,h1,h2,h3⟩ := h.rate
  exact ⟨ψ,V,τ,hψ,ht.comp hψ.tendsto_atTop,hv,h,h1,h2,h3⟩

end WilsonScreening.Polyakov

end
end
