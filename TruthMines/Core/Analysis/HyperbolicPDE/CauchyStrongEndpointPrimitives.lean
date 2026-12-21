module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongWeakTrace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Compact endpoint-held wave primitives

Holding a displacement or a physical momentum at its two actual trace values
makes it a primitive of a zero-extended rate, but not necessarily a whole-line
L² field. Subtract a distant translate: the resulting compact pulse and its
rate difference have the exact Bochner increments required by mixed integration
by parts. Displacement is translated to the right, momentum to the left, so
their remote copies do not interact. No topology or differentiability of an
inverse inertia family is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Function Metric
open scoped Topology NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

section
variable {E : Type*} [AddCommGroup E]
/-- Constant extensions retain the fixed weak trace as one factor in each
boundary strip, as opposed to squared norms of unknown near-endpoint values. -/
def holdWaveEndpoints (a b : ℝ) (x : ℝ → E) (xₐ xᵦ : E) (r : ℝ) : E :=
  if r ≤ a then xₐ else if r ≤ b then x r else xᵦ

theorem holdEndpoint_diff_on_slab {a b h r : ℝ} (hh : 0 < h) (hr : r ∈ Ioc a b)
    (x : ℝ → E) (xₐ xᵦ : E) :
    holdWaveEndpoints a b x xₐ xᵦ (r+h) - holdWaveEndpoints a b x xₐ xᵦ (r-h) =
      ((Ioc a b).indicator x (r+h) - (Ioc a b).indicator x (r-h)) +
      (if b < r+h then xᵦ else 0) - (if r-h ≤ a then xₐ else 0) := by
  obtain ⟨har,hrb⟩ := hr
  have hp : a < r+h := by linarith
  have hm : r-h ≤ b := by linarith
  by_cases h₁ : r+h ≤ b <;> by_cases h₂ : r-h ≤ a
  all_goals simp [holdWaveEndpoints,Set.indicator,Set.mem_Ioc,hp,hm,
    not_le.mpr hp,h₁,h₂,not_lt.mpr,lt_of_not_ge]
  all_goals abel

theorem zeroSlab_diff_left {a b h r : ℝ} (hh : 0 < h) (hspan : h ≤ b-a) (hr : r ≤ a)
    (w : ℝ → E) :
    (Ioc a b).indicator w (r+h) - (Ioc a b).indicator w (r-h) =
      (Ioc (a-h) a).indicator (fun p => w (p+h)) r := by
  have hm : ¬a < r-h := by linarith
  have hp : r+h ≤ b := by linarith
  have e : a < r+h ↔ a-h < r := by constructor <;> intro z <;> linarith
  simp [Set.indicator,Set.mem_Ioc,hm,hp,e,hr]

theorem zeroSlab_diff_right {a b h r : ℝ} (hh : 0 < h) (hspan : h ≤ b-a) (hr : b < r)
    (w : ℝ → E) :
    (Ioc a b).indicator w (r+h) - (Ioc a b).indicator w (r-h) =
      - (Ioc b (b+h)).indicator (fun p => w (p-h)) r := by
  have hp : ¬r+h ≤ b := by linarith
  have hm : a < r-h := by linarith
  have e : r-h ≤ b ↔ r ≤ b+h := by constructor <;> intro z <;> linarith
  simp [Set.indicator,Set.mem_Ioc,hp,hm,e,hr]
end

section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Holding the coordinate trajectory at its genuine endpoint traces gives
the global primitive of the zero-extended rate. The endpoint values are not
demanded to be strong continuity points of the trajectory. -/
theorem held_wave_primitive {a b : ℝ} (hab : a ≤ b) (J : E →L[ℝ] H)
    (x : ℝ → E) (w : ℝ → H) (xa xb : E) (hw : IntervalIntegrable w volume a b)
    (hx : ∀ r ∈ Ioc a b, J (x r) = J xa + ∫ z in a..r, w z)
    (hb : J xb = J xa + ∫ z in a..b, w z) (r : ℝ) :
    J (holdWaveEndpoints a b x xa xb r) = J xa + ∫ z in a..r, (Ioc a b).indicator w z := by
  let v := (Ioc a b).indicator w
  have vi : Integrable v := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hw)
  have inside (q : ℝ) (haq : a ≤ q) (hqb : q ≤ b) :
      (∫ z in a..q, v z) = ∫ z in a..q, w z := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with z hz
    have hz' : z ∈ Ioc a q := by simpa [uIoc_of_le haq] using hz
    exact indicator_of_mem (show z ∈ Ioc a b from ⟨hz'.1,hz'.2.trans hqb⟩) w
  have left (q : ℝ) (hq : q ≤ a) : (∫ z in a..q, v z) = 0 := by
    have ee : (∫ z in a..q, v z) = ∫ _z in a..q, (0:H) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with z hz
      have hz' : z ∈ Ioc q a := by simpa [uIoc_of_ge hq] using hz
      exact indicator_of_notMem (fun (h : z ∈ Ioc a b) => (not_lt_of_ge hz'.2) h.1) w
    simpa using ee
  have right (q : ℝ) (hq : b ≤ q) : (∫ z in b..q, v z) = 0 := by
    have ee : (∫ z in b..q, v z) = ∫ _z in b..q, (0:H) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with z hz
      have hz' : z ∈ Ioc b q := by simpa [uIoc_of_le hq] using hz
      exact indicator_of_notMem (fun (h : z ∈ Ioc a b) => (not_le_of_gt hz'.1) h.2) w
    simpa using ee
  change J (holdWaveEndpoints a b x xa xb r) = J xa + ∫ z in a..r, v z
  by_cases l : r ≤ a
  · simp [holdWaveEndpoints,l,left r l]
  by_cases k : r ≤ b
  · simpa [holdWaveEndpoints,l,k,inside r (le_of_not_ge l) k] using hx r ⟨lt_of_not_ge l,k⟩
  · rw [show holdWaveEndpoints a b x xa xb r = xb by simp [holdWaveEndpoints,l,k]]
    rw [←intervalIntegral.integral_add_adjacent_intervals (vi.intervalIntegrable (a:=a) (b:=b))
      (vi.intervalIntegrable (a:=b) (b:=r)),right r (le_of_not_ge k),add_zero,inside b hab le_rfl]
    exact hb
end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Subtracting a distant translate of both a primitive and its rate
preserves all actual Bochner increments, without a smooth cutoff. -/
theorem translatedDifference_primitive (J : E →L[ℝ] F) (x : ℝ → E) (v : ℝ → F)
    (hv : Integrable v) (hx : ∀ r z : ℝ, J (x z - x r) = ∫ t in r..z, v t)
    (c r z : ℝ) :
    J ((x z - x (z+c)) - (x r - x (r+c))) = ∫ t in r..z, (v t - v (t+c)) := by
  have hshift : Integrable (fun t : ℝ => v (t+c)) := (measurePreserving_add_right volume c).integrable_comp_of_integrable hv
  rw [intervalIntegral.integral_sub hv.intervalIntegrable hshift.intervalIntegrable,
    intervalIntegral.integral_comp_add_right,←hx r z,←hx (r+c) (z+c),←map_sub]
  congr 1
  abel

/-- Subtracting any constant momentum from a centered derivative of the
integrable zero extension has zero integral, including both boundary strips. -/
theorem centered_const_pair_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : ℝ → H) (hw : Integrable w) (p : H) (h : ℝ) :
    (∫ r : ℝ, inner ℝ p (w (r+h) - w (r-h))) = 0 := by
  let g : ℝ → ℝ := fun r => inner ℝ p (w r)
  have gi : Integrable g := (innerSL ℝ p).integrable_comp hw
  have gp : Integrable (fun r : ℝ => g (r+h)) := (measurePreserving_add_right volume h).integrable_comp_of_integrable gi
  have gm : Integrable (fun r : ℝ => g (r+(-h))) := (measurePreserving_add_right volume (-h)).integrable_comp_of_integrable gi
  simp only [inner_sub_right]
  change (∫ r : ℝ, g (r+h) - g (r+(-h))) = 0
  rw [integral_sub gp gm, integral_add_right_eq_self, integral_add_right_eq_self,sub_self]
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Holding the two endpoint values does not introduce a measurability
assumption on an unbounded interval or separability of the ambient space. -/
theorem held_aestronglyMeasurable {a b : ℝ} (hab : a ≤ b) {x : ℝ → E}
    (hx : AEStronglyMeasurable ((Ioc a b).indicator x) (volume : Measure ℝ)) (xa xb : E) :
    AEStronglyMeasurable (holdWaveEndpoints a b x xa xb) (volume : Measure ℝ) := by
  have eq : holdWaveEndpoints a b x xa xb =
      fun r => (Iic a).indicator (fun _ : ℝ => xa) r +
        (Ioc a b).indicator x r + (Ioi b).indicator (fun _ : ℝ => xb) r := by
    funext r
    by_cases l : r ≤ a
    · have k : r ≤ b := l.trans hab
      simp [holdWaveEndpoints,l,Set.indicator,Set.mem_Ioc,not_lt.mpr l,not_lt.mpr k]
    · have l' := lt_of_not_ge l
      by_cases k : r ≤ b
      · simp [holdWaveEndpoints,l,k,Set.indicator,Set.mem_Ioc,l',not_lt.mpr k]
      · simp [holdWaveEndpoints,l,k,Set.indicator,Set.mem_Ioc,lt_of_not_ge k]
  rw [eq]
  exact ((aestronglyMeasurable_const.indicator measurableSet_Iic).add hx).add
    (aestronglyMeasurable_const.indicator measurableSet_Ioi)

omit [NormedSpace ℝ E] in
/-- The difference of two translates of a bounded endpoint-constant
trajectory is genuinely whole-line square integrable, without cutoffs. -/
theorem translated_held_memLp {a b : ℝ} (hab : a ≤ b) {x : ℝ → E}
    (hx : AEStronglyMeasurable ((Ioc a b).indicator x) (volume : Measure ℝ))
    (xa xb : E) (M : ℝ) (ha : ‖xa‖ ≤ M) (hb : ‖xb‖ ≤ M) (hu : ∀ r ∈ Ioc a b, ‖x r‖ ≤ M)
    (c : ℝ) : MemLp (fun r => holdWaveEndpoints a b x xa xb r -
      holdWaveEndpoints a b x xa xb (r+c)) 2 (volume : Measure ℝ) := by
  let X := holdWaveEndpoints a b x xa xb
  let Z (r : ℝ) := X r - X (r+c)
  let S := Ioc (a-|c|-1) (b+|c|+1)
  have Xm : AEStronglyMeasurable X (volume : Measure ℝ) := held_aestronglyMeasurable hab hx xa xb
  have Zm : AEStronglyMeasurable Z (volume : Measure ℝ) := Xm.sub
    (Xm.comp_quasiMeasurePreserving (measurePreserving_add_right volume c).quasiMeasurePreserving)
  have bounded (r : ℝ) : ‖X r‖ ≤ M := by
    by_cases l : r ≤ a
    · simpa [X,holdWaveEndpoints,l] using ha
    by_cases k : r ≤ b
    · simpa [X,holdWaveEndpoints,l,k] using hu r ⟨lt_of_not_ge l,k⟩
    · simpa [X,holdWaveEndpoints,l,k] using hb
  have restricted : MemLp Z 2 ((volume : Measure ℝ).restrict S) :=
    MemLp.of_bound Zm.restrict (M+M) (.of_forall (fun r => (norm_sub_le _ _).trans
      (add_le_add (bounded r) (bounded (r+c)))))
  have full : MemLp (S.indicator Z) 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict (μ:=volume) measurableSet_Ioc.nullMeasurableSet).mpr restricted
  have eq : S.indicator Z = Z := by
    funext r
    by_cases sr : r ∈ S
    · exact indicator_of_mem sr Z
    rw [indicator_of_notMem sr]
    by_cases l : r ≤ a-|c|-1
    · have e : r ≤ a := by linarith [abs_nonneg c]
      have ec : r+c ≤ a := by linarith [le_abs_self c]
      simp [Z,X,holdWaveEndpoints,e,ec]
    · have k : b+|c|+1 < r :=
        lt_of_not_ge (fun bb => sr ⟨lt_of_not_ge l,bb⟩)
      have e : b < r := by linarith [abs_nonneg c]
      have ec : b < r+c := by linarith [neg_abs_le c]
      simp [Z,X,holdWaveEndpoints,not_le.mpr e,not_le.mpr ec,
        not_le.mpr (lt_of_le_of_lt hab e),not_le.mpr (lt_of_le_of_lt hab ec)]
  rwa [eq] at full
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
/-- The whole-line centered Bochner pairing is represented by time-translated
raw data. Translation preserves all exceptional null sets used here. -/
theorem raw_centered_pair {p u : ℝ → E} (hp : MemLp p 2 (volume : Measure ℝ))
    (hu : MemLp u 2 (volume : Measure ℝ)) (h : ℝ) :
    inner ℝ (hp.toLp p) (timeCentral h (hu.toLp u)) =
      ∫ r : ℝ, inner ℝ (p r) (h⁻¹ • (u (r+h)-u (r-h))) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have e₁ := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu.coeFn_toLp
  have e₂ := (measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae hu.coeFn_toLp
  filter_upwards [hp.coeFn_toLp,timeCentral_ae h (hu.toLp u),e₁,e₂] with r hr hc ep em
  change hu.toLp u (r+h) = u (r+h) at ep
  change hu.toLp u (r+(-h)) = u (r+(-h)) at em
  change timeCentral h (hu.toLp u) r = h⁻¹ • (hu.toLp u (r+h)-hu.toLp u (r+(-h))) at hc
  rw [hr,hc,ep,em,sub_eq_add_neg r h]

/-- Exact finite-difference testing of genuine primitive increments, before
passing to coefficient limits and before evaluating either endpoint. -/
theorem raw_finite_mixed_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J : E →L[ℝ] H) {x d : ℝ → E} {w p : ℝ → H}
    (hx : MemLp x 2 (volume : Measure ℝ)) (hd : MemLp d 2 (volume : Measure ℝ))
    (hw : MemLp w 2 (volume : Measure ℝ)) (hp : MemLp p 2 (volume : Measure ℝ))
    (ip : ∀ h : ℝ, ∀ᵐ r : ℝ, J.adjoint (p (r+h)-p r) = ∫ z in r..r+h, d z)
    (ix : ∀ h : ℝ, ∀ᵐ r : ℝ, J (x (r+h) - x r) = ∫ z in r..r+h, w z) (h : ℝ) :
    (∫ r : ℝ, inner ℝ (d r) (h⁻¹ • (x (r+h)-x (r-h)))) +
      (∫ r : ℝ, inner ℝ (p r) (h⁻¹ • (w (r+h)-w (r-h)))) = 0 := by
  have ip' := representative_increment J.adjoint hp hd ip
  have ix' := representative_increment J hx hw ix
  have hi := mixed_primitive_integration_by_parts J (timeCentral h (hx.toLp x)) (hd.toLp d)
    (hp.toLp p) (timeCentral h (hw.toLp w)) ip' (kinematic_timeCentral J _ _ ix' h)
  rw [real_inner_comm (hd.toLp d) (timeCentral h (hx.toLp x)),raw_centered_pair hd hx,
    raw_centered_pair hp hw] at hi
  linarith
end

section
variable {E : Type*} [NormedAddCommGroup E]

def waveJump (h : ℝ) (x : ℝ → E) (r : ℝ) : E := x (r+h)-x (r-h)

theorem waveJump_sub_translation (h c : ℝ) (x : ℝ → E) (r : ℝ) :
    waveJump h (fun q => x q - x (q+c)) r =
      waveJump h x r - waveJump h x (r+c) := by
  dsimp only [waveJump]
  rw [show r+h+c=r+c+h by ring,show r-h+c=r+c-h by ring]
  abel

theorem waveJump_held_left {a b h r : ℝ} (hh : 0 ≤ h) (hl : r+h ≤ a)
    (x : ℝ → E) (xa xb : E) :
    waveJump h (holdWaveEndpoints a b x xa xb) r = 0 := by
  have hm : r-h ≤ a := by linarith
  simp [waveJump,holdWaveEndpoints,hl,hm]

theorem waveJump_zero_left {a b h r : ℝ} (hh : 0 ≤ h) (hl : r+h ≤ a) (v : ℝ → E) :
    waveJump h ((Ioc a b).indicator v) r = 0 := by
  have hm : r-h ≤ a := by linarith
  simp [waveJump,Set.indicator,Set.mem_Ioc,not_lt.mpr hl,not_lt.mpr hm]

variable [InnerProductSpace ℝ E]
/-- In the dual-rate term, the left translated forcing and right translated
displacement cannot meet. The identity is pointwise, including both edges. -/
theorem separated_rate_pair {a b L h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (h1 : h ≤ 1)
    (hl : b-a+2 < L) (x d : ℝ → E) (xa xb : E) (r : ℝ) :
    let D := (Ioc a b).indicator d
    let X := holdWaveEndpoints a b x xa xb
    inner ℝ (D r-D (r+L)) (waveJump h (fun t => X t-X (t-L)) r) =
      inner ℝ (D r) (waveJump h X r) := by
  dsimp only
  have hp : 0 < L := by linarith
  simp only [sub_eq_add_neg _ L,waveJump_sub_translation]
  by_cases ri : r ∈ Ioc a b
  · have hfar : b < r+L := by linarith [ri.1]
    have hy := waveJump_held_left (a:=a) (b:=b) (r:=r+(-L)) hh
      (show r+(-L)+h ≤ a by linarith [ri.2]) x xa xb
    rw [indicator_of_notMem (fun (q:r+L ∈ Ioc a b) => (not_le_of_gt hfar) q.2),hy]
    simp
  · rw [indicator_of_notMem ri]
    by_cases rz : r+L ∈ Ioc a b
    · have hv := waveJump_held_left (a:=a) (b:=b) (r:=r) hh
        (show r+h ≤ a by linarith [rz.2]) x xa xb
      have hy := waveJump_held_left (a:=a) (b:=b) (r:=r+(-L)) hh
        (show r+(-L)+h ≤ a by linarith [rz.2]) x xa xb
      simp [hv,hy]
    · rw [indicator_of_notMem rz]
      simp

/-- In the momentum term, the far translated velocity meets exactly zero
momentum. On the physical strip the only difference is a fixed constant,
whose integral against the centered velocity difference is zero. -/
theorem separated_momentum_pair {a b L h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (h1 : h ≤ 1)
    (hl : b-a+2 < L) (p v : ℝ → E) (pa pb : E) (r : ℝ) :
    let W := (Ioc a b).indicator v
    let P := holdWaveEndpoints a b p pa pb
    inner ℝ (P r-P (r+L)) (waveJump h (fun t => W t-W (t-L)) r) =
      inner ℝ (P r-pb) (waveJump h W r) := by
  dsimp only
  have hp : 0 < L := by linarith
  simp only [sub_eq_add_neg _ L,waveJump_sub_translation]
  by_cases hr : r ≤ a-h
  · have h0 := waveJump_zero_left (a:=a) (b:=b) (r:=r) hh
      (show r+h ≤ a by linarith) v
    have hzero := waveJump_zero_left (a:=a) (b:=b) (r:=r+(-L)) hh
      (show r+(-L)+h ≤ a by linarith) v
    simp [h0,hzero]
  · have hf : b < r+L := by linarith
    have pp : holdWaveEndpoints a b p pa pb (r+L) = pb := by
      simp [holdWaveEndpoints,not_le.mpr hf,not_le.mpr (lt_of_le_of_lt hab hf)]
    rw [pp]
    by_cases right : b < r
    · have pq : holdWaveEndpoints a b p pa pb r = pb := by
        simp [holdWaveEndpoints,not_le.mpr right,not_le.mpr (lt_of_le_of_lt hab right)]
      simp [pq]
    · have hzero := waveJump_zero_left (a:=a) (b:=b) (r:=r+(-L)) hh
        (show r+(-L)+h ≤ a by linarith) v
      simp [hzero]
end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Differences of any two actual primitive values on the line equal the
oriented integral between them; this applies also beyond either end of a slab. -/
theorem increment_of_global_prefix (J : E →L[ℝ] F) (x : ℝ → E) (d : ℝ → F)
    (di : Integrable d) (a : ℝ) (c : F)
    (hx : ∀ r, J (x r) = c + ∫ y in a..r, d y) (r z : ℝ) :
    J (x z - x r) = ∫ y in r..z, d y := by
  rw [map_sub,hx z,hx r,
    ← intervalIntegral.integral_add_adjacent_intervals (di.intervalIntegrable (a:=a) (b:=r))
        (di.intervalIntegrable (a:=r) (b:=z))]
  abel

omit [NormedSpace ℝ E] in
/-- A zero extension on a finite slab in L² also lies in L¹ on the line. -/
theorem integrable_of_truncated_memLp {a b : ℝ} {g : ℝ → E}
    (hg : MemLp ((Ioc a b).indicator g) 2 (volume : Measure ℝ)) :
    Integrable ((Ioc a b).indicator g) := by
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (((memLp_indicator_iff_restrict (μ:=volume) measurableSet_Ioc.nullMeasurableSet).mp hg).integrable
      (by norm_num))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- A compactly supported velocity and its centered differences remain in L¹. -/
theorem integrable_centered_jump (w : ℝ → H) (hw : Integrable w) (h : ℝ) :
    Integrable (fun r => h⁻¹ • waveJump h w r) := by
  have p := (measurePreserving_add_right volume h).integrable_comp_of_integrable hw
  have m := (measurePreserving_add_right volume (-h)).integrable_comp_of_integrable hw
  refine ((p.sub m).smul h⁻¹).congr <| .of_forall (fun r => ?_)
  change h⁻¹ • (w (r+h)-w (r+(-h))) = h⁻¹ • waveJump h w r
  simp only [waveJump,sub_eq_add_neg r h]
end

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
