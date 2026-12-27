module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-!
# Sharp transfer moment changes between rectangular tori

Normalizing the time spectrum at one time gives a probability list. A high power
sum at a second time implies that every other tested time behaves at least as
well as the extremal binary spectrum. This works for an arbitrary type of modes
and does not require a gap or a bound on the number of modes.
-/

@[expose] public section
namespace BinaryTransfer

open Real Set
noncomputable section
set_option autoImplicit false

def rank (s a : ℝ) := a^s + (1-a)^s

theorem rank_strict {s : ℝ} (hs : 1 < s) : StrictMonoOn (rank s) (Icc (1/2) 1) := by
  have hs' : 0 < s := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · unfold rank
    fun_prop (disch := positivity)
  intro x hx
  rw [interior_Icc] at hx
  have h := (hasDerivAt_rpow_const (x := x) (p := s) (.inr hs.le)).add
    (((hasDerivAt_id' x).const_sub (1:ℝ)).rpow_const (p := s) (.inr hs.le))
  unfold rank
  change 0 < deriv ((fun y : ℝ => y ^ s) + fun y => (1 - y) ^ s) x
  rw [h.deriv]
  have ht := Real.rpow_lt_rpow (x := 1-x) (y := x) (z := s-1)
    (by linarith [hx.2]) (by linarith [hx.1]) (by linarith)
  nlinarith [mul_pos hs' (sub_pos.mpr ht)]

theorem rstep {x s : ℝ} (hx : 0 ≤ x) (hs : 1 < s) : x^s = x ^ (s-1) * x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, zero_rpow (by linarith : s ≠ 0), mul_zero]
  simpa using (rpow_add_one h.ne' (s-1))

variable {ι : Type*} {p : ι → ℝ} {i : ι} {s q a z : ℝ}

/-- The attained top mass bounds the matching binary mass from above. -/
theorem major (hp : HasSum p 1) (hn : ∀ k, 0 ≤ p k) (ht : ∀ k, p k ≤ p i)
    (hs : 1 < s) (hz : HasSum (fun k => p k ^ s) z)
    (ha : a ∈ Icc (1/2) 1) (he : rank s a ≤ z) :
    a ≤ p i ∧ p i ≤ 1 ∧ z ≤ rank s (p i) := by
  classical
  have hb := hasSum_le (g := p) (fun k => show (if k = i then p i else (0:ℝ)) ≤ p k by
    split
    · rename_i h
      rw [h]
    · exact hn k) (hasSum_ite_eq i (p i)) hp
  have hm : (1:ℝ)/2 ≤ p i := by
    have h₁ : z ≤ (p i)^(s-1) * 1 := by
      refine hasSum_le (fun k => ?_) hz (hp.mul_left _)
      rw [rstep (hn k) hs]
      exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow (hn k) (ht k) (by linarith)) (hn k)
    have h₂ := (rank_strict hs).monotoneOn
      (show (1:ℝ)/2 ∈ Icc (1/2) 1 from ⟨le_rfl, by norm_num⟩) ha ha.1
    rw [show rank s (1/2) = (1/2:ℝ)^(s-1) by
      unfold rank
      rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, rstep (by norm_num : (0:ℝ) ≤ 1/2) hs]
      ring] at h₂
    by_contra! h
    have h₃ := rpow_lt_rpow (hn i) h (show 0 < s-1 by linarith)
    linarith
  have htail := hp.sub (hasSum_ite_eq i (p i))
  have hcap : z ≤ rank s (p i) := by
    have h₁ : z - p i ^ s ≤ (1-p i)^(s-1) * (1-p i) := by
      refine hasSum_le (fun k => ?_) (hz.sub (hasSum_ite_eq i (p i ^ s)))
        (htail.mul_left _)
      by_cases hk : k = i
      · simp [hk]
      simp only [hk, ↓reduceIte, sub_zero]
      have h₂ : p k ≤ 1 - p i := by
        refine hasSum_le (fun j => ?_) (hasSum_ite_eq k (p k)) htail
        by_cases hj : j = i
        · simp [hj, Ne.symm hk]
        by_cases hh : j = k
        · simp [hh, hk]
        · simp [hh, hj, hn j]
      rw [rstep (hn k) hs]
      exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow (hn k) h₂ (by linarith)) (hn k)
    unfold rank
    rw [rstep (sub_nonneg.mpr hb) hs]
    linarith
  refine ⟨?_,hb,hcap⟩
  by_contra! h
  exact (rank_strict hs ⟨hm,hb⟩ ha h).not_ge (he.trans hcap)

/-- Remainder after subtracting the tangent at w. -/
def gap (r w u : ℝ) := u^r - w^r - r*w^(r-1)*(u-w)

theorem gap_nonneg {r w u : ℝ} (hr : 1 < r) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    0 ≤ gap r w u := by
  have hc := convexOn_rpow hr.le
  have hd := hasDerivAt_rpow_const (p := r) (x := w) (.inr hr.le)
  unfold gap
  rcases lt_trichotomy w u with h|h|h
  · have e := hc.le_slope_of_hasDerivAt hw hu h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at e
    linarith
  · rw [h]
    simp
  · have e := hc.slope_le_of_hasDerivAt hu hw h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at e
    linarith

theorem gap_mono {r w u v : ℝ} (hr : 1 < r) (hw : 0 ≤ w) (hu : w ≤ u) (hv : u ≤ v) :
    gap r w u ≤ gap r w v := by
  rcases hu.eq_or_lt with h|h
  · rw [← h, show gap r w w = 0 by simp [gap]]
    exact gap_nonneg hr hw (hw.trans (hu.trans hv))
  rcases hv.eq_or_lt with hh|hh
  · exact hh ▸ le_rfl
  have hc := convexOn_rpow hr.le
  have hd := hasDerivAt_rpow_const (p := r) (x := w) (.inr hr.le)
  have e := hc.le_slope_of_hasDerivAt hw (hw.trans hu) h hd
  rw [slope_def_field] at e
  have t := e.trans (hc.slope_mono_adjacent hw (hw.trans (hu.trans hv)) h hh)
  rw [le_div_iff₀ (sub_pos.mpr hh)] at t
  unfold gap
  linarith

def residual (s q b u : ℝ) := u * gap ((q-1)/(s-1)) (b^(s-1)) (u^(s-1))

def tilt (s q b : ℝ) := (q-1)/(s-1) * (b^(s-1))^((q-1)/(s-1)-1)

theorem residual_eq {b u : ℝ} (hs : 1 < s) (hq : s < q) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    residual s q b u = u^q - tilt s q b * u^s -
      (b^(q-1) - tilt s q b * b^(s-1)) * u := by
  have h : (s-1)*((q-1)/(s-1)) = q-1 := mul_div_cancel₀ _ (sub_ne_zero.mpr hs.ne')
  unfold residual gap tilt
  rw [← rpow_mul hu, h, ← rpow_mul hb, h, rstep hu (hs.trans hq), rstep hu hs]
  ring

theorem power_compare (hp : HasSum p 1) (hn : ∀ k, 0 ≤ p k)
    (ha : a ∈ Icc (1/2) 1) (ht : a ≤ p i) (hs : 1 < s) (hq : s < q)
    (hz : HasSum (fun k => p k ^ s) z) {y : ℝ} (hy : HasSum (fun k => p k ^ q) y) :
    tilt s q (1-a) * (z - rank s a) ≤ y - rank q a := by
  classical
  let b := 1-a
  have hb : 0 ≤ b := sub_nonneg.mpr ha.2
  have hba : b ≤ a := by unfold b; linarith [ha.1]
  have ha' := hb.trans hba
  have hr : 1 < (q-1)/(s-1) := by
    rw [lt_div_iff₀ (by linarith : 0 < s-1)]
    linarith
  have hg (k) : 0 ≤ residual s q b (p k) :=
    mul_nonneg (hn k) (gap_nonneg hr (by positivity) (rpow_nonneg (hn k) _))
  have hax : residual s q b a ≤ residual s q b (p i) := by
    refine mul_le_mul ht (gap_mono hr (by positivity) ?_ ?_)
      (gap_nonneg hr (by positivity) (by positivity)) (hn i)
    · exact rpow_le_rpow hb hba (by linarith)
    · exact rpow_le_rpow ha' ht (by linarith)
  have hsum : HasSum (fun k => residual s q b (p k))
      (y - tilt s q b * z - (b^(q-1) - tilt s q b * b^(s-1)) * 1) := by
    simp_rw [fun k => residual_eq hs hq hb (hn k)]
    exact (hy.sub (hz.mul_left _)).sub (hp.mul_left _)
  have hval := hasSum_le (fun k => show
      (if k = i then residual s q b a else 0) ≤ residual s q b (p k) by
      split
      · rename_i hk
        exact hk.symm ▸ hax
      · exact hg k) (hasSum_ite_eq i (residual s q b a)) hsum
  have hzero : residual s q b b = 0 := by simp [residual,gap]
  rw [residual_eq hs hq hb hb] at hzero
  rw [residual_eq hs hq hb ha'] at hval
  change tilt s q b * (z - (a^s + b^s)) ≤ y - (a^q + b^q)
  have hunit : (b^(q-1) - tilt s q b * b^(s-1)) * a +
      (b^(q-1) - tilt s q b * b^(s-1)) * b =
      (b^(q-1) - tilt s q b * b^(s-1)) * 1 := by rw [← mul_add, show a+b = 1 by unfold b; ring]
  linarith

theorem power_above (hp : HasSum p 1) (hn : ∀ k, 0 ≤ p k) (ht : ∀ k, p k ≤ p i)
    (hs : 1 < s) (hz : HasSum (fun k => p k ^ s) z)
    (ha : a ∈ Icc (1/2) 1) (he : rank s a ≤ z)
    {y : ℝ} (hq : s < q) (hy : HasSum (fun k => p k ^ q) y) :
    rank q a ≤ y := by
  have h := power_compare hp hn ha (major hp hn ht hs hz ha he).1 hs hq hz hy
  have hw : 0 ≤ tilt s q (1-a) := by
    unfold tilt
    have : 0 ≤ 1-a := sub_nonneg.mpr ha.2
    have : 0 < q-1 := by linarith
    have : 0 < s-1 := by linarith
    positivity
  exact sub_nonneg.mp ((mul_nonneg hw (sub_nonneg.mpr he)).trans h)

/-- A single binary spectrum agrees at the chosen power s and gives simultaneous
comparison at every higher and lower power, in opposite directions. -/
theorem envelope (hp : HasSum p 1) (hn : ∀ k, 0 ≤ p k) (ht : ∀ k, p k ≤ p i)
    (hs : 1 < s) (hz : HasSum (fun k => p k ^ s) z)
    (ha : a ∈ Icc (1/2) 1) (he : rank s a ≤ z) :
    ∃ c ∈ Icc a (p i), rank s c = z ∧ ∀ q y : ℝ, 1 < q →
      HasSum (fun k => p k ^ q) y →
      (s < q → rank q c ≤ y) ∧ (q < s → y ≤ rank q c) := by
  obtain ⟨htop, hone, hrank⟩ := major hp hn ht hs hz ha he
  have hs' : 0 < s := by linarith
  have hc : ContinuousOn (rank s) (Icc a (p i)) := by
    unfold rank
    fun_prop (disch := positivity)
  obtain ⟨c, hci, hcz⟩ := intermediate_value_Icc htop hc
    (show z ∈ Icc (rank s a) (rank s (p i)) from ⟨he,hrank⟩)
  have hcr : c ∈ Icc (1/2) 1 := ⟨ha.1.trans hci.1,hci.2.trans hone⟩
  refine ⟨c,hci,hcz,?_⟩
  intro q y hq hy
  refine ⟨fun h => power_above hp hn ht hs hz hcr hcz.le h hy,?_⟩
  intro h
  rcases hcr.2.eq_or_lt with h₁ | h₁
  · rw [h₁, rank, one_rpow, sub_self, zero_rpow (by linarith : q ≠ 0), add_zero]
    refine hasSum_le (fun k => ?_) hy hp
    rw [rstep (hn k) hq]
    exact mul_le_of_le_one_left (hn k)
      (rpow_le_one (hn k) ((ht k).trans hone) (by linarith))
  have hval := power_compare hp hn hcr hci.2 hq h hy hz
  have h₁ : 0 < 1-c := sub_pos.mpr h₁
  have ht' : 0 < tilt q s (1-c) := by
    unfold tilt
    have : 0 < q-1 := by linarith
    have : 0 < s-1 := by linarith
    positivity
  rw [hcz,sub_self] at hval
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hval ht')

def peaked (r a : ℝ) := a^r / rank r a

theorem rank_pos {r : ℝ} (ha : a ∈ Icc (1/2) 1) : 0 < rank r a := by
  have ha' : 0 < a := by linarith [ha.1]
  exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos ha' _)
    (rpow_nonneg (sub_nonneg.mpr ha.2) _)

theorem peaked_mem {r : ℝ} (hr : 0 ≤ r) (ha : a ∈ Icc (1/2) 1) :
    peaked r a ∈ Icc (1/2) 1 := by
  have hb := sub_nonneg.mpr ha.2
  have hx := rpow_le_rpow hb (show 1-a ≤ a by linarith [ha.1]) hr
  have hw := rpow_nonneg hb r
  have h := rank_pos (r := r) ha
  unfold peaked
  constructor
  · rw [le_div_iff₀ h]
    unfold rank
    linarith
  · rw [div_le_iff₀ h]
    unfold rank
    linarith

theorem peaked_mono {r c : ℝ} (hr : 0 ≤ r) (ha : a ∈ Icc (1/2) 1)
    (hc : c ∈ Icc (1/2) 1) (he : a ≤ c) : peaked r a ≤ peaked r c := by
  have h := mul_le_mul (rpow_le_rpow (show 0 ≤ a by linarith [ha.1]) he hr)
    (rpow_le_rpow (sub_nonneg.mpr hc.2) (sub_le_sub_left he 1) hr)
    (rpow_nonneg (sub_nonneg.mpr hc.2) _) (rpow_nonneg (by linarith [hc.1]) _)
  unfold peaked
  rw [div_le_div_iff₀ (rank_pos ha) (rank_pos hc)]
  unfold rank
  linarith

theorem rank_peaked {r : ℝ} (hr : 0 < r) (ha : a ∈ Icc (1/2) 1) :
    rank (s/r) (peaked r a) = rank s a / (rank r a)^(s/r) := by
  have hu : 0 ≤ a := by linarith [ha.1]
  have hb := sub_nonneg.mpr ha.2
  have he := rank_pos (r := r) ha
  have h : 1-peaked r a = (1-a)^r / rank r a := by
    unfold peaked
    rw [eq_div_iff he.ne', sub_mul, div_mul_cancel₀ _ he.ne', one_mul]
    unfold rank
    ring
  rw [rank, h]
  unfold peaked
  rw [Real.div_rpow (rpow_nonneg hu _) he.le, Real.div_rpow (rpow_nonneg hb _) he.le,
    ← rpow_mul hu, ← rpow_mul hb, mul_div_cancel₀ _ hr.ne', ← add_div]
  rfl

/-- The transfer mass test survives a time increase by q at the same reference
length. All three masses use one normalization. -/
theorem time_step (hp : HasSum p 1) (hn : ∀ k, 0 ≤ p k) (ht : ∀ k, p k ≤ p i)
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hs : 1 < s) (hz : HasSum (fun k => p k ^ s) (B / A^s))
    (ha : a ∈ Icc (1/2) 1) (he : rank s a ≤ B / A^s)
    (hq : 1 < q) (hqs : q < s) (hy : HasSum (fun k => p k ^ q) (C / A^q)) :
    rank (s/q) (peaked q a) ≤ B / C^(s/q) := by
  obtain ⟨c, hc, hcg, hcp⟩ := envelope hp hn ht hs hz ha he
  have hq' : 0 < q := by linarith
  have he' := (major hp hn ht hs hz ha he).2.1
  have hci : c ∈ Icc (1/2) 1 := ⟨ha.1.trans hc.1,hc.2.trans he'⟩
  have hqr : 1 < s/q := by rwa [one_lt_div hq']
  have hcm := (rank_strict hqr).monotoneOn (peaked_mem hq'.le ha)
    (peaked_mem hq'.le hci) (peaked_mono hq'.le ha hci hc.1)
  refine hcm.trans ?_
  rw [rank_peaked hq' hci, hcg]
  have hm := (hcp q _ hq hy).2 hqs
  refine (div_le_div_of_nonneg_left (by positivity)
    (show 0 < (C / A ^ q) ^ (s/q) by positivity)
    (rpow_le_rpow (by positivity) hm (by linarith))).trans ?_
  rw [Real.div_rpow hC.le (by positivity), ← rpow_mul hA.le, mul_div_cancel₀ _ hq'.ne']
  exact le_of_eq (div_div_div_cancel_right₀ (by positivity) _ _)

/-- On rotating a rectangle, C is the mass at the original time after increasing
one spatial side from s to q in time units. B is simultaneously the old q-time
and the new s-time mass. The last hypothesis is the spatial power inequality. -/
theorem rotate_step (hp : HasSum p 1) (hn : ∀ k, 0 ≤ p k) (ht : ∀ k, p k ≤ p i)
    {A B C d : ℝ} (_hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hs : 1 < s) (hz : HasSum (fun k => p k ^ s) z)
    (ha : a ∈ Icc (1/2) 1) (he : rank s a ≤ z)
    (hq : s < q) (hy : HasSum (fun k => p k ^ q) (B / A^q))
    (hcheck : rank s d ≤ rank q a) (hrot : C^s ≤ A^q) :
    rank s d ≤ B / C^s :=
  hcheck.trans ((power_above hp hn ht hs hz ha he hq hy).trans
    (div_le_div_of_nonneg_left hB.le (by positivity) hrot))

end

end BinaryTransfer

