import TruthMines.SpinTransport.AreaObstruction
import TruthMines.SpinTransport.RampEnergy

/-!
# An alternative for the signed second moment

Small signed moments up to a horizon give a uniform fluctuation estimate
whenever the ramp width exceeds the time. Pass back to a common finite
chain for the two finite families needed by the ordered-area test. This
forces a large signed moment at one of the two horizons or earlier.
-/

open Filter Real Finset
noncomputable section
namespace TruthMines.SpinTransport

variable {r h m l j : ℕ} {u b y : ℝ}

/-- The factor 2^24 r pays for the accumulated energy errors. -/
def allowance (r : ℕ) (u : ℝ) := (gain r * u)^2 / (2^24 * r)

theorem allowance_mono (hr : 100 ≤ r) (hu : 1 ≤ u) : allowance r 1 ≤ allowance r u := by
  have hg : 0 ≤ gain r := by linarith [gain_large hr]
  unfold allowance
  gcongr

private lemma uniform (hr : 100 ≤ r) (ha : 1 ≤ allowance r 1) (hc : tailCost ≤ allowance r 1)
    (hu : 1 ≤ u) (hj : j ≤ 11*r)
    (hs : ∀ i ≤ j, signedMoment (2^i) ≤ allowance r u * 2^i)
    (hl : (2:ℝ)^j ≤ l) (p k : ℕ) (a : Axis) :
    ∀ᶠ N : ℕ in atTop, size (step (generator (3*N)) (2^j) (box (3*N) a (N+p) k l))^2 <
      (gain r*u)^2 * 2^j * l := by
  apply (variance_limit (by positivity) p k l a).eventually_lt_const
  have he := allowance_mono hr hu
  have hg := ha.trans he
  have hg' : 0 < allowance r u := by linarith
  have hl' : 0 < (l:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hr' : (100:ℝ) ≤ r := by exact_mod_cast hr
  have hj' : (j:ℝ) ≤ 11*r := by exact_mod_cast hj
  have he' : (4096*j+64)*allowance r u < (gain r*u)^2 := by
    refine (mul_lt_mul_of_pos_right (by linarith : 4096*(j:ℝ)+64 < 2^24*r) hg').trans_eq ?_
    rw [allowance, mul_div_cancel₀ _ (by linarith)]
  refine (signed_to_ramps hg (hc.trans he) hs k l).trans_lt ?_
  calc
    _ ≤ (4096*j+64)*allowance r u * 2^j * l := by
      have hh := mul_le_mul_of_nonneg_left hl
        (by positivity : 0 ≤ 4096*j*allowance r u*2^j)
      linarith only [hh]
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he' (by positivity)) hl'

private lemma short_family (hr : 100 ≤ r) (ha : 1 ≤ allowance r 1) (hc : tailCost ≤ allowance r 1)
    (hb : b = 2^r) (hy : 0 < y) (hy' : y^2 ≤ b) (hl : (l:ℝ) = b^8)
    (hs : ∀ i ≤ 8*r, signedMoment (2^i) ≤ allowance r (b/y^2) * 2^i) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ShortRamps (3*N) N m l r b y := by
  have hu := (one_le_div (by positivity : 0 < y^2)).mpr hy'
  have hg : 0 ≤ gain r := by linarith [gain_large hr]
  have hb' : 0 < b := by rw [hb]; positivity
  have hf : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range (8*r+1), ∀ p ∈ range (2*m+1),
      ∀ k ∈ range (m+1), ∀ a : Axis,
      size (step (generator (3*N)) (2^j) (box (3*N) a (N+p) k l))^2 <
        (gain r*(b/y^2))^2 * 2^j * l := by
    refine (eventually_all_finset _).mpr fun j hj => (eventually_all_finset _).mpr fun p _ =>
      (eventually_all_finset _).mpr fun k _ => ?_
    have hj' := mem_range.mp hj
    have hh := uniform hr ha hc hu (by omega : j ≤ 11*r) (fun i hi => hs i (by omega))
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : j ≤ 8*r)).trans_eq
        (by rw [hl, hb, ← pow_mul, Nat.mul_comm] : (2:ℝ)^(8*r) = l)) p k
    filter_upwards [hh .x, hh .y, hh .z] with N hx hy hz
    rintro (_|_|_)
    · exact hx
    · exact hy
    · exact hz
  filter_upwards [hf] with N hN
  intro j hj a p k hp hq hk
  have hh := hN j (mem_range.mpr (by omega)) (p-N) (mem_range.mpr (by omega))
    k (mem_range.mpr (by omega)) a
  rw [Nat.add_sub_of_le hp] at hh
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.le.trans_eq (by rw [mul_pow _ (b/y^2 * _), mul_pow _ (√((2:ℝ)^j)), Real.sq_sqrt (by positivity), hl]; ring)

private lemma large_family (hr : 100 ≤ r) (ha : 1 ≤ allowance r 1) (hc : tailCost ≤ allowance r 1)
    (hh : 2*h ≤ r) (hb : b = 2^r) (hy : 1 ≤ y) (hm : (m:ℝ) = b^14)
    (hs : ∀ i ≤ 10*r+2*h, signedMoment (2^i) ≤ allowance r y * 2^i) :
    ∀ᶠ N : ℕ in atTop, SlowProbe (3*N) N m r h b y := by
  have hg : 0 ≤ gain r := by linarith [gain_large hr]
  have hb' : 0 < b := by rw [hb]; positivity
  have hf : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range (10*r+2*h+1),
      size (step (generator (3*N)) (2^j) (probe (3*N) N m))^2 <
        (gain r*y)^2 * 2^j * (3*m:ℕ) := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hj' := mem_range.mp hj
    have hw : (2:ℝ)^j ≤ (3*m:ℕ) := by
      apply le_trans (b := (m:ℝ)) _ (by exact_mod_cast (show m ≤ 3*m by omega))
      rw [hm, hb, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    simpa only [probe, Nat.add_zero] using uniform hr ha hc hy (by omega : j ≤ 11*r)
      (fun i hi => hs i (by omega)) hw 0 (3*m) Axis.z
  filter_upwards [hf] with N hN
  intro j hj
  have hh' := hN j (mem_range.mpr (by omega))
  apply le_of_sq_le_sq _ (by positivity)
  refine hh'.le.trans ?_
  rw [mul_pow _ (√((2:ℝ)^j)), Real.sq_sqrt (by positivity), Nat.cast_mul, Nat.cast_ofNat, hm]
  linarith only [show 0 ≤ gain r^2*y^2*2^j*b^14 by positivity]

theorem signed_alternative (hr : 100 ≤ r) (ha : 1 ≤ allowance r 1)
    (hc : tailCost ≤ allowance r 1) (hh : 2*h ≤ r) (hb : b = 2^r) (hy : y = 2^h) :
    (∃ i ≤ 8*r, allowance r (b/y^2) * 2^i < signedMoment (2^i)) ∨
    (∃ i ≤ 10*r+2*h, allowance r y * 2^i < signedMoment (2^i)) := by
  by_contra! h'
  let m := ((2:ℕ)^r)^14
  let l := ((2:ℕ)^r)^8
  have hm : (m:ℝ) = b^14 := by unfold m; rw [hb]; push_cast; rfl
  have hl : (l:ℝ) = b^8 := by unfold l; rw [hb]; push_cast; rfl
  have hy' : 1 ≤ y := by rw [hy]; exact one_le_pow₀ (by norm_num)
  have he : y^2 ≤ b := by
    rw [hy, hb, ← pow_mul, Nat.mul_comm h]
    exact pow_le_pow_right₀ (by norm_num) hh
  have hs := short_family hr ha hc hb (by linarith : 0 < y) he hl h'.1 m
  have ht := large_family hr ha hc hh hb hy' hm h'.2
  obtain ⟨N,⟨hs',ht'⟩,hN⟩ := ((hs.and ht).and (eventually_ge_atTop (6*m+65*l+1))).exists
  have S : AreaScale (3*N) N m l r h b y := ⟨hr,hh,hb,hy,hm,hl,by omega,by omega⟩
  exact S.impossible hs' ht'

end TruthMines.SpinTransport
