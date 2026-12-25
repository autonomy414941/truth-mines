module

public import TruthMines.Results.TotallyRealFiniteFold.Primitive

/-!
# A polynomial height test

The parameter J supplies a multiplicative allowance for the sizes of
neighboring pairs. The output H is a sum of two squares. For log J of
order n, log H is at most quadratic in n, and a quadratic lower bound is
attainable. All sizes are taken at real embeddings.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Height Real
open WeierstrassCurve.Affine.Point hiding map_zero

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

def Neighbor (Q : EC K) (J a b t : 𝓞 K) : Prop :=
  ∃ r s : 𝓞 K, Chord Q a b t r s ∧ ∀ v, 1 ≤ sqSize r s v ∧
    sqSize r s v ^ places K ≤ sqSize a b v ^ places K * ev v J

def Window (S : Finset (EC K)) (J H : 𝓞 K) : Prop :=
  ∃ a b u w t : 𝓞 K, H = a ^ 2 + b ^ 2 ∧ Primitive a b u w ∧ Cubic a b t ∧
    ∀ Q : S, Neighbor Q.val J a b t

lemma ne_of_size {a b : 𝓞 K} (h : ∀ v, 1 ≤ sqSize a b v) : pair a b ≠ 0 := by
  apply pair_ne
  by_contra! hz
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hh := h v
  norm_num [sqSize, hz.1, hz.2] at hh

lemma neighbor_bound {a b r s : 𝓞 K} {v : InfinitePlace K} {L e : ℝ} (hl : 1 ≤ L)
    (he : e ≤ L) (hh : sqSize r s v ^ places K ≤ sqSize a b v ^ places K * e) :
    sqSize r s v ≤ sqSize a b v * L := by
  have hp := sqSize_nonneg a b v
  have ht := places_pos K
  apply (pow_le_pow_iff_left₀ (sqSize_nonneg ..)
    (mul_nonneg hp (zero_le_one.trans hl)) ht.ne').mp
  rw [mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_left (he.trans (le_self_pow₀ hl ht.ne'))
    (pow_nonneg hp _))

lemma neighbor_volume {a b u w r s J : 𝓞 K} {L : ℝ} (hl : 1 ≤ L) (hj : ∀ v, ev v J ≤ L)
    (hp : Primitive a b u w)
    (hh : ∀ v, sqSize r s v ^ places K ≤ sqSize a b v ^ places K * ev v J) :
    volume r s ≤ exp ((places K : ℝ) * (log 2 + log L) + 2 * logHeight (pair a b)) := by
  have hL : 0 < L := by linarith
  rw [exp_add, exp_nat_mul, exp_add, exp_log (by norm_num), exp_log hL, mul_pow]
  apply le_trans (Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => sqSize_nonneg r s v)
    (fun v _ => neighbor_bound hl (hj v) (hh v)))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_right_comm (2 ^ places K)]
  exact mul_le_mul_of_nonneg_right hp.volume_le (pow_nonneg hL.le _)

variable [DecidableEq K]

theorem Neighbor.increase {a b u w t J : 𝓞 K} {P Q : EC K} {L : ℝ} (hl : 1 ≤ L)
    (hj : ∀ v, ev v J ≤ L) (hp : Primitive a b u w) (ht : Tracks a b t P)
    (hq : Q.naiveHeight < P.naiveHeight) (h : Neighbor Q J a b t) :
    (P + Q).naiveHeight ≤ P.naiveHeight + places K * (log 2 + log L) := by
  have hd : 0 ≤ (places K : ℝ) * (log 2 + log L) := mul_nonneg (by positivity)
    (add_nonneg (log_nonneg (by norm_num)) (log_nonneg hl))
  by_cases hz : Q = 0
  · rw [hz, add_zero]
    exact le_add_of_nonneg_right hd
  obtain ⟨r, s, hch, hs⟩ := h
  have hn := ne_of_size (fun v => (hs v).1)
  have hf := (chord_iff ht hz hq hn).mp hch
  have hv := (volume_bounds hn).1.trans (neighbor_volume hl hj hp (fun v => (hs v).2))
  rw [exp_le_exp, hf.height, ht.1.height, ← naiveHeight_eq_logHeight,
    ← naiveHeight_eq_logHeight] at hv
  linarith

private theorem window_upper {S : Finset (EC K)} {C : ℝ} (hc : 1 ≤ C)
    (htest : ∀ (P : EC K) (t : ℝ), 0 ≤ t →
      (∀ Q ∈ S, (P + Q).naiveHeight ≤ P.naiveHeight + t) → P.naiveHeight ≤ (C + t) ^ 2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (J H : 𝓞 K) (L : ℝ), 1 ≤ L →
      (∀ v, ev v J ≤ L) → Window S J H →
        ∀ v, 1 ≤ ev v H ∧ ev v H ≤ exp (B * (1 + log L) ^ 2) := by
  obtain ⟨D, hd, hb⟩ := upper (fun Q : S => Q.val.naiveHeight)
  let d : ℝ := places K
  let Z : ℝ := C + D + d * log 2 + d
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hz : 1 ≤ Z := by unfold Z; nlinarith
  refine ⟨d * log 2 + 2 * Z ^ 2, by nlinarith, ?_⟩
  rintro J H L hl hj ⟨a, b, u, w, t, rfl, hp, he, h⟩ v
  obtain ⟨P, ht⟩ := of_cubic hp.ne he
  have hL := log_nonneg hl
  have hpos : 0 ≤ d * (log 2 + log L) := by positivity
  have hZ : 1 ≤ Z * (1 + log L) := one_le_mul_of_one_le_of_one_le hz (by linarith)
  have hH : P.naiveHeight ≤ (Z * (1 + log L)) ^ 2 := by
    by_cases hbig : D < P.naiveHeight
    · have hq (Q : EC K) (hq : Q ∈ S) : Q.naiveHeight < P.naiveHeight :=
        (hb ⟨Q,hq⟩).trans_lt hbig
      apply (htest _ _ hpos fun Q hQ => Neighbor.increase hl hj hp ht (hq Q hQ) (h ⟨Q,hQ⟩)).trans
      have hm : d ≤ Z := by unfold Z; nlinarith
      apply pow_le_pow_left₀ (by linarith)
      have hh : C + d * log 2 ≤ Z := by unfold Z; linarith
      nlinarith [mul_le_mul_of_nonneg_right hm hL]
    · have hh : D ≤ Z := by unfold Z; nlinarith
      nlinarith [mul_nonneg (zero_le_one.trans hz) hL]
  refine ⟨(hp.2 v).1, (hp.size_le v).trans ?_⟩
  rw [ht.1.height, ← naiveHeight_eq_logHeight, show (2 : ℝ) ^ places K = exp (d * log 2) by
    rw [show d = (places K : ℝ) by rfl, exp_nat_mul, exp_log (by norm_num)],
    ← exp_add, exp_le_exp]
  have hsq : 1 ≤ (1 + log L) ^ 2 := one_le_pow₀ (by linarith)
  nlinarith only [hH, mul_le_mul_of_nonneg_left hsq (mul_nonneg hd0 h2)]

private theorem window_lower {S : Finset (EC K)} {A C : ℝ} (ha : 0 < A) (hc : 1 ≤ C)
    (hseq : ∀ n : ℕ, ∃ P : EC K,
      (∃ R : EC ℚ, ∀ i, P.xRep i = (algebraMap ℚ K) (R.xRep i)) ∧
      A * n ^ 2 - C ≤ P.naiveHeight ∧
      ∀ Q ∈ S, (P + Q).naiveHeight ≤ P.naiveHeight + C * (n + 1)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) (J : 𝓞 K), (∀ v, exp (B * (n + 1)) ≤ ev v J) →
      ∃ H, Window S J H ∧ ∀ v, exp (A / places K * n ^ 2) ≤ ev v H := by
  obtain ⟨U, hu, hrepr⟩ := representatives K
  obtain ⟨D, hd, hb⟩ := upper (fun Q : S => Q.val.naiveHeight)
  obtain ⟨N, hn⟩ := exists_nat_gt ((C + D) / A)
  have hn' := (div_lt_iff₀ ha).mp hn
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hc' : 0 < C := by linarith
  have hU := log_nonneg hu
  let B := log U + 2 * C * (N + 2)
  refine ⟨B, by unfold B; nlinarith, fun n J hj => ?_⟩
  obtain ⟨P, hr, hp, hh⟩ := hseq (n + N + 1)
  simp only [Nat.cast_add, Nat.cast_one] at hp hh
  have hn2 : (n : ℝ) ^ 2 + N ≤ ((n : ℝ) + N + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hn0]
  have hbig : A * (n : ℝ) ^ 2 + D < P.naiveHeight := by
    nlinarith only [hp, hn', mul_le_mul_of_nonneg_left hn2 ha.le]
  obtain ⟨a, b, u, w, t, hp', hcub, ht, hlo⟩ := rational_center P hr
  refine ⟨a ^ 2 + b ^ 2, ⟨a, b, u, w, t, rfl, hp', hcub, fun Q => ?_⟩, fun v => ?_⟩
  · have hq : Q.val.naiveHeight < P.naiveHeight :=
      (hb Q).trans_lt (by nlinarith [mul_nonneg ha.le (sq_nonneg (n : ℝ))])
    obtain ⟨r, s, hf, hs⟩ := hrepr (P + Q.val).xRep (xRep_ne_zero _)
    refine ⟨r, s, ?_, fun v => ⟨(hs v).1, (hs v).2.trans ?_⟩⟩
    · by_cases hz : Q.val = 0
      · rw [hz]; exact True.intro
      · exact (chord_iff ht hz hq (hf.ne (xRep_ne_zero _))).mpr hf
    apply le_trans _ (mul_le_mul (hlo v) (hj v) (exp_pos _).le
      (pow_nonneg (sqSize_nonneg ..) _))
    rw [← naiveHeight_eq_logHeight, ← exp_add, ← exp_log (zero_lt_one.trans_le hu),
      ← exp_add, exp_le_exp]
    have hnB : log U + 2 * C * ((n : ℝ) + N + 1 + 1) ≤ B * (n + 1) := by
      unfold B
      have h := mul_nonneg hU (Nat.cast_nonneg (α := ℝ) n)
      have h' := mul_nonneg (mul_nonneg hc'.le hn0) (Nat.cast_nonneg (α := ℝ) n)
      nlinarith
    linarith [hh Q.val Q.property]
  · have hd' : (0 : ℝ) < places K := by exact_mod_cast places_pos K
    apply (pow_le_pow_iff_left₀ (exp_pos _).le (sqSize_nonneg a b v) (places_pos K).ne').mp
    apply le_trans _ (hlo v)
    rw [← exp_nat_mul, exp_le_exp, ← mul_assoc, mul_div_cancel₀ _ hd'.ne']
    nlinarith [mul_nonneg ha.le (sq_nonneg (n : ℝ))]

/-- Polynomial conditions witnessing growth on a precise logarithmic scale. -/
theorem height_test (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K] :
    ∃ (S : Finset (EC K)) (a B : ℝ), 0 < a ∧ 1 ≤ B ∧
      (∀ (J H : 𝓞 K) (L : ℝ), 1 ≤ L → (∀ v, ev v J ≤ L) → Window S J H →
        ∀ v, 1 ≤ ev v H ∧ ev v H ≤ exp (B * (1 + log L) ^ 2)) ∧
      ∀ (n : ℕ) (J : 𝓞 K), (∀ v, exp (B * (n + 1)) ≤ ev v J) →
        ∃ H, Window S J H ∧ ∀ v, exp (a * n ^ 2) ≤ ev v H := by
  obtain ⟨S, A, C, ha, hc, htest, hseq⟩ := elliptic_test K
  obtain ⟨B, hb, hi⟩ := window_upper hc htest
  obtain ⟨D, _, lo⟩ := window_lower ha hc hseq
  have hd : (0 : ℝ) < places K := by exact_mod_cast places_pos K
  refine ⟨S, A / places K, max B D, div_pos ha hd, hb.trans (le_max_left ..),
    fun J H L hl hj hh v => ⟨(hi J H L hl hj hh v).1, (hi J H L hl hj hh v).2.trans ?_⟩,
    fun n J hj => lo n J fun v => le_trans ?_ (hj v)⟩
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end TruthMines.Results.TotallyRealFiniteFold
