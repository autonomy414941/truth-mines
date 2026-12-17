import TruthMines.SpinTransport.Moments

/-!
# Multiplication by a spin block

Use the high moment at a single time, with iterated applications of Cauchy–Schwarz
in the Hilbert space of operators. No independence at distinct times is used.
-/

open Matrix Finset
noncomputable section
namespace TruthMines.SpinTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma shrink {A B : Op ι} (hb : Bᴴ = B) {U K : ℝ} (hu : 0 ≤ U) (hk : 0 ≤ K)
    (ha : size A ≤ U) {j : ℕ} (hm : size (A * B^(2*j)) ≤ U * K^(2*j)) :
    size (A * B^j) ≤ U * K^j := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq, pair_right, conjTranspose_pow, hb, Matrix.mul_assoc, ← pow_add, ← two_mul]
  exact ((le_abs_self _).trans (pair_le _ _)).trans
    ((mul_le_mul ha hm (size_nn _) hu).trans_eq (by ring))

private lemma interpolate {A B : Op ι} (hb : Bᴴ = B) {U K : ℝ} (hu : 0 ≤ U) (hk : 0 ≤ K)
    (ha : size A ≤ U) (i j : ℕ)
    (hm : size (A * B^(2^i*j)) ≤ U * K^(2^i*j)) :
    size (A * B^j) ≤ U * K^j := by
  induction i generalizing j with
  | zero => simpa only [pow_zero, one_mul] using hm
  | succ i ih =>
    rw [pow_succ, Nat.mul_assoc] at hm
    exact shrink hb hu hk ha (ih (2*j) hm)

variable {n p m l q : ℕ} {t : ℝ}

private lemma box_action (n : ℕ) (a : Axis) (p m l : ℕ) (B : Chain n) :
    size (box n a p m l * B) ≤ m * (l * size B) := by
  simp only [box, block, sum_mul]
  refine (size_sum_le _ _ (c := l * size B) ?_).trans_eq (by rw [card_range])
  intro i _
  refine (size_sum_le _ _ (c := size B) ?_).trans_eq (by rw [card_range])
  intro j _
  exact (size_unit_left (spin_unit ..) B).le

theorem box_step_action (n : ℕ) (a : Axis) (p m l : ℕ) (t : ℝ) (B : Chain n) :
    size (step (generator n) t (box n a p m l) * B) ≤ 2*m*l * size B := by
  let G := generator n
  have h (i : ℕ) : size (flow G t (spin n a i) * B) = size B := by
    apply size_unit_left
    rw [flow_adj (generator_adj n), ← flow_mul, spin_unit, flow, mul_one, exp_cancel]
  have h' : size (flow G t (box n a p m l) * B) ≤ m * (l * size B) := by
    simp only [box, block, flow_sum, sum_mul]
    refine (size_sum_le _ _ (c := l * size B) ?_).trans_eq (by rw [card_range])
    intro i _
    refine (size_sum_le _ _ (c := size B) ?_).trans_eq (by rw [card_range])
    exact fun _ _ => (h _).le
  rw [step, sub_mul]
  exact (size_sub _ _).trans ((add_le_add h' (box_action n a p m l B)).trans_eq (by ring))

omit [Nonempty ι] in
private lemma flow_pow (G A : Op ι) (s : ℝ) (k : ℕ) :
    (flow G s A)^k = flow G s (A^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, flow, mul_one, exp_cancel]
  | succ k ih => rw [pow_succ, ih, ← flow_mul, pow_succ]

/-- For spatial scales `b^12` and `b^8`, with `b=2^r`, test the
diffusive bound enlarged by this factor. -/
def gain (r : ℕ) := (2^r : ℝ) / (2^24 * r)

variable {r : ℕ} {b : ℝ}

theorem gain_mul (hr : 100 ≤ r) (he : b = 2^r) :
    gain r * (2^24 * r) = b := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [gain, div_mul_cancel₀ _ (by positivity), he]

theorem gain_large (hr : 100 ≤ r) : 4 ≤ gain r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [gain, le_div_iff₀ (by positivity)]
  clear hr'
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [Nat.cast_succ, pow_succ _ r]
    have hr' : (100:ℝ) ≤ r := by exact_mod_cast hr
    linarith

private lemma gain_pow (he : b = 2^r) {d : ℕ} (hd : r < d) :
    2*b^22 ≤ ((2:ℝ)^22)^d := by
  rw [he, ← pow_mul, ← pow_mul, ← pow_succ']
  apply pow_le_pow_right₀ (by norm_num)
  omega

/-- The wider range of lengths used for the signed second moment.
The two times may differ. -/
theorem step_product_wide (a c : Axis) (hr : 100 ≤ r) (he : b = 2^r)
    (hm : (m:ℝ) ≤ b^14) (hl : (l:ℝ) = b^8) (hq : q+l < n)
    {w : ℝ} (hw : 1 ≤ w) (s : ℝ)
    (ha : size (step (generator n) t (box n a p m l)) ≤ gain r * b^4 * w) :
    size (step (generator n) t (box n a p m l) * flow (generator n) s (block n c q l))
      ≤ b^9 * w := by
  have hb : 1 ≤ b := by rw [he]; exact one_le_pow₀ (by norm_num)
  have hg : 1 ≤ gain r := by linarith [gain_large hr]
  have hu := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hg
    (one_le_pow₀ (n := 4) hb)) hw
  let d := 2^(r.log2+1)
  have hd : r < d := Nat.lt_log2_self
  have hd' : d ≤ r*2 := by
    unfold d
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
  have hD : 2*(d:ℝ) ≤ 4*r := by
    have := (Nat.cast_le (α := ℝ)).mpr hd'
    push_cast at this
    linarith
  have hB := block_moment c hq d hD
  rw [hl, show b^8 = (b^4)^2 by ring, Real.sqrt_sq (by positivity)] at hB
  have hpow : size (step (generator n) t (box n a p m l) *
      flow (generator n) s (block n c q l)^d) ≤
      gain r*b^4*w * (2^24*r*b^4)^d := by
    rw [flow_pow]
    refine le_trans (box_step_action _ _ _ _ _ _ _) ?_
    rw [size_flow (generator_adj n), hl]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ b^8))
      hB (size_nn _) (by positivity)).trans ?_
    calc
      _ = 2*b^22 * (4*r*b^4)^d := by ring
      _ ≤ ((2:ℝ)^22)^d * (4*r*b^4)^d := by gcongr; exact gain_pow he hd
      _ = (2^24*r*b^4)^d := by rw [← mul_pow]; congr 1; ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hu
  have hh := interpolate (A := step (generator n) t (box n a p m l))
    (B := flow (generator n) s (block n c q l)) (K := 2^24*r*b^4)
    (by rw [flow_adj (generator_adj n), block_adj]) (zero_le_one.trans hu) (by positivity)
    ha (r.log2+1) 1 (by simpa only [Nat.mul_one] using hpow)
  rw [pow_one, pow_one] at hh
  refine hh.trans_eq ?_
  calc
    _ = (gain r * (2^24*r)) * b^8 * w := by ring
    _ = _ := by rw [gain_mul hr he]; ring

/-- At the two chosen scales a factor logarithmic in the time horizon
pays for multiplication by the normalized block. The two times may differ. -/
theorem step_product (a c : Axis) (hr : 100 ≤ r) (he : b = 2^r)
    (hm : (m:ℝ) ≤ b^12) (hl : (l:ℝ) = b^8) (hq : q+l < n)
    {w : ℝ} (hw : 1 ≤ w) (s : ℝ)
    (ha : size (step (generator n) t (box n a p m l)) ≤ gain r * b^4 * w) :
    size (step (generator n) t (box n a p m l) * flow (generator n) s (block n c q l))
      ≤ b^9 * w := by
  have hb : 1 ≤ b := by rw [he]; exact one_le_pow₀ (by norm_num)
  exact step_product_wide a c hr he (hm.trans (pow_le_pow_right₀ hb (by norm_num))) hl hq hw s ha

theorem product_step (a c : Axis) (hr : 100 ≤ r) (he : b = 2^r)
    (hm : (m:ℝ) ≤ b^12) (hl : (l:ℝ) = b^8) (hq : q+l < n)
    {w : ℝ} (hw : 1 ≤ w)
    (ha : size (step (generator n) t (box n a p m l)) ≤ gain r * b^4 * w) :
    size (block n c q l * step (generator n) t (box n a p m l)) ≤ b^9 * w := by
  have hh := step_product a c hr he hm hl hq hw 0 ha
  rw [flow_zero] at hh
  rw [← size_adj, conjTranspose_mul, block_adj, step, conjTranspose_sub,
    flow_adj (generator_adj n), box_adj]
  exact hh

end TruthMines.SpinTransport
