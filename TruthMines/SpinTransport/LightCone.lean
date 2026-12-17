import TruthMines.SpinTransport.Decay

/-!
# A uniform light cone for the two-point function

Use the Lieb–Robinson commutator argument in the normalized trace norm of
order two. The derivative of an evolved spin is a sum of four two-letter
words. Each commutator therefore costs at most eight commutators one site
closer, since all the other factors are unitary. This gives a spatially
exponential tail *uniform* outside a cone of fixed speed.
-/

open Matrix Real Filter
noncomputable section
namespace TruthMines.SpinTransport
open Axis

variable {n i j R : ℕ} {t : ℝ}

def bracket (V A : Chain n) := A * V - V * A

theorem bracket_pair (A B : Chain n) {V : Chain n} (hv : Vᴴ = V) :
    pair (bracket V A) B = pair A (bracket V B) := by
  rw [bracket, bracket, pair_sub_l, pair_right, pair_left V, hv, pair_sub_r]

private lemma word_comm (A B : Chain n) (ha : Aᴴ * A = 1) (hb : B * Bᴴ = 1) (V : Chain n) :
    size (bracket V (A * B)) ≤ size (bracket V A) + size (bracket V B) := by
  have he : bracket V (A*B) = bracket V A * B + A * bracket V B := by
    simp [bracket, Matrix.mul_assoc, mul_sub, sub_mul]
  have hr : size (bracket V A * B) = size (bracket V A) := by
    rw [← size_adj, conjTranspose_mul, size_unit_left (by rw [conjTranspose_conjTranspose, hb]),
      size_adj]
  rw [he]
  exact (size_add ..).trans_eq (congrArg₂ (· + ·) hr (size_unit_left ha _))

theorem current_comm {V : Chain n} {c : ℝ} (a : Axis)
    (h : ∀ b k, (k = i ∨ k = i+1) →
      size (bracket V (flow (generator n) t (spin n b k))) ≤ c) :
    size (bracket V (flow (generator n) t (current n a i))) ≤ 4*c := by
  have hu (b : Axis) (k : ℕ) :
      flow (generator n) t (spin n b k) * flow (generator n) t (spin n b k) = 1 := by
    rw [← flow_mul, spin_sq, flow, mul_one, exp_cancel]
  have hh (b d : Axis) :
      size (bracket V (flow (generator n) t (spin n b i * spin n d (i+1)))) ≤ c+c := by
    rw [flow_mul]
    exact (word_comm _ _ (by rw [flow_adj (generator_adj n), spin_adj, hu])
      (by rw [flow_adj (generator_adj n), spin_adj, hu]) _).trans
      (add_le_add (h _ _ (.inl rfl)) (h _ _ (.inr rfl)))
  have he (A B : Chain n) : bracket V (A-B) = bracket V A - bracket V B := by
    unfold bracket
    simp only [sub_mul, mul_sub]
    abel
  rw [current, flow_sub, he]
  exact (size_sub ..).trans ((add_le_add (hh ..) (hh ..)).trans_eq (by ring))

def cone (R : ℕ) (s : ℝ) := 2 * exp (16*s - R/2)

private lemma cone_deriv (R : ℕ) (s : ℝ) :
    HasDerivAt (cone (R+1)) (16 * cone (R+1) s) s := by
  have hh := ((((hasDerivAt_id' s).const_mul 16).sub_const (((R+1:ℕ):ℝ)/2)).exp).const_mul 2
  convert hh using 1 <;> unfold cone <;> ring

private lemma cone_step (R : ℕ) (s : ℝ) :
    4 * cone R s + 4 * cone R s ≤ 16 * cone (R+1) s := by
  have h : 1/2 ≤ exp (-(1/2)) := by linarith [add_one_le_exp (-(1/2))]
  have hh := mul_le_mul_of_nonneg_left h (exp_pos (16*s - R/2)).le
  rw [← exp_add] at hh
  unfold cone
  rw [Nat.cast_add, Nat.cast_one, show 16*s - ((R:ℝ)+1)/2 =
    16*s - R/2 + -(1/2) by ring]
  linarith

/-- Locality against any self-adjoint involution which acts trivially
on the open ball around the initial spin. -/
theorem bracket_bound {V : Chain n} (hv : Vᴴ = V) (hu : V*V = 1) (a : Axis)
    (hl : R ≤ i) (hr : i+R < n)
    (ho : ∀ b k, k < i+R → i < k+R → spin n b k * V = V * spin n b k) (ht : 0 ≤ t) :
    size (bracket V (flow (generator n) t (spin n a i))) ≤ cone R t := by
  induction R generalizing i a t with
  | zero =>
    rw [bracket]
    refine (size_sub ..).trans ?_
    have hvv : Vᴴ * V = 1 := by rw [hv, hu]
    have he (A : Chain n) : size (A * V) = size A := by
      rw [← size_adj, conjTranspose_mul, hv, size_unit_left hvv, size_adj]
    rw [he, size_unit_left hvv, size_flow (generator_adj _), spin_size, cone,
      Nat.cast_zero, zero_div, sub_zero]
    linarith [one_le_exp_iff.mpr (show 0 ≤ 16*t by positivity)]
  | succ R ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    let G := generator n
    let A := spin n a (i+1)
    let B := bracket V (flow G t A)
    have h₀ : bracket V (flow G 0 A) = 0 := by
      rw [flow_zero, bracket, ho a (i+1) (by omega) (by omega), sub_self]
    rcases ht.eq_or_lt with he | hp
    · rw [← he, h₀, size_zero]
      unfold cone
      positivity
    have hh (s : ℝ) (hs : 0 ≤ s) :
        size (bracket V (flow G s (rate G A))) ≤ 16 * cone (R+1) s := by
      have he (X Y : Chain n) : bracket V (X-Y) = bracket V X - bracket V Y := by
        unfold bracket
        simp only [sub_mul, mul_sub]
        abel
      unfold G A
      rw [continuity_eq a (by omega), flow_sub, he]
      refine (size_sub ..).trans (le_trans (add_le_add (current_comm _ ?_) (current_comm _ ?_))
        (cone_step R s))
      all_goals
        intro b k hk
        apply ih b (by omega) (by omega) _ hs
        intro c u hu₁ hu₂
        exact ho c u (by omega) (by omega)
    let f (s : ℝ) := cone (R+1) s * size B - pair (flow G s A) (bracket V B)
    let g (s : ℝ) := 16 * cone (R+1) s * size B - pair (flow G s (rate G A)) (bracket V B)
    have hd (s : ℝ) : HasDerivAt f (g s) s :=
      ((cone_deriv R s).mul_const _).sub (pair_deriv _ _ _ _)
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g hp
      (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
      (fun x _ => hd x)
    have hn : 0 ≤ g s := by
      unfold g
      rw [← bracket_pair _ _ hv]
      exact sub_nonneg.mpr (((le_abs_self _).trans (pair_le _ _)).trans
        (mul_le_mul_of_nonneg_right (hh s hs.1.le) (size_nn _)))
    rw [eq_div_iff (by linarith)] at he
    have hinit : 0 ≤ f 0 := by
      unfold f
      rw [← bracket_pair _ _ hv, h₀, pair_zero_l, sub_zero]
      exact mul_nonneg (by unfold cone; positivity) (size_nn _)
    have hfin : 0 ≤ f t := by linarith only [he, hinit, mul_nonneg hn (sub_nonneg.mpr ht)]
    unfold f at hfin
    rw [← bracket_pair _ _ hv] at hfin
    change 0 ≤ cone (R+1) t * size B - pair B B at hfin
    rw [← size_sq, pow_two] at hfin
    rcases (size_nn B).eq_or_lt with hz | hz
    · change size B ≤ _
      rw [← hz]
      unfold cone
      positivity
    exact (mul_le_mul_iff_left₀ hz).mp (sub_nonneg.mp hfin)

private lemma cone_corr (hl : R ≤ i) (hr : i+R < n) (hj : j < n)
    (ho : i+R ≤ j ∨ j+R ≤ i) (ht : 0 ≤ t) :
    |corr n z t i j| ≤ cone R t := by
  have hh : ∀ b k, k < i+R → i < k+R →
      spin n b k * spin n x j = spin n x j * spin n b k := by
    intro b k h₁ h₂
    exact spin_comm n b x (by omega)
  let B := spin n z j * spin n x j
  have hb : size B = 1 := by unfold B; rw [size_unit_left (spin_unit ..), spin_size]
  have hx : spin n x j * spin n z j = -(spin n z j * spin n x j) := by
    change spin n z.succ j * spin n z j = -(spin n z j * spin n z.succ j)
    rw [spin_reverse z hj, spin_cycle z hj]
  have he : bracket (spin n x j) B = spin n z j - -spin n z j := by
    unfold B bracket
    rw [Matrix.mul_assoc, spin_sq, mul_one, ← Matrix.mul_assoc, hx, neg_mul,
      Matrix.mul_assoc, spin_sq, mul_one]
  have h := (pair_le (bracket (spin n x j) (flow (generator n) t (spin n z i))) B).trans
    (mul_le_mul_of_nonneg_right (bracket_bound (spin_adj ..) (spin_sq ..) z hl hr hh ht) (size_nn _))
  have neg_pair (A C : Chain n) : pair A (-C) = -pair A C := by
    simpa using pair_smul_r (-1) A C
  rw [hb, mul_one, bracket_pair _ _ (spin_adj ..), he, pair_sub_r, neg_pair, sub_neg_eq_add, ← two_mul,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  unfold corr
  linarith only [h, abs_nonneg (pair (flow (generator n) t (spin n z i)) (spin n z j))]

private lemma cone_bulk (ht : 0 ≤ t) (h : i+R ≤ j ∨ j+R ≤ i) :
    |bulk t i j| ≤ cone R t := by
  apply le_of_tendsto (bulk_limit ht i j).abs
  filter_upwards [eventually_ge_atTop (R+i+j+1)] with N hN
  exact cone_corr (by omega) (by omega) (by omega) (by omega) ht

/-- At distance at least 64 times the elapsed time the symmetrized
correlation admits a time-independent summable majorant. -/
theorem shell_cone {d : ℕ} (ht : 0 < t) (hd : 64*t ≤ d) :
    |shell t d| ≤ 4 * (exp (-(1/4)))^d := by
  have hn : d ≠ 0 := by intro h; rw [h, Nat.cast_zero] at hd; linarith
  rw [shell, ite_eq_right hn, ← exp_nat_mul]
  refine (abs_add_le ..).trans ((add_le_add (cone_bulk ht.le (R := d) (by omega))
    (cone_bulk ht.le (R := d) (by omega))).trans ?_)
  rw [← two_mul, cone, ← mul_assoc, show (2:ℝ)*2 = 4 by norm_num]
  gcongr
  linarith

end TruthMines.SpinTransport
