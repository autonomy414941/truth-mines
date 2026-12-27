module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeEnvelope

/-!
# A uniform Wilson transfer bound from a single even period

The induction grows time and all three spatial periods through the
sequence 2, 3, 4 in units of a common period. A separate argument at
unchanged time covers every intervening integer side. All numerical
thresholds here are rational.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

/-- A distinguished positive eigenvalue dominates all the others by
the factor q. The transfer acts on the physical gauge-invariant space. -/
def Separated (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (a b c : ℕ)
    [NeZero a] [NeZero b] [NeZero c] (q : ℝ) : Prop :=
  let T := transfer N (axes a b c) hβ
  ∃ i, 0 < T.value i ∧ ∀ j, j ≠ i → T.value j ≤ q * T.value i

/-- A period no longer than half the side at which the *sum* of all
relative excitations is bounded. This controls both the spectrum and
longer thermal traces. -/
def Anchor (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (q : ℝ) : Prop :=
  ∃ n, 0 < n ∧ 2*n ≤ L ∧ Dominated N hβ n L L L (0.6*q^n)

/-- A residual amplitude preserved by doubling any even seed. -/
def base : ℝ := 0.0201

variable {N n a b c L u : ℕ} [NeZero n] [NeZero a] [NeZero b] [NeZero c]
    [NeZero L] [NeZero u] {β q t : ℝ} {hβ : 0 ≤ β}

theorem Dominated.separated (h : Dominated N hβ n a b c t)
    (hq : 0 ≤ q) (ht : t ≤ q^n) : Separated N hβ a b c q := by
  let T := transfer N (axes a b c) hβ
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, hi, fun j hj => ?_⟩
  rw [← div_le_iff₀ hi]
  apply (pow_le_pow_iff_left₀ (div_nonneg (T.nonneg j) hi.le) hq (NeZero.ne n)).mp
  exact (T.excitation_mode hi (NeZero.pos n) hj).trans (he.trans ht)

/-- The bound covers all integer sides between two consecutive dyadic
spatial scales. It also permits three independently chosen lengths. -/
theorem Dominated.fill (h : Dominated N hβ n (2*n) (2*n) (2*n) (0.031*t))
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 2*n ≤ a) (ha' : a ≤ 4*n)
    (hb : 2*n ≤ b) (hb' : b ≤ 4*n) (hc : 2*n ≤ c) (hc' : c ≤ 4*n) :
    Dominated N hβ n a b c (0.45*t) := by
  have h1 : Slope 1 2 0.031 0.0653 := by norm_num [Slope, twoMode]
  have h2 : Slope 1 2 0.0653 0.1472 := by norm_num [Slope, twoMode]
  have h3 : Slope 1 2 0.1472 0.45 := by norm_num [Slope, twoMode]
  have h4 := h.side_scaled (by decide) (by decide) ha (by omega) ht ht' h1
  have h5 := h4.side_scaled (by decide) (by decide) hb (by omega) ht ht' h2
  exact h5.side_scaled (by decide) (by decide) hc (by omega) ht ht' h3

/-- Two fractional changes suffice to retain the same amplitude with
twice the exponent. -/
theorem Dominated.double
    (h : Dominated N hβ (2*u) (2*(2*u)) (2*(2*u)) (2*(2*u)) (base*q^(2*u)))
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Dominated N hβ (2*(2*u)) (2*(2*(2*u))) (2*(2*(2*u))) (2*(2*(2*u))) (base*q^(2*(2*u))) := by
  have h1 : Slope 2 3 base 0.030790 := by norm_num [Slope, twoMode, base]
  have h2 : Slope 2 3 0.030790 0.047731 := by norm_num [Slope, twoMode]
  have h3 : Slope 2 3 0.047731 0.075497 := by norm_num [Slope, twoMode]
  have h4 : Slope 3 4 0.020745 0.028163 := by norm_num [Slope, twoMode]
  have h5 : Slope 3 4 0.028163 0.038495 := by norm_num [Slope, twoMode]
  have h6 : Slope 3 4 0.038495 0.053137 := by norm_num [Slope, twoMode]
  have hm := h.grow (m := 3*u) (y := 0.020745) (by decide) (by decide)
    (by omega) (by ring) hq hq' h1 h2 h3 (by norm_num) (by norm_num)
  exact hm.grow (by decide) (by decide) (by omega) (by ring)
    hq hq' h4 h5 h6 (by norm_num [base]) (by norm_num [base])

/-- The cube notation retains the spatial and time periods in
the type of the statement. -/
def Seed (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n] (q : ℝ) : Prop :=
  Dominated N hβ n (2*n) (2*n) (2*n) (base*q^n)

theorem Seed.congr (h : Seed N hβ n q) (he : n = a) : Seed N hβ a q := by
  subst a
  exact h

theorem Seed.all (h : Seed N hβ (2*u) q) (hq : 0 ≤ q) (hq' : q ≤ 1) (j : ℕ) :
    Seed N hβ (2*(2^j*u)) q := by
  induction j with
  | zero => simpa using h
  | succ j hj =>
    have h' : Seed N hβ (2*(2*(2^j*u))) q := Dominated.double hj hq hq'
    exact h'.congr (by rw [pow_succ', Nat.mul_assoc 2 (2^j)])

theorem Seed.anchor (h : Seed N hβ (2*u) q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hL : 2*(2*u) ≤ L) : Anchor N hβ L q := by
  have hu := NeZero.pos (2*(2*u))
  have hone : 1 ≤ L/(2*(2*u)) := (Nat.le_div_iff_mul_le hu).mpr (by simpa using hL)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hone (by decide : 1 < (2:ℕ))
  let p := 2*(2^j*u)
  have h1 : 2*p ≤ L := by
    rw [show 2*p = 2^j*(2*(2*u)) by unfold p; ring]
    exact (Nat.le_div_iff_mul_le hu).mp hj
  have h2 : L ≤ 4*p := by
    rw [show 4*p = 2^(j+1)*(2*(2*u)) by unfold p; rw [pow_succ]; ring]
    exact ((Nat.div_lt_iff_lt_mul hu).mp hj').le
  have hs : Dominated N hβ p (2*p) (2*p) (2*p) (base*q^p) := h.all hq hq' j
  have ht := pow_nonneg hq p
  have he := hs.mono (mul_le_mul_of_nonneg_right (by norm_num [base] : base ≤ 0.031) ht)
  have hf := he.fill ht (pow_le_one₀ hq hq') h1 h2 h1 h2 h1 h2
  exact ⟨p, NeZero.pos _, h1, hf.mono (mul_le_mul_of_nonneg_right (by norm_num) ht)⟩

theorem Anchor.separated (h : Anchor N hβ L q) (hq : 0 ≤ q) : Separated N hβ L L L q := by
  obtain ⟨p, hp, _, hf⟩ := h
  let : NeZero p := ⟨hp.ne'⟩
  exact hf.separated hq (mul_le_of_le_one_left (pow_nonneg hq p) (by norm_num))

/-- The moment estimate for a time extent at least the spatial
side has no volume factor and requires no loss of rate. -/
theorem Anchor.long (h : Anchor N hβ L q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hn : L ≤ n) : ratio N β n L L L - 1 ≤ q^n := by
  obtain ⟨p, hp, hL, hf⟩ := h
  let : NeZero p := ⟨hp.ne'⟩
  have hpow : (0.6*q^p)^n ≤ (0.36*q^n)^p := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p n]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
    rw [show (0.36:ℝ) = 0.6^2 by norm_num, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hL.trans hn)
  have ht := hf.time hp (by omega : p ≤ n) (Nat.mul_comm n p)
    (by positivity : 0 ≤ (0.36:ℝ)*q^n) hpow
  obtain ⟨i, hi, hsmall⟩ := ht
  let T := transfer N (axes L L L) hβ
  have hd := T.excitation_defect hi (NeZero.pos n)
  have hs := pow_le_pow_left₀
    (add_nonneg zero_le_one (T.excitation_nonneg hi (NeZero.pos n)))
    (add_le_add (le_refl 1) hsmall) 2
  have hb := mul_nonneg (add_nonneg zero_le_one (T.defect_nonneg (NeZero.pos n)))
    (T.excitation_nonneg hi (NeZero.pos (2*n)))
  have hq2 := mul_le_of_le_one_right (pow_nonneg hq n) (pow_le_one₀ hq hq' (n := n))
  rw [← to_ratio N n L L L hβ]
  change T.defect n ≤ q^n
  linarith only [hd, hs, hb, hq2, pow_nonneg hq n]

/-- A scalar excess at most four percent at *one* even time gives the
same separated spectrum on every larger spatial cube. -/
theorem even_seed (hβ : 0 ≤ β)
    (h : ratio N β (2*u) (2*(2*u)) (2*(2*u)) (2*(2*u)) ≤ 1.04)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : 0.996 ≤ q^(2*u))
    (hL : 2*(2*u) ≤ L) : Anchor N hβ L q := by
  have hs := select hβ (by norm_num : (0.020019:ℝ) < 1)
    (h.trans (by norm_num [twoMode]))
  have hb : Seed N hβ (2*u) q := hs.mono (by unfold base; linarith only [ht])
  exact hb.anchor hq hq' hL

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
