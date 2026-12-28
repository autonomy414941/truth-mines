module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEulerAlgebra

/-!
# The common kernel argument for both moments
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Latitude

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ## Cancelling the pole powers in the two fourth-order equations -/

lemma Equation.single {b m δ s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ)
    (hm : m = -s*(2*k+2)) {f g : A}
    (eq : Equation b m δ (heavy s k * f) (heavy (-s) k * g)) :
    E4 s s (2*k) (2*k+2) (frame b m δ * f) =
      -link b m δ * (frame (-b) (-m) δ * g) := by
  have ht := (polar_weights hs k hm).apply_four eq
  rw [single_fourth] at ht
  exact cancel_section (fun z => by rw [map_pow]; exact pow_ne_zero _ (pole_nonzero hs z)) ht

lemma Equation.split {b δ s : ℝ} (hs : s = 1 ∨ s = -1)
    {f g : A} (eq : Equation b 0 δ (radial*f) (radial*g)) :
    E4 s (-s) 2 0 (frame b 0 δ * f) =
      -link b 0 δ * (frame (-b) 0 δ * g) := by
  have ht := clamped_weights.apply_four eq
  rw [split_fourth hs, one_mul, neg_zero] at ht
  exact ht

lemma system_of_equations {b m δ s t : ℝ} {n p : ℕ} {f g : Fn} (hf : Regular f) (hg : Regular g)
    (h₁ : E4 s (-1) n p (frame b m δ * restrict f hf) =
      -link b m δ * (frame (-b) (-m) δ * restrict g hg))
    (h₂ : E4 t 1 n p (frame (-b) (-m) δ * restrict g hg) =
      -link (-b) (-m) δ * (frame b m δ * restrict f hf)) :
    System b m δ s t n p (rotate b m δ f) (rotate (-b) (-m) δ g) := by
  rw [← rotate_restrict, ← rotate_restrict, E4_restrict] at h₁ h₂
  intro z hz
  constructor
  · simpa using congrArg (ev ⟨z,hz⟩) h₁
  · simpa only [map_mul, map_neg, ev_restrict, link_neg] using congrArg (ev ⟨z,hz⟩) h₂

lemma restrict_zero {f : Fn} (hf : Regular f) (h₀ : ∀ z ∈ inside, f z = 0) :
    restrict f hf = 0 := by
  apply ext
  intro z
  rw [ev_restrict, map_zero]
  exact h₀ _ z.property

theorem polar_zero {b δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2))
    (k : ℕ) {f g : Fn} (hf : Regular f) (hg : Regular g)
    (eq : PairEquation b (2*k+2) δ (heavy (-1) k * restrict f hf) (heavy 1 k * restrict g hg)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  have h₁ := Equation.single (b := b) (m := 2*k+2) (δ := δ) (s := -1)
    (f := restrict f hf) (g := restrict g hg) (Or.inr rfl) k (by ring)
      (by simpa only [neg_neg] using eq.plus)
  have h₂ := Equation.single (s := 1) (Or.inl rfl) k (by ring : -(2*(k:ℝ)+2) = -1*(2*k+2)) eq.minus
  rw [neg_neg, neg_neg] at h₂
  have he := system_of_equations hf hg h₁ h₂
  have hz := positive_frequency hb (n := 2*k) hδ (even_two_mul k)
    (rotate_regular hf b (2*k+2) δ) (rotate_regular hg (-b) (-(2*k+2)) δ)
    (by simpa using he)
  exact fun z h => ⟨rotate_zero (hz z h).1, rotate_zero (hz z h).2⟩

theorem clamped_zero {b δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2))
    {f g : Fn} (hf : Regular f) (hg : Regular g)
    (eq : PairEquation b 0 δ (radial*restrict f hf) (radial*restrict g hg)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  have h₁ := eq.plus.split (Or.inl rfl)
  have h₂ := Equation.split (b := -b) (δ := δ) (s := -1) (f := restrict g hg)
    (g := restrict f hf) (Or.inr rfl) (by simpa using eq.minus)
  have he := system_of_equations (b := b) (m := 0) (δ := δ) (s := 1) (t := -1)
    (n := 2) (p := 0) hf hg (by simpa using h₁) (by simpa using h₂)
  have hz := zero_frequency hb hδ (rotate_regular hf _ _ _) (rotate_regular hg _ _ _) he
  exact fun z h => ⟨rotate_zero (hz z h).1, rotate_zero (hz z h).2⟩

/-! ## No regular separated solutions at any even azimuthal frequency -/

/-- The two pole factors use the same oriented axes as the cylindrical chart. -/
def weight (k : ℤ) : A := (1-Z)^(k+1).natAbs * (1+Z)^(k-1).natAbs

lemma weight_neg (k : ℤ) :
    weight (-k) = (1-Z)^(k-1).natAbs * (1+Z)^(k+1).natAbs := by
  rw [weight, show -k+1 = -(k-1) by ring, show -k-1 = -(k+1) by ring,
    Int.natAbs_neg, Int.natAbs_neg]

lemma weight_zero : weight 0 = radial := by
  change (1-Z)^1 * (1+Z)^1 = _
  unfold radial
  ring

lemma weight_pos (k : ℕ) :
    weight (k+1) = heavy (-1) k * C ((-1:ℂ)^(k+2)) := by
  have h₁ : ((k:ℤ)+1+1).natAbs = k+2 := by omega
  have h₂ : ((k:ℤ)+1-1).natAbs = k := by omega
  rw [weight, h₁, h₂, heavy, map_pow, ← mul_right_comm, ← mul_pow]
  simp only [pole, Complex.ofReal_neg, Complex.ofReal_one, map_neg, map_one, neg_neg]
  rw [show (-1+Z)* -1 = 1-Z by ring]

lemma weight_neg_pos (k : ℕ) :
    weight (-(k+1)) = heavy 1 k * C ((-1:ℂ)^k) := by
  have h₁ : ((k:ℤ)+1+1).natAbs = k+2 := by omega
  have h₂ : ((k:ℤ)+1-1).natAbs = k := by omega
  rw [weight_neg, h₁, h₂, heavy, map_pow, mul_assoc, ← mul_pow]
  simp only [pole, Complex.ofReal_neg, Complex.ofReal_one, map_neg, map_one]
  rw [show (-1+Z)* -1 = 1-Z by ring, mul_comm]

lemma sign_regular {f : Fn} (hf : Regular f) (n : ℕ) :
    Regular (fun z => (-1:ℂ)^n*f z) := contDiffOn_const.mul hf

lemma sign_restrict {f : Fn} (hf : Regular f) (n : ℕ) :
    C ((-1:ℂ)^n) * restrict f hf =
      restrict (fun z => (-1:ℂ)^n * f z) (sign_regular hf n) := by
  apply ext
  intro z
  simp

theorem natural_zero {b δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2))
    (k : ℕ) {f g : Fn} (hf : Regular f) (hg : Regular g)
    (eq : PairEquation b (2*((k:ℤ) : ℝ)) δ
      (weight k * restrict f hf) (weight (-(k:ℤ)) * restrict g hg)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, Int.cast_zero, neg_zero, mul_zero, weight_zero] at eq
    exact clamped_zero hb hδ hf hg eq
  | succ k =>
    rw [Nat.cast_succ, weight_pos, weight_neg_pos, mul_assoc, mul_assoc,
      sign_restrict, sign_restrict] at eq
    have hh := polar_zero hb hδ k (sign_regular hf (k+2)) (sign_regular hg k)
      (by convert eq using 1; push_cast; ring)
    intro z hz
    simpa using hh z hz

theorem even_zero {b δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2))
    (k : ℤ) {f g : Fn} (hf : Regular f) (hg : Regular g)
    (eq : PairEquation b (2*k) δ (weight k * restrict f hf) (weight (-k) * restrict g hg)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  rcases le_total 0 k with hk | hk
  · have he : k = (k.toNat : ℤ) := by omega
    rw [he] at eq
    exact natural_zero hb hδ _ hf hg eq
  · have he : -k = ((-k).toNat : ℤ) := by omega
    have ht := natural_zero (b := -b) (by simpa using hb) (by simpa using hδ) (-k).toNat hg hf
      (by rw [← he, neg_neg]; simpa only [Int.cast_neg, mul_neg] using eq.swap)
    exact fun z hz => (ht z hz).symm

/-! ## The two smooth latitude kernels, including zero and both signs of the mode -/

/-- Spin-two and spin-zero amplitudes of the incident data. -/
def amplitude (k : ℤ) (f : Fn) (hf : Regular f) := weight k * restrict f hf
def lapseAmplitude (k : ℤ) (w : Fn) (hw : Regular w) := radial ^ k.natAbs * restrict w hw

theorem second_moment_kernel {b : ℝ} (hb : |b| < 1) (k : ℤ)
    {f g : Fn} (hf : Regular f) (hg : Regular g)
    (eq : PairEquation b (2*k) (1-b^2) (amplitude k f hf) (amplitude (-k) g hg)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 :=
  even_zero hb ⟨by nlinarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2], le_rfl⟩ k hf hg eq

theorem first_moment_kernel {b : ℝ} (hb : |b| < 1) (k : ℤ)
    {f g w : Fn} (hf : Regular f) (hg : Regular g) (hw : Regular w)
    (eq : FirstMoment b (2*k) (amplitude k f hf) (amplitude (-k) g hg)
      (lapseAmplitude k w hw)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 ∧ w z = 0 := by
  have hδ : halfGap b ∈ Icc 0 (1-b^2) := by
    unfold halfGap
    constructor <;> nlinarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]
  have hs := even_zero hb hδ k hf hg eq.reduce
  have ha : amplitude k f hf = 0 := by
    rw [amplitude, restrict_zero hf (fun z hz => (hs z hz).1), mul_zero]
  have hg' : amplitude (-k) g hg = 0 := by
    rw [amplitude, restrict_zero hg (fun z hz => (hs z hz).2), mul_zero]
  have hw' := eq.lapse hb ha hg'
  intro z hz
  refine ⟨(hs z hz).1, (hs z hz).2, ?_⟩
  have he := congrArg (ev ⟨z,hz⟩) hw'
  rw [lapseAmplitude, map_mul, map_pow, ev_restrict, map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (radial_ne _))

end TruthMines.SubextremalKerrHorizonGluing.Latitude
