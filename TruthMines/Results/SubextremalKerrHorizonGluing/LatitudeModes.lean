module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeReduction

/-!
# No regular separated solutions at any even azimuthal frequency
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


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

end TruthMines.SubextremalKerrHorizonGluing.Latitude
