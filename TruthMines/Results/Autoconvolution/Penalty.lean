module

public import TruthMines.Results.Autoconvolution.Pairs
public import TruthMines.Results.Autoconvolution.Average

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

open Finset (range)

/-- The smoothed near-minimizer. -/
structure Profile (p d M : ℝ) (f : ℝ → ℝ) : Prop where
  hp : 2 < p
  hd : 0 < d
  hM : 0 < M
  prob : Prob f (1+d)
  level : energy p f ≤ base p + d
  norm : (∫ x, f x ^ 2) = M
  center : ∀ x, |x| ≤ d → M ≤ 4 * selfConv f x

def outerC (p : ℝ) : ℝ := p * 4 ^ (p-1)
def mixC (p : ℝ) : ℝ := cost p / 2
def totalC (p : ℝ) : ℝ := 2 * outerC p + 4 * mixC p
def saving (p : ℝ) : ℝ := 2*p * (1/16:ℝ) ^ (p-1)

lemma outerC_pos (hp : 2 < p) : 0 < outerC p :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
lemma mixC_pos (hp : 2 < p) : 0 < mixC p := half_pos (cost_pos hp)
lemma totalC_pos (hp : 2 < p) : 0 < totalC p :=
  add_pos (mul_pos (by norm_num) (outerC_pos hp)) (mul_pos (by norm_num) (mixC_pos hp))
lemma saving_pos (hp : 2 < p) : 0 < saving p :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)

/-- The sum of both positive error terms before the weight G^(p−2). -/
def penalty (p M : ℝ) (f u v : ℝ → ℝ) (x : ℝ) :=
  outerC p * M * (selfConv u x + selfConv v x) +
    mixC p * conv (fun t => u t + v t) f x ^ 2

variable {u v : ℝ → ℝ}

lemma Pair.ng (H : Pair d M u v) (t : ℝ) : 0 ≤ u t + v t := add_nonneg (H.nu _) (H.nv _)

lemma Pair.weight (H : Pair d M u v) :
    (∫ t, u t + v t) = 2 * ∫ t, u t := by
  rw [integral_add H.gu.int H.gv.int, H.equal, two_mul]

lemma Pair.good (H : Pair d M u v) (hf : Good f) (p : ℝ) :
    Good (penalty p M f u v) :=
  ((H.gu.self.add H.gv.self).scale _).add (((H.gu.add H.gv).convolve hf).sq.scale _)

lemma Pair.nonneg (H : Pair d M u v) (hp : 2 < p) (hM : 0 < M) (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ penalty p M f u v x :=
  add_nonneg (mul_nonneg (mul_pos (outerC_pos hp) hM).le
    (add_nonneg (conv_nonneg H.nu H.nu x) (conv_nonneg H.nv H.nv x)))
    (mul_nonneg (mixC_pos hp).le (sq_nonneg _))

private lemma sharp_sq (hf : Good f) (hg : Good g)
    (nf : ∀ t, 0 ≤ f t) (ng : ∀ t, 0 ≤ g t) :
    (∫ x, conv f g x ^ 2) ≤ (∫ t, f t)^2 * ∫ t, g t ^ 2 := by
  rcases (integral_nonneg (μ := volume) (f := f) nf).eq_or_lt with he|he
  · have hh : f =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg (f := f) nf hf.int).mp he.symm
    have hz (x : ℝ) : conv f g x = 0 := by
      unfold conv
      apply integral_eq_zero_of_ae
      filter_upwards [hh] with t ht
      simp [ht]
    simp [hz, ← he]
  exact conv_sq_mass hf hg nf ng he le_rfl

lemma Pair.integral (H : Pair d M u v) (P : Profile p d M f) :
    (∫ x, penalty p M f u v x) ≤ totalC p * M * (∫ t, u t)^2 := by
  have E := sharp_sq (H.gu.add H.gv) P.prob.toGood H.ng P.prob.nn
  rw [P.norm, H.weight] at E
  have i₁ := H.gu.self.add H.gv.self
  have i₂ := ((H.gu.add H.gv).convolve P.prob.toGood).sq
  unfold penalty
  rw [integral_add (i₁.int.const_mul _) (i₂.int.const_mul _), integral_const_mul,
    integral_const_mul, integral_add H.gu.self.int H.gv.self.int, selfConv, selfConv,
    conv_mass H.gu H.gu, conv_mass H.gv H.gv, H.equal]
  unfold totalC
  linarith only [mul_le_mul_of_nonneg_left E (mixC_pos P.hp).le]

end TruthMines.Results.Autoconvolution
