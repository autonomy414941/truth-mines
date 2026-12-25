module

public import TruthMines.Results.Autoconvolution.Penalty

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

open Finset (range)

variable {u v : ℕ → ℝ → ℝ} {n : ℕ}

private lemma sum_mixed (F : Family f d M n u v) (P : Profile p d M f) (x : ℝ) :
    ∑ i ∈ range n, conv (fun t => u i t + v i t) f x ^ 2 ≤ 32*d*M^3 := by
  let w (i : ℕ) (t : ℝ) := u i t + v i t
  have hw (i : ℕ) : Good (w i) := (F.pairs i).gu.add (F.pairs i).gv
  have hm := P.hM
  have hd := P.hd
  have im (i : ℕ) (_ : i ∈ range n) := (hw i).pair P.prob.sq x
  have hb : ∑ i ∈ range n, conv (w i) (fun t => f t ^ 2) x ≤ 4*M*M := by
    unfold conv
    rw [← integral_finsetSum _ im]
    have eq : (∫ t, 4*M*f (x-t)^2) = 4*M*M := by
      rw [integral_const_mul, integral_sub_left_eq_self (fun t => f t ^ 2) volume x, P.norm]
    rw [← eq]
    apply integral_mono (integrable_finsetSum _ im) ((P.prob.sq.int.comp_sub_left x).const_mul _)
    intro t
    change (∑ i ∈ range n, w i t * f (x-t)^2) ≤ 4*M * f (x-t)^2
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (F.cap t) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ range n, 8*d*M * conv (w i) (fun t => f t ^ 2) x := by
      apply Finset.sum_le_sum
      intro i _
      have h := F.pairs i
      apply conv_sq_point (hw i) P.prob.toGood h.ng P.prob.nn (by positivity)
      change (∫ t, u i t + v i t) ≤ 8*d*M
      rw [h.weight]
      linarith only [h.small]
    _ ≤ 8*d*M * (4*M*M) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Uniform peak bound. The same-side self convolutions of different positive
cells have disjoint supports. For the other term, apply Cauchy–Schwarz before
summing the unsigned amplitudes. -/
lemma Family.peaks (F : Family f d M n u v) (P : Profile p d M f) (x : ℝ) :
    ∑ i ∈ range n, penalty p M f (u i) (v i) x ≤ 8*totalC p*d*M^3 := by
  have hm := P.hM
  have hd := P.hd
  have hb : ∑ i ∈ range n, (selfConv (u i) x + selfConv (v i) x) ≤ 4*d*M * (4*M) := by
    apply (Finset.sum_le_sum (fun i _ => (F.pairs i).outer x)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (F.cap (x/2)) (by positivity)
  unfold penalty totalC
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hb (mul_pos (outerC_pos P.hp) hm).le,
    mul_le_mul_of_nonneg_left (sum_mixed F P x) (mixC_pos P.hp).le]

def fee (p M : ℝ) (f u v : ℝ → ℝ) :=
  ∫ x, selfConv f x ^ (p-2) * penalty p M f u v x

/-- Below the cut, save the factor ε^(p−2). Above the cut, absorb the
extra power using the known p-th moment of G. -/
private lemma split_weight {a z B L : ℝ} (hp : 2 < p)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hu : z ≤ B) (hL : 0 < L) :
    a ^ (p-2) * z ≤ L ^ (p-2) * z + (B/L^2) * a^p := by
  rcases le_total a L with h|h
  · have hb := hz.trans hu
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha h (by linarith)) hz) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  calc
    _ ≤ a ^ (p-2) * (B/L^2 * a^2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ha _)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul hu (pow_le_pow_left₀ hL.le h _) (sq_nonneg _) (hz.trans hu)
    _ = _ := by rw [mul_left_comm, rp_two hp ha]

lemma Family.fees (F : Family f d M n u v) (P : Profile p d M f) {e : ℝ} (he : 0 < e) :
    ∑ i ∈ range n, fee p M f (u i) (v i) ≤
      (e*M) ^ (p-2) * (totalC p * M * ∑ i ∈ range n, (∫ t, u i t)^2) +
      (8*totalC p*d*M^3/(e*M)^2) * energy p f := by
  have hp := P.hp
  have hm := P.hM
  let Z (i : ℕ) := penalty p M f (u i) (v i)
  have ig (i : ℕ) : Good (Z i) := (F.pairs i).good P.prob.toGood p
  have iw := P.prob.self.rp P.prob.sc (by linarith : 0 < p-2)
  have iz (i : ℕ) (_ : i ∈ range n) := (ig i).int
  have ie (i : ℕ) (_ : i ∈ range n) := (iw.mul (ig i)).int
  let B := 8*totalC p*d*M^3
  calc
    _ ≤ ∫ x, (e*M) ^ (p-2) * (∑ i ∈ range n, Z i x) + (B/(e*M)^2)*selfConv f x^p := by
      unfold fee
      rw [← integral_finsetSum _ ie]
      apply integral_mono (integrable_finsetSum _ ie)
        (addInt ((integrable_finsetSum _ iz).const_mul _) ((P.prob.powInt (by linarith : 0 < p)).const_mul _))
      intro x
      dsimp only
      rw [← Finset.mul_sum]
      exact split_weight hp (P.prob.sc x) (Finset.sum_nonneg
        (fun i _ => (F.pairs i).nonneg hp hm f x)) (F.peaks P x) (by positivity)
    _ ≤ _ := by
      rw [integral_add ((integrable_finsetSum _ iz).const_mul _)
        ((P.prob.powInt (by linarith : 0 < p)).const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum _ iz, Finset.mul_sum (range n) _ (totalC p * M)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := range n) (fun i _ => (F.pairs i).integral P))
          (show 0 ≤ (e*M) ^ (p-2) by positivity)) _

end TruthMines.Results.Autoconvolution
