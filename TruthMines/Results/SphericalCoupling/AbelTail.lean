module

public import TruthMines.Results.SphericalCoupling.Weights
public import TruthMines.Results.WeakSlicing.Abel

/-!
# Decay of a translated Abel difference
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.WeakSlicing

namespace Abel

private lemma truncate {F : ℝ → ℝ} (hf : Continuous F)
    {l L : ℝ} (hl : 0 ≤ l) (hL : 0 ≤ L)
    (ha : ∀ t, t ≤ l^2 → F t = 0) (hb : ∀ t, L^2 < t → F t = 0) :
    (∫ x : ℝ, F (x^2)) = 2 * ∫ x in l..L, F (x^2) := by
  have hc : Continuous (fun x : ℝ => F (x^2)) := by fun_prop
  have he : (∫ x in (0:ℝ)..l, F (x^2)) = 0 := by
    rw [intervalIntegral.integral_of_le hl]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      ha _ (pow_le_pow_left₀ hx.1.le hx.2 _)
  rw [even_reduce F hL hb,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (0:ℝ) l) (hc.intervalIntegrable l L),he,zero_add]

private lemma endpoint_error {T h : ℝ} (ht : 18 < T) (hh : 0 < h) (hu : h ≤ 1) :
    ((T+8 - √(h+(T+8)^2)) - (T-8 - √(h+(T-8)^2))) * (1+T)^2 ≤ 33*h := by
  let l := T-8
  let L := T+8
  let v := √(h+l^2)
  let w := √(h+L^2)
  have hl : 0 < l := by unfold l; linarith
  have hL : 0 < L := by unfold L; linarith
  have hv : l ≤ v := le_sqrt_of_sq_le (by linarith)
  have hw : L ≤ w := le_sqrt_of_sq_le (by linarith)
  have ha : w ≤ L+1 := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have he : L + w - (l+v) ≤ 33 := by unfold l L at *; linarith
  have hm : 1+T ≤ l+v := by unfold l at *; linarith
  have hn : 1+T ≤ L+w := by unfold L at *; linarith
  have hx : (v-l)*(v+l) = h := by nlinarith [show v^2 = h+l^2 from sq_sqrt (by positivity)]
  have hy : (w-L)*(w+L) = h := by nlinarith [show w^2 = h+L^2 from sq_sqrt (by positivity)]
  have hp : (1+T)^2 ≤ (v+l)*(w+L) := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  change ((L-w) - (l-v)) * (1+T)^2 ≤ _
  rcases le_total ((L-w) - (l-v)) 0 with hz|hz
  · exact (mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg _)).trans (by positivity)
  refine (mul_le_mul_of_nonneg_left hp hz).trans ?_
  calc
    _ = (v-l)*(v+l)*(w+L) - (w-L)*(w+L)*(v+l) := by ring
    _ = (L+w-(l+v))*h := by rw [hx,hy]; ring
    _ ≤ _ := by gcongr

lemma tail {T h M : ℝ} (ht : 18 < T) (hh : 0 < h) (hu : h ≤ 1) (hm : 0 ≤ M)
    {F : ℝ → ℝ} (hf : Continuous F) (hb : ∀ t, 0 ≤ t → |F t| ≤ M)
    (ha : ∀ t, t ≤ h+(T-8)^2 → F t = 0) (hd : ∀ t, (T+8)^2 < t → F t = 0) :
    |(∫ x : ℝ, F (x^2)) - (∫ x : ℝ, F (h+x^2))| * (1+T)^2 ≤ 66*h*M := by
  rw [truncate hf (sqrt_nonneg (h+(T-8)^2)) (sqrt_nonneg (h+(T+8)^2))
      (by rw [sq_sqrt (by positivity)]; exact ha)
      (by rw [sq_sqrt (by positivity)]; exact fun t ht => hd _ (by linarith)),
    truncate (F := fun u => F (h+u)) (by fun_prop)
      (show 0 ≤ T-8 by linarith) (show 0 ≤ T+8 by linarith)
      (fun t ht => ha _ (by linarith)) (fun t ht => hd _ (by linarith)),
    abs_sub_comm,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := jacobian_error hh (by linarith : T-8 ≤ T+8) hf hb
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (endpoint_error ht hh hu) hm]

theorem weighted {t h M : ℝ} (hh : 0 < h) (hu : h ≤ 1) (hm : 0 ≤ M)
    {F : ℝ → ℝ} (hf : Continuous F) (hb : ∀ s, 0 ≤ s → |F s| ≤ M)
    (hs : ∀ s, 7 < abs (|t|-√s) → F s = 0) :
    |(∫ x : ℝ, F (x^2)) - (∫ x : ℝ, F (h+x^2))| * spanWeight t ^ 2 ≤ 2000 * √h * M := by
  have hd (s : ℝ) (hz : (|t|+8)^2 < s) : F s = 0 := by
    have := (lt_sqrt (by positivity)).mpr hz
    exact hs s (by linarith [neg_le_abs (|t|-√s)])
  rcases le_or_gt |t| 18 with ht|ht
  · have hw : spanWeight t ^ 2 ≤ 19^2 := pow_le_pow_left₀ (weight_pos t).le
      (by unfold spanWeight; linarith) _
    refine (mul_le_mul (abel_bound hh hm hf hb hd) hw (sq_nonneg _) (by positivity)).trans ?_
    linarith [mul_nonneg (sqrt_nonneg h) hm]
  have ha (s : ℝ) (hz : s ≤ h+(|t|-8)^2) : F s = 0 := by
    have : √s < |t|-7 := (sqrt_lt' (by linarith)).mpr (by nlinarith)
    exact hs s (by linarith [le_abs_self (|t|-√s)])
  refine (tail ht hh hu hm hf hb ha hd).trans ?_
  have : h ≤ √h := le_sqrt_of_sq_le (by nlinarith)
  gcongr
  norm_num


end Abel

end TruthMines.SphericalCoupling
