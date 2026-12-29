module

public import TruthMines.Results.SpherePackingArc.Schur
public import TruthMines.Results.SpherePackingArc.Waves

/-!
# Two endpoint estimates for the Gram sum

The difference and midpoint Gaussians factor exactly into a residual
Gaussian on differences and a geometric mean on the two endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mid (X : ι → E) (a : ι × ι) : E := (1/2 : ℝ) • (X a.1 + X a.2)

private lemma split (D t : ℝ) (p q : E) :
    gauss (D/4) (p-q) * gauss t ((1/2 : ℝ) • (p+q)) ≤
    gauss ((D-t)/4) (p-q) * ((gauss t p + gauss t q) / 2) := by
  calc
    _ = gauss ((D-t)/4) (p-q) * (gauss (t/2) p * gauss (t/2) q) := by
      unfold gauss
      simp only [← Real.exp_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        norm_add_sq_real, norm_sub_sq_real]
      congr 1
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (gauss_pos _ _).le
      have H := sq_nonneg (gauss (t/2) p - gauss (t/2) q)
      rw [sub_sq, gauss_sq, gauss_sq, show 2 * (t/2) = t by ring] at H
      linarith

omit [Fintype ι] in
private lemma split_pair (X : ι → E) (l D t : ℝ) (a b : ι × ι) :
    coeff X l a * coeff X l b *
      (gauss (D/4) (diff X a - diff X b) * gauss t (mid X a - mid X b)) ≤
    (endpoint X l ((D-t)/4) t a b + endpoint X l ((D-t)/4) t a.swap b.swap) / 2 := by
  have hv : diff X a - diff X b = (X a.1 - X b.1) - (X a.2 - X b.2) := by
    unfold diff
    abel
  have hu : mid X a - mid X b =
      (1/2 : ℝ) • ((X a.1 - X b.1) + (X a.2 - X b.2)) := by
    unfold mid
    rw [← smul_sub]
    congr 1
    abel
  have hn (i : ι × ι) : diff X i.swap = -diff X i := neg_sub _ _ |>.symm
  have hc (i : ι × ι) : coeff X l i.swap = coeff X l i := by
    rw [coeff, hn, gauss_neg, coeff]
  have hdiff : diff X a.swap - diff X b.swap = -(diff X a - diff X b) := by
    rw [hn, hn]
    abel
  unfold endpoint
  rw [hc, hc, hdiff, gauss_neg, hv, hu]
  refine (mul_le_mul_of_nonneg_left (split D t _ _)
    (mul_pos (show 0 < coeff X l a from gauss_pos _ _)
      (show 0 < coeff X l b from gauss_pos _ _)).le).trans ?_
  simp only [Prod.fst_swap]
  exact le_of_eq (by ring)

private lemma both_endpoints (X : ι → E) (l D t : ℝ) :
    (∑ a, ∑ b, coeff X l a * coeff X l b *
      (gauss (D/4) (diff X a - diff X b) * gauss t (mid X a - mid X b))) ≤
    ∑ a, ∑ b, endpoint X l ((D-t)/4) t a b := by
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    split_pair X l D t a b).trans ?_
  let f := endpoint X l ((D-t)/4) t
  have hs : (∑ a : ι × ι, ∑ b : ι × ι, f a.swap b.swap) = ∑ a, ∑ b, f a b := by
    refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun a => ?_
    exact Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun b => rfl
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
  change ((∑ a, ∑ b, f a b) + ∑ a : ι × ι, ∑ b : ι × ι, f a.swap b.swap) / 2 ≤ _
  rw [hs]
  exact le_of_eq (by dsimp [f]; ring)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : ℕ} {l D : ℝ}

lemma diff_wave_bound (X : ι → E) (hd : Module.finrank ℝ E = 2*m)
    (hD : 10 ≤ D) (hl : 0 < l) (hl' : l ≤ 1) :
    (∫ w, ‖wave D (diff X) (mid X) (coeff X l) w‖ ^ 2) ≤
      8 * control X m ^ 3 * Fintype.card ι * l⁻¹ ^ m := by
  have hD0 : 0 < D := by linarith
  have hM := control_pos X m
  have h1 : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc : 2 ≤ (D-D⁻¹)/4 := by linarith
  have hu : D⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) h1
  have hv : 1 ≤ l⁻¹ ^ m := one_le_pow₀ ((one_le_inv₀ hl).mpr hl')
  have hw : ∀ a, 0 ≤ coeff X l a := fun _ => (gauss_pos _ _).le
  refine (wave_sq_le hd hD0 _ _ hw).trans ?_
  refine (mul_le_mul_of_nonneg_left ((both_endpoints X l D D⁻¹).trans
    (endpoint_le X m hc hl (inv_pos.mpr hD0))) (by positivity)).trans ?_
  rw [inv_inv]
  have he : D⁻¹ ^ m * (1 + D ^ m) ≤ 2 := by
    rw [mul_add, mul_one, inv_pow, inv_mul_cancel₀ (by positivity)]
    rw [inv_pow] at hu
    linarith
  calc
    _ = 2 * control X m ^ 3 * Fintype.card ι * (D⁻¹ ^ m * (1 + D ^ m)) * (1 + l⁻¹ ^ m) := by ring
    _ ≤ 2 * control X m ^ 3 * Fintype.card ι * 2 * (2 * l⁻¹ ^ m) := by
      gcongr
      linarith
    _ = _ := by ring

lemma point_wave_bound (X : ι → E) (hd : Module.finrank ℝ E = 2*m)
    (hl : 0 < l) (hl' : l ≤ 1) :
    (∫ w, ‖wave l (fun _ => 0) X (fun _ => 1) w‖ ^ 2) ≤
      2 * control X m * Fintype.card ι * l⁻¹ ^ m := by
  have hM := control_pos X m
  have h := wave_sq_le hd hl (fun _ => 0) X (p := fun _ => 1) (fun _ => zero_le_one)
  have hg : gauss (l/4) (0 : E) = 1 := by simp [gauss]
  simp only [sub_self, hg, one_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (energy_one_le X m (inv_pos.mpr hl)) (by positivity)).trans ?_)
  rw [inv_inv]
  have hu := pow_le_one₀ hl.le hl' (n := m)
  calc
    _ ≤ l⁻¹ ^ m * (control X m * 2 * Fintype.card ι) := by gcongr; linarith
    _ = _ := by ring

end SpherePackingArc
