module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Irrelevant perturbations of a magnetic determinant

The mass identity lives in a traced ring. It applies to matrix-valued
magnetic symbols truncated at fixed magnetic order. The bound on the
remaining mass term is an analytic input. A separate accounting lemma
tracks a change of inverse-coupling coordinate through a nonlinear step.
-/

@[expose] public section
namespace MagneticResponse
noncomputable section

section Trace
variable {S : Type*} [Ring S]

/-- The gauge generator and its adjoint may be embedded as square
blocks. The path varies both link and site coordinates. -/
def variation (H J K A B W : S) : S :=
  B*H + H*A - A*J*K - J*K*B + J*W*K

/-- Ward relations move the regulated inverse across the insertion. -/
theorem ward (G H J K R M Q : S)
    (hl : G*(H+J*K+M)=1) (hr : (H+J*K+M)*G=1)
    (ql : Q*(K*J+M)=1) (qr : (K*J+M)*Q=1)
    (hJM : M*J = J*M) (hMK : K*M = M*K)
    (hj : H*J=0) (hk : K*H=0) (hjR : R*J=0) (hkR : K*R=0) :
    G*R*G*J = 0 ∧ K*(G*R*G) = 0 := by
  have h1 : (H+J*K+M)*J=J*(K*J+M) := by
    rw [add_mul, add_mul, hj, zero_add, hJM, mul_assoc J K J, mul_add]
  have h2 : K*(H+J*K+M)=(K*J+M)*K := by
    rw [mul_add, mul_add, hk, zero_add, hMK, ← mul_assoc K J K, add_mul]
  have h3 : G*J=J*Q := by
    calc
      _ = G*(J*(K*J+M))*Q := by rw [mul_assoc, mul_assoc J, qr, mul_one]
      _ = _ := by rw [← h1, ← mul_assoc G, hl, one_mul]
  have h4 : K*G=Q*K := by
    calc
      _ = Q*((K*J+M)*K)*G := by rw [← mul_assoc Q, ql, one_mul]
      _ = _ := by rw [← h2, mul_assoc, mul_assoc K, hr, mul_one]
  constructor
  · rw [mul_assoc, h3, ← mul_assoc, mul_assoc G R, hjR, mul_zero, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, h4, mul_assoc Q, hkR, mul_zero, zero_mul]

/-- Variation of the trace leaves only two terms with the mass. -/
theorem mass_identity (tr : S →+ ℝ) (cy : ∀ X Y, tr (X*Y)=tr (Y*X))
    (G H J K R M A B W : S)
    (hl : G*(H+J*K+M)=1) (hr : (H+J*K+M)*G=1)
    (hJ : (G*R*G)*J=0) (hK : K*(G*R*G)=0) :
    tr (G*(B*R+R*A) - G*(variation H J K A B W)*G*R) =
      tr (B*M*(G*R*G) + (G*R*G)*M*A) := by
  let C := G*R*G
  have h1 : H*C + M*C = R*G := by
    have ht : (H+J*K+M)*C=R*G := by
      dsimp [C]
      rw [← mul_assoc, ← mul_assoc, hr, one_mul]
    rwa [add_mul, add_mul, mul_assoc J K C, show K*C=0 from hK, mul_zero, add_zero] at ht
  have h2 : C*H + C*M = G*R := by
    have ht : C*(H+J*K+M)=G*R := by
      dsimp [C]
      rw [mul_assoc, hl, mul_one]
    rwa [mul_add, mul_add, ← mul_assoc C J K, show C*J=0 from hJ, zero_mul, add_zero] at ht
  have h3 : tr (G*(variation H J K A B W)*G*R) = tr (variation H J K A B W*C) := by
    rw [mul_assoc _ G R, mul_assoc G, cy G]
    simp only [C, mul_assoc]
  have h4 : tr (variation H J K A B W*C) = tr (B*(H*C))+tr (C*H*A) := by
    have h5 : tr (J*K*B*C)=0 := by
      rw [cy _ C, ← mul_assoc, ← mul_assoc, show C*J=0 from hJ, zero_mul, zero_mul, map_zero]
    unfold variation
    rw [add_mul, sub_mul, sub_mul, add_mul, mul_assoc (J*W) K C, mul_assoc (A*J) K C,
      show K*C=0 from hK, mul_zero, mul_zero, sub_zero, add_zero,
      map_sub, map_add, h5, sub_zero, cy (H*A) C, ← mul_assoc C H A, mul_assoc B H C]
  have h5 : tr (G*(B*R+R*A)) = tr (B*(R*G))+tr (G*R*A) := by
    rw [mul_add, map_add, cy G (B*R), mul_assoc B, ← mul_assoc G]
  rw [map_sub,h3,h4,h5]
  conv_lhs => rw [← h1,← h2,mul_add,add_mul]
  change _ = tr (B*M*C+C*M*A)
  rw [mul_assoc B M, map_add, map_add, map_add]
  ring

end Trace

open Filter Topology Set Real

/-- In four dimensions a fifth-order infrared pole in the differentiated
coefficient costs at most m/4 after angular constants are taken out. -/
theorem radial {R m : ℝ} (hR : 0 ≤ R) (hm : 0 < m) :
    (∫ r in (0:ℝ)..R, m^2 * r^3 / (m+r)^5) ≤ m/4 := by
  let f := fun r : ℝ => m/4*(r/(m+r))^4
  have hd : ∀ r ∈ uIcc (0:ℝ) R, HasDerivAt f (m^2 * r^3 / (m+r)^5) r := by
    intro r hr
    rw [uIcc_of_le hR] at hr
    have a := hr.1
    have h : m+r ≠ 0 := by positivity
    have q := (hasDerivAt_id' r).div ((hasDerivAt_const r m).add (hasDerivAt_id' r)) h
    convert (q.pow 4).const_mul (m/4) using 1
    dsimp
    field_simp
    ring
  have hi : IntervalIntegrable (fun r : ℝ => m^2*r^3/(m+r)^5) MeasureTheory.volume 0 R := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro r hr
    rw [uIcc_of_le hR] at hr
    have a := hr.1
    exact pow_ne_zero _ (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have h : R/(m+R) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  simp only [f, add_zero, zero_div, zero_pow (by decide : 4 ≠ 0), mul_zero, sub_zero]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h)

/-- Fold by 16 and rescale the curvature by 4. The path estimate is
uniform for the coefficient of order two in the field. -/
theorem remove_mass (F F' : ℝ → ℝ → ℝ) (E L L' C : ℝ)
    (hd : ∀ᶠ m in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (F m) (F' m t) (Icc (0:ℝ) 1) t)
    (hb : ∀ᶠ m in 𝓝[>] (0:ℝ), ∀ t ∈ Ico (0:ℝ) 1, ‖F' m t‖ ≤ C*m)
    (h0 : Tendsto (fun m => F m 0) (𝓝[>] (0:ℝ)) (𝓝 (16*L)))
    (h1 : Tendsto (fun m => F m 1) (𝓝[>] (0:ℝ)) (𝓝 (8*E + 16*L'))) :
    E = 2*L - 2*L' := by
  have hr : Tendsto (fun m => C*m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (show Tendsto (fun m : ℝ => m) (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have h : ‖8*E+16*L'-16*L‖ ≤ (0:ℝ) := by
    apply le_of_tendsto_of_tendsto (h1.sub h0).norm hr
    filter_upwards [hd,hb] with m hm hx
    exact norm_image_sub_le_of_norm_deriv_le_segment_01' hm hx
  have hz := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  linarith

/-- Corrected inverse coupling. The finite part c is at tree level.
The second finite part z includes the linear functional on perturbations
and the transient of the two-loop coefficient. -/
def label (b c z : ℝ) := b+2*c+z/b

/-- The two terms charging the unscaled perturbation disappear. Only
the error in transporting that perturbation is charged. -/
theorem relabel {b t c c' k k' L L' P E F a u M H V W : ℝ}
    (hb : 0 < b) (ht : b ≤ 2*t) (hm : |b-t| ≤ M)
    (hstep : t = b-a-2*(c'-c) + (-u+k-k'+2*L-2*P)/b + E/b^2)
    (htrans : 2*L' = 2*P + F/b)
    (he : |E| ≤ V) (hf : |F| ≤ W) (hz : |k'+2*L'| ≤ H) :
    |label t c' (k'+2*L') - label b c (k+2*L) + a + u/b| ≤
      (V+W+2*M*H)/b^2 := by
  have hp : 0 < t := by linarith
  have h₁ : (t-b+a+2*(c'-c) + (u-k+k'-2*L+2*P)/b)=E/b^2 := by
    rw [hstep]
    ring
  have iden : label t c' (k'+2*L') - label b c (k+2*L) + a + u/b =
      (E+F+(k'+2*L')*(b-t)*(b/t))/b^2 := by
    calc
      _ = (t-b+a+2*(c'-c)+(u-k+k'-2*L+2*P)/b) +
          F/b^2 + (k'+2*L')*(b-t)/(b*t) := by
            unfold label
            rw [htrans]
            field_simp
            ring
      _ = _ := by rw [h₁]; field_simp
  rw [iden, abs_div, abs_of_pos (sq_pos_of_pos hb)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (abs_add_le _ _).trans
  apply add_le_add ((abs_add_le _ _).trans (add_le_add he hf))
  rw [abs_mul, abs_mul, abs_of_pos (div_pos hb hp), show 2*M*H = H*M*2 by ring]
  exact mul_le_mul (mul_le_mul hz hm (abs_nonneg _) ((abs_nonneg _).trans hz))
    ((div_le_iff₀ hp).2 ht) (by positivity) (mul_nonneg ((abs_nonneg _).trans hz)
      ((abs_nonneg _).trans hm))

def oneLoop := 11*log 2/(3*π^2)
def twoLoop := 17*log 2/(3*π^4)

theorem coefficients :
    257/1000 ≤ oneLoop ∧ oneLoop ≤ 258/1000 ∧
    40/1000 ≤ twoLoop ∧ twoLoop ≤ 41/1000 := by
  have p : 3.1415 ≤ π := pi_gt_d4.le
  have q : π ≤ 3.1416 := pi_lt_d4.le
  have y := log_two_gt_d9
  have z := log_two_lt_d9
  unfold oneLoop twoLoop
  refine ⟨(le_div_iff₀ (by positivity)).2 ?_,(div_le_iff₀ (by positivity)).2 ?_,
          (le_div_iff₀ (by positivity)).2 ?_,(div_le_iff₀ (by positivity)).2 ?_⟩
  · linarith [pow_le_pow_left₀ pi_pos.le q 2]
  · linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) p 2]
  · linarith [pow_le_pow_left₀ pi_pos.le q 4]
  · linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) p 4]

/-- A sufficient budget down to 8, per doubling. This does not assert
that the Wilson flow lies within the budget. -/
theorem budget {x y b h K : ℝ} (hb : 8 ≤ b) (hh : 0 ≤ h)
    (hK : K ≤ 6*h)
    (he : |y-x+h*oneLoop+(h*twoLoop)/b| ≤ K/b^2) :
    4*h/25 ≤ x-y ∧ x-y ≤ 9*h/25 := by
  obtain ⟨a,A,u,U⟩ := coefficients
  have hp : 0 < b := by linarith
  have m : K/b^2 ≤ 6*h/64 := by
    apply (div_le_div_of_nonneg_right hK (sq_nonneg _)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  have n : 0 ≤ h*twoLoop/b := div_nonneg (mul_nonneg hh (by linarith)) hp.le
  have r : h*twoLoop/b ≤ h*(41/1000)/8 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left U hh) hp.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hb)
  obtain ⟨l,w⟩ := abs_le.mp (he.trans m)
  constructor <;> linarith [mul_le_mul_of_nonneg_left a hh, mul_le_mul_of_nonneg_left A hh]

end
end MagneticResponse
