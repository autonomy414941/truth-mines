module

public import TruthMines.Results.SubWeyl.Away

/-!
# Rapid decay of the scaled transform off the critical band
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real
open scoped FourierTransform ContDiff

variable {L : Scale} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Chart E} {r : ℝ} {θ : ℕ → E} {p : ℕ → ℝ} {f : Window} {t : ℝ}

theorem Scale.Size.nat_pow {g : ℕ → ℝ} (h : L.Size g t) (k : ℕ) :
    L.Size (fun i => g i ^ k) (k*t) := by
  induction k with
  | zero => simpa using L.size_const zero_lt_one
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h

theorem output_outer (P : Chart E) (θ : ℕ → E) (p : ℕ → ℝ)
    (f : Window) (i : ℕ) (z : ℝ) :
    outputs (oscillate P θ p f) p i z =
      (↑(√|p i|) : ℂ) * outerInt P (θ i) (p i) (f i) (fun _ _ => 1) z := by
  simp only [outputs,packet,oscillate,twist,transform,outerInt,oscInt,mul_one]
  congr 2
  ext1 x
  rw [mul_comm (f i x),← mul_assoc,← wave_add]
  congr 2
  unfold linearPhase
  ring

private theorem spatial (c : ℝ) (hr : 0 < r) (k : ℕ) {z : ℝ} (hz : r ≤ |c-z|) :
    decay z ≤ ((1+(1+|c|)/r)^4 / r^k) * |c-z|^(4+k) := by
  have hu : 1+|z| ≤ (1+(1+|c|)/r)*|c-z| := by
    have h : 1+|c| ≤ (1+|c|)/r*|c-z| :=
      (div_mul_cancel₀ _ hr.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hz (by positivity))
    have hd := abs_sub c (c-z)
    rw [sub_sub_cancel] at hd
    linarith
  have h' := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|z|) hu 4
  unfold decay
  apply h'.trans
  rw [mul_pow,pow_add,← mul_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz k) (by positivity)

private theorem exterior_point {C p : ℝ} (hp : 0 < |p|) {z c : ℝ} (hr : 0 < r)
    (hz : r ≤ |c-z|) (k : ℕ) (I : ℂ)
    (hi : (‖spin p‖ * |c-z|)^(4+k) * ‖I‖ ≤ C) :
    ‖(↑(√|p|) : ℂ) * I‖ * decay z ≤
      ((1+(1+|c|)/r)^4/r^k) * (√|p|/(2*π* |p|)^(4+k) * C) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (spatial c hr k hz) (by positivity)).trans
  rw [spin_norm,mul_pow] at hi
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ √|p|/(2*π* |p|)^(4+k))) (by positivity))
  field_simp

theorem Exterior.output (D : Exterior P r) (ht : Tendsto θ L.F (𝓝 P.a))
    (hp : L.Size (fun i => |p i|) t) (ht' : 0 < t)
    (hf : Light L f) (hi : Inside L f D.K) (a : ℝ) :
    ∀ᶠ i in L.F, ∀ z, r ≤ |P.z-z| →
      ‖outputs (oscillate P θ p f) p i z‖ * decay z ≤ L.X a i := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((t/2-a)/t)
  have hlt : t/2-((4+k:ℕ):ℝ)*t < a := by
    push_cast
    linarith [(div_lt_iff₀ ht').mp hk]
  have hW : Joint (fun (_ : E × ℝ) (_ : ℝ) => (1:ℂ)) := contDiff_const
  obtain ⟨C,hc⟩ := D.strength p ht hf hi hW (4+k)
  have hs := (L.size_const (by positivity : 0 < 2*π)).mul hp
  rw [zero_add] at hs
  have hv := hp.sqrt.div (hs.nat_pow (4+k))
  have hu := hv.upper.mul C.rate (hv.pos.mono fun i e => e.le) C.nonneg
  rw [add_zero] at hu
  have hr := D.pos
  have he := hu.const_mul ((1+(1+|P.z|)/r)^4/r^k) (by positivity)
  filter_upwards [hc,hp.pos,he a hlt] with i ci pi' ei z hz
  rw [output_outer]
  exact (exterior_point pi' hr hz k _ (ci z hz)).trans ei

end TruthMines.Results.SubWeyl
