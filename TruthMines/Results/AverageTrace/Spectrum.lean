module

public import TruthMines.Results.AverageTrace.Orthogonal
public import TruthMines.Results.AverageTrace.Attenuation

/-!
# A finite band approximation of each tilted packet
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}
variable {W : ℕ → ℝ}
variable {ν : ℂ}
variable {M : ℝ}
variable {o h₀ D₀ J : ℕ}

lemma BoxWidth.translation (h : BoxWidth b l) (ht : |t| ≤ 4*b) (hJ : J ≤ 2*(m*l)) :
    ‖frame t (m*l) J‖ ≤ exp (m/10) := by
  have hh : |(J:ℝ)-((m*l:ℕ):ℝ)| ≤ ((m*l:ℕ):ℝ) := by
    have hu : (J:ℝ) ≤ ((2*(m*l):ℕ):ℝ) := Nat.cast_le.mpr hJ
    push_cast at hu ⊢
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) J]
  rw [frame,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  rw [Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left (h.tilt ht) (Nat.cast_nonneg (α := ℝ) m)]

lemma BoxWidth.spectrum (h : BoxWidth b l) (ht : |t| ≤ 4*b) (hJ : J ≤ 2*(m*l))
    (d : ℕ) (hz : ‖z‖ = 1) (hu : ‖boxMean l (exp t*conj z)‖ ≤ exp u) :
    ‖packetSpectrum m l d J t z‖ ≤ exp (m/10+m*u) := by
  simp only [packetSpectrum,norm_mul,norm_pow,Complex.norm_conj,hz,one_pow,mul_one,
    exp_add,exp_nat_mul]
  exact mul_le_mul (h.translation ht hJ) (pow_le_pow_left₀ (norm_nonneg _) hu m)
    (by positivity) (exp_pos _).le

private lemma sum_average {U : Finset ℕ} {F : ℕ → ℝ} (hn : 0 < n)
    (hU : U ⊆ range n) (h : ∀ i ∈ U, F i ≤ exp E/n) : ∑ i ∈ U, F i ≤ exp E := by
  have hu := card_le_card hU
  rw [card_range] at hu
  refine (sum_le_card_nsmul U F _ h).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

lemma BoxWidth.band (h : BoxWidth b l) (ht : |t| ≤ 4*b) (hJ : J ≤ 2*(m*l))
    (N d : ℕ) : Band N b m (AverageTrace.tilt (packet m l d J) t d) := by
  classical
  let n := d+J+m*l+N+1
  have hn : 0 < n := by unfold n; omega
  let w := Complex.exp (2 * π * Complex.I / n)
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n hn.ne'
  let c : Row := fun k => packetSpectrum m l d J t (w^k)/(n:ℂ)
  let ok : ℕ → Prop := fun k => ‖1-w^k‖ ≤ 10^6*b
  have hz (k : ℕ) : ‖w^k‖ = 1 := by rw [norm_pow,hw.norm'_eq_one hn.ne',one_pow]
  refine ⟨(range n).filter ok,c,(w^·),fun k hk => ⟨hz k,(mem_filter.mp hk).2⟩,?_,?_⟩
  · apply sum_average hn (filter_subset _ _)
    intro k _
    unfold c
    rw [norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (h.spectrum ht hJ d (hz k) (h.mean ht (hz k))).trans
      (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  intro i hi
  rw [← packet_invert hw (by unfold n; omega) (by unfold n; omega) t,trig,trig]
  change ‖(∑ k ∈ range n, c k*(w^k)^i) - _‖ ≤ _
  rw [← sum_filter_add_sum_filter_not (range n) ok,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_average hn (filter_subset _ _) ?_)
  intro k hk
  have hf : 10^6*b ≤ ‖1-w^k‖ := (not_le.mp (mem_filter.mp hk).2).le
  unfold c
  rw [norm_mul,norm_pow,hz,one_pow,mul_one,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (h.spectrum ht hJ d (hz k) (h.high ht (hz k) hf)).trans
    (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))

end

end TruthMines.Results.AverageTrace
