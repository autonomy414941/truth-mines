module

public import TruthMines.Results.SyncTrace.Decoding

/-!
# A uniform guarantee for channels truncated at the input length
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}
variable {S X Y : ℝ} {p : Parameter}

open Filter

def samples (S : ℝ) : ℕ := ⌈exp (10*S^131)⌉₊

lemma samples_le (h : Horizon p n R S) : (samples S:ℝ) ≤ exp (11*S^131) := by
  have hh : S ≤ S^131 := by simpa using h.power (show 1 ≤ 131 by decide)
  have he := (Nat.ceil_lt_add_one (exp_pos (10*S^131)).le).le
  have hg : 1 ≤ exp (10*S^131) := one_le_exp_iff.mpr (by linarith [h.pos])
  exact he.trans ((show exp (10*S^131)+1 ≤ 2*exp (10*S^131) by linarith).trans
    (times_exp (by linarith [h.large])))

lemma sampling_small (h : Horizon p n R S) :
    samplingError n (samples S) S ≤ exp (-(n:ℝ)) := by
  have hh : S ≤ S^131 := by simpa using h.power (show 1 ≤ 131 by decide)
  have hb : 80*(n:ℝ) ≤ tolerance S^2*samples S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg _))
    rw [tolerance,sq,← exp_add,← exp_add,← h.scale]
    exact times_exp (by linarith [h.large])
  have ht := power_exp 2 (by norm_num) n
  unfold samplingError
  rw [mul_comm (2^n*2^n) _,mul_assoc]
  refine le_trans (b := 2*(exp (-(tolerance S^2)*samples S/8)*(exp (n*2)*exp (n*2))))
    (by gcongr) ?_
  rw [← exp_add,← exp_add]
  exact times_exp (by linarith [h.large,h.self])

lemma finite_reconstruction (hC : Regular C H n) (hm : Margin H δ)
    (h : Horizon p n R S) (hHS : H ≤ S) (hδ : 10^22 ≤ S*δ) :
    ∃ D : List Bits → Bits, ∀ x : Bits, x.length = n →
      prob (sample (reads C x) (samples S)) (fun u => D u ≠ x) ≤ exp (-(n:ℝ)) := by
  obtain ⟨W,hb,hw⟩ := hC.tests hm h hHS hδ
  exact ⟨decode C W n (samples S) S,fun _ hx =>
    (hw.error hb h.pos.le hx _).trans (sampling_small h)⟩

/-- All estimates are uniform over a sequence of cutoff channels. -/
theorem finite_eventually (H : ℝ) (hH : 2 ≤ H) :
    ∀ᶠ n : ℕ in atTop, (samples (log n):ℝ) ≤ exp (11*(log n)^131) ∧
      ∀ C, Regular C H n → ∃ D : List Bits → Bits, ∀ x : Bits, x.length = n →
        prob (sample (reads C x) (samples (log n))) (fun u => D u ≠ x) ≤ exp (-(n:ℝ)) := by
  let δ := (128*H^5)⁻¹
  have hH' : 0 < H := by linarith
  have hm : Margin H δ := ⟨hH,by unfold δ; positivity,(mul_inv_cancel₀ (by positivity)).le⟩
  let p : Parameter := ⟨1/2,by norm_num,by norm_num⟩
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [horizon_eventually p,hh.eventually (eventually_ge_atTop H),
    hh.eventually (eventually_ge_atTop (10^22/δ))] with n h hn hδ
  obtain ⟨R,hR⟩ := h
  exact ⟨samples_le hR,fun _ hC =>
    finite_reconstruction hC hm hR hn ((div_le_iff₀ hm.positive).mp hδ)⟩

end

end TruthMines.Results.SyncTrace
