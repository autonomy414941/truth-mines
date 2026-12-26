module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P : ThermalTransfer H)

/-- Log trace contrast with a longer period at the same spatial size. -/
def contrast (m t : ℕ) : ℝ :=
  Real.log (P.Z t) - (t : ℝ) / m * Real.log (P.Z m)

def excitedTrace (v : P.Index) (t : ℕ) : ℝ := P.Z t / P.value v ^ t

def weights (t : ℕ) (i : P.Index) : ℝ := P.value i ^ t / P.Z t

variable {P} {v : P.Index} {m t : ℕ}

theorem ratioExpansion (_hv : 0 < P.value v) (ht : 0 < t) :
    HasSum (fun i => (P.value i / P.value v) ^ t) (excitedTrace P v t) := by
  simpa only [excitedTrace, div_pow] using ((P.powers t ht).div_const (P.value v ^ t))

theorem one_le_trace (hv : 0 < P.value v) (ht : 0 < t) :
    1 ≤ excitedTrace P v t := by
  have h := le_hasSum (P.powers t ht) v (fun i _ => pow_nonneg (P.nonneg i) t)
  exact (one_le_div (pow_pos hv _)).mpr h

theorem trace_pos (hv : 0 < P.value v) (ht : 0 < t) :
    0 < excitedTrace P v t := lt_of_lt_of_le zero_lt_one (one_le_trace hv ht)

theorem trace_mono (hv : 0 < P.value v) (hmax : ∀ i, P.value i ≤ P.value v)
    (ht : 0 < t) (hle : t ≤ m) : excitedTrace P v m ≤ excitedTrace P v t := by
  apply hasSum_le _ (ratioExpansion hv (ht.trans_le hle)) (ratioExpansion hv ht)
  intro i
  exact pow_le_pow_of_le_one (div_nonneg (P.nonneg i) hv.le) ((div_le_one hv).mpr (hmax i)) hle

theorem contrast_eq (hv : 0 < P.value v) (ht : 0 < t) (hm : 0 < m) :
    contrast P m t = Real.log (excitedTrace P v t)
      - (t : ℝ) / m * Real.log (excitedTrace P v m) := by
  unfold contrast excitedTrace
  rw [Real.log_div (P.pos t ht).ne' (pow_pos hv t).ne',
    Real.log_div (P.pos m hm).ne' (pow_pos hv m).ne', Real.log_pow, Real.log_pow]
  have hd : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem contrast_nonneg (hv : 0 < P.value v) (hmax : ∀ i, P.value i ≤ P.value v)
    (ht : 0 < t) (hle : t ≤ m) : 0 ≤ contrast P m t := by
  have hm := ht.trans_le hle
  rw [contrast_eq hv ht hm]
  apply sub_nonneg.mpr
  refine le_trans ?_ (Real.log_le_log (trace_pos hv hm) (trace_mono hv hmax ht hle))
  exact mul_le_of_le_one_left (Real.log_nonneg (one_le_trace hv hm))
    ((div_le_one (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast hle))

theorem contrast_step (hv : 0 < P.value v) (ht : 0 < t) (hm : 0 < m) :
    1 - excitedTrace P v (t + 1) / excitedTrace P v t ≤
    contrast P m t - contrast P m (t + 1) := by
  rw [contrast_eq hv ht hm, contrast_eq hv (by omega : 0 < t + 1) hm]
  have ha := trace_pos hv ht
  have hb := trace_pos hv (by omega : 0 < t + 1)
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have hlog := Real.log_nonneg (one_le_trace hv hm)
  push_cast
  have : 0 ≤ 1 / (m : ℝ) * Real.log (excitedTrace P v m) := by positivity
  rw [add_div]
  linarith only [h, this]

end TruthMines.Results.WilsonThermalResponse
