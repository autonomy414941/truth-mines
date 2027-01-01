/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.LogFrequencyWidths
public import TruthMines.Results.YangMills4DMassGap.PositiveHeatFilter
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! # Exact Fourier expansion and finite propagation comparison

The time shift is a genuine complex linear isometry. Orthogonality
after filtering follows from its commuting with the given operator.
We use the square of the real polynomial in the propagation identity,
reducing the allowable degree by a fixed factor and eliminating any
need to order complex traces or assume positivity of the polynomial.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset Polynomial
open scoped InnerProductSpace FourierTransform
open TruthMines.Results.YangMills4DMassGap
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency

section Fourier
variable {L:ℕ}[NeZero L]
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

theorem frequencyRoot_eq_char (n:ZMod L):frequencyRoot L n.val=ZMod.stdAddChar n:=by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  unfold frequencyRoot
  push_cast
  congr 1
  ring

theorem frequencyRoot_pow (t n:ZMod L):
    (frequencyRoot L n.val)^t.val=ZMod.stdAddChar (t*n):=by
  rw [frequencyRoot_eq_char,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]

def actualWindowWeight (L:ℕ)[NeZero L](t:ZMod L):ℝ:=
  boxcarWindow L (boxcarLong L) (boxcarShort L) (boxcarRepeats L) ((ZMod.finEquiv L).symm t)

def windowAverage (h:ZMod L→H):H:=(L:ℂ) • ∑t:ZMod L,(actualWindowWeight L t:ℂ) • h t

def timeFourier (h:ZMod L→H)(n:ZMod L):H:=ZMod.dft h n

theorem actualWindowWeight_nonneg (t:ZMod L):0≤actualWindowWeight L t:=
  boxcarWindow_nonneg _ _ _ _ _

theorem actualWindowWeight_mass (W:BoxcarWidths L):
    ∑t:ZMod L,actualWindowWeight L t=1:=by
  rw [←Fintype.sum_equiv (ZMod.finEquiv L).toEquiv
    (fun t:Fin L=>boxcarWindow L (boxcarLong L) (boxcarShort L) (boxcarRepeats L) t) _ (by
      intro t;unfold actualWindowWeight;simp)]
  exact boxcarWindow_mass W.long_pos W.short_pos W.support

theorem actualWindowWeight_char (n:ZMod L):
    ∑t:ZMod L,(actualWindowWeight L t:ℂ)*ZMod.stdAddChar (t*n)=logBoxcarFourier L n.val:=by
  unfold logBoxcarFourier windowFourier
  refine (Fintype.sum_equiv (ZMod.finEquiv L).toEquiv
    (fun t:Fin L=>(boxcarWindow L (boxcarLong L) (boxcarShort L) (boxcarRepeats L) t:ℂ)*
      (frequencyRoot L n.val)^t.val) _ ?_).symm
  intro t
  have he:((ZMod.finEquiv L) t).val=t.val:=by cases L with
    | zero=>exact (NeZero.ne 0 rfl).elim
    | succ L=>rfl
  rw [←he,frequencyRoot_pow]
  unfold actualWindowWeight
  simp

omit [CompleteSpace H] in
theorem windowAverage_fourier (h:ZMod L→H):
    windowAverage h=∑n:ZMod L,logBoxcarFourier L n.val • timeFourier h n:=by
  have hInv(t:ZMod L):(L:ℂ) • h t=
      ∑n:ZMod L,ZMod.stdAddChar (n*t) • timeFourier h n:=by
    have H:=ZMod.invDFT_apply (ZMod.dft h) t
    rw [LinearEquiv.symm_apply_apply] at H
    rw [H,smul_smul,mul_inv_cancel₀ (by exact_mod_cast (NeZero.ne L)),one_smul]
    rfl
  unfold windowAverage
  rw [Finset.smul_sum]
  simp_rw [smul_comm (L:ℂ),hInv,Finset.smul_sum,smul_smul,mul_comm _ (ZMod.stdAddChar _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [←Finset.sum_smul]
  congr 1
  simpa [mul_comm] using actualWindowWeight_char n

end Fourier
end TruthMines.Results.YangMills4DMassGap.LogFrequency
end
