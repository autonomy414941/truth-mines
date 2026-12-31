/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.WeightedComposition
public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.JetCalculus
import Mathlib.Tactic.Module

/-! # The exact differentiated cutoff, including low-order terms -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset Function
open scoped ContDiff NNReal Laplacian
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

variable {E F G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Multiplying by the indicated power of the cutoff. -/
def pw (ρ:E→ℝ) (n:ℕ) (f:E→F) (x:E) : F := (ρ x)^n • f x

theorem pw_smooth {ρ:E→ℝ} {f:E→F} (hρ:ContDiff ℝ ∞ ρ) (hf:ContDiff ℝ ∞ f) (n:ℕ) :
    ContDiff ℝ ∞ (pw ρ n f) := (hρ.pow n).smul hf

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pw_succ (ρ:E→ℝ) (n:ℕ) (f:E→F) (x:E) :
    pw ρ (n+1) f x=ρ x • pw ρ n f x := by simp [pw,pow_succ,mul_comm,mul_smul]

theorem along_const_smul {f:E→F} (hf:ContDiff ℝ ∞ f) (c:ℝ) (e:E) :
    along e (fun x=>c • f x)=fun x=>c • along e f x := by
  rw [along_smul contDiff_const hf]
  funext x
  simp [along]

theorem along_pw {ρ:E→ℝ} {f:E→F} (hρ:ContDiff ℝ ∞ ρ) (hf:ContDiff ℝ ∞ f) (e:E) (n:ℕ) :
    along e (pw ρ n f) = fun x=>pw ρ n (along e f) x+
      (n:ℝ) • (along e ρ x • pw ρ (n-1) f x) := by
  unfold pw
  rw [along_smul (hρ.pow n) hf,along_pow hρ]
  funext x
  module

theorem along_pw_succ {ρ:E→ℝ} {f:E→F} (hρ:ContDiff ℝ ∞ ρ) (hf:ContDiff ℝ ∞ f) (e:E) (n:ℕ) :
    along e (pw ρ (n+1) f) = fun x=>pw ρ (n+1) (along e f) x+
      ((n:ℝ)+1) • (along e ρ x • pw ρ n f x) := by
  rw [along_pw hρ hf]
  funext x
  simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one]

/-- The full two-derivative product error (the final term vanishes at n=0). -/
def cutoffSecondError (ρ:E→ℝ) (n:ℕ) (f:E→F) (e d:E) (x:E) : F :=
  ((n:ℝ)+1) • (along d ρ x • pw ρ n (along e f) x +
    along e ρ x • pw ρ n (along d f) x + along d (along e ρ) x • pw ρ n f x) +
  (((n:ℝ)+1)*n) • ((along e ρ x*along d ρ x) • pw ρ (n-1) f x)

theorem along2_pw_succ {ρ:E→ℝ} {f:E→F} (hρ:ContDiff ℝ ∞ ρ) (hf:ContDiff ℝ ∞ f) (e d:E) (n:ℕ) :
    along d (along e (pw ρ (n+1) f)) = fun x=>pw ρ (n+1) (along d (along e f)) x+
      cutoffSecondError ρ n f e d x := by
  have h1 : along e (pw ρ (n+1) f) = fun x=>pw ρ (n+1) (along e f) x+
      ((n:ℝ)+1) • (along e ρ x • pw ρ n f x) := by
    rw [along_pw hρ hf]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  have hc : ContDiff ℝ ∞ (fun x=>along e ρ x • pw ρ n f x) :=
    (along_smooth hρ e).smul (pw_smooth hρ hf n)
  have hcc : ContDiff ℝ ∞ (fun x=>((n:ℝ)+1) • (along e ρ x • pw ρ n f x)) :=
    contDiff_const.smul hc
  rw [h1,along_add (pw_smooth hρ (along_smooth hf e) _) hcc,
    along_pw hρ (along_smooth hf e),along_const_smul hc,
    along_smul (along_smooth hρ e) (pw_smooth hρ hf n),along_pw hρ hf]
  funext x
  simp only [cutoffSecondError,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  module

omit [NormedSpace ℝ E] in
theorem HBound.evalFixed {k:ℕ} {A:E→F [×k]→L[ℝ] G} {C:ℝ}
    (h:HBound A C) (v:Fin k→F) (hv:∀ i,‖v i‖≤1) :
    HBound (fun x=>A x v) C := by
  have hp : ∏ i,‖v i‖≤1 := by
    calc
      _ ≤ ∏ _i : Fin k,(1:ℝ) := Finset.prod_le_prod₀ (fun i _=>norm_nonneg _) (fun i _=>hv i)
      _ = _ := by simp
  refine ⟨h.1,fun x=>?_,fun x y=>?_⟩
  · exact ((A x).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans (h.2.1 x))
  · rw [← sub_apply]
    exact ((A x-A y).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans (h.2.2 x y))

omit [NormedSpace ℝ E] in
theorem HBound.evalLinearFixed {L:E→F→L[ℝ] G} {C:ℝ} (h:HBound L C) (v:F) (hv:‖v‖≤1) :
    HBound (fun x=>L x v) C := by
  refine ⟨h.1,fun x=>?_,fun x y=>?_⟩
  · exact ((L x).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (h.2.1 x))
  · rw [← sub_apply]
    exact ((L x-L y).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (h.2.2 x y))

private theorem opNorm_le_of_unit {L:F→L[ℝ] G} {C:ℝ} (hC:0≤C) (h:∀ e,‖e‖≤1→‖L e‖≤C) :
    ‖L‖≤C := by
  apply L.opNorm_le_bound hC
  intro e
  by_cases he:e=0
  · subst e; simp
  have hp:0<‖e‖ := norm_pos_iff.2 he
  have hn : ‖‖e‖⁻¹ • e‖≤1 := by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have hh := h _ hn
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity)] at hh
  exact (div_le_iff₀ hp).1 (by simpa [div_eq_mul_inv,mul_comm] using hh)

omit [NormedSpace ℝ E] in
theorem HBound.ofLinearFixed {L:E→F→L[ℝ] G} {C:ℝ} (hC:0≤C)
    (h:∀ v:F,‖v‖≤1→HBound (fun x=>L x v) C) : HBound L C := by
  refine ⟨hC,fun x=>opNorm_le_of_unit hC (fun v hv=>(h v hv).2.1 x),fun x y=>?_⟩
  apply opNorm_le_of_unit (by positivity)
  intro v hv
  rw [sub_apply]
  exact (h v hv).2.2 x y

end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
