/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.LocalizedJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # One uniform bound on every differentiated cutoff coefficient -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped ContDiff NNReal
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure CutoffBounds (ρ:E→ℝ) (C:ℝ) : Prop where
  one_le : 1≤C
  zero : HBound ρ C
  first : ∀ e:E,‖e‖≤1→HBound (along e ρ) C
  second : ∀ e d:E,‖e‖≤1→‖d‖≤1→HBound (along d (along e ρ)) C

theorem exists_cutoffBounds {ρ:E→ℝ} (hρ:ContDiff ℝ ∞ ρ) (hc:HasCompactSupport ρ) :
    ∃ C, CutoffBounds ρ C := by
  obtain ⟨C,hC,hJ⟩ := compactJet_HBound hc hρ 2
  have h0 := (hJ 0 (by omega)).evalFixed (fun _=>0) (fun i=>Fin.elim0 i)
  have hn (e:E) : along e ρ=plainJet ρ 1 (Fin.cons e (fun _ : Fin 0=>0)) := by
    rw [←along_plainJet hρ,plainJet_zero]
  refine ⟨C,hC,?_,fun e he=>?_,fun e d he hd=>?_⟩
  · have h0' : HBound (plainJet ρ 0 (fun _=>0)) C := h0
    rwa [plainJet_zero] at h0'
  · rw [hn e]
    exact (hJ 1 (by omega)).evalFixed _ (fun i=>Fin.cases (by simpa using he) (fun i=>Fin.elim0 i) i)
  · rw [hn e,along_plainJet hρ]
    exact (hJ 2 le_rfl).evalFixed _ (fun i=>Fin.cases (by simpa using hd)
      (fun j=>Fin.cases (by simpa using he) (fun i=>Fin.elim0 i) j) i)

namespace LocalizedJets
variable {ρ:E→ℝ} {u:E→F} {g:E→F×(E→L[ℝ]F)} {C:ℝ}

theorem cutoffFirstBound (P:LocalizedJets ρ u g) (B:CutoffBounds ρ C)
    {n:ℕ} {A:ℝ} (h:WeightedJetBound ρ g n A)
    (v:Fin n→E) (hv:∀ i,‖v i‖≤1) (e:E) (he:‖e‖≤1) :
    HBound (fun x=>((n:ℝ)+1) • (along e ρ x • pw ρ n (plainJet u n v) x))
      (2*C*((n:ℝ)+1)*A) := by
  have h' := ((B.first e he).smul (P.fstBound h v hv)).const_smul ((n:ℝ)+1)
  rw [Real.norm_of_nonneg (by positivity)] at h'
  convert h' using 1; ring

/-- A single quadratic expression in the cutoff norm bounds the two-jet
commutator, uniformly in the differentiated equation's order. -/
theorem cutoffSecondBound (P:LocalizedJets ρ u g) (B:CutoffBounds ρ C)
    {n:ℕ} {a:ℕ→ℝ} (ha:∀ j,0≤a j)
    (h:∀ j≤n,WeightedJetBound ρ g j (a j))
    (v:Fin n→E) (hv:∀ i,‖v i‖≤1) (e d:E) (he:‖e‖≤1) (hd:‖d‖≤1) :
    HBound (cutoffSecondError ρ n (plainJet u n v) e d)
      (6*C^2*((n:ℝ)+1)*(a n+(n:ℝ)*a (n-1))) := by
  have h₁ : HBound (fun x=>along d ρ x • pw ρ n (along e (plainJet u n v)) x) (2*C*a n) := by
    rw [along_plainJet P.smooth_u]
    exact P.maskedSndBound (h n le_rfl) (B.first d hd) (fun x hx=>P.cutoffDerivative_zero d hx)
      _ (fun i=>Fin.cases (by simpa using he) (fun j=>by simpa using hv j) i)
  have h₂ : HBound (fun x=>along e ρ x • pw ρ n (along d (plainJet u n v)) x) (2*C*a n) := by
    rw [along_plainJet P.smooth_u]
    exact P.maskedSndBound (h n le_rfl) (B.first e he) (fun x hx=>P.cutoffDerivative_zero e hx)
      _ (fun i=>Fin.cases (by simpa using hd) (fun j=>by simpa using hv j) i)
  have h₃ := (B.second e d he hd).smul (P.fstBound (h n le_rfl) v hv)
  have h123 := ((h₁.add h₂).add h₃).const_smul ((n:ℝ)+1)
  rw [Real.norm_of_nonneg (by positivity)] at h123
  have h4 : HBound
      (fun x=>(((n:ℝ)+1)*n) • ((along e ρ x*along d ρ x) • pw ρ (n-1) (plainJet u n v) x))
      (4*C*C*((n:ℝ)+1)*(n:ℝ)*a (n-1)) := by
    cases n with
    | zero => simpa using (HBound.zero (E:=E) (F:=F))
    | succ n =>
      have hm : HBound (fun x=>along e ρ x*along d ρ x) (2*C*C) := by
        simpa only [smul_eq_mul] using (B.first e he).smul (B.first d hd)
      have hv' := P.maskedSndBound (h n (Nat.le_succ n)) hm
        (fun x hx=>by rw [P.cutoffDerivative_zero e hx,zero_mul]) v hv
      -- Keep the exact (n+1)n product, including at the first step.
      have h4'' := hv'.const_smul ((((n+1:ℕ):ℝ)+1)*((n+1:ℕ):ℝ))
      rw [Real.norm_of_nonneg (by positivity)] at h4''
      simp only [Nat.add_sub_cancel]
      convert h4'' using 1 <;> ring
  have hh := h123.add h4
  change HBound (cutoffSecondError ρ n (plainJet u n v) e d) _ at hh
  apply hh.mono
  have hC0 : 0≤C := by linarith [B.one_le]
  have hC2 : C≤C^2 := by nlinarith [B.one_le, sq_nonneg (C-1)]
  have hN : 0≤(n:ℝ)+1 := by positivity
  calc
    _ = ((n:ℝ)+1)*(6*C*a n+4*C*C*(n:ℝ)*a (n-1)) := by ring
    _ ≤ ((n:ℝ)+1)*(6*C^2*a n+6*C^2*(n:ℝ)*a (n-1)) := by
      apply mul_le_mul_of_nonneg_left _ hN
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith : 6*C≤6*C^2) (ha n)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by nlinarith [sq_nonneg C] : 4*C*C≤6*C^2) (by positivity : 0≤(n:ℝ))) (ha (n-1))
    _ = _ := by ring

end LocalizedJets
end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
