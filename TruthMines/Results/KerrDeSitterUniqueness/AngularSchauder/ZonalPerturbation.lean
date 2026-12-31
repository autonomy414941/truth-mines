/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalEquation
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.TameProduct
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.RadialFreeze

/-! # Small highest-order coefficient perturbations in big Hölder norms -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

open InnerProductSpace
open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] {m : ℕ} {α : ℝ≥0}

/-- A sum of true second directional derivatives on bounded Hölder
spaces. -/
def sumLapCLM (b : ι→E) : BoundedHolder E ℝ (m+2) α →L[ℝ] BoundedHolder E ℝ m α :=
  ∑ i,laplaceTerm (b i)

theorem sumLapCLM_apply (b : ι→E) (u : BoundedHolder E ℝ (m+2) α) (x : E) :
    sumLapCLM b u x = ∑ i, iteratedFDeriv ℝ 2 (u : E→ℝ) x ![b i,b i] := by
  rw [sumLapCLM,sum_apply]
  change BoundedHolder.evalCLM x (∑ i,laplaceTerm (b i) u)=_
  rw [map_sum]
  simp only [BoundedHolder.evalCLM_apply,laplaceTerm_apply]

theorem sumLapCLM_lower (hα : α≤1) (b : ι→E)
    (u : BoundedHolder E ℝ (m+3) α) :
    (sumLapCLM (m:=m+1) b u).lowerHolder (Nat.le_succ m) hα =
      sumLapCLM b (u.lowerHolder (Nat.le_succ (m+2)) hα) := by
  apply BoundedHolder.ext
  intro x
  rw [show (sumLapCLM (m:=m+1) b u).lowerHolder (Nat.le_succ m) hα x =
    sumLapCLM (m:=m+1) b u x from congrFun (BoundedHolder.coe_lowerHolder _ _ _) x,
    sumLapCLM_apply,sumLapCLM_apply,BoundedHolder.coe_lowerHolder]

/-- Given a desired small constant on the highest norm, sufficiently
small zeroth Hölder norm of the coefficient permits it, with a finite
constant on one lower norm. No smallness of high derivatives of the
coefficient is needed. -/
theorem exists_sumLap_perturbation (m : ℕ) (α : ℝ≥0) (hα : α≤1) (b : ι→E) {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a : BoundedHolder E ℝ m α,
      ‖a.lowerHolder (Nat.zero_le m) hα‖≤δ →
      ∃ C : ℝ, 0≤C ∧ ∀ u : BoundedHolder E ℝ (m+2) α,
        ‖BoundedHolder.mulHolder hα a (sumLapCLM b u)‖ ≤
          ε*‖u‖ + C*‖u.lowerHolder (Nat.le_succ (m+1)) hα‖ := by
  let N := ‖(sumLapCLM (m:=m) (α:=α) b)‖
  let δ := ε/(4*2^m*N+1)
  have hN : 0≤N := norm_nonneg _
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hsmall : 4*2^m*δ*N≤ε := by
    have hh : δ*(4*2^m*N+1)=ε := by dsimp [δ]; field_simp
    nlinarith
  refine ⟨δ,hδ,?_⟩
  intro a ha
  cases m with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro u
    have he : a.lowerHolder (Nat.zero_le 0) hα=a := BoundedHolder.ext
      (congrFun (BoundedHolder.coe_lowerHolder _ _ _))
    rw [he] at ha
    have hd : ‖sumLapCLM b u‖≤N*‖u‖ := (sumLapCLM (m:=0) (α:=α) b).le_opNorm u
    refine (BoundedHolder.norm_mulHolder_le hα a _).trans ?_
    have h := mul_le_mul ha hd (norm_nonneg _) hδ.le
    simp only [zero_mul,add_zero]
    calc
      _ ≤ 4*2^0*(δ*(N*‖u‖)) := by nlinarith
      _ = (4*2^0*δ*N)*‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  | succ n =>
    let N₀ := ‖(sumLapCLM (m:=n) (α:=α) b)‖
    refine ⟨4*2^(n+1)*‖a‖*N₀,by positivity,?_⟩
    intro u
    have hd : ‖sumLapCLM b u‖≤N*‖u‖ := (sumLapCLM (m:=n+1) (α:=α) b).le_opNorm u
    have hlow : ‖(sumLapCLM (m:=n+1) b u).lowerHolder (Nat.sub_le (n+1) 1) hα‖ ≤
        N₀*‖u.lowerHolder (Nat.le_succ (n+2)) hα‖ := by
      rw [sumLapCLM_lower hα b u]
      exact (sumLapCLM (m:=n) (α:=α) b).le_opNorm _
    refine (BoundedHolder.norm_mulHolder_tame hα (Nat.succ_pos n) a (sumLapCLM b u)).trans ?_
    calc
      _ ≤ 4*2^(n+1)*(δ*(N*‖u‖)+‖a‖*(N₀*‖u.lowerHolder (Nat.le_succ (n+2)) hα‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul ha hd (norm_nonneg _) hδ.le)
          (mul_le_mul_of_nonneg_left hlow (norm_nonneg _))) (by positivity)
      _ = (4*2^(n+1)*δ*N)*‖u‖ + (4*2^(n+1)*‖a‖*N₀)*‖u.lowerHolder (Nat.le_succ (n+2)) hα‖ := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)) le_rfl

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
