module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickPolySampling
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickSemigroup
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Jointly holomorphic ordered Hilbert-space correlations in arbitrarily many gap variables -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open Set ComplexTime
open scoped BigOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

private theorem tail_diff (n : ℕ) :
    Differentiable ℂ (fun z : Fin (n+1) → ℂ => fun i : Fin n => z i.succ) := by
  apply differentiable_pi.mpr
  intro i
  fun_prop

private theorem vector_word_hol (B : ℂ → Op) (hB : IsSupportedHolomorphicSemigroup B)
    (Ω : H) (n : ℕ) (A : Fin n → Op) :
    DifferentiableOn ℂ (wordVector (fun t => B t) Ω n A) (tube openHalf n) := by
  induction n with
  | zero =>
    change DifferentiableOn ℂ (fun _ : Fin 0 → ℂ => Ω) (tube openHalf 0)
    fun_prop
  | succ n ih =>
    have ht : MapsTo (fun z : Fin (n+1) → ℂ => fun i : Fin n => z i.succ)
        (tube openHalf (n+1)) (tube openHalf n) := fun _ hz i => hz i.succ
    have hd := (ih (fun i => A i.succ)).comp (tail_diff n).differentiableOn ht
    have hd0 := (A 0).differentiable.comp_differentiableOn hd
    have he : Differentiable ℂ (fun z : Fin (n+1) → ℂ => z 0) := by fun_prop
    have hm : MapsTo (fun z : Fin (n+1) → ℂ => z 0) (tube openHalf (n+1)) openHalf :=
      fun _ hz => hz 0
    exact (hB.2.2.2.1.comp he.differentiableOn hm).clm_apply hd0

private theorem strong_joint (B : ℂ → Op) (hB : IsSupportedHolomorphicSemigroup B) :
    ContinuousOn (fun p : ℂ × H => B p.1 p.2) (closedHalf ×ˢ Set.univ) := by
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ 1
  · intro z hz
    have h : LipschitzWith 1 (B z) := ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := B z) (K := 1) (hB.1 z hz)
    exact h.lipschitzOnWith
  · intro x _
    exact hB.2.2.2.2.1 x

/-- Ordered vector words are strongly continuous up to all imaginary faces of the closed tube. -/
theorem vector_word_continuous (B : ℂ → Op) (hB : IsSupportedHolomorphicSemigroup B)
    (Ω : H) (n : ℕ) (A : Fin n → Op) :
    ContinuousOn (wordVector (fun t => B t) Ω n A) (tube closedHalf n) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have ht : MapsTo (fun z : Fin (n+1) → ℂ => fun i : Fin n => z i.succ)
        (tube closedHalf (n+1)) (tube closedHalf n) := fun _ hz i => hz i.succ
    have hd := (ih (fun i => A i.succ)).comp (tail_diff n).continuous.continuousOn ht
    have he : Continuous (fun z : Fin (n+1) → ℂ => z 0) := continuous_apply 0
    have v := (A 0).continuous.comp_continuousOn hd
    exact (strong_joint B hB).comp (he.continuousOn.prodMk v)
      (fun _ hz => ⟨hz 0,Set.mem_univ _⟩)

omit [CompleteSpace H] in
/-- Word bound from only the sampled gap contractions, independent of any holomorphy. -/
theorem word_contraction_bound {D : Type*} (B : D → H →L[ℂ] H) (Ω : H)
    (n : ℕ) (A : Fin n → H →L[ℂ] H) (z : Fin n → D) (hB : ∀ i, ‖B (z i)‖ ≤ 1) :
    ‖wordVector (fun t => B t) Ω n A z‖ ≤ (∏ i, ‖A i‖)*‖Ω‖ := by
  induction n with
  | zero => simp [wordVector]
  | succ n ih =>
    let v := wordVector (fun t => B t) Ω n (fun i => A i.succ) (fun i => z i.succ)
    have hv := ih (fun i => A i.succ) (fun i => z i.succ) (fun i => hB i.succ)
    change ‖B (z 0) (A 0 v)‖ ≤ _
    calc
      _ ≤ ‖B (z 0)‖ * ‖A 0 v‖ := (B (z 0)).le_opNorm _
      _ ≤ ‖A 0 v‖ := mul_le_of_le_one_left (norm_nonneg _) (hB 0)
      _ ≤ ‖A 0‖ * ‖v‖ := (A 0).le_opNorm _
      _ ≤ ‖A 0‖ * ((∏ i : Fin n, ‖A i.succ‖)*‖Ω‖) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = _ := by rw [Fin.prod_univ_succ]; ring

private theorem vector_word_bound (B : ℂ → Op) (hB : IsSupportedHolomorphicSemigroup B)
    (Ω : H) (n : ℕ) (A : Fin n → Op) (z : Fin n → ℂ) (hz : z ∈ tube closedHalf n) :
    ‖wordVector (fun t => B t) Ω n A z‖ ≤ (∏ i, ‖A i‖) * ‖Ω‖ :=
  word_contraction_bound B Ω n A z (fun i => hB.1 (z i) (hz i))

omit [CompleteSpace H] in
private theorem vector_word_samples (B : ℂ → Op) (T : Op)
    (hs : ∀ n : ℕ, B ((n+1:ℕ):ℂ) = T^(n+1)) (Ω : H) (n : ℕ) (A : Fin n → Op)
    (d : Fin n → ℕ) :
    wordVector (fun t => B t) Ω n A (sample d) =
      wordVector (fun (k : ℕ) x => (T^(k+1)) x) Ω n A d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B ((d 0+1:ℕ):ℂ) (A 0 (wordVector _ Ω n _ (sample (fun i => d i.succ)))) = _
    rw [hs,ih]
    rfl

/-- Every positive contraction on an arbitrary physical Hilbert space has
one supported complex-time calculus whose ordered coefficients are uniquely
reconstructed from all tuples of strictly positive discrete times. -/
theorem ordered_wick_calculus (T : Op) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    HasOrderedWickCalculus T := by
  let B := evolution T hT hn
  have hB := global_supported_evolution T hT hn
  refine ⟨B,hB,evolution_sample T hT hn,evolution_kernel T hT hn,?_⟩
  intro n A Ω
  let F := fun z => inner ℂ Ω (wordVector (fun t => B t) Ω n A z)
  have hh : DifferentiableOn ℂ F (tube openHalf n) :=
    (innerSL ℂ Ω).differentiable.comp_differentiableOn (vector_word_hol B hB Ω n A)
  have hc : ContinuousOn F (tube closedHalf n) :=
    (innerSL ℂ Ω).continuous.comp_continuousOn (vector_word_continuous B hB Ω n A)
  have hb (z) (hz : z ∈ tube closedHalf n) : ‖F z‖ ≤ ‖Ω‖^2 * ∏ i, ‖A i‖ := calc
    _ ≤ ‖Ω‖*‖wordVector (fun t => B t) Ω n A z‖ := norm_inner_le_norm _ _
    _ ≤ ‖Ω‖*((∏ i, ‖A i‖)*‖Ω‖) :=
      mul_le_mul_of_nonneg_left (vector_word_bound B hB Ω n A z hz) (norm_nonneg _)
    _ = _ := by ring
  let c := fun d => inner ℂ Ω (wordVector (fun (k : ℕ) x => (T^(k+1)) x) Ω n A d)
  have hi : IsInterpolation c F := ⟨hh,⟨_,fun z hz => hb z
    (fun i => show 0 ≤ (z i).re from (show 0 < (z i).re from hz i).le)⟩,
    fun d => congrArg (inner ℂ Ω) (vector_word_samples B T (evolution_sample T hT hn) Ω n A d)⟩
  exact ⟨hi,hc,hb,fun _ hG => interpolations_eqOn hG hi⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
