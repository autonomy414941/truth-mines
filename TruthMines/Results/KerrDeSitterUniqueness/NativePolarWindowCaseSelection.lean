/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarWindowNormalization
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! # Subsequence selection for the six polar charts

This is only the finite-chart and bounded/escaping corner-time
selection in the actual failure sequence. The selected energies,
physical margins and fixed-spin family conditions are preserved. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def NativePolarWindow.label : NativePolarWindow → Sum (Bool × Bool) Bool
  | .corner left north _ => .inl (left,north)
  | .axis north _ _ => .inr north

private def NativePolarWindow.cornerTime : NativePolarWindow → ℝ
  | .corner _ _ t => t
  | .axis _ _ _ => 0

private def NativePolarWindow.axisFirst : NativePolarWindow → ℝ
  | .axis _ a _ => a
  | .corner _ _ _ => 0

private def NativePolarWindow.axisLast : NativePolarWindow → ℝ
  | .axis _ _ b => b
  | .corner _ _ _ => 0

private theorem corner_of_label {w:NativePolarWindow}{left north:Bool}
    (h:w.label=Sum.inl (left,north)):
    w=.corner left north w.cornerTime:=by
  cases w with
  | corner l n t =>
      simp [NativePolarWindow.label] at h
      rcases h with ⟨rfl,rfl⟩
      rfl
  | axis n a b => simp [NativePolarWindow.label] at h

private theorem axis_of_label {w:NativePolarWindow}{north:Bool}
    (h:w.label=Sum.inr north):
    w=.axis north w.axisFirst w.axisLast:=by
  cases w with
  | corner l n t => simp [NativePolarWindow.label] at h
  | axis n a b =>
      simp [NativePolarWindow.label] at h
      subst north
      rfl

private theorem bounded_or_escaping (t:ℕ→ℝ):
    (∃ C:ℝ,∀n,t n≤C) ∨ ∃ψ:ℕ→ℕ,StrictMono ψ∧Tendsto (fun n=>t (ψ n)) atTop atTop:=by
  by_cases h:∃C:ℝ,∀n,t n≤C
  · exact Or.inl h
  right
  have hp(N:ℕ):∃C:ℝ,∀n<N,t n≤C:=by
    induction N with
    | zero => exact ⟨0,by simp⟩
    | succ N ih =>
        obtain ⟨C,hC⟩:=ih
        refine ⟨max C (t N),?_⟩
        intro n hn
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hn'|rfl
        · exact (hC n hn').trans (le_max_left _ _)
        · exact le_max_right _ _
  have hf(k:ℕ):∃ᶠ n in atTop,(k:ℝ)<t n:=by
    apply frequently_atTop.2
    intro N
    by_contra! hh
    obtain ⟨C,hC⟩:=hp N
    apply h
    refine ⟨max C (k:ℝ),?_⟩
    intro n
    by_cases hn:n<N
    · exact (hC n hn).trans (le_max_left _ _)
    · exact (hh n (Nat.le_of_not_gt hn)).trans (le_max_right _ _)
  obtain ⟨ψ,hψ,hT⟩:=extraction_forall_of_frequently hf
  refine ⟨ψ,hψ,tendsto_atTop.2 ?_⟩
  intro b
  obtain ⟨N,hN⟩:=exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.le.trans ((Nat.cast_le.mpr hn).trans (hT n).le)

/-- Any sequence of actual windows admits a strictly increasing
subsequence in a single chart. Corner time is either bounded or
tends to infinity on the selected subsequence. -/
theorem nativePolarWindow_case_subsequence (w:ℕ→NativePolarWindow):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧
      ((∃(north:Bool)(a b:ℕ→ℝ),∀n,w (ψ n)=.axis north (a n) (b n)) ∨
       ∃(left north:Bool)(t:ℕ→ℝ),(∀n,w (ψ n)=.corner left north (t n))∧
         ((∃ C:ℝ,∀n,t n≤C) ∨ Tendsto t atTop atTop)):=by
  have H:∃ᶠ n in atTop,∃ l:Sum (Bool×Bool) Bool,(w n).label=l:=
    (Eventually.of_forall (fun n=>⟨(w n).label,rfl⟩)).frequently
  obtain ⟨l,hl⟩:=frequently_exists.1 H
  obtain ⟨ψ,hψ,hlabel⟩:=extraction_of_frequently_atTop hl
  cases l with
  | inr north =>
      exact ⟨ψ,hψ,Or.inl ⟨north,fun n=>(w (ψ n)).axisFirst,
        fun n=>(w (ψ n)).axisLast,fun n=>axis_of_label (hlabel n)⟩⟩
  | inl sides =>
      let t:ℕ→ℝ:=fun n=>(w (ψ n)).cornerTime
      have ht(n:ℕ):w (ψ n)=.corner sides.1 sides.2 (t n):=corner_of_label (hlabel n)
      rcases bounded_or_escaping t with h|⟨χ,hχ,hEsc⟩
      · exact ⟨ψ,hψ,Or.inr ⟨sides.1,sides.2,t,ht,Or.inl h⟩⟩
      · exact ⟨ψ∘χ,hψ.comp hχ,Or.inr
          ⟨sides.1,sides.2,t∘χ,fun n=>ht (χ n),Or.inr hEsc⟩⟩

/-- The same selection applied to the true fixed-spin failure
sequence, retaining its original normalizations, numerical energy
fractions, physical margins and family parameters. -/
theorem nativePolarWindow_failure_case_subsequence
    {Λ J A δ r0 d B:ℝ}(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(w:ℕ→NativePolarWindow)
    (hfamily:∀n,(S n).Λ=Λ∧(T n).J=J∧(S n).horizonAreaLeft≤A∧(S n).horizonAreaRight≤A)
    (hM:Tendsto (fun n=>nativePolarNormalization (S n) (T n) r0 δ B d) atTop atTop)
    (hE:∀n,(w n).Valid (S n) d∧
      nativePolarNormalization (S n) (T n) r0 δ B d/4<
        nativePolarWindowEnergy (S n) (T n) r0 δ B (w n)):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧
      (∀n,(S (ψ n)).Λ=Λ∧(T (ψ n)).J=J∧
        (S (ψ n)).horizonAreaLeft≤A∧(S (ψ n)).horizonAreaRight≤A)∧
      Tendsto (fun n=>nativePolarNormalization (S (ψ n)) (T (ψ n)) r0 δ B d) atTop atTop∧
      (∀n,nativePolarNormalization (S (ψ n)) (T (ψ n)) r0 δ B d/4<
        nativePolarWindowEnergy (S (ψ n)) (T (ψ n)) r0 δ B (w (ψ n)))∧
      ((∃(north:Bool)(a b:ℕ→ℝ),∀n,w (ψ n)=.axis north (a n) (b n)∧
          d≤a n∧a n≤b n∧b n≤(S (ψ n)).μ*Real.pi-d∧b n-a n≤1)∨
       ∃(left north:Bool)(t:ℕ→ℝ),(∀n,w (ψ n)=.corner left north (t n)∧0≤t n)∧
         ((∃C:ℝ,∀n,t n≤C)∨Tendsto t atTop atTop)):=by
  obtain ⟨ψ,hψ,hcases⟩:=nativePolarWindow_case_subsequence w
  refine ⟨ψ,hψ,fun n=>hfamily (ψ n),hM.comp hψ.tendsto_atTop,
    fun n=>(hE (ψ n)).2,?_⟩
  rcases hcases with ⟨north,a,b,hab⟩|⟨left,north,t,ht,hlim⟩
  · left
    refine ⟨north,a,b,fun n=>⟨hab n,?_⟩⟩
    simpa only [hab n,NativePolarWindow.Valid] using (hE (ψ n)).1
  · right
    refine ⟨left,north,t,fun n=>⟨ht n,?_⟩,hlim⟩
    simpa only [ht n,NativePolarWindow.Valid] using (hE (ψ n)).1

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
