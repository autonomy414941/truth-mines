/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Uniqueness of the four conformal-time model profiles

Actual positive reciprocal radius keeps the scalar autonomous field
smooth on a neighborhood of the two compact trajectory images.
Ordinary ODE uniqueness identifies the profiles up to their common
positive exit; this makes no assertion that a trajectory exists.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

/-- The regular conformal-time equations for reciprocal radius,
its proper-distance derivative, normalized lapse and normal lapse rate. -/
def staticConformalProfileRHS (Λ : ℝ) (z : ℝ×ℝ×ℝ×ℝ) : ℝ×ℝ×ℝ×ℝ :=
  let w := z.1
  let d := z.2.1
  let U := z.2.2.1
  let A := z.2.2.2
  (w*d, 1/(2*w)-Λ*w^2/3, w*A, -U*(1/w^2+Λ*w/3))

private theorem staticConformalProfileRHS_smoothAt (Λ : ℝ) {z : ℝ×ℝ×ℝ×ℝ}
    (h : 0<z.1) : ContDiffAt ℝ 1 (staticConformalProfileRHS Λ) z := by
  have hw : ContDiffAt ℝ 1 (fun x : ℝ×ℝ×ℝ×ℝ=>x.1) z := contDiffAt_fst
  have hd : ContDiffAt ℝ 1 (fun x : ℝ×ℝ×ℝ×ℝ=>x.2.1) z := contDiffAt_fst.comp z contDiffAt_snd
  have hu : ContDiffAt ℝ 1 (fun x : ℝ×ℝ×ℝ×ℝ=>x.2.2.1) z :=
    contDiffAt_fst.comp z (contDiffAt_snd.comp z contDiffAt_snd)
  have ha : ContDiffAt ℝ 1 (fun x : ℝ×ℝ×ℝ×ℝ=>x.2.2.2) z :=
    contDiffAt_snd.comp z (contDiffAt_snd.comp z contDiffAt_snd)
  have h2 : (2:ℝ)*z.1≠0 := mul_ne_zero (by norm_num) h.ne'
  have hw2 : z.1^2≠0 := pow_ne_zero _ h.ne'
  have h₂ := ((contDiffAt_const (c:=(1:ℝ))).div ((contDiffAt_const (c:=(2:ℝ))).mul hw) h2).sub
    (((contDiffAt_const (c:=Λ)).mul (hw.pow 2)).div_const 3)
  have h₄ := hu.neg.mul (((contDiffAt_const (c:=(1:ℝ))).div (hw.pow 2) hw2).add
    (((contDiffAt_const (c:=Λ)).mul hw).div_const 3))
  exact (hw.mul hd).prodMk (h₂.prodMk ((hw.mul ha).prodMk h₄))

/-- Literal uniqueness on the common closed admitted interval.
The actual derivatives need only be right derivatives before exit. -/
theorem staticConformalProfile_unique (Λ : ℝ) {L : ℝ}
    (f g : ℝ→ℝ×ℝ×ℝ×ℝ)
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hfpos : ∀t∈Icc 0 L,0<(f t).1) (hgpos : ∀t∈Icc 0 L,0<(g t).1)
    (hfD : ∀t∈Ico 0 L,HasDerivWithinAt f (staticConformalProfileRHS Λ (f t)) (Ici t) t)
    (hgD : ∀t∈Ico 0 L,HasDerivWithinAt g (staticConformalProfileRHS Λ (g t)) (Ici t) t)
    (hzero : f 0=g 0) : EqOn f g (Icc 0 L) := by
  let C := f '' Icc 0 L ∪ g '' Icc 0 L
  have hC : IsCompact C :=
    (isCompact_Icc.image_of_continuousOn hf).union (isCompact_Icc.image_of_continuousOn hg)
  have hpos (z : ℝ×ℝ×ℝ×ℝ) (hz : z∈C) : 0<z.1 := by
    rcases hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact hfpos t ht
    · exact hgpos t ht
  have hloc : LocallyLipschitzOn C (staticConformalProfileRHS Λ) := by
    intro z hz
    obtain ⟨K,s,hs,hK⟩ := (staticConformalProfileRHS_smoothAt Λ (hpos z hz)).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,hK⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hC hloc
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun _=>staticConformalProfileRHS Λ)
    (s:=fun _=>C) (K:=K) (fun _ _=>hK) hf hfD
    (fun t ht=>Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht))) hg hgD
    (fun t ht=>Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) hzero

/-- A positive normalized lapse with zero exit value cannot have
different exit lengths for the same initial data. -/
theorem staticConformalProfile_positive_exit_unique (Λ : ℝ) {L₁ L₂ : ℝ}
    (hL₁ : 0<L₁) (hL₂ : 0<L₂)
    (f g : ℝ→ℝ×ℝ×ℝ×ℝ)
    (hf : ContinuousOn f (Icc 0 L₁)) (hg : ContinuousOn g (Icc 0 L₂))
    (hfpos : ∀t∈Icc 0 L₁,0<(f t).1) (hgpos : ∀t∈Icc 0 L₂,0<(g t).1)
    (hfD : ∀t∈Ico 0 L₁,HasDerivWithinAt f (staticConformalProfileRHS Λ (f t)) (Ici t) t)
    (hgD : ∀t∈Ico 0 L₂,HasDerivWithinAt g (staticConformalProfileRHS Λ (g t)) (Ici t) t)
    (hzero : f 0=g 0)
    (hfu : ∀t∈Ioo 0 L₁,0<(f t).2.2.1)
    (hgu : ∀t∈Ioo 0 L₂,0<(g t).2.2.1)
    (hfe : (f L₁).2.2.1=0) (hge : (g L₂).2.2.1=0) :
    L₁=L₂ ∧ EqOn f g (Icc 0 L₁) := by
  have heq (L : ℝ) (h₁ : L≤L₁) (h₂ : L≤L₂) : EqOn f g (Icc 0 L) := by
    have a : Icc (0:ℝ) L⊆Icc 0 L₁ := fun _ ht=>⟨ht.1,ht.2.trans h₁⟩
    have b : Icc (0:ℝ) L⊆Icc 0 L₂ := fun _ ht=>⟨ht.1,ht.2.trans h₂⟩
    exact staticConformalProfile_unique Λ f g (hf.mono a) (hg.mono b)
      (fun t ht=>hfpos t (a ht)) (fun t ht=>hgpos t (b ht))
      (fun t ht=>hfD t ⟨ht.1,ht.2.trans_le h₁⟩)
      (fun t ht=>hgD t ⟨ht.1,ht.2.trans_le h₂⟩) hzero
  have h12 : L₁≤L₂ := by
    by_contra! h
    have hE := congrArg (fun z : ℝ×ℝ×ℝ×ℝ=>z.2.2.1)
      (heq L₂ h.le le_rfl ⟨hL₂.le,le_rfl⟩)
    exact (hfu L₂ ⟨hL₂,h⟩).ne' (hE.trans hge)
  have h21 : L₂≤L₁ := by
    by_contra! h
    have hE := congrArg (fun z : ℝ×ℝ×ℝ×ℝ=>z.2.2.1)
      (heq L₁ le_rfl h.le ⟨hL₁.le,le_rfl⟩)
    exact (hgu L₁ ⟨hL₁,h⟩).ne' (hE.symm.trans hfe)
  exact ⟨le_antisymm h12 h21,heq L₁ le_rfl h12⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
