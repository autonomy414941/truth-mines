module

public import TruthMines.Results.OpenErnstMap.Frozen
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # The scalar equation on the disk with its full transverse term -/

open Frozen

def potential (g : Sym2Field4) (ψ : Scalar) (p q : Vec4) :=
  complexify (X g q) (centered ψ (ψ p) q)

def entry (g : Sym2Field4) (i : Jx) (q : Vec4) :=
  complexify (part i (X g) q) (W g i q)

def symb (g : Sym2Field4) (q : Vec4) := complexify (shift g q) (scale g q)

def rhs (g : Sym2Field4) (q : Vec4) := complexify (br g q) (bi g q)

def horizontalEntry (g : Sym2Field4) (i : Jx) (q : Vec4) :=
  entry g i q + (A g i.succ q : ℂ) * entry g 2 q

def restriction (g : Sym2Field4) (ψ : Scalar) (p : Vec4) (Z : Height) :=
  potential g ψ p ∘ diskMap Z p

def discrepancyTerm (a z : ℂ) := (z.re : ℂ) + a * z.im

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p q : Vec4} {Z : Height}

lemma state_entry (g : Sym2Field4) (i : Jx) (q : Vec4) :
    state g 0 q i.succ = entry g i q := by
  change complexify (P g 0 i q) (W g i q) = _
  simp only [P, zero_mul, add_zero]
  rfl

lemma smooth_potential (h : Chart g U ψ) (hq : q ∈ U) (p : Vec4) :
    ContDiffAt ℝ ∞ (potential g ψ p) q :=
  smoothComplex (h.smoothα hq 0) (h.center_smooth hq _)

lemma derivative_entry (h : Chart g U ψ) (hq : q ∈ U) (p : Vec4) (i : Jx) :
    fderiv ℝ (potential g ψ p) q (basisVec4 i.succ) = entry g i q := by
  have hp := ((smooth_potential h hq p).differentiableAt (by simp)).hasFDerivAt
  apply Complex.ext
  · change Complex.reCLM (fderiv ℝ (potential g ψ p) q (basisVec4 i.succ)) = fderiv ℝ (Complex.reCLM ∘ potential g ψ p) q _
    rw [(Complex.reCLM.hasFDerivAt.comp q hp).fderiv]
    rfl
  · change Complex.imCLM (fderiv ℝ (potential g ψ p) q (basisVec4 i.succ)) = W g i q
    rw [← h.deriv hq (ψ p) i]
    change _ = fderiv ℝ (Complex.imCLM ∘ potential g ψ p) q _
    rw [(Complex.imCLM.hasFDerivAt.comp q hp).fderiv]
    rfl

lemma horizontal_eq (h : Chart g U ψ) (hr : Regular g U q) (p : Vec4) :
    horizontalEntry g 0 q + symb g q * horizontalEntry g 1 q =
      rhs g q * X g q := by
  obtain ⟨ha,hb⟩ := h.scalar_equations hr (ψ p)
  simp only [realRow,imagRow,act,Stationary.dot_reL,Stationary.dot_imL,h.deriv hr.mem] at ha hb
  apply Complex.ext
  · simpa [horizontalEntry, entry, symb, rhs, complexify, add_sub_assoc, add_assoc] using ha
  · simpa [horizontalEntry, entry, symb, rhs, complexify, add_sub_assoc, add_assoc] using hb

structure Lifted (g : Sym2Field4) (U : Set Vec4) (ψ : Scalar) (p : Vec4) (Z : Height)
    : Prop extends Chart g U ψ where
  base : Regular g U p
  lift : IsLift (A g 1) (A g 2) p Z
  null : X g p = 0

namespace Lifted
variable (h : Lifted g U ψ p Z)
include h

lemma model : Model (onDisk g Z) (0,p) := by
  obtain ⟨K,hk,ht⟩ := h.disk_tests h.lift h.base 0
  exact ⟨near_slice (h.smooth_disks h.lift h.base 0), K, hk, near_slice ht⟩

lemma near_reg : ∀ᶠ w in 𝓝 (0 : Plane), Regular g U (diskMap Z p w) :=
  (disk_limit h.lift).eventually (h.regular_nhds h.base)

lemma slice_smoothness : DiscSmooth (restriction g ψ p Z) := by
  filter_upwards [h.near_reg, disk_smooth h.lift] with w hw hd
  exact (smooth_potential h.toChart hw.mem p).comp w hd

lemma zero : restriction g ψ p Z 0 = 0 := by
  simp [restriction, disk_zero h.lift, potential, h.null, centered, complexify]
  rfl

lemma graph_derivatives :
    ∀ᶠ w in 𝓝 (0 : Plane),
      along ex (restriction g ψ p Z) w = entry g 0 (diskMap Z p w) +
        Complex.ofReal (along ex (heightAt Z p) w) * entry g 2 (diskMap Z p w) ∧
      along ey (restriction g ψ p Z) w = entry g 1 (diskMap Z p w) +
        Complex.ofReal (along ey (heightAt Z p) w) * entry g 2 (diskMap Z p w) := by
  filter_upwards [h.near_reg, near_slice h.lift.smooth] with w hw he
  have hf : ContDiffAt ℝ ∞ (heightAt Z p) w := slice_smooth he
  have hh := (smooth_potential h.toChart hw.mem p).differentiableAt (by simp)
  have ht (i : Jx) := derivative_entry h.toChart hw.mem p i
  unfold restriction diskMap at *
  rw [chain_lift hh hf, chain_lift hh hf]
  simp only [ex,ey,one_smul,zero_smul,add_zero,zero_add,map_add,map_smul,Complex.real_smul]
  rw [← ht 0,← ht 1,← ht 2]
  exact ⟨rfl,rfl⟩

lemma scalar_disk :
    ∀ᶠ w in 𝓝 (0 : Plane), cr (symb g (diskMap Z p w)) (restriction g ψ p Z) w =
      rhs g (diskMap Z p w) * X g (diskMap Z p w) +
      discrepancyTerm (symb g (diskMap Z p w)) (slice (onDisk g Z).z (0,p) w) *
        entry g 2 (diskMap Z p w) := by
  filter_upwards [h.near_reg,h.graph_derivatives] with w hw he
  rw [cr,he.1,he.2,← horizontal_eq h.toChart hw p]
  simp only [horizontalEntry,discrepancyTerm,slice,onDisk,complexify,defectX,defectY,
    diskMap,Complex.ofReal_sub,show (0:Jx).succ = 1 from rfl, show (1:Jx).succ = 2 from rfl]
  ring

end Lifted

end TruthMines.Results.OpenErnstMap
end
