module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowImpulseIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-window compensation of optical cost and gradient potential

The unweighted optical cost is independent of the position of a
compact exponential-area window, whereas the exact torsion gradient
moment is multiplied by its exponential position. Two separated
windows therefore adjust these two quantities independently with
strictly positive squared amplitudes. A scalar offset of the gradient
potential has no torsion effect.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Reservoir

open Pulse TruthMines.BlackHoleUniqueness

def firstSquare (c k₁ k₂ C W : ℝ) := (k₂*C-c*W)/(c*(k₂-k₁))
def secondSquare (c k₁ k₂ C W : ℝ) := (c*W-k₁*C)/(c*(k₂-k₁))

lemma squares_pos {c k₁ k₂ C W : ℝ} (hc : 0<c) (hk : k₁<k₂)
    (h₁ : k₁*C<c*W) (h₂ : c*W<k₂*C) :
    0<firstSquare c k₁ k₂ C W ∧ 0<secondSquare c k₁ k₂ C W :=
  ⟨div_pos (sub_pos.mpr h₂) (mul_pos hc (sub_pos.mpr hk)),
    div_pos (sub_pos.mpr h₁) (mul_pos hc (sub_pos.mpr hk))⟩

theorem squares_spec {c k₁ k₂ C W : ℝ} (hc : c≠0) (hk : k₁≠k₂) :
    c*(firstSquare c k₁ k₂ C W+secondSquare c k₁ k₂ C W)=C ∧
    k₁*firstSquare c k₁ k₂ C W+k₂*secondSquare c k₁ k₂ C W=W := by
  unfold firstSquare secondSquare
  constructor <;> field_simp [hc,sub_ne_zero.mpr hk.symm] <;> ring

def costCoefficient := Waveform.cost Waveform.loop Waveform.loop
def potentialCoefficient (o : ℝ) := Real.exp o*Waveform.flux Waveform.loop Waveform.loop/2

lemma costCoefficient_pos : 0<costCoefficient := Waveform.cost_pos

lemma potentialCoefficient_strict {o₁ o₂ : ℝ} (ho : o₁<o₂) :
    potentialCoefficient o₁<potentialCoefficient o₂ := by
  unfold potentialCoefficient
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr ho) Waveform.flux_pos) (by norm_num)

/-- Cutoff-supported smooth amplitudes with independent optical
cost and exact gradient potential. The strict pointwise inequalities
are ensured by the two uniform offset constants in the controller. -/
theorem smooth_amplitudes {o₁ o₂ : ℝ} (ho : o₁<o₂) {C W χ : Pt2→ℝ}
    (hC : ContDiff ℝ ∞ C) (hW : ContDiff ℝ ∞ W) (hχ : ContDiff ℝ ∞ χ)
    (h₁ : ∀ p,potentialCoefficient o₁*C p<costCoefficient*W p)
    (h₂ : ∀ p,costCoefficient*W p<potentialCoefficient o₂*C p) :
    ∃ a b : Pt2→ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      (∀ p,χ p=0→a p=0 ∧ b p=0) ∧
      (∀ p,costCoefficient*(a p^2+b p^2)=χ p^2*C p ∧
        potentialCoefficient o₁*a p^2+potentialCoefficient o₂*b p^2=χ p^2*W p) := by
  let c := costCoefficient
  let k₁ := potentialCoefficient o₁
  let k₂ := potentialCoefficient o₂
  let A p := firstSquare c k₁ k₂ (C p) (W p)
  let B p := secondSquare c k₁ k₂ (C p) (W p)
  have hc := costCoefficient_pos
  have hk := potentialCoefficient_strict ho
  have hp (p : Pt2) : 0<A p ∧ 0<B p := squares_pos hc hk (h₁ p) (h₂ p)
  have hA : ContDiff ℝ ∞ A := by dsimp [A,firstSquare]; fun_prop
  have hB : ContDiff ℝ ∞ B := by dsimp [B,secondSquare]; fun_prop
  refine ⟨fun p=>χ p*Real.sqrt (A p),fun p=>χ p*Real.sqrt (B p),
    hχ.mul (hA.sqrt fun p=>(hp p).1.ne'),hχ.mul (hB.sqrt fun p=>(hp p).2.ne'),?_,?_⟩
  · intro p h
    simp [h]
  · intro p
    obtain ⟨ha,hb⟩ := squares_spec (C:=C p) (W:=W p) hc.ne' hk.ne
    change c*(A p+B p)=C p at ha
    change k₁*A p+k₂*B p=W p at hb
    rw [mul_pow,mul_pow,Real.sq_sqrt (hp p).1.le,Real.sq_sqrt (hp p).2.le]
    constructor
    · linear_combination (χ p)^2*ha
    · linear_combination (χ p)^2*hb

/-- A pair of positive weights can absorb arbitrary bounded signed
angle-dependent deviations by adding uniform optical and potential
budgets. This proof does not presume positivity of the target
deviations. -/
theorem uniform_offsets {c k₁ k₂ m : ℝ} (hc : 0<c) (hm₁ : k₁<m) (hm₂ : m<k₂)
    {C W : Pt2→ℝ} {M : ℝ} (hM : ∀ p,|C p|≤M ∧ |W p|≤M) :
    ∃ L : ℝ, 0<L ∧ ∀ p,
      k₁*(L+C p)<c*(m/c*L+W p) ∧
      c*(m/c*L+W p)<k₂*(L+C p) := by
  let L := 1+M*(c+|k₁|)/(m-k₁)+M*(c+|k₂|)/(k₂-m)
  have hM₀ : 0≤M := le_trans (abs_nonneg (C 0)) (hM 0).1
  have hL : 0<L := by
    dsimp [L]
    positivity
  refine ⟨L,hL,fun p=>?_⟩
  have p₁ : k₁*C p-c*W p≤M*(|k₁|+c) := by
    have h : k₁*C p≤ |k₁| *M := calc
      _≤ |k₁*C p| := le_abs_self _
      _=|k₁| *|C p| := abs_mul _ _
      _≤ |k₁| *M := mul_le_mul_of_nonneg_left (hM p).1 (abs_nonneg _)
    have h' := mul_le_mul_of_nonneg_left (abs_le.mp (hM p).2).1 hc.le
    linarith
  have p₂ : c*W p-k₂*C p≤M*(c+|k₂|) := by
    have h : -(k₂*C p)≤ |k₂| *M := calc
      _≤ |k₂*C p| := neg_le_abs _
      _=|k₂| *|C p| := abs_mul _ _
      _≤ |k₂| *M := mul_le_mul_of_nonneg_left (hM p).1 (abs_nonneg _)
    have h' := mul_le_mul_of_nonneg_left (abs_le.mp (hM p).2).2 hc.le
    linarith
  have hl₁ : M*(|k₁|+c)<(m-k₁)*L := by
    have h : 0<m-k₁ := sub_pos.mpr hm₁
    have h' : 0<k₂-m := sub_pos.mpr hm₂
    have hLt : M*(c+|k₁|)/(m-k₁)<L := by
      dsimp only [L]
      have hn : 0≤M*(c+|k₂|)/(k₂-m) := by positivity
      linarith
    have he : (m-k₁)*(M*(c+|k₁|)/(m-k₁))=M*(c+|k₁|) := by field_simp [h.ne']
    have hh := mul_lt_mul_of_pos_left hLt h
    rw [he] at hh
    linarith
  have hl₂ : M*(c+|k₂|)<(k₂-m)*L := by
    have h : 0<m-k₁ := sub_pos.mpr hm₁
    have h' : 0<k₂-m := sub_pos.mpr hm₂
    have hLt : M*(c+|k₂|)/(k₂-m)<L := by
      dsimp only [L]
      have hn : 0≤M*(c+|k₁|)/(m-k₁) := by positivity
      linarith
    have he : (k₂-m)*(M*(c+|k₂|)/(k₂-m))=M*(c+|k₂|) := by field_simp [h'.ne']
    have hh := mul_lt_mul_of_pos_left hLt h'
    rw [he] at hh
    exact hh
  have he : c*(m/c*L+W p)=m*L+c*W p := by field_simp [hc.ne'] <;> ring
  rw [he]
  constructor <;> linarith

end TruthMines.SubextremalKerrHorizonGluing.Optics.Reservoir
