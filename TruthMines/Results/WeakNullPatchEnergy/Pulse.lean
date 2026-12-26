module

public import TruthMines.Results.WeakNullPatchEnergy.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A Lorentzian metric with angular concentration and its true Levi-Civita connection -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Concentration

open Optical ContinuousLinearMap

def X₁ : Plane →L[ℝ] ℝ := fst ℝ ℝ ℝ
def X₂ : Plane →L[ℝ] ℝ := snd ℝ ℝ ℝ
def V : Event →L[ℝ] ℝ := fst ℝ ℝ _
def I : Event →L[ℝ] ℝ := X₁.comp ((fst ℝ Plane ℝ).comp (snd ℝ ℝ _))
def J : Event →L[ℝ] ℝ := X₂.comp ((fst ℝ Plane ℝ).comp (snd ℝ ℝ _))

def tensor (A B : Event →L[ℝ] ℝ) (W : Event) : Event →L[ℝ] Event →L[ℝ] Event :=
  A.smulRight (B.smulRight W)

def sym (A B : Event →L[ℝ] ℝ) (W : Event) : Event →L[ℝ] Event →L[ℝ] Event :=
  tensor A B W + tensor B A W

def gamma (p : Event) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  X₁.smulRight X₁ + X₂.smulRight X₂ +
    w p • (X₁.smulRight X₂ + X₂.smulRight X₁) + w p ^ 2 • X₁.smulRight X₁

/-- Splitting the Christoffels into time-independent tensors keeps their
smoothness separate from evaluation on the slots. -/
def christ (p : Event) : Event →L[ℝ] Event →L[ℝ] Event :=
  wx p • tensor I I (ang ey) +
  (wv p / 4) • (sym I J U + w p • sym I I U) +
  (wv p / 2) • (sym V J (ang ex) + w p • sym V I (ang ex) +
    sym V I (ang ey) - w p • sym V J (ang ey) - w p ^ 2 • sym V I (ang ey))

/-- The metric is `-4 du dv + dx² + (dy + w dx)²`. -/
def pulse : Optical := ⟨fun _ => 1,fun _ => 0,gamma,christ⟩

def B (p : Event) (x : Plane) := x.2 + w p * x.1

variable {p : Event}

lemma gamma_eq (p : Event) (x y : Plane) :
    pulse.γ p x y = x.1*y.1 + B p x * B p y := by
  simp [pulse,gamma,X₁,X₂,B]
  ring

lemma metric_eq (p X Z : Event) :
    pulse.metric p X Z = -2 * (X.2.2 * Z.1 + X.1 * Z.2.2) +
      (X.2.1.1 * Z.2.1.1 + B p X.2.1 * B p Z.2.1) := by
  rw [metric,gamma_eq]
  simp [screen,pulse]

lemma christ_eq (p X Z : Event) :
    pulse.Γ p X Z =
      (0, (wv p / 2 * (X.1 * B p Z.2.1 + Z.1 * B p X.2.1),
           wx p * X.2.1.1 * Z.2.1.1 + wv p / 2 * (X.1 * Z.2.1.1 + Z.1 * X.2.1.1) -
             w p * (wv p / 2 * (X.1 * B p Z.2.1 + Z.1 * B p X.2.1))),
       wv p / 4 * (X.2.1.1 * B p Z.2.1 + Z.2.1.1 * B p X.2.1)) := by
  ext <;> simp [pulse,christ,sym,tensor,I,J,V,X₁,X₂,ang,U,ex,ey,B] <;> ring_nf
  simp

lemma q_eq (p : Event) (x y : Plane) :
    pulse.Q p x y = wv p / 4 * (x.1 * B p y + y.1 * B p x) := by
  rw [Q,christ_eq]
  rfl

lemma gamma_smooth (hp : p ∈ slab) : ContDiffAt ℝ ∞ pulse.γ p := by
  let _ : IsBoundedSMul ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Plane →L[ℝ] Plane →L[ℝ] ℝ)
  have hw := w_smooth hp
  exact (contDiffAt_const.add (hw.smul contDiffAt_const)).add
    ((hw.pow 2).smul contDiffAt_const)

lemma christ_smooth (hp : p ∈ slab) : ContDiffAt ℝ ∞ pulse.Γ p := by
  let _ : IsBoundedSMul ℝ (Event →L[ℝ] Event →L[ℝ] Event) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Event →L[ℝ] Event →L[ℝ] Event)
  have hw := w_smooth hp
  have ht := wv_smooth hp
  have h4 : ContDiffAt ℝ ∞ (fun z => wv z / 4) p :=
    ht.div contDiffAt_const (by norm_num)
  have h2 : ContDiffAt ℝ ∞ (fun z => wv z / 2) p :=
    ht.div contDiffAt_const (by norm_num)
  exact (((wx_smooth hp).smul contDiffAt_const).add
    (h4.smul (contDiffAt_const.add (hw.smul contDiffAt_const)))).add
      (h2.smul ((((contDiffAt_const.add (hw.smul contDiffAt_const)).add
        contDiffAt_const).sub (hw.smul contDiffAt_const)).sub
          ((hw.pow 2).smul contDiffAt_const)))

lemma metric_derivative (hp : p ∈ slab) (X Y Z : Event) :
    pulse.dg p X Y Z = (wv p * X.1 + wx p * X.2.1.1) *
      (Y.2.1.1 * B p Z.2.1 + Z.2.1.1 * B p Y.2.1) := by
  have h := ((w_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have hx (x : Plane) := (hasFDerivAt_const (𝕜 := ℝ) x.2 p).fun_add
    (h.fun_mul (hasFDerivAt_const x.1 p))
  have hd := (hasFDerivAt_const (𝕜 := ℝ)
    (-2 * (Y.2.2 * Z.1 + Y.1 * Z.2.2)) p).fun_add
      ((hasFDerivAt_const (Y.2.1.1 * Z.2.1.1) p).fun_add
        ((hx Y.2.1).fun_mul (hx Z.2.1)))
  unfold dg
  simp_rw [metric_eq, B]
  rw [hd.fderiv]
  simp [w_diff hp]
  ring

lemma regular : pulse.regular := by
  intro p hp
  refine ⟨contDiffAt_const,contDiffAt_const,gamma_smooth hp,christ_smooth hp,?_,?_,?_⟩
  · intro x y
    rw [gamma_eq,gamma_eq]
    ring
  · intro X Y
    rw [christ_eq,christ_eq]
    ext <;> dsimp <;> ring
  intro X Y Z
  simp only [metric_eq,christ_eq,metric_derivative hp,B]
  ring

lemma null_identities : pulse.nullIdentities := by
  intro p _
  have hL : pulse.L p = (1,0,0) := rfl
  have h : pulse.Γ p U U = 0 := by
    rw [christ_eq]
    simp [U,B]
  refine ⟨?_,?_,?_,?_⟩
  · intro X
    simp [hL,christ_eq,B]
  · intro X
    rw [christ_eq]
  · rw [christ_eq]
    simp [pulse]
  rw [h]
  simp

end Concentration

end TruthMines.Results.WeakNullPatchEnergy

