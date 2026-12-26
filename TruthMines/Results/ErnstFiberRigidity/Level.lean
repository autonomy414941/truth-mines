module

public import TruthMines.Results.ErnstFiberRigidity.Transport
public import TruthMines.Results.StationaryPrehorizonClosure.DiskLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # The two scalar equations on a stationary chart -/

def level (g : Sym2Field4) (U : Set Vec4) (ψ : Scalar) (t a : ℝ) : Set Vec4 :=
  {p ∈ U | p 0 = t ∧ 0 < g p 0 3 ∧ X g p = 0 ∧ ψ p = a ∧ ¬ PrehorizonAt g U p}

def centered (ψ : Scalar) (a : ℝ) : Scalar := fun q => ψ q - a

/-- Smooth stationary vacuum with a local primitive of the twist. -/
structure Chart (g : Sym2Field4) (U : Set Vec4) (ψ : Scalar) : Prop extends Stationary g U where
  smooth : ContDiffOn ℝ ∞ ψ U
  twist : ∀ p ∈ U, ∀ i, pderiv4 i ψ p = tw g i p

variable {g : Sym2Field4} {U R : Set Vec4} {ψ : Scalar} {p : Vec4} {a t : ℝ}

theorem chart_of_volume (h : Stationary g U) (hs : ContDiffOn ℝ ∞ ψ U)
    (hw : ∀ p ∈ U, ∀ i, Real.sqrt (-(g p).det) * pderiv4 i ψ p =
      papapetrouFourForm4 timeField (fun _ => basisVec4 i) timeField g p) :
    Chart g U ψ := by
  refine ⟨h, hs, fun p hp i => ?_⟩
  have he := (TruthMines.DegenerateErgoregionKillingExtension.papapetrouFourForm4_eq_twist_contractions
    (T := timeField) (Z := fun _ => basisVec4 i) (h.vac.lorentzian p hp)).1
  apply mul_left_cancel₀ (h.density_pos hp).ne'
  rw [show density g p = Real.sqrt (-(g p).det) from rfl, hw p hp]
  apply he.trans
  simp [basisVec4, tw]

theorem level_slice (q : Vec4) (hq : q ∈ level g U ψ t a) : q 0 = t := hq.2.1

namespace Chart
variable (h : Chart g U ψ)
include h

lemma reg (hp : p ∈ level g U ψ t a) : Regular g U p := by
  apply h.regular_of_null hp.1 hp.2.2.2.1
  have hh := hp.2.2.1
  rw [h.sym hp.1 0 3] at hh
  exact hh

lemma center_smooth (hp : p ∈ U) (a : ℝ) : ContDiffAt ℝ ∞ (centered ψ a) p :=
  (h.smooth.contDiffAt (h.vacuum.open_domain.mem_nhds hp)).sub contDiffAt_const

lemma deriv (hp : p ∈ U) (a : ℝ) (i : Jx) :
    part i (centered ψ a) p = W g i p := by
  have hh := (h.smooth.contDiffAt (h.vacuum.open_domain.mem_nhds hp)).differentiableAt (by simp)
  unfold centered
  rw [part_sub hh (differentiableAt_const a)]
  change pderiv4 i.succ ψ p - pderiv4 i.succ (fun _ => a) p = _
  rw [h.twist p hp]
  simp [pderiv4, W]

lemma scalar_equations (hr : Regular g U p) (a : ℝ) :
    realRow (reL g) (imL g) (X g) (centered ψ a) p = br g p * X g p ∧
    imagRow (reL g) (imL g) (X g) (centered ψ a) p = bi g p * X g p := by
  have hw (L : Rows) : act L (centered ψ a) p = dot L (W g) p := by
    unfold act dot
    simp_rw [h.deriv hr.mem a]
  have hf (L : Rows) : act L (X g) p = dot L (P g 0) p := by
    simp only [act, dot, P, zero_mul, add_zero]
    rfl
  unfold realRow imagRow
  rw [hf, hf, hw, hw]
  exact ⟨h.real_eq hr _, h.imag_eq hr _⟩

lemma all_jets {v : Scalar}
    (hr : Transverse R (level g U ψ t a) t (reL g) (imL g) v) (n : ℕ) :
    Jets R n (X g) ∧ Jets R n (centered ψ a) := by
  have hb (p) (hp : p ∈ R) := h.regular_nhds (h.reg (hr.sub hp).1)
  induction n with
  | zero =>
    refine ⟨⟨fun p hp => (hb p hp).mono (fun _ hq => h.smoothα hq.mem 0),
      fun p hp => (hr.sub hp).1.2.2.2.1⟩, ?_⟩
    exact ⟨fun p hp => (hb p hp).mono (fun _ hq => h.center_smooth hq.mem a),
      fun p hp => sub_eq_zero.mpr (hr.sub hp).1.2.2.2.2.1⟩
  | succ n ih =>
    apply hr.raise ih.1 ih.2
    · have hs : Smooth R (br g) := fun p hp => (hb p hp).mono fun _ hq => h.smoothBr hq
      exact (ih.1.mul hs).congr (fun p hp =>
        (hb p hp).mono fun _ hq => (h.scalar_equations hq a).1.symm)
    · have hs : Smooth R (bi g) := fun p hp => (hb p hp).mono fun _ hq => h.smoothBi hq
      exact (ih.1.mul hs).congr (fun p hp =>
        (hb p hp).mono fun _ hq => (h.scalar_equations hq a).2.symm)

end Chart

end TruthMines.Results.ErnstFiberRigidity
end
