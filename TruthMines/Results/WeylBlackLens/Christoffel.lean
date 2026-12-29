module

public import TruthMines.Results.WeylBlackLens.Currents
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Connection coefficients and traces of the five-dimensional block metric
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {A : Plane → ℝ}

theorem Chart.metric_inv (h : w.Chart S) (hp : 0 < p.1) (ha : 0 < A p) :
    (w.metric A p)⁻¹ = fromBlocks ((A p)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
      (w.g p)⁻¹ := by
  apply inv_eq_left_inv
  rw [metric,fromBlocks_multiply,nonsing_inv_mul _ (h.unit hp)]
  simp [smul_smul,ha.ne']

theorem Chart.symmetric_dg (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    (w.dg a p)ᵀ = w.dg a p := by
  ext i j
  have he : (fun q => w.g q j i) =ᶠ[𝓝 p] fun q => w.g q i j := by
    filter_upwards [nearby hp] with q hq
    exact congrArg (fun m : Mat => m i j) (h.symmetry q hq.le)
  have ht := congrArg (fun m : Plane →L[ℝ] ℝ => m (dir a)) (he.fderiv_eq (𝕜 := ℝ))
  simpa only [entry_rate (h.diff_g hp),h.rate_g hp] using! ht

theorem Chart.raised (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    w.dg a p * (w.g p)⁻¹ = w.logRate a p := by
  rw [dg,mul_assoc,mul_nonsing_inv _ (h.unit hp),mul_one]

theorem Chart.symmetric_square (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    (w.logRate a p * w.dg a p)ᵀ = w.logRate a p * w.dg a p := by
  rw [← h.raised hp a,transpose_mul,transpose_mul,h.symmetric_dg hp,transpose_nonsing_inv,
    h.symmetry p hp.le,mul_assoc]

def baseRate (A : Plane → ℝ) (a : Fin 2) (q : Plane) := fderiv ℝ A q (dir a)

def dBlock (w : Weyl) (A : Plane → ℝ) (p : Plane) : Slot → Matrix Slot Slot ℝ
  | .inl a => fromBlocks (baseRate A a p • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 (w.dg a p)
  | .inr _ => 0

theorem Chart.d_metric (h : w.Chart S) (hp : 0 < p.1) (hd : DifferentiableAt ℝ A p)
    (a i j : Slot) :
    rate a (fun q => w.metric A q i j) p = w.dBlock A p a i j := by
  cases a with
  | inr => rfl
  | inl a =>
    cases i <;> cases j
    · simp only [metric,rate,dBlock,fromBlocks_apply₁₁,Matrix.smul_apply,smul_eq_mul,baseRate]
      rw [fderiv_mul_const hd]
      simp [mul_comm]
    · simp [metric,rate,dBlock]
    · simp [metric,rate,dBlock]
    · simp only [metric,rate,dBlock,fromBlocks_apply₂₂,entry_rate (h.diff_g hp),h.rate_g hp]

end Weyl

/-! ## Christoffel symbols with two transverse and three commuting directions -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

open TruthMines.Core.Geometry.Lorentzian

variable {A : Plane → ℝ}

def α (A : Plane → ℝ) (a : Fin 2) (p : Plane) := (2*A p)⁻¹ * baseRate A a p

def δ (a b : Fin 2) : ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) a b

def baseSymbol (A : Plane → ℝ) (p : Plane) (a b c : Fin 2) :=
  α A b p * δ c a + α A c p * δ b a - α A a p * δ b c

def normalSymbol (w : Weyl) (A : Plane → ℝ) (a : Fin 2) (p : Plane) :=
  (-(2*A p)⁻¹) • w.dg a p

def Γ (w : Weyl) (A : Plane → ℝ) (p : Plane) : Slot → Slot → Slot → ℝ
  | .inl a,.inl b,.inl c => baseSymbol A p a b c
  | .inl a,.inr i,.inr j => w.normalSymbol A a p i j
  | .inr k,.inl a,.inr i => 1/2 * w.logRate a p i k
  | .inr k,.inr i,.inl a => 1/2 * w.logRate a p i k
  | _,_,_ => 0

private theorem select (r : ℝ) (a : Fin 2) (f : Fin 2 → ℝ) :
    ∑ b, (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b * f b = r * f a := by
  simp [Matrix.one_apply]

private theorem contract (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) (k i : Fin 3) :
    ∑ j, (w.g p)⁻¹ k j * w.dg a p i j = w.logRate a p i k := by
  rw [← h.raised hp a,Matrix.mul_apply]
  have hs : (w.g p)⁻¹ᵀ = (w.g p)⁻¹ := by rw [transpose_nonsing_inv,h.symmetry p hp.le]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_comm,← hs]
    simp only [transpose_apply]
    exact congrArg (fun m : Mat => w.dg a p i j * m k j) hs

theorem Chart.christoffel (h : w.Chart S) (hp : 0 < p.1) (ha : 0 < A p)
    (hd : DifferentiableAt ℝ A p) (a b c : Slot) :
    Coordinate.christoffel rate (w.metric A) p a b c = w.Γ A p a b c := by
  rw [Coordinate.christoffel,h.metric_inv hp ha]
  simp only [h.d_metric hp hd,Fintype.sum_sum_type]
  cases a <;> cases b <;> cases c <;>
    simp only [Γ,dBlock,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,zero_add,sub_zero,
      zero_sub,mul_zero,contract h hp,select]
  · simp only [baseSymbol,α,δ,Matrix.smul_apply,smul_eq_mul,_root_.mul_inv_rev]
    ring
  · simp only [normalSymbol,Matrix.smul_apply,smul_eq_mul,_root_.mul_inv_rev]
    ring

end Weyl

/-! ## The coordinate Ricci tensor and the trace of the connection -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

open TruthMines.Core.Geometry.Lorentzian

variable {A : Plane → ℝ}

structure Conformal (A : Plane → ℝ) (p : Plane) : Prop where
  pos : 0 < A p
  smooth : ContDiffAt ℝ 2 A p

theorem Conformal.diff (ha : Conformal A p) : DifferentiableAt ℝ A p :=
  ha.smooth.differentiableAt (by norm_num)

theorem Conformal.around (ha : Conformal A p) : ∀ᶠ q in 𝓝 p, Conformal A q := by
  filter_upwards [ha.smooth.continuousAt.eventually (lt_mem_nhds ha.pos),
    ha.smooth.eventually (by simp)] with q hq hs
  exact ⟨hq,hs⟩

theorem Chart.connection_rate (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (d a b c : Slot) :
    rate d (fun q => Coordinate.christoffel rate (w.metric A) q a b c) p =
    rate d (fun q => w.Γ A q a b c) p := by
  have he : (fun q => Coordinate.christoffel rate (w.metric A) q a b c) =ᶠ[𝓝 p]
      fun q => w.Γ A q a b c := by
    filter_upwards [nearby hp,ha.around] with q hq hh using h.christoffel hq hh.pos hh.diff a b c
  cases d
  · rw [rate,rate,he.fderiv_eq]
  · rfl

def connectionTrace (w : Weyl) (A : Plane → ℝ) (p : Plane) (k : Slot) :=
  ∑ a, w.Γ A p a a k

theorem Chart.connect_base (h : w.Chart S) (hp : 0 < p.1) (A : Plane → ℝ) (a : Fin 2) :
    w.connectionTrace A p (.inl a) = 2*α A a p + (dir a).1/p.1 := by
  rw [connectionTrace,Fintype.sum_sum_type]
  simp only [Γ,← Finset.mul_sum]
  change _ + 1/2 * (w.logRate a p).trace = _
  rw [h.trace_log hp]
  fin_cases a <;> simp [baseSymbol,δ,Matrix.one_apply,Fin.sum_univ_succ] <;> ring

theorem connect_cyclic (w : Weyl) (A : Plane → ℝ) (p : Plane) (i : Fin 3) :
    w.connectionTrace A p (.inr i) = 0 := by
  simp [connectionTrace,Γ]

theorem Chart.ricci_sum (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p) (i j : Slot) :
    w.ricci A p i j =
      (∑ a, rate a (fun q => w.Γ A q a j i) p) -
      (∑ a, rate j (fun q => w.Γ A q a a i) p) +
      (∑ k, w.connectionTrace A p k * w.Γ A p k j i) -
      ∑ a, ∑ k, w.Γ A p a j k * w.Γ A p k a i := by
  simp only [ricci,Coordinate.ricci,Coordinate.riemann,h.connection_rate hp ha,
    h.christoffel hp ha.pos ha.diff,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    add_sub_assoc,connectionTrace,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun a k => w.Γ A p a a k * w.Γ A p k j i)]

theorem Chart.ricci_left (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (a : Fin 2) (i : Fin 3) : w.ricci A p (.inl a) (.inr i) = 0 := by
  rw [h.ricci_sum hp ha]
  simp [Fintype.sum_sum_type,Γ,rate,connect_cyclic]

theorem Chart.ricci_right (h : w.Chart S) (hp : 0 < p.1) (ha : Conformal A p)
    (a : Fin 2) (i : Fin 3) : w.ricci A p (.inr i) (.inl a) = 0 := by
  rw [h.ricci_sum hp ha]
  simp [Fintype.sum_sum_type,Γ,rate,connect_cyclic]

end Weyl

end

end TruthMines.Results.WeylBlackLens
