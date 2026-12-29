module
public import TruthMines.Results.VacuumCharacteristicRigidity.GridBend
public import TruthMines.Results.VacuumCharacteristicRigidity.VacuumEvolution
public import TruthMines.Results.VacuumCharacteristicRigidity.StripBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A divergence form of the mixed Ricci equation in a transported angular chart -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField I₄ M} {A : Marking M}
  {S : Set M} {d ε : ℝ} {p : M}


namespace Grid
variable {P : Grid M} {z Z t s n : ℝ}

/-- Torsion with its angular connection correction, pulled back to n=0. -/
def corrected (P : Grid M) (t s : ℝ) : ℝ :=
  P.b t s 0 * ((P.val t s 0).q + (P.val t s 0).w₂)

private theorem mixed (v : Spin ℝ) (j : Fin 4 → Spin ℝ)
    (h : v.contraction j 0 3 = 0) (hr : v.w₀ = v.y) :
    (j 0).q + (j 0).w₂ + (v.a/2+v.x)*(v.q+v.w₂) =
    (j 2).w₀ - 2*(v.a/2-v.x)*v.q - 2*v.y*v.p := by
  simp [Spin.contraction,Spin.component,Spin.Γ,Fin.sum_univ_four,hr] at h
  linarith only [h]

namespace Strip
variable (H : Strip P g D T A S d ε z Z p)

private theorem small_pair (v : Spin ℝ) (h : v.torsionSq ≤ ε/z) (he : 1 ≤ ε/z) :
    |v.p| ≤ ε/z ∧ |v.q| ≤ ε/z := by
  unfold Spin.torsionSq at h
  constructor <;> apply le_of_sq_le_sq _ (zero_le_one.trans he) <;> rw [sq_abs] <;>
    nlinarith only [h,he,sq_nonneg v.p,sq_nonneg v.q]

include H

theorem torsion_variation (ht : t ∈ Icc 0 (Z^4-z^4)) (hs : s ∈ Icc 0 (z^2)) :
    |(P.val t s 0).q - (P.val t 0 0).q| ≤ 4*ε*z := by
  have h : |(P.val t s 0).q - (P.val t 0 0).q| ≤ 4*(ε/z)*(s-0) := by
    refine two_sided (f := fun x => (P.val t x 0).q) hs.1 ?_
    intro x hx
    have hs' : x ∈ Icc 0 (z^2) := ⟨hx.1,hx.2.trans hs.2⟩
    have hn : (0:ℝ) ∈ Icc 0 (z^2) := left_mem_Icc.mpr (sq_nonneg z)
    obtain ⟨hp,_,hb,_,_,B,R⟩ := H.box.grid _ ht _ (short hs') _ hn
    have hv : B.val = P.val t x 0 := by rw [Frame.val,R.coeff];rfl
    have hh := R.cal.screen.2.2.2.1
    have h₂ : |B.val.w₂|^2 ≤ ε/z := by
      rw [sq_abs,hv,le_div_iff₀ H.pos,mul_comm]
      exact (H.box.bend t ht x hs').rotation
    have he : B.val.torsionSq ≤ ε/z := by rw [hv];exact (H.optical ht (short hs') hn).2.2.2
    have h₁ : |B.val.t₁₂ B.jet| ≤ ε/z :=
      (le_div_iff₀ H.pos).mpr (by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (H.depth ht (short hs') hn) (abs_nonneg _)).trans hh)
    have bound : |(B.jet 2).q| ≤ 2*(ε/z) := by
      rw [sq_abs] at h₂
      unfold Spin.t₁₂ at h₁
      unfold Spin.torsionSq at he
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp h₁,h₂,he,sq_nonneg B.val.q,
        sq_nonneg (B.val.w₂+B.val.p),sq_nonneg (B.val.w₂-B.val.p)]
    obtain ⟨_,_,_,_,_,_,_,_,hq,_⟩ := B.regular
    have rate : Rate (P.b t x 0 • B.E 2 (P.point t x 0)) P.spin.q
        (P.b t x 0 * (B.jet 2).q) := by
      rw [← R.coeff]
      exact ⟨hq,by rw [map_smul];rfl⟩
    refine ⟨_,R.first.along rate,?_⟩
    rw [abs_mul,abs_of_nonneg (by linarith [hb.1] : 0 ≤ P.b t x 0)]
    linarith only [mul_le_mul hb.2 bound (abs_nonneg _) zero_le_two]
  have hz := H.pos
  rw [sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hs.2 (by linarith only [H.one])).trans
    (le_of_eq (by field_simp)))

variable (hD : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ D.toFun W)
  (htor : D.torsion = 0) (hr : ∀ p, ricciTensor D hD htor p = 0)
include hD htor hr

theorem balance (ht : t ∈ Icc 0 (Z^4-z^4)) (hs : s ∈ Icc 0 (z^2)) :
    DifferentiableAt ℝ (P.turn t) s ∧ |P.turn t s| ≤ 256*(ε/z) ∧
      ∃ u, HasDerivAt (fun v => P.corrected v s) u t ∧
        u ≤ deriv (P.turn t) s + 2048*(ε/z)^2 := by
  have hn : (0:ℝ) ∈ Icc 0 (z^2) := left_mem_Icc.mpr (sq_nonneg z)
  obtain ⟨_,_,hb,_,_,B,R⟩ := H.box.grid _ ht _ (short hs) _ hn
  obtain ⟨_,h₁,h₂,h₃⟩ := H.optical ht (short hs) hn
  have hv : B.val = P.val t s 0 := by rw [Frame.val,R.coeff];rfl
  obtain ⟨_,_,_,_,_,_,_,_,hq,_,_,h₀,_,hω,_⟩ := B.regular
  have rate : Rate (P.b t s 0 • B.E 2 (P.point t s 0)) P.spin.w₀
      (P.b t s 0 * (B.jet 2).w₀) := by
    rw [← R.coeff]
    exact ⟨h₀,by rw [map_smul];rfl⟩
  have turn : HasDerivAt (P.turn t) (P.b t s 0 * (B.jet 2).w₀) s := R.first.along rate
  have rate' : Rate (A.out (P.point t s 0)) (fun x => P.spin.q x + P.spin.w₂ x)
      ((B.jet 0).q + (B.jet 0).w₂) := by
    rw [← R.coeff,← R.cal.out.self_of_nhds]
    exact (Rate.self _ hq).add (Rate.self _ hω)
  have rt : HasDerivAt (fun v => (P.val v s 0).q + (P.val v s 0).w₂)
      ((B.jet 0).q + (B.jet 0).w₂) t := R.time.along rate'
  have hi := mixed B.val B.jet (B.contraction_zero hD htor (hr _) 0 3)
    (by rw [hv];exact R.rotation)
  rw [hv] at hi
  obtain ⟨hp,hq'⟩ := small_pair _ h₃ H.one
  refine ⟨turn.differentiableAt,show |(P.val t s 0).w₀| ≤ _ by rwa [R.rotation],
    _,R.rate_b.fun_mul rt,?_⟩
  rw [turn.deriv]
  have prod {u v : ℝ} (hu : |u| ≤ 256*(ε/z)) (hv : |v| ≤ ε/z) :
      |P.b t s 0 * u * v| ≤ 512*(ε/z)^2 := by
    have h : 0 ≤ ε/z := zero_le_one.trans H.one
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [hb.1] : 0 ≤ P.b t s 0)]
    linarith only [mul_le_mul (mul_le_mul hb.2 hu (abs_nonneg _) zero_le_two)
      hv (abs_nonneg _) (by positivity)]
  linarith only [congrArg (fun x => P.b t s 0 * x) hi,
    abs_le.mp (prod h₁ hq'),abs_le.mp (prod h₂ hp)]

end Strip

end Grid

end TruthMines.Results.VacuumCharacteristicRigidity
