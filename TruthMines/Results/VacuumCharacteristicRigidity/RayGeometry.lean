module
public import TruthMines.Results.VacuumCharacteristicRigidity.Flows
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A positive primitive bounding the concentration of the exterior shear -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
variable {A : Marking M} {S : Set M} {d ε : ℝ} {p : M}
  (H : Band A S d ε) {γ : ℝ → M} (G : Generator A S d γ)

namespace Marking

/-- Relative area, reciprocal area, and normalized area deficit. -/
def m (A : Marking M) (x : M) := Real.exp (A.f x)
def n (A : Marking M) (x : M) := Real.exp (-A.f x)
def deficit (A : Marking M) (x : M) := 1 - A.n x

theorem m_pos (A : Marking M) (x : M) : 0 < A.m x := Real.exp_pos _
theorem n_pos (A : Marking M) (x : M) : 0 < A.n x := Real.exp_pos _
theorem nm (A : Marking M) (x : M) : A.n x * A.m x = 1 := by
  rw [m,n,← Real.exp_add,neg_add_cancel,Real.exp_zero]

/-- The primitive of minus the weighted null shear energy. -/
def budget (A : Marking M) (x : M) := A.f x + A.z x ^ 4 * A.a x

end Marking

theorem start : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩

namespace Band

include H

theorem sq : 10^8 * ε^2 ≤ ε := by
  linarith only [mul_le_mul_of_nonneg_right H.size H.pos.le]

theorem four : 10^8 * ε^4 ≤ ε^2 := by
  linarith only [mul_le_mul_of_nonneg_right H.sq (sq_nonneg ε),
    mul_le_mul_of_nonneg_right H.at_most (sq_nonneg ε)]

theorem cutTrace (hp : p ∈ S) (hd : A.z p = d) : |d*A.a p| ≤ 2*ε := by
  obtain ⟨E⟩ := H.laws _ hp
  have b := (H.cut _ hp hd).1
  have v : (d*A.a p)^2 ≤ (2*ε)^2 := by
    linarith only [mul_le_mul_of_nonneg_left E.trace (sq_nonneg d),b,sq_nonneg ε]
  exact le_of_sq_le_sq (by rwa [sq_abs]) (mul_nonneg zero_le_two H.pos.le)

theorem zTrace (hp : p ∈ S) (hd : A.z p = d) : d^4 * |A.a p| ≤ 2*ε^4 := by
  have he := H.cutTrace hp hd
  rw [abs_mul,abs_of_pos H.width] at he
  have h := pow_le_pow_left₀ H.width.le H.small 3
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ d^3 from pow_nonneg H.width.le _),
    mul_le_mul_of_nonneg_right h H.pos.le]

end Band

namespace Generator
include G

theorem start_cut : A.z (γ 0) = d := by simpa using G.location 0 start

include H

theorem trace_le {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : A.a (γ t) ≤ A.a (γ 0) := by
  have hh : (A.a ∘ γ) t - (A.a ∘ γ) 0 ≤ 0*(t-0) :=
    one_sided ht.1 fun u hu => by
      have h := show u ∈ Ico (0:ℝ) 1 from ⟨hu.1,hu.2.trans_lt ht.2⟩
      obtain ⟨E⟩ := H.laws _ (G.stays h)
      exact ⟨_,G.along h E.a,mul_nonpos_of_nonneg_of_nonpos
        (speed_pos H.width h).le (neg_nonpos.mpr E.norm)⟩
  simpa [sub_nonpos] using hh

theorem expansion_le {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    A.z (γ t)^4 * A.a (γ t) ≤ 2*ε^4 * (1-t)^4 := by
  rw [G.location _ ht,mul_pow]
  have h := (G.trace_le H ht).trans (le_abs_self _)
  have u := (mul_le_mul_of_nonneg_left h (show 0 ≤ d^4 from by positivity)).trans
    (H.zTrace (G.stays start) G.start_cut)
  linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ (1-t)^4 from by positivity)]

theorem log_step {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (h : s ≤ t) : A.f (γ t) - A.f (γ s) ≤ 8*ε^4 := by
  have hh : (A.f ∘ γ) t - (A.f ∘ γ) s ≤ 8*ε^4*(t-s) := by
    refine one_sided h fun u hu => ?_
    have xu : u ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans hu.1,hu.2.trans_lt ht.2⟩
    obtain ⟨E⟩ := H.laws _ (G.stays xu)
    refine ⟨_,G.along xu E.f,?_⟩
    have v := (G.trace_le H xu).trans (le_abs_self _)
    have h1 : speedR d u ≤ 4*d^4 := by
      have h' := pow_le_pow_left₀ (sub_pos.mpr xu.2).le (show 1-u ≤ 1 by linarith [xu.1]) 3
      unfold speedR
      linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ d^4 by positivity)]
    refine (mul_le_mul_of_nonneg_left v (speed_pos H.width xu).le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h1 (abs_nonneg (A.a (γ 0))),
      H.zTrace (G.stays start) G.start_cut]
  exact hh.trans (mul_le_of_le_one_right (by positivity) (by linarith [hs.1,ht.2]))

omit H in
theorem budget_rate {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (E : Equations A ε (γ t)) :
    HasDerivAt (fun s => A.f (γ s) + (d*(1-s))^4*A.a (γ s))
      (-(speedR d t)*(A.z (γ t)^4)*A.X (γ t)) t := by
  have h := (G.along ht E.f).add
    (((((hasDerivAt_id' t).const_sub 1).const_mul d).pow 4).mul (G.along ht E.a))
  convert h using 1
  · rfl
  · simp only [speedR,G.location _ ht,Function.comp_apply,Pi.pow_apply]
    ring

theorem budget_nonneg {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : 0 ≤ A.budget (γ t) := by
  have lim : Tendsto (A.budget ∘ γ) (𝓝[<] 1) (𝓝 0) := by
    simpa only [zero_add] using! G.area.add G.scaled_expansion
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
  have xs : s ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hs.1.le,hs.2⟩
  let f := fun u => A.f (γ u) + (d*(1-u))^4*A.a (γ u)
  have hv : f s - f t ≤ 0*(s-t) := by
    refine one_sided hs.1.le fun u hu => ?_
    have xu : u ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hu.1,hu.2.trans_lt hs.2⟩
    obtain ⟨E⟩ := H.laws _ (G.stays xu)
    refine ⟨_,G.budget_rate xu E,?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (speed_pos H.width xu).le) (by positivity)) E.norm
  simp only [Function.comp_apply,Marking.budget,G.location _ ht,G.location _ xs]
  exact sub_nonpos.mp (hv.trans (by simp))

theorem trace_floor {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : -2*ε^4 ≤ A.f (γ t) := by
  have h := G.budget_nonneg H ht
  unfold Marking.budget at h
  have h' := pow_le_pow_left₀ (sub_pos.mpr ht.2).le (show 1-t ≤ 1 by linarith [ht.1]) 4
  linarith only [h,G.expansion_le H ht,
    mul_le_mul_of_nonneg_left h' (show 0 ≤ ε^4 by positivity)]

end Generator

end TruthMines.Results.VacuumCharacteristicRigidity
