module
public import TruthMines.Results.VacuumCharacteristicRigidity.AreaFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An unstable area deficit excludes a hidden loss of area at the cut -/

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
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
variable {A : Marking M} {S : Set M} {d ε : ℝ} {p : M}
  (H : Band A S d ε) {γ : ℝ → M} (G : Generator A S d γ)

/-- Normalized derivative of the reciprocal area. -/
theorem deficit_rate {v : TangentSpace I₄ p} {c : ℝ}
    (h : Rate v A.f c) : Rate v A.deficit (A.n p * c) := by
  have hf := h.neg
  have hc := Real.hasDerivAt_exp (-A.f p)
  have hd := hc.differentiableAt.mdifferentiableAt
  have hm : Rate v A.n (A.n p * (-c)) := by
    refine ⟨hd.comp p hf.1,?_⟩
    change mvfderiv I₄ (Real.exp ∘ fun y => -A.f y) p v = _
    rw [mvfderiv_comp_apply p hd hf.1, mvfderiv_eq_fderiv, hc.hasFDerivAt.fderiv]
    change mvfderiv I₄ (fun y => -A.f y) p v * Real.exp (-A.f p) = _
    rw [hf.2,mul_comm]
    rfl
  have he := (Rate.const v 1).sub hm
  rw [mul_neg,zero_sub,neg_neg] at he
  exact he

namespace Generator
include G H

theorem drift_bound {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    |A.n (γ t) * A.e (γ t) + A.l (γ t) * A.deficit (γ t)| ≤
      256*ε^4*(1-t)^3 := by
  have b := mul_le_mul_of_nonneg_left (G.corrected_le H ht) (A.n_pos (γ t)).le
  have he : A.n (γ t) * A.e (γ t) + A.l (γ t) * A.deficit (γ t) =
      A.n (γ t) * A.corrected (γ t) := by
    unfold Marking.deficit Marking.corrected Marking.flux
    linear_combination -A.l (γ t) * A.nm (γ t)
  rw [he,abs_mul,abs_of_pos (A.n_pos _)]
  refine b.trans_eq ?_
  linear_combination 256*ε^4*(1-t)^3 * A.nm (γ t)

end Generator

namespace Band
include H

theorem drift_bound (hp : p ∈ S) :
    |A.n p * A.e p + A.l p * A.deficit p| ≤ 256*ε^4*(A.z p / d)^3 := by
  obtain ⟨γ,hγ,t,ht,rfl⟩ := H.flow.outgoing p hp
  rw [hγ.location t ht,mul_div_cancel_left₀ _ H.width.ne']
  exact hγ.drift_bound H ht

theorem reciprocal (hp : p ∈ S) : A.n p ≤ 2 := by
  obtain ⟨γ,hγ,t,ht,rfl⟩ := H.flow.outgoing p hp
  exact hγ.reciprocal H ht

private theorem cylinder_error (hp : p ∈ S) (hd : A.z p = d) :
    |A.n p * ((A.z p^4 - A.F p) * A.a p)| ≤ 8*ε^4 := by
  have hf := (H.cut _ hp hd).2.2.2.2
  have h1 : |d^4-A.F p| ≤ 2*d^4 := by
    rw [abs_le]; rw [abs_le] at hf
    constructor <;> linarith [hf,sq_nonneg (d^2)]
  rw [hd,abs_mul,abs_of_pos (A.n_pos _),abs_mul]
  refine (mul_le_mul (H.reciprocal hp)
    (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_two).trans ?_
  linarith only [H.zTrace hp hd]

/-- On the cylinder the normalized deficit is bounded above by 1.
If it exceeds the tolerance it grows at least linearly for all future
logarithmic time. This derives the first area bound without imposing
a uniform distortion bound on the screen. -/
theorem cut_deficit (hp : p ∈ S) (hd : A.z p = d) : A.deficit p ≤ ε^2 := by
  let f (x : M) := A.deficit x - ε^2
  have bound : ∀ x ∈ S, f x ≤ 1 := by
    intro x _
    dsimp [f,Marking.deficit]
    linarith only [A.n_pos x,sq_nonneg ε]
  suffices f p ≤ 0 from sub_nonpos.mp this
  refine H.cut_barrier f 1 bound ?_ hp hd
  intro x hx hz
  obtain ⟨E⟩ := H.laws _ hx
  have hf : Rate (A.cyl x) A.f (A.e x + (A.z x^4-A.F x)*A.a x) := by
    refine ⟨E.f.1,?_⟩
    rw [Marking.cyl,map_add,map_smul,smul_eq_mul,E.f_in.2,E.f.2]
  refine ⟨_,(deficit_rate hf).sub (Rate.const _ (ε^2)),?_⟩
  intro h
  dsimp only [f] at h ⊢
  have h1 := H.drift_bound hx
  rw [hz,div_self H.width.ne',one_pow,mul_one] at h1
  have h2 := H.cylinder_error hx hz
  have h3 := (H.cut _ hx hz).2.1
  have h4 : A.l x ≤ -1 := by linarith [(abs_le.mp h3).2,H.at_most]
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ A.deficit x from
    le_trans (sq_nonneg ε) (sub_pos.mp h).le)
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,h5,h,H.four,sq_nonneg ε]

theorem cut_log (hp : p ∈ S) (hd : A.z p = d) : A.f p ≤ 2*ε^2 := by
  have h0 := H.cut_deficit hp hd
  unfold Marking.deficit at h0
  have hh := mul_le_mul_of_nonneg_right (show 1-ε^2 ≤ A.n p by linarith) (A.m_pos p).le
  rw [A.nm] at hh
  have hs : ε^2 ≤ 1/2 := by linarith [H.sq,H.at_most]
  have h1 := mul_le_mul_of_nonneg_right hs (sq_nonneg ε)
  have h2 := Real.add_one_le_exp (A.f p)
  change A.f p + 1 ≤ A.m p at h2
  apply le_of_mul_le_mul_left _ (show 0 < 1-ε^2 by linarith)
  linarith only [h1,hh,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-ε^2 by linarith)]

end Band

end TruthMines.Results.VacuumCharacteristicRigidity
