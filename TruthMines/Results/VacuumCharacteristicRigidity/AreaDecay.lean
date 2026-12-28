module
public import TruthMines.Results.VacuumCharacteristicRigidity.Lapse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering decay in relative area from the two flows -/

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

namespace Band
include H

/-- Integrate a one-sided slope bound from the incoming end. -/
theorem one_sided_lapse (b k : ℝ) (h : ∀ x ∈ S, b*A.κ x ≤ k) (hp : p ∈ S) :
    -k*A.z p^4 ≤ b*A.F p := by
  obtain ⟨γ,G,t,ht,rfl⟩ := H.flow.outgoing p hp
  let f (s : ℝ) := b*A.F (γ s) + k*(d*(1-s))^4
  have u : Tendsto (fun s => d*(1-s)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have v : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := d)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub v)
  have lim : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : 4 ≠ 0),add_zero] using!
      ((tendsto_const_nhds (x := b)).mul G.aligned).add
        ((tendsto_const_nhds (x := k)).mul (u.pow 4))
  have pos : 0 ≤ f t := by
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    have hs' : f s - f t ≤ 0*(s-t) := by
      refine one_sided hs.1.le fun x hx => ?_
      have xx : x ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hx.1,hx.2.trans_lt hs.2⟩
      obtain ⟨E⟩ := H.laws _ (G.stays xx)
      have dh := ((G.along xx E.slope).const_mul b).add
        (((((hasDerivAt_id' x).const_sub 1).const_mul d).pow 4).const_mul k)
      refine ⟨_,dh,?_⟩
      have ht' := mul_le_mul_of_nonneg_left (h (γ x) (G.stays xx)) (speed_pos H.width xx).le
      unfold speedR at ht' ⊢
      norm_num
      linarith only [ht']
    simpa [sub_nonpos] using hs'
  rw [G.location t ht]
  dsimp only [f] at pos
  linarith only [pos]

theorem slow_exit (hp : p ∈ S) :
    (A.z p^4 - A.F p)/(4*A.z p^3) ≤ A.z p/2 := by
  have hz := (H.scales _ hp).1
  have h := H.one_sided_lapse 1 (7*ε) (fun _ hx => by simpa using H.lapse_upper hx) hp
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_right
    (show 7*ε ≤ 1 by linarith only [H.size]) (show 0 ≤ A.z p^4 by positivity)]

/-- The smallness derived on the cut improves to a quantitative
modulus at the face. Large negative lapse slope is harmless at this
stage, since it can only delay exit. -/
theorem decay (hp : p ∈ S) : A.deficit p ≤ ε^2*(A.z p/d)^2 := by
  let c := ε^2/d^2
  let f (x : M) := A.deficit x - c*A.z x^2
  have h0 := H.width
  have hpos : 0 ≤ c := by unfold c; positivity
  have eq (x : M) : c*A.z x^2 = ε^2*(A.z x/d)^2 := by unfold c; ring
  have bound : ∀ x ∈ S, f x ≤ 1 := by
    intro x _
    dsimp only [f,Marking.deficit]
    linarith only [A.n_pos x,mul_nonneg hpos (sq_nonneg (A.z x))]
  rw [← eq]
  refine sub_nonpos.mp (H.incoming_barrier f 1 bound ?_ ?_ hp)
  · intro x hx h
    dsimp only [f]
    rw [eq,h,div_self h0.ne',one_pow,mul_one]
    exact sub_nonpos.mpr (H.cut_deficit hx h)
  intro x hx
  obtain ⟨E⟩ := H.laws _ hx
  refine ⟨_,(deficit_rate E.f_in).sub (E.z_in.square.scale c),?_⟩
  intro hf
  dsimp only [f] at hf ⊢
  obtain ⟨hz,hd⟩ := H.scales _ hx
  have hl := mul_le_mul_of_nonneg_right (H.l_bounds hx).2
    ((mul_nonneg hpos (sq_nonneg (A.z x))).trans (sub_pos.mp hf).le)
  have hu := mul_le_mul_of_nonneg_left (H.slow_exit hx)
    (show 0 ≤ c*(2*A.z x) by positivity)
  have hy := (div_le_one h0).mpr hd
  have he : 256*ε^4*(A.z x / d)^3 ≤ c*A.z x^2/4 := by
    rw [eq]
    have h1 := mul_le_mul_of_nonneg_left hy
      (show 0 ≤ ε^4*(A.z x/d)^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right H.four (sq_nonneg (A.z x/d))
    linarith only [h1,h2,mul_nonneg (sq_nonneg ε) (sq_nonneg (A.z x/d))]
  linarith only [hl,hu,he,(abs_le.mp (H.drift_bound hx)).1,hf,mul_nonneg hpos (sq_nonneg (A.z x))]

end Band

namespace Generator
include G H

theorem budget_decay {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    A.budget (γ t) ≤ 3*ε^2*(1-t)^2 := by
  have h := G.stays ht
  have hd := H.decay h
  rw [G.location _ ht,mul_div_cancel_left₀ _ H.width.ne'] at hd
  have hb := mul_le_mul hd (H.mass h).2.1 (A.m_pos _).le
    (show 0 ≤ ε^2*(1-t)^2 by positivity)
  unfold Marking.deficit at hb
  rw [sub_mul,one_mul,A.nm] at hb
  have hh := Real.add_one_le_exp (A.f (γ t))
  change _ ≤ A.m (γ t) at hh
  have hy : (1-t)^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have he := mul_le_mul_of_nonneg_left hy (show 0 ≤ ε^4*(1-t)^2 by positivity)
  have h1 := mul_le_mul_of_nonneg_right H.four (sq_nonneg (1-t))
  unfold Marking.budget
  linarith only [G.expansion_le H ht,hb,hh,he,h1,mul_nonneg (sq_nonneg ε) (sq_nonneg (1-t))]

end Generator

end TruthMines.Results.VacuumCharacteristicRigidity
