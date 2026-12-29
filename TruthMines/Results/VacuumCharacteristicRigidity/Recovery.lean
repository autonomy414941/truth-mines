module
public import TruthMines.Results.VacuumCharacteristicRigidity.SharpShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the exterior shear by propagation back from the cut -/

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

private theorem growing {a l x y z v k c b ε : ℝ}
    (hx : 0 ≤ x) (hz : 0 < z) (hv : z/5 ≤ v)
    (hε : 0 < ε) (hs : 10^8*ε ≤ 1)
    (hl : |l+2| ≤ 6*ε) (hk : |k| ≤ 8*ε) (hy : y ≤ 2048*ε^2)
    (ha : a^2 ≤ 2*x) (hc : c^2 ≤ x*y) (hb : (z*b)^2 ≤ (64*ε)^2*x) :
    0 < z^2*x - 32768*ε^2 → z^2*x - 32768*ε^2 ≤
      16*(z^2*(-(2+2*k+l)*x - l*a^2/2 - a*c + b) + x*(2*z*v) - 0) := by
  have ac : a*c ≤ 64*ε*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have h1 := hc.trans (mul_le_mul_of_nonneg_left hy hx)
    linarith only [mul_le_mul ha h1 (sq_nonneg c) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hv (show 0 ≤ z*x by positivity)
  have h2 : z^2*x/8+8192*ε^2 + z^2*b ≥ 0 := by
    have hsq := mul_le_mul_of_nonneg_left hb (sq_nonneg z)
    have hlt : -(z^2*b) ≤ z^2*x/8+8192*ε^2 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hsq,sq_nonneg (z^2*x/8-8192*ε^2)]
    linarith
  have h3 := mul_le_mul_of_nonneg_right ac (sq_nonneg z)
  have h4 := mul_le_mul_of_nonneg_right (show 2+2*k+l ≤ 22*ε by
      linarith only [(abs_le.mp hl).2,(abs_le.mp hk).2]) (show 0 ≤ z^2*x by positivity)
  have h5 := mul_nonpos_of_nonpos_of_nonneg (show l ≤ 0 by
    linarith only [(abs_le.mp hl).2,hs]) (show 0 ≤ z^2*a^2 by positivity)
  have h6 := mul_le_mul_of_nonneg_right (show 86*ε ≤ 1/40 by linarith only [hs])
    (show 0 ≤ z^2*x by positivity)
  intro h0
  linarith only [h0,h1,h2,h3,h4,h5,h6,show 0 ≤ z^2*x by positivity]

namespace Band
include H

/-- No arrival at the inner cut was part of the coverage hypothesis.
It is a consequence of the sign and size recovered for F. -/
theorem reach (hp : p ∈ S) :
    ∃ (s : ℝ) (γ : ℝ → M), 0 ≤ s ∧ γ 0 = p ∧
      (∀ t ∈ Icc 0 s, γ t ∈ S ∧ Moves γ t (A.inc (γ t))) ∧ A.z (γ s) = d := by
  have hpz := (H.scales _ hp).1
  have h0 := H.width
  let b := 32*d/A.z p
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨s,γ,hs,hp',hγ,he⟩ := H.flow.incoming p hp b hb
  refine ⟨s,γ,hs,hp',hγ,?_⟩
  rcases he with he|he
  · exact he
  have h := grow_to_end hs (f := A.z ∘ γ) (by simpa [hp'] using hpz) fun t ht => by
    obtain ⟨hx,hd⟩ := hγ t ht
    obtain ⟨E⟩ := H.laws _ hx
    refine ⟨_,hd.along E.z_in,?_⟩
    simp only [Function.comp_apply]
    intro h
    linarith only [H.fast_exit hx,h]
  simp only [Function.comp_apply,hp'] at h
  have eq : A.z p/32*b = d := by unfold b; field_simp
  have hx := (hγ s (right_mem_Icc.mpr hs)).1
  linarith only [h,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A.z p/32),
    eq,(H.scales _ hx).2,hpz]

/-- No derivative in the free radiation direction was assumed in
the open layer. Recover its full pointwise weighted norm, including
its trace-free part. -/
theorem sharp_exterior (hp : p ∈ S) : A.z p^2*A.X p ≤ 32768*ε^2 := by
  let f (x : M) := A.z x^2*A.X x - 32768*ε^2
  suffices f p ≤ 0 from sub_nonpos.mp this
  by_contra! h0
  obtain ⟨s,γ,hs,hp',hγ,he⟩ := H.reach hp
  have h := grow_to_end hs (f := f ∘ γ) (by simpa [hp'] using h0) fun t ht => by
    obtain ⟨hx,hd⟩ := hγ t ht
    obtain ⟨E⟩ := H.laws _ hx
    refine ⟨_,hd.along ((E.z_in.square.mul E.x_in).sub (Rate.const _ (32768*ε^2))),?_⟩
    exact growing E.norm (H.scales _ hx).1 (H.fast_exit hx) H.pos H.size
      (H.expansion hx) (H.sharp_lapse hx) (H.sharp_shear hx) E.trace E.product E.bP
  simp only [Function.comp_apply,hp'] at h
  have hv : 0 < f (γ s) := lt_of_lt_of_le h0 ((le_add_of_nonneg_right
    (mul_nonneg (by positivity : 0 ≤ f p/32) hs)).trans h)
  dsimp only [f] at hv
  rw [he] at hv
  have hx := (hγ s (right_mem_Icc.mpr hs)).1
  linarith only [hv,(H.cut _ hx he).1,sq_nonneg ε]

end Band

end TruthMines.Results.VacuumCharacteristicRigidity
