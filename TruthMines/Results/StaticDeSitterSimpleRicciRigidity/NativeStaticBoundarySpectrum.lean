/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticCotton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The actual horizon normal spectrum

At a zero of the lapse the undivided Cotton identity is a pointwise
algebraic equation. Its nonzero actual lapse gradient is an eigenvector,
and the metric-orthogonal plane has a repeated eigenvalue. The strict
least Ricci gap fixes which eigenspace is the normal line. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

theorem staticWeyl3_symmetric (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (u v : TangentSpace I3 p) :
    staticWeyl3 S p u v = staticWeyl3 S p v u := by
  simp only [staticWeyl3, sub_apply, smul_apply, smul_eq_mul,
    S.g.symmetric p u v, staticRicci_symmetric S p u v]

private theorem static_extend_eventually_smooth {p : M} (u : TangentSpace I3 p) :
    ∀ᶠ q in 𝓝 p, ContMDiffAt I3 I3.tangent ∞
      (fun z => TotalSpace.mk' Euc3 z (extend Euc3 u z)) q := by
  obtain ⟨s,hs,hσ⟩ := exists_contMDiffOn_extend (k := ∞) I3 Euc3 u
  have hp : p ∈ interior s := mem_interior_iff_mem_nhds.mpr hs
  filter_upwards [isOpen_interior.mem_nhds hp] with q hq
  exact (hσ q (interior_subset hq)).contMDiffAt (mem_interior_iff_mem_nhds.mp hq)

/-- The actual lapse-zero restriction of the weighted Cotton equation, on
arbitrary tangent vectors, via their genuine smooth extensions. -/
theorem staticBoundary_Cotton_algebra (S : CompactOrientedStaticDeSitterTriple M)
    {p : M} (hp : p ∈ I3.boundary M) (u v w : TangentSpace I3 p) :
    let g := S.g.form p
    let W := staticWeyl3 S p
    let B := riemannianGrad S.g S.V p
    0 = -2 * (g B u * W v w - g B v * W u w) -
      (W u B * g v w - W v B * g u w) := by
  obtain ⟨U,hs,hU,hpU⟩ := mem_nhds_iff.mp
    ((static_extend_eventually_smooth u).and
      ((static_extend_eventually_smooth v).and (static_extend_eventually_smooth w)))
  have h := staticCotton_weighted S hU hpU (extend Euc3 u) (extend Euc3 v) (extend Euc3 w)
    (fun q hq => (hs hq).1.contMDiffWithinAt)
    (fun q hq => (hs hq).2.1.contMDiffWithinAt)
    (fun q hq => (hs hq).2.2.contMDiffWithinAt)
  simpa only [extend_apply_self, S.V_zero_boundary p hp, zero_mul,
    ← staticGrad_pair S p] using h

/-- Explicit spectrum of the signed trace-free Ricci form at a horizon.
This statement does not yet choose the sign of the normal eigenvalue. -/
theorem staticBoundary_Weyl_normal_form (S : CompactOrientedStaticDeSitterTriple M)
    {p : M} (hp : p ∈ I3.boundary M) :
    let g := S.g.form p
    let W := staticWeyl3 S p
    let B := riemannianGrad S.g S.V p
    let b := g B B
    let ell := W B B / b
    0 < b ∧ (∀ u, W B u = ell * g B u) ∧
      ∀ u v, W u v = (3 * ell / (2 * b)) * g B u * g B v - ell / 2 * g u v := by
  let g := S.g.form p
  let W := staticWeyl3 S p
  let B := riemannianGrad S.g S.V p
  let b := g B B
  let ell := W B B / b
  change 0 < b ∧ (∀ u, W B u = ell * g B u) ∧
    ∀ u v, W u v = (3 * ell / (2 * b)) * g B u * g B v - ell / 2 * g u v
  have hb : 0 < b := S.riemannian p B (S.gradV_nonvanishing_boundary p hp)
  have hell : ell * b = W B B := div_mul_cancel₀ _ hb.ne'
  have hg (u v : TangentSpace I3 p) : g u v = g v u := S.g.symmetric p u v
  have hW (u v : TangentSpace I3 p) : W u v = W v u := staticWeyl3_symmetric S p u v
  have hc (u v w : TangentSpace I3 p) :
      0 = -2 * (g B u * W v w - g B v * W u w) -
        (W u B * g v w - W v B * g u w) :=
    staticBoundary_Cotton_algebra S hp u v w
  have horth (t : TangentSpace I3 p) (ht : g B t = 0) : W t B = 0 := by
    have h := hc B t B
    rw [ht, hg t B, ht] at h
    change 0 = -2 * (b * W t B - 0 * W B B) -
      (W B B * 0 - W t B * b) at h
    have hzero : b * W t B = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left hb.ne'
  have htW (t : TangentSpace I3 p) (ht : g B t = 0) (v : TangentSpace I3 p) :
      W t v = -ell / 2 * g t v := by
    have h := hc B t v
    rw [ht, horth t ht, ← hell] at h
    change 0 = -2 * (b * W t v - 0 * W B v) -
      (ell * b * g t v - 0 * g B v) at h
    apply (mul_left_cancel₀ hb.ne')
    linear_combination h / 2
  have hnormal (u : TangentSpace I3 p) : W B u = ell * g B u := by
    let c := g B u / b
    let t := u - c • B
    have hc : c * b = g B u := div_mul_cancel₀ _ hb.ne'
    have hgu : g B t = 0 := by
      change g B (u - c • B) = 0
      simp only [map_sub, map_smul, smul_eq_mul]
      exact sub_eq_zero.mpr hc.symm
    have ht := horth t hgu
    rw [hW t B] at ht
    change W B (u - c • B) = 0 at ht
    simp only [map_sub, map_smul, smul_eq_mul] at ht
    rw [← hell] at ht
    rw [← hc]
    linear_combination ht
  refine ⟨hb, hnormal, ?_⟩
  intro u v
  let c := g B u / b
  let t := u - c • B
  have hc : c * b = g B u := div_mul_cancel₀ _ hb.ne'
  have hgu : g B t = 0 := by
    change g B (u - c • B) = 0
    simp only [map_sub, map_smul, smul_eq_mul]
    exact sub_eq_zero.mpr hc.symm
  have h := htW t hgu v
  change W (u - c • B) v = -ell / 2 * g (u - c • B) v at h
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul] at h
  rw [hnormal] at h
  dsimp only [c] at h
  field_simp [hb.ne'] at h ⊢
  nlinarith

/-- The strict least Ricci gap forces the normal to be the simple greatest
eigenline of W (and the corresponding normal eigenvalue is positive). -/
theorem staticBoundary_Weyl_simple_normal (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p ∈ I3.boundary M) :
    let g := S.g.form p
    let W := staticWeyl3 S p
    let B := riemannianGrad S.g S.V p
    let b := g B B
    let ell := W B B / b
    0 < b ∧ 0 < ell ∧ (∀ u, W B u = ell * g B u) ∧
      ∀ u v, W u v = (3 * ell / (2 * b)) * g B u * g B v - ell / 2 * g u v := by
  let g := S.g.form p
  let W := staticWeyl3 S p
  let B := riemannianGrad S.g S.V p
  let b := g B B
  let ell := W B B / b
  change 0 < b ∧ 0 < ell ∧ (∀ u, W B u = ell * g B u) ∧
    ∀ u v, W u v = (3 * ell / (2 * b)) * g B u * g B v - ell / 2 * g u v
  obtain ⟨hb,hn,hform⟩ := staticBoundary_Weyl_normal_form S hp
  change 0 < b at hb
  change ∀ u, W B u = ell * g B u at hn
  change ∀ u v, W u v = (3 * ell / (2 * b)) * g B u * g B v - ell / 2 * g u v at hform
  refine ⟨hb, ?_, hn, hform⟩
  obtain ⟨r₀,r₁,r₂,h01,_,h12,e,hg,hR⟩ := hgap p
  have hw (i j : Fin 3) : W (e i) (e j) =
      if i = j then 2 * S.Λ / 3 - (![r₀,r₁,r₂] i) else 0 := by
    change (2 * S.Λ / 3) * g (e i) (e j) - S.ricci p (e i) (e j) = _
    rw [hg, hR]
    split_ifs <;> ring
  have h001 : W (e 0) (e 0) > W (e 1) (e 1) := by
    rw [hw,hw]
    simp
    linarith
  have h002 : W (e 0) (e 0) > W (e 2) (e 2) := by
    rw [hw,hw]
    simp
    linarith
  let A := 3 * ell / (2 * b)
  have hf (i : Fin 3) : W (e i) (e i) = A * (g B (e i)) ^ 2 - ell / 2 := by
    rw [hform, hg i i]
    simp only [ite_true]
    dsimp only [A]
    ring
  rw [hf 0, hf 1] at h001
  rw [hf 0, hf 2] at h002
  by_contra! hell
  have hA : A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hAne : A ≠ 0 := by
    intro he
    rw [he] at h001
    linarith
  have h0 : A * (g B (e 0)) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg _)
  have he₁ : g B (e 1) ≠ 0 := by
    intro he
    rw [he] at h001
    linarith
  have he₂ : g B (e 2) ≠ 0 := by
    intro he
    rw [he] at h002
    linarith
  have hz := hform (e 1) (e 2)
  rw [hw, hg] at hz
  simp only [show (1 : Fin 3) ≠ 2 by decide, ite_false] at hz
  change 0 = A * g B (e 1) * g B (e 2) - ell / 2 * 0 at hz
  have hz' : A * g B (e 1) * g B (e 2) = 0 := by linarith
  exact (mul_ne_zero (mul_ne_zero hAne he₁) he₂) hz'

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
