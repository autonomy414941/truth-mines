/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundarySpectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The first-order static eigenframe equations

The identities are stated on genuine local smooth eigenframes, with no
claim that the lower eigenvectors extend smoothly across crossings.
The actual frame derivatives, metric pairing, and lapse differential
are those of the reviewed half-space static triple. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

/-- A genuine smooth local orthonormal eigenframe (also allowed on an open
repeated-spectrum region). The eigenvalues need not be extended globally
as smooth functions. -/
structure StaticWeylFrame (S : CompactOrientedStaticDeSitterTriple M) (U : Set M) where
  e : Fin 3 → PseudoRiemannianMetric.TangentField I3 M
  ell : Fin 3 → M → ℝ
  smooth : ∀ i, ContMDiffOn I3 I3.tangent ∞ (T% (e i)) U
  orthonormal : ∀ p ∈ U, ∀ i j : Fin 3,
    S.g.form p (e i p) (e j p) = if i = j then 1 else 0
  eigen : ∀ p ∈ U, ∀ (i : Fin 3) (u : TangentSpace I3 p),
    staticWeyl3 S p (e i p) u = ell i p * S.g.form p (e i p) u

namespace StaticWeylFrame
variable {S : CompactOrientedStaticDeSitterTriple M} {U : Set M}
    (F : StaticWeylFrame S U)

def directional (i : Fin 3) (f : M → ℝ) (p : M) : ℝ :=
  mvfderiv I3 f p (F.e i p)

def connection (i j k : Fin 3) (p : M) : ℝ :=
  S.g.form p (S.cov (F.e j) p (F.e i p)) (F.e k p)

def h (i j : Fin 3) (p : M) : ℝ := F.connection j i j p

def v (i : Fin 3) (p : M) : ℝ := F.directional i S.V p / S.V p

/-- The three genuine orthonormal frame vectors span the actual tangent
space, not a proxy copy of its coordinate directions. -/
def basisAt (p : M) (hp : p ∈ U) : Module.Basis (Fin 3) ℝ (TangentSpace I3 p) := by
  classical
  have hli : LinearIndependent ℝ (fun i => F.e i p) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc i
    have hh := congrArg (fun u => S.g.form p u (F.e i p)) hc
    simpa [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul,
      F.orthonormal p hp, mul_ite] using hh
  exact basisOfLinearIndependentOfCardEqFinrank hli
    (by change Fintype.card (Fin 3) = Module.finrank ℝ Euc3; simp [Euc3])

theorem basisAt_apply (p : M) (hp : p ∈ U) (i : Fin 3) :
    F.basisAt p hp i = F.e i p := by
  unfold basisAt
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

theorem sum_frame (p : M) (hp : p ∈ U) (u : TangentSpace I3 p) :
    ∑ i, S.g.form p u (F.e i p) • F.e i p = u := by
  let b := F.basisAt p hp
  have hb (i : Fin 3) : b i = F.e i p := F.basisAt_apply p hp i
  have hc (i : Fin 3) : S.g.form p u (F.e i p) = b.repr u i := by
    calc
      _ = S.g.form p (∑ j, b.repr u j • b j) (F.e i p) :=
        congrArg (fun z => S.g.form p z (F.e i p)) (b.sum_repr u).symm
      _ = ∑ j, b.repr u j * (if j = i then 1 else 0) := by
        simp only [map_sum, map_smul, _root_.sum_apply, smul_apply,
          smul_eq_mul, hb, F.orthonormal p hp]
      _ = _ := by simp [mul_ite]
  calc
    _ = ∑ i, b.repr u i • b i := Finset.sum_congr rfl (fun i _ => by rw [hc, hb])
    _ = _ := b.sum_repr u

theorem Weyl_diagonal {p : M} (hp : p ∈ U) (i j : Fin 3) :
    staticWeyl3 S p (F.e i p) (F.e j p) = if i = j then F.ell i p else 0 := by
  rw [F.eigen p hp, F.orthonormal p hp]
  split_ifs <;> ring

theorem ell_sum {p : M} (hp : p ∈ U) : ∑ i, F.ell i p = 0 := by
  let b := F.basisAt p hp
  have hb (i : Fin 3) : b i = F.e i p := F.basisAt_apply p hp i
  have h := staticRicci_diagonal_sum S p b (by intro i j; simpa only [hb] using F.orthonormal p hp i j)
  have he (i : Fin 3) : F.ell i p = 2 * S.Λ / 3 - S.ricci p (b i) (b i) := by
    have he := F.Weyl_diagonal hp i i
    simp only [ite_true] at he
    change 2 * S.Λ / 3 * S.g.form p (F.e i p) (F.e i p) -
      S.ricci p (F.e i p) (F.e i p) = _ at he
    rw [F.orthonormal p hp, ← hb] at he
    simp at he
    linarith
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, h]
  ring

theorem ell_sum_distinct {p : M} (hp : p ∈ U) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F.ell i p + F.ell j p + F.ell k p = 0 := by
  have he := F.ell_sum hp
  rw [Fin.sum_univ_three] at he
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all only [Fin.isValue, ne_eq, Fin.reduceFinMk, not_true_eq_false] <;> linarith

theorem ell_smooth (hU : IsOpen U) (i : Fin 3) :
    ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (F.ell i) U := by
  have hW : ContMDiffOn I3 𝓘(ℝ,ℝ) ∞
      (fun p => staticWeyl3 S p (F.e i p) (F.e i p)) U := by
    have hg : ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (S.g.pairField (F.e i) (F.e i)) U := by
      intro p hp
      have hs := (S.g.smooth_form p).clm_bundle_apply₂
        ((F.smooth i p hp).contMDiffAt (hU.mem_nhds hp))
        ((F.smooth i p hp).contMDiffAt (hU.mem_nhds hp))
      exact ((Bundle.contMDiffAt_section p).mp hs).contMDiffWithinAt
    let C : ℝ →L[ℝ] ℝ := (2 * S.Λ / 3) • ContinuousLinearMap.id ℝ ℝ
    have hC : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ C univ :=
      C.contDiff.contMDiff.contMDiffOn
    have hm : ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (C ∘ S.g.pairField (F.e i) (F.e i)) U :=
      hC.comp hg (fun _ _ => Set.mem_univ _)
    exact hm.sub (staticRicci_eval_smoothOn S hU
      (F.e i) (F.e i) (F.smooth i) (F.smooth i))
  apply hW.congr
  intro p hp
  simpa only [ite_true] using (F.Weyl_diagonal hp i i).symm

theorem connection_skew (hU : IsOpen U) {p : M} (hp : p ∈ U) (i j k : Fin 3) :
    F.connection i j k p = -F.connection i k j p := by
  let c : ℝ := if j = k then 1 else 0
  have ev : S.g.pairField (F.e j) (F.e k) =ᶠ[𝓝 p] fun _ => c := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact F.orthonormal q hq j k
  have hd : mvfderiv I3 (S.g.pairField (F.e j) (F.e k)) p = 0 := by
    rw [show mvfderiv I3 (S.g.pairField (F.e j) (F.e k)) p =
      mvfderiv I3 (fun _ => c) p from ev.mfderiv_eq, mvfderiv_const]
  have hr := S.cov_compatible p (F.e j) (F.e k)
    (((F.smooth j p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (((F.smooth k p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) (F.e i p)
  change mvfderiv I3 (S.g.pairField (F.e j) (F.e k)) p (F.e i p) = _ at hr
  rw [hd, zero_apply] at hr
  change 0 = F.connection i j k p + F.connection i k j p at hr
  linarith

theorem connection_diag_zero (hU : IsOpen U) {p : M} (hp : p ∈ U) (i j : Fin 3) :
    F.connection i j j p = 0 := by
  linarith only [F.connection_skew hU hp i j j]

/-- True tensor derivative in the local moving eigenframe. -/
theorem WeylRate_eval (hU : IsOpen U) {p : M} (hp : p ∈ U) (i j k : Fin 3) :
    staticWeylRate S (F.e i) (F.e j) (F.e k) p =
      (if j = k then F.directional i (F.ell j) p else 0) +
      (F.ell j p - F.ell k p) * F.connection i j k p := by
  let A := fun q => staticWeyl3 S q (F.e j q) (F.e k q)
  let B := if j = k then F.ell j else fun _ : M => 0
  have ev : A =ᶠ[𝓝 p] B := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (F.Weyl_diagonal hq j k).trans (by by_cases h : j = k <;> simp [B,h])
  have hd : mvfderiv I3 A p (F.e i p) =
      if j = k then F.directional i (F.ell j) p else 0 := by
    rw [show mvfderiv I3 A p = mvfderiv I3 B p from ev.mfderiv_eq]
    by_cases he : j = k
    · simp [B, he, directional]
    · simp [B, he, mvfderiv_const]
  have hd₁ : staticWeyl3 S p (S.cov (F.e j) p (F.e i p)) (F.e k p) =
      F.ell k p * F.connection i j k p := by
    rw [staticWeyl3_symmetric S p, F.eigen p hp, S.g.symmetric]
    rfl
  have hd₂ : staticWeyl3 S p (F.e j p) (S.cov (F.e k) p (F.e i p)) =
      F.ell j p * F.connection i k j p := by
    rw [F.eigen p hp, S.g.symmetric]
    rfl
  unfold staticWeylRate
  change mvfderiv I3 A p (F.e i p) - _ - _ = _
  rw [hd, hd₁, hd₂, F.connection_skew hU hp i k j]
  ring

/-- EZ2 (S1), using the actual static Cotton equation on a positive-lapse
local eigenframe (including a repeated lower eigenvalue). -/
theorem eigenvalue_directional (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F.directional i (F.ell j) p =
      (F.ell i p - F.ell j p) * F.h i j p +
      (F.ell k p - F.ell j p) * F.v i p := by
  have h := staticCotton_weighted S hU hp (F.e i) (F.e j) (F.e j)
    (F.smooth i) (F.smooth j) (F.smooth j)
  rw [F.WeylRate_eval hU hp, F.WeylRate_eval hU hp, F.Weyl_diagonal hp,
    F.Weyl_diagonal hp, F.eigen p hp, F.eigen p hp, F.orthonormal p hp,
    F.orthonormal p hp, S.g.symmetric p (F.e i p) (riemannianGrad S.g S.V p),
    S.g.symmetric p (F.e j p) (riemannianGrad S.g S.V p),
    staticGrad_pair S p, staticGrad_pair S p] at h
  simp only [hij, ite_true, ite_false, sub_self, zero_mul, add_zero,
    zero_add, mul_zero, mul_one, sub_zero] at h
  have hsum := F.ell_sum_distinct hp hij hik hjk
  change S.V p * (F.directional i (F.ell j) p -
    (F.ell i p - F.ell j p) * F.h i j p) =
    -2 * (F.directional i S.V p * F.ell j p) -
      F.ell i p * F.directional i S.V p at h
  unfold v
  apply mul_left_cancel₀ hV.ne'
  field_simp [hV.ne']
  linear_combination h - (F.directional i S.V p) * hsum

/-- EZ2 (S2) without division by eigenvalue differences. -/
theorem offDiagonal_Cotton (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) {i j k : Fin 3}
    (_hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (F.ell j p - F.ell k p) * F.connection i j k p =
      (F.ell i p - F.ell k p) * F.connection j i k p := by
  have h := staticCotton_weighted S hU hp (F.e i) (F.e j) (F.e k)
    (F.smooth i) (F.smooth j) (F.smooth k)
  rw [F.WeylRate_eval hU hp, F.WeylRate_eval hU hp, F.Weyl_diagonal hp,
    F.Weyl_diagonal hp, F.orthonormal p hp, F.orthonormal p hp] at h
  simp only [hjk, hik, ite_false, zero_add, mul_zero, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hV.ne')

end StaticWeylFrame
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
