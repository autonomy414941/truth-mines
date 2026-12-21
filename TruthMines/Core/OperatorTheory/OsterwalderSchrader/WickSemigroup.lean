module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickLinear
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickOperatorHolomorphy

/-!
# One supported holomorphic transfer on the whole Hilbert space

Both multiplication and adjointness can be tested using the original cyclic
theorem, once positive integer samples have made its orbits compatible.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open Set ComplexTime CyclicSpectrum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
variable (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)

/-- Any bounded intertwiner of the positive-integer samples intertwines the full
analytic transfer on the closed half-plane. In particular, a model on a cyclic subspace
and a second model on the entire space have the same boundary, not merely the same moments. -/
theorem evolution_agreement {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (V : K →L[ℂ] H) (B : ℂ → K →L[ℂ] K) (hB : IsSupportedHolomorphicSemigroup B)
    (hs : ∀ (n : ℕ) (y : K), V (B ((n+1:ℕ):ℂ) y) = (T^(n+1)) (V y))
    (y : K) {z : ℂ} (hz : z ∈ closedHalf) : evolution T hT hn z (V y) = V (B z y) := by
  let E : (K →L[ℂ] K) →L[ℂ] H := V.comp (ContinuousLinearMap.apply ℂ K y)
  have hd : DifferentiableOn ℂ (fun w => E (B w)) openHalf :=
    E.differentiable.comp_differentiableOn hB.2.2.2.1
  have hc : ContinuousOn (fun w => E (B w)) closedHalf :=
    V.continuous.comp_continuousOn (hB.2.2.2.2.1 y)
  have hb (w : ℂ) (hw : w ∈ openHalf) : ‖E (B w)‖ ≤ ‖V‖*‖y‖ :=
    (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((B w).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _)
        (hB.1 w (show 0 ≤ w.re from (show 0 < w.re from hw).le)))) (norm_nonneg _))
  refine vectors_eq_on_closed (C:=‖V y‖) (D:=‖V‖*‖y‖) (evolution_orbit_hol T hT hn (V y)) hd
    (evolution_strong T hT hn (V y)) hc (fun w hw => ?_) hb ?_ hz
  · exact ((evolution T hT hn w).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (evolution_contracts T hT hn
        (show 0 ≤ w.re from (show 0 < w.re from hw).le)))
  · intro m hm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [evolution_sample T hT hn]
    exact (hs j y).symm

private theorem cyclic_agreement (S : Submodule ℂ H) [CompleteSpace S] (B : ℂ → S →L[ℂ] S)
    (hB : IsSupportedHolomorphicSemigroup B)
    (hs : ∀ (n : ℕ) (y : S), (B ((n+1:ℕ):ℂ) y : H) = (T^(n+1)) (y:H))
    (y : S) {z : ℂ} (hz : z ∈ closedHalf) : evolution T hT hn z (y:H) = (B z y : H) :=
  evolution_agreement T hT hn S.subtypeL B hB hs y hz


include hT hn in
/-- The cyclic verification can be made on the true subspace containing an
arbitrary test vector, with no decomposition or orthonormal basis of H. -/
private theorem actual_sector (x : H) :
    let S := timeCyclicSubspace T x
    letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    ∃ (e : S) (B : ℂ → S →L[ℂ] S), (e : H) = x ∧ IsSupportedHolomorphicSemigroup B ∧
      ∀ (n : ℕ) (y : S), (B ((n+1:ℕ):ℂ) y : H) = (T^(n+1)) (y:H) := by
  let S := timeCyclicSubspace T x
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have he : x ∈ S := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0,by simp⟩)
  have ex := cyclic_continuation T hT hn x
  refine Exists.elim ex ?_
  intro J hJ
  obtain ⟨B,_,_,hB,hs,_,_⟩ := hJ
  exact ⟨⟨x,he⟩,B,rfl,hB,hs⟩

theorem evolution_add {z w : ℂ} (hz : z ∈ closedHalf) (hw : w ∈ closedHalf) :
    evolution T hT hn (z+w) = evolution T hT hn z * evolution T hT hn w := by
  ext x
  let S := timeCyclicSubspace T x
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨e,B,he,hB,hs⟩ := actual_sector T hT hn x
  let eq := cyclic_agreement T hT hn S B hB hs
  calc
    _ = evolution T hT hn (z+w) (e:H) := congrArg (evolution T hT hn (z+w)) he.symm
    _ = (B (z+w) e : H) := eq e (add_mem_half hz hw)
    _ = (B z (B w e) : H) := congrArg (fun L : S →L[ℂ] S => (L e : H)) (hB.2.1 z hz w hw)
    _ = evolution T hT hn z (B w e : H) := (eq (B w e) hz).symm
    _ = _ := congrArg (evolution T hT hn z) ((eq e hw).symm.trans (congrArg (evolution T hT hn w) he))

theorem evolution_star {z : ℂ} (hz : z ∈ closedHalf) :
    star (evolution T hT hn z) = evolution T hT hn (star z) := by
  let A := evolution T hT hn
  have h : (star (A z)).toLinearMap = (A (star z)).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    let S := timeCyclicSubspace T x
    let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    obtain ⟨e,B,he,hB,hs⟩ := actual_sector T hT hn x
    have hw := star_mem_half hz
    let eq := cyclic_agreement T hT hn S B hB hs
    change inner ℂ ((A z).adjoint x) x = inner ℂ (A (star z) x) x
    rw [ContinuousLinearMap.adjoint_inner_left, ← he, eq e hz, eq e hw]
    change inner ℂ e (B z e) = inner ℂ (B (star z) e) e
    rw [← hB.2.2.1 z hz]
    exact (ContinuousLinearMap.adjoint_inner_left (B z) e e).symm
  exact ContinuousLinearMap.ext (fun x => DFunLike.congr_fun h x)

/-- Global holomorphic semigroup, with the unitary time boundary on precisely
the support and no assumption that the original transfer is injective. -/
theorem global_supported_evolution : IsSupportedHolomorphicSemigroup (evolution T hT hn) := by
  let B := evolution T hT hn
  have hc := evolution_strong T hT hn
  have hb := fun z (hz : z ∈ closedHalf) => evolution_contracts T hT hn hz
  have ha := fun z (hz : z ∈ closedHalf) w (hw : w ∈ closedHalf) => evolution_add T hT hn hz hw
  have hh : DifferentiableOn ℂ B openHalf :=
    operator_holomorphic_of_strong (isOpen_lt continuous_const Complex.continuous_re) B
      (fun z hz => hb z (show 0 ≤ z.re from (show 0 < z.re from hz).le)) (evolution_orbit_hol T hT hn)
  exact ⟨hb,ha,fun _ hz => evolution_star T hT hn hz,hh,hc,unitary_boundary B hb ha hc⟩

/-- Identifying the fixed space of the zero-time projection prevents a merely
abstract unitary-boundary statement from concealing which physical states support it. -/
theorem boundary_orthogonal_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} {B : ℂ → H →L[ℂ] H}
    (hb : IsSupportedHolomorphicSemigroup B) (hk : ∀ x, B 0 x = 0 ↔ T x = 0) :
    fixedSpace (B 0) = T.kerᗮ ∧ B 0 = T.kerᗮ.starProjection := by
  let P := B 0
  have h0 : (0 : ℂ) ∈ closedHalf := by
    change (0 : ℝ) ≤ (0 : ℂ).re
    simp
  have hs : P.adjoint = P := by
    simpa only [P,ContinuousLinearMap.star_eq_adjoint,star_zero] using hb.2.2.1 0 h0
  have hp : P = P*P := by simpa only [zero_add] using hb.2.1 0 h0 0 h0
  have hr : P.range = fixedSpace P := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      change P (P v) - P v = 0
      exact sub_eq_zero.mpr (congrArg (fun L : H →L[ℂ] H => L v) hp).symm
    · intro hx
      change P x - x = 0 at hx
      exact ⟨x,sub_eq_zero.mp hx⟩
  have he : P.ker = T.ker := by ext x; exact hk x
  have hcl : IsClosed ((fixedSpace P : Submodule ℂ H) : Set H) := (P-1).isClosed_ker
  have hc : (fixedSpace P).topologicalClosure = fixedSpace P := by
    apply SetLike.coe_injective
    exact hcl.closure_eq
  have hfixed : fixedSpace P = T.kerᗮ := calc
    fixedSpace P = (fixedSpace P).topologicalClosure := hc.symm
    _ = P.adjoint.range.topologicalClosure := by rw [hs,hr]
    _ = P.kerᗮ := P.orthogonal_ker.symm
    _ = T.kerᗮ := by rw [he]
  refine ⟨hfixed,?_⟩
  ext x
  change P x = T.kerᗮ.starProjection x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hfixed,← hr]; exact ⟨x,rfl⟩
  · intro w hw
    rw [← hfixed] at hw
    change P w - w = 0 at hw
    have adj := ContinuousLinearMap.adjoint_inner_left P w x
    rw [hs] at adj
    rw [inner_sub_left,adj,sub_eq_zero.mp hw,sub_self]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
