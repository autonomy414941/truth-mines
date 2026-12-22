module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.ProjectivePointChart
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Local arcs in the ordinary topology of an elliptic curve

The strict inverse function theorem produces points approaching the
identity and the affine two-torsion points over a complete normed field.
Together the arcs show density of the points with nonzero double.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology WeierstrassCurve Polynomial
open scoped Classical Topology

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F]

private theorem exists_square_lift (P : F[X]) (a : F)
    (ha : P.eval a = 0) (hd : P.derivative.eval a ≠ 0) :
    ∃ g : F → F, ContinuousAt g 0 ∧ g 0 = a ∧ ∀ᶠ t in 𝓝 (0 : F), P.eval (g t) = t ^ 2 := by
  let h := P.hasStrictDerivAt a
  let inv := HasStrictDerivAt.localInverse P.eval (P.derivative.eval a) a h hd
  let g (t : F) := inv (t ^ 2)
  have hi0 : inv 0 = a := by
    have h₀ := (h.eventually_left_inverse hd).self_of_nhds
    simpa only [ha] using h₀
  have hC : ContinuousAt inv 0 := by
    simpa only [ha] using (h.hasStrictFDerivAt_equiv hd).localInverse_continuousAt
  have hSq : Tendsto (fun t : F ↦ t ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : F ↦ t ^ 2) 0 := by fun_prop
    simpa using hc.tendsto
  have hR : ∀ᶠ t in 𝓝 (0 : F), P.eval (inv t) = t := by
    simpa only [ha] using h.eventually_right_inverse hd
  refine ⟨g, ?_, ?_, hSq.eventually hR⟩
  · change Tendsto g (𝓝 0) (𝓝 (g 0))
    have h0 : g 0 = inv 0 := by simp [g]
    rw [h0]
    exact hC.tendsto.comp hSq
  · simpa [g] using hi0

variable (W : WeierstrassCurve F)

omit [CompleteSpace F] in
private theorem fw_hasStrictFDerivAt_zero :
    HasStrictFDerivAt (fun p : F × F ↦ fw W p.1 p.2) (0 : (F × F) →L[F] F) 0 := by
  have hz : HasStrictFDerivAt (fun p : F × F ↦ p.1) (ContinuousLinearMap.fst F F F) 0 :=
    (ContinuousLinearMap.fst F F F).hasStrictFDerivAt
  have hw : HasStrictFDerivAt (fun p : F × F ↦ p.2) (ContinuousLinearMap.snd F F F) 0 :=
    (ContinuousLinearMap.snd F F F).hasStrictFDerivAt
  have hMul {g h : F × F → F} {g' h' : (F × F) →L[F] F}
      (hg : HasStrictFDerivAt g g' 0) (hh : HasStrictFDerivAt h h' 0)
      (hg₀ : g 0 = 0) (hh₀ : h 0 = 0) :
      HasStrictFDerivAt (fun p ↦ g p * h p) (0 : (F × F) →L[F] F) 0 := by
    refine (hg.mul hh).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change g 0 * h' p + h 0 * g' p = 0
    rw [hg₀, hh₀, zero_mul, zero_mul, zero_add]
  have hz2 := hMul hz hz rfl rfl
  have hw2 := hMul hw hw rfl rfl
  have hz3 := hMul hz2 hz (by change (0 : F) * 0 = 0; exact zero_mul _) rfl
  have hw3 := hMul hw2 hw (by change (0 : F) * 0 = 0; exact zero_mul _) rfl
  have hzw := hMul hz hw rfl rfl
  have hz2w := hMul hz2 hw (by change (0 : F) * 0 = 0; exact zero_mul _) rfl
  have hzw2 := hMul hz hw2 rfl (by change (0 : F) * 0 = 0; exact zero_mul _)
  have hEq : (fun p : F × F ↦ fw W p.1 p.2) = fun p : F × F ↦
      p.1 * p.1 * p.1 + W.a₁ * (p.1 * p.2) + W.a₂ * (p.1 * p.1 * p.2) +
        W.a₃ * (p.2 * p.2) + W.a₄ * (p.1 * (p.2 * p.2)) + W.a₆ * (p.2 * p.2 * p.2) := by
    funext p
    unfold fw fwLin fwQuad
    ring
  rw [hEq]
  refine (((((hz3.add (hzw.const_mul W.a₁)).add (hz2w.const_mul W.a₂)).add
    (hw2.const_mul W.a₃)).add (hzw2.const_mul W.a₄)).add (hw3.const_mul W.a₆)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  change (0 : F) + W.a₁ * 0 + W.a₂ * 0 + W.a₃ * 0 + W.a₄ * 0 + W.a₆ * 0 = 0
  simp only [mul_zero, add_zero]

private theorem exists_infinity_arc :
    ∃ w : F → F, ContinuousAt w 0 ∧ w 0 = 0 ∧ ∀ᶠ z in 𝓝 (0 : F), fw W z (w z) = w z := by
  let E := F × F
  let f (p : E) : E := (p.1, p.2 - fw W p.1 p.2)
  let e : E ≃L[F] E := ContinuousLinearEquiv.refl F E
  have hz : HasStrictFDerivAt (fun p : E ↦ p.1) (ContinuousLinearMap.fst F F F) 0 :=
    (ContinuousLinearMap.fst F F F).hasStrictFDerivAt
  have hw : HasStrictFDerivAt (fun p : E ↦ p.2) (ContinuousLinearMap.snd F F F) 0 :=
    (ContinuousLinearMap.snd F F F).hasStrictFDerivAt
  have hId : (ContinuousLinearMap.fst F F F).prod ((ContinuousLinearMap.snd F F F) - 0) =
      (e : E →L[F] E) := by
    apply ContinuousLinearMap.ext
    intro p
    change (p.1, p.2 - 0) = p
    simp
  have hf : HasStrictFDerivAt f (e : E →L[F] E) 0 := by
    rw [← hId]
    exact hz.prodMk (hw.sub (fw_hasStrictFDerivAt_zero W))
  have hf0 : f 0 = 0 := by
    change (0, 0 - fw W 0 0) = ((0 : F), (0 : F))
    simp [fw, fwLin, fwQuad]
  let g := hf.localInverse f e 0
  let p (z : F) : E := (z, 0)
  let w (z : F) : F := (g (p z)).2
  have hg0 : g 0 = 0 := by simpa only [hf0] using hf.localInverse_apply_image
  have hp : Tendsto p (𝓝 (0 : F)) (𝓝 (0 : E)) := by
    have hc : ContinuousAt p 0 := by unfold p; fun_prop
    exact hc.tendsto
  have hg : ContinuousAt g 0 := by simpa only [hf0] using hf.localInverse_continuousAt
  have hgc : ContinuousAt (fun z : F ↦ g (p z)) 0 := hg.tendsto.comp hp
  refine ⟨w, continuous_snd.continuousAt.tendsto.comp hgc.tendsto, ?_, ?_⟩
  · change (g 0).2 = 0
    rw [hg0]
    rfl
  · have hR : ∀ᶠ r in 𝓝 (0 : E), f (g r) = r := by
      simpa only [hf0] using hf.eventually_right_inverse
    filter_upwards [hp.eventually hR] with z hzR
    have h₁ : (g (p z)).1 = z := congrArg Prod.fst hzR
    have h₂ := congrArg Prod.snd hzR
    change (g (p z)).2 - fw W (g (p z)).1 (g (p z)).2 = 0 at h₂
    rw [h₁] at h₂
    exact (sub_eq_zero.mp h₂).symm


section CharacteristicZero

variable [CharZero F] [W.IsElliptic]
local notation "G" => W.toAffine.Point

local instance : TopologicalSpace G := nativePointAffineCompactificationTopology W

omit [CompleteSpace F] [CharZero F] [W.IsElliptic] in
private theorem double_some_ne_zero {x y : F} (h : W.toAffine.Nonsingular x y)
    (hD : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    (2 : ℕ) • Affine.Point.some x y h ≠ 0 := by
  have hy : y ≠ W.toAffine.negY x y := by
    intro he
    apply hD
    unfold Affine.negY at he
    linear_combination he
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy]
  simp

omit [CompleteSpace F] [W.IsElliptic] in
private theorem equation_of_psi2Sq_eq {x y : F}
    (h : W.Ψ₂Sq.eval x = (2 * y + W.a₁ * x + W.a₃) ^ 2) : W.toAffine.Equation x y := by
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h
  rw [Affine.equation_iff']
  have he : (4 : F) * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
    linear_combination -h
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

private theorem affineTwoTorsion_mem_closure {x y : F} (h : W.toAffine.Nonsingular x y)
    (h₂ : (2 : ℕ) • Affine.Point.some x y h = 0) :
    Affine.Point.some x y h ∈ closure ({P : G | (2 : ℕ) • P ≠ 0} : Set G) := by
  have hY : 2 * y + W.a₁ * x + W.a₃ = 0 := by
    by_contra hn
    exact (double_some_ne_zero W h hn) h₂
  have hRoot : W.Ψ₂Sq.eval x = 0 := by
    simpa [WeierstrassCurve.Ψ₂Sq, hY] using Affine.den_duplication_eq h.1
  have hGrad := ((Affine.nonsingular_iff' x y).mp h).2.resolve_right (not_not_intro hY)
  have hDerivative : W.Ψ₂Sq.derivative.eval x =
      -(4 : F) * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) := by
    simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.derivative_add,
      Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X,
      Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
    linear_combination 2 * W.a₁ * hY
  obtain ⟨X, hX, hX₀, hLift⟩ :=
    exists_square_lift W.Ψ₂Sq x hRoot (by rw [hDerivative]; exact mul_ne_zero (by norm_num) hGrad)
  let Y (t : F) := (t - W.a₁ * X t - W.a₃) / 2
  have hYcont : ContinuousAt Y 0 := by dsimp [Y]; fun_prop
  have hDen (t : F) : 2 * Y t + W.a₁ * X t + W.a₃ = t := by unfold Y; ring
  have hY₀ : Y 0 = y := by
    change (0 - W.a₁ * X 0 - W.a₃) / 2 = y
    rw [hX₀, div_eq_iff (by norm_num : (2 : F) ≠ 0)]
    linear_combination -hY
  have hEq : ∀ᶠ t in 𝓝 (0 : F), W.toAffine.Equation (X t) (Y t) := by
    filter_upwards [hLift] with t ht
    exact equation_of_psi2Sq_eq W (by rw [hDen, ht])
  let P (t : F) : G := if he : W.toAffine.Equation (X t) (Y t) then
    Affine.Point.some (X t) (Y t) (W.toAffine.equation_iff_nonsingular.mp he) else 0
  let l := 𝓝[≠] (0 : F)
  have hEqu : ∀ᶠ t in l, W.toAffine.Equation (X t) (Y t) := hEq.filter_mono nhdsWithin_le_nhds
  have hP : ∀ᶠ t in l, P t ≠ 0 := by
    filter_upwards [hEqu] with t ht
    simp [P, ht]
  have hPair : Tendsto (fun t : F ↦ (X t, Y t)) l (𝓝 (x, y)) := by
    have hc := hX.tendsto.prodMk_nhds hYcont.tendsto
    rw [hX₀, hY₀] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hCoord : Tendsto (fun t ↦ nativeAffineCoordinates W (P t)) l
      (𝓝 (nativeAffineCoordinates W (Affine.Point.some x y h))) := by
    refine hPair.congr' ?_
    filter_upwards [hEqu] with t ht
    simp [P, ht, nativeAffineCoordinates]
  apply mem_closure_of_tendsto
    (nativePoint_tendsto_of_affineCoordinates W (by simp) hP hCoord)
  have ht : ∀ᶠ t in l, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hEqu, ht] with t he hne
  simp only [P, dite_eq_left he]
  apply double_some_ne_zero W
  simpa only [hDen] using hne

omit [CompleteSpace F] in
private theorem identity_mem_closure_nonTwoTorsion [ProperSpace F] :
    (0 : G) ∈ closure ({P : G | (2 : ℕ) • P ≠ 0} : Set G) := by
  obtain ⟨w, hw, hw₀, hArc⟩ := exists_infinity_arc W
  let l := 𝓝[≠] (0 : F)
  let X (z : F) := z / w z
  let Y (z : F) := -(w z)⁻¹
  let D (z : F) := -2 + W.a₁ * z + W.a₃ * w z
  have hD₀ : D 0 ≠ 0 := by simp [D, hw₀]
  have hDc : ContinuousAt D 0 := by dsimp [D]; fun_prop
  have hD : ∀ᶠ z in l, D z ≠ 0 :=
    (hDc.tendsto.eventually (isOpen_compl_singleton.mem_nhds hD₀)).filter_mono nhdsWithin_le_nhds
  have hz : ∀ᶠ z in l, z ≠ 0 := self_mem_nhdsWithin
  have hArc' := hArc.filter_mono (show l ≤ 𝓝 (0 : F) from nhdsWithin_le_nhds)
  have hW : ∀ᶠ z in l, w z ≠ 0 := by
    filter_upwards [hArc', hz] with z he hn h0
    rw [h0] at he
    exact pow_ne_zero 3 hn (by simpa [fw] using he)
  have hEq : ∀ᶠ z in l, W.toAffine.Equation (X z) (Y z) := by
    filter_upwards [hArc', hW] with z he hn
    exact (nativeEquation_chart_iff W hn).mpr he
  let P (z : F) : G := if he : W.toAffine.Equation (X z) (Y z) then
    Affine.Point.some (X z) (Y z) (W.toAffine.equation_iff_nonsingular.mp he) else 0
  have hT : Tendsto P l (𝓝 (0 : G)) := by
    apply (nativePoint_tendsto_zero_iff_infinityCoordinates W).mpr
    refine ⟨?_, ?_⟩
    · filter_upwards [hEq, hW] with z he hn _
      simp [P, he, nativeAffineCoordinates, Y, hn]
    · have hId : Tendsto (id : F → F) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hwlim : Tendsto w l (𝓝 (0 : F)) := by
        simpa only [hw₀] using
          hw.tendsto.mono_left (show l ≤ 𝓝 (0 : F) from nhdsWithin_le_nhds)
      have hPair : Tendsto (fun z : F ↦ (z, w z)) l (𝓝 (0, 0)) := hId.prodMk_nhds hwlim
      refine hPair.congr' ?_
      filter_upwards [hEq, hW] with z he hn
      simp only [P, dite_eq_left he, nativeZ, nativeW]
      apply Prod.ext
      · change z = -((z / w z) / -(w z)⁻¹)
        field_simp [hn]
      · simp [Y]
  apply mem_closure_of_tendsto hT
  filter_upwards [hEq, hW, hD] with z he hn hDz
  simp only [P, dite_eq_left he]
  apply double_some_ne_zero W
  have hDen : 2 * Y z + W.a₁ * X z + W.a₃ = D z / w z := by
    unfold X Y D
    field_simp [hn]
  rw [hDen]
  exact div_ne_zero hDz hn

omit [CompleteSpace F] in
/-- The points with nonzero double are dense in the actual elliptic point
topology over a proper nontrivially normed field of characteristic zero. -/
theorem nativePoint_nonTwoTorsion_dense [ProperSpace F] :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    Dense ({P : G | (2 : ℕ) • P ≠ 0} : Set G) := by
  intro P
  by_cases hP : (2 : ℕ) • P = 0
  · cases P with
    | zero => exact identity_mem_closure_nonTwoTorsion W
    | some x y h => exact affineTwoTorsion_mem_closure W h hP
  · exact subset_closure hP

end CharacteristicZero

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end

end
