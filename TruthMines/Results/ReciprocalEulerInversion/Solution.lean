module

public import TruthMines.Results.ReciprocalEulerInversion.Statement
import TruthMines.Results.ReciprocalEulerInversion.Inversion
import TruthMines.Results.MixedOrderMazurTate.Projection
import Mathlib.Tactic.Ring

namespace TruthMines.Results.ReciprocalEulerInversion

open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Results.MixedOrderMazurTate
open WeightTwoAnalyticL HeckePeriods MazurTate ComplexPeriodSymbols
open CongruenceSubgroup Finset
open scoped ModularForm

noncomputable section

variable {R : Subring ℂ} (χ : ∀ q : ℕ, (ZMod q)ˣ →* Rˣ) (a : ℕ → R)
    (π : R) (w : ℕ → ℕ) (h : ℕ) (s : Finset ℕ)

private theorem cross_bound
    (hc : ∀ q ∈ s, ∀ u, π ^ w q ∣ (χ q u : R) - 1) (i q : ℕ) (hq : q ∈ s) :
    π ^ w q ∣ (cross χ q i : R) - 1 ∧
    π ^ w q ∣ (↑((cross χ q i)⁻¹) : R) - 1 := by
  unfold cross
  split
  next h =>
    rw [← map_inv]
    exact ⟨hc q hq _,hc q hq _⟩
  next => simp

private theorem reciprocal_order
    (hw : ∀ q ∈ s, h ≤ w q)
    (ha : ∀ q ∈ s, π ^ (2*h) ∣ a q - 2)
    (hc : ∀ q ∈ s, ∀ u, π ^ w q ∣ (χ q u : R) - 1) (i : ℕ) (hi : i ∈ s) :
    orderBound π w h s 2 (euler χ a i) := by
  let x := fun j ↦ (cross χ j i : R)
  let y := fun j ↦ (↑((cross χ j i)⁻¹) : R)
  have hx := orderBound_monomial π w h s x hw
    (fun j hj ↦ (cross_bound χ π w s hc i j hj).1)
  have hy := orderBound_monomial π w h s y hw
    (fun j hj ↦ (cross_bound χ π w s hc i j hj).2)
  have eq : euler χ a i = fun b ↦ (a i - 2) +
      ((∏ j ∈ b, x j) - 1) * ((∏ j ∈ b, y j) - 1) := by
    funext b
    simp only [x, y, ← Units.coe_prod, prod_inv_distrib, euler]
    linear_combination -(∏ j ∈ b, cross χ j i).mul_inv
  rw [eq]
  exact orderBound_add π w h s 2 (orderBound_const _ _ _ _ _ _ (ha i hi))
    (orderBound_mul _ _ _ _ 1 1 hx hy)

private def lifted (q : ℕ) : (ZMod q)ˣ →* ℂˣ :=
  (Units.map R.subtype.toMonoidHom).comp (χ q)

private theorem lifted_euler (i : ℕ) (b : Finset ℕ) :
    R.subtype (euler χ a i b) =
      euler (lifted χ) (fun j ↦ R.subtype (a j)) i b := by
  have eq (q : ℕ) : cross (lifted χ) q i =
      Units.map R.subtype.toMonoidHom (cross χ q i) := by
    unfold cross
    split
    · rfl
    · rw [map_one]
  simp only [euler, map_sub, eq, ← map_prod, ← map_inv]
  rfl

variable {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)

private def coeff (b : Finset ℕ) : ℂ :=
  moment (complexPeriodSymbol N f) (fun q v ↦ (lifted χ q v : ℂ)) b

private theorem difference_relation
    (hp : ∀ i ∈ s, Nat.Prime i) (hn : ∀ i ∈ s, Nat.Coprime N i)
    (he : ∀ i ∈ s, ∀ (hi : 0 < i) (hc : Nat.Coprime N i),
      cuspFormHecke N i hi hc f = (a i : ℂ) • f) :
    (∑ u ∈ s.powerset, ((-1 : R) ^ (s \ u).card *
      ∏ i ∈ s \ u, euler χ a i u) • coeff χ f u) = differenceMoment R f χ s := by
  have hem : ∀ i ∈ s, ∀ (hi : 0 < i) (hc : Nat.Coprime N i),
      (complexPeriodSymbol N f).comp (weightTwoHecke N i hi hc) =
        R.subtype (a i) • (complexPeriodSymbol N f) := by
    intro i hi hi' hc
    have e := complexPeriodMap_cuspFormHecke N i hi' hc f
    rw [he i hi hi' hc, map_smul] at e
    exact e.symm
  have hd := mixedDifference (complexPeriodSymbol N f) (lifted χ)
    (fun i ↦ R.subtype (a i)) s hp hn hem 1
    (fun q u ↦ R.subtype (χ q u : R) - 1) (fun _ ↦ 0) (fun _ _ _ ↦ (one_mul _).symm)
  rw [one_pow, one_mul] at hd
  refine Eq.trans ?_ hd
  refine sum_congr rfl fun u hu ↦ ?_
  rw [Subring.smul_def, smul_eq_mul]
  change R.subtype ((-1 : R) ^ (s \ u).card * ∏ i ∈ s \ u, euler χ a i u) * coeff χ f u = _
  rw [map_mul, map_pow, map_neg, map_one, map_prod]
  simp_rw [lifted_euler]
  rfl

private theorem even_sum {m : ℕ} [NeZero m] (g z : (ZMod m)ˣ → ℂ)
    (he : ∀ u, z (-u) = z u) :
    ∑ u, g u * z u = ∑ u, (g u + g (-u)) / 2 * z u := by
  have hx : ∑ u, g (-u) * z u = ∑ u, g u * z u := by
    simpa only [Equiv.neg_apply, he] using
      Equiv.sum_comp (Equiv.neg (ZMod m)ˣ) (fun u ↦ g u * z u)
  simp_rw [div_mul_eq_mul_div, add_mul]
  rw [← sum_div, sum_add_distrib, hx]
  ring

private theorem reduce_neg {m q : ℕ} (hq : q ∣ m) (u : (ZMod m)ˣ) :
    reduceConductor hq (-u) = -(reduceConductor hq u) := by
  apply Units.ext
  simp only [reduceConductor, ZMod.unitsMap_val, Units.val_neg]
  exact map_neg (ZMod.castHom hq (ZMod q)) (u : ZMod m)

private theorem difference_power {M : ℕ} (hm : conductor s ∣ M)
    (he : ∀ q ∈ s, χ q (-1) = 1)
    (hc : ∀ q ∈ s, ∀ u, π ^ w q ∣ (χ q u : R) - 1) :
    inPower π (periods R f M) (∑ i ∈ s, w i) (differenceMoment R f χ s) := by
  unfold differenceMoment moment
  by_cases hs : conductor s ≠ 0
  · rw [dite_eq_left hs]
    let : NeZero (conductor s) := ⟨hs⟩
    have even (u : (ZMod (conductor s))ˣ) :
        (∏ q ∈ s, if hq : q ∣ conductor s then
          R.subtype (χ q (reduceConductor hq (-u)) : R) - 1 else 1) =
        ∏ q ∈ s, if hq : q ∣ conductor s then
          R.subtype (χ q (reduceConductor hq u) : R) - 1 else 1 := by
      refine prod_congr rfl fun q hq ↦ ?_
      rw [dite_eq_left (show q ∣ conductor s from dvd_prod_of_mem (fun i ↦ i) hq),
        dite_eq_left (show q ∣ conductor s from dvd_prod_of_mem (fun i ↦ i) hq), reduce_neg,
        ← neg_one_mul, map_mul, he q hq, one_mul]
    rw [even_sum _ _ even]
    apply power_sum
    intro u _
    let z := fun q ↦ if hq : q ∣ conductor s then (χ q (reduceConductor hq u) : R) - 1 else 1
    have heq : (∏ q ∈ s, if hq : q ∣ conductor s then
        R.subtype (χ q (reduceConductor hq u) : R) - 1 else 1) = R.subtype (∏ q ∈ s, z q) := by
      rw [map_prod]
      refine prod_congr rfl fun q _ ↦ ?_
      unfold z
      split <;> simp
    have hz : π ^ (∑ i ∈ s, w i) ∣ ∏ i ∈ s, z i := by
      rw [← prod_pow_eq_pow_sum]
      refine prod_dvd_prod_of_dvd _ _ fun i hi ↦ ?_
      unfold z
      rw [dite_eq_left (show i ∣ conductor s from dvd_prod_of_mem (fun j ↦ j) hi)]
      exact hc i hi _
    obtain ⟨v,hv⟩ := hz
    rw [heq, hv, map_mul]
    let θ := thetaAtConductor ℂ N (conductor s) (complexPeriodSymbol N f)
    let y := (θ.coeff u + θ.coeff (-u)) / 2
    have hy : y ∈ periods R f M :=
      Submodule.subset_span ⟨conductor s, hm, inferInstance, u, rfl⟩
    refine ⟨v • y, (periods R f M).smul_mem _ hy, ?_⟩
    simp only [Subring.smul_def, smul_eq_mul]
    exact mul_comm _ _ |>.trans (mul_assoc _ _ _)
  · rw [dite_eq_right hs]
    exact ⟨0,(periods R f M).zero_mem, (smul_zero _).symm⟩

private theorem birch [NeZero (conductor s)] (ψ : DirichletCharacter ℂ (conductor s))
    (hp : ψ.IsPrimitive)
    (hχ : ∀ u : (ZMod (conductor s))ˣ, ψ (u : ZMod (conductor s)) =
      ∏ q ∈ s, if hq : q ∣ conductor s then R.subtype (χ q (reduceConductor hq u) : R) else 1) :
    coeff χ f s = gaussSum ψ ZMod.stdAddChar * twistedAnalyticL f ψ⁻¹ 1 := by
  have hb := complexCharacterEvaluation_thetaAtConductor_eq_gauss_mul N (conductor s) f ψ hp
  rw [complexCharacterEvaluation_eq_sum] at hb
  calc
    _ = ∑ u : (ZMod (conductor s))ˣ, ψ (u : ZMod (conductor s)) *
          (thetaAtConductor ℂ N (conductor s) (complexPeriodSymbol N f)).coeff u := by
      unfold coeff moment
      rw [dite_eq_left (NeZero.ne (conductor s))]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [hχ, mul_comm]
      rfl
    _ = _ := by
      rw [hb, twistedAnalyticL, Complex.Gammaℂ_one, div_div_eq_mul_div, div_one]
      ring

public theorem centralValue : Claim.centralValue := by
  intro R π N _ f s _ a χ ψ w d h hp hn he hψ hev hχ hw ha hc hd ht
  rw [← birch χ s f ψ hψ hχ]
  refine invert (euler χ a) (coeff χ f) π (periods R f (conductor s)) w h s (differenceMoment R f χ) d
    (reciprocal_order χ a π w h s hw ha hc) ?_ ?_ ?_ hd ht
  · intro i hi b _ hb
    have h : ¬Nat.Coprime i i := fun H ↦ (hp i hi).ne_one (by simpa [Nat.Coprime] using H)
    simp only [euler, prod_insert hb, show cross χ i i = 1 by simp [cross,h], one_mul]
  · intro b hb
    exact difference_relation χ a b f (fun i hi ↦ hp i (hb hi)) (fun i hi ↦ hn i (hb hi))
      (fun i hi ↦ he i (hb hi))
  · intro b hb
    exact difference_power χ π w b f (prod_dvd_prod_of_subset b s (fun i ↦ i) hb)
      (fun i hi ↦ hev i (hb hi)) (fun i hi ↦ hc i (hb hi))

end
end TruthMines.Results.ReciprocalEulerInversion
