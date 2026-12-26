module

public import TruthMines.Results.MixedOrderMazurTate.Statement
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring

/-! Mixed character differences at the squarefree conductor, with the inactive
components removed by the actual weight-two norm law. -/

noncomputable section

namespace TruthMines.Results.MixedOrderMazurTate

open TruthMines.Core.NumberTheory.EllipticArithmetic
open MazurTate OrdinarySymbolMeasure Finset

variable {R : Type*} [CommRing R] {N : ℕ}
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (χ : ∀ q : ℕ, (ZMod q)ˣ →* Rˣ)

private def charAt (m : ℕ) (u : Finset ℕ) : (ZMod m)ˣ →* Rˣ :=
  ∏ q ∈ u, if h : q ∣ m then (χ q).comp (reduceConductor h) else 1

private def evaluate (m : ℕ) (u : Finset ℕ) : MonoidAlgebra R (ZMod m)ˣ →ₐ[R] R :=
  MonoidAlgebra.lift R R _ ((Units.coeHom R).comp (charAt χ m u))

private theorem eval_sum {m : ℕ} [NeZero m] (u : Finset ℕ)
    (x : MonoidAlgebra R (ZMod m)ˣ) :
    evaluate χ m u x =
      ∑ v : (ZMod m)ˣ, x.coeff v *
        ∏ q ∈ u, if h : q ∣ m then (χ q (reduceConductor h v) : R) else 1 := by
  unfold evaluate
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · apply sum_congr rfl
    intro v _
    rw [smul_eq_mul, MonoidHom.comp_apply, Units.coeHom_apply, charAt,
      MonoidHom.finsetProd_apply, Units.coe_prod]
    congr 1
    exact prod_congr rfl fun i _ ↦ by split <;> simp_all
  · intro
    exact zero_smul R _

private theorem eval_reduce {m M : ℕ} (h : m ∣ M) (u : Finset ℕ)
    (hu : ∀ q ∈ u, q ∣ m) (x : MonoidAlgebra R (ZMod M)ˣ) :
    evaluate χ M u x = evaluate χ m u (projectConductor R h x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single v r =>
    change _ = evaluate χ m u (MonoidAlgebra.mapDomain (reduceConductor h)
      (MonoidAlgebra.single v r))
    rw [MonoidAlgebra.mapDomain_single]
    unfold evaluate
    rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
    simp only [MonoidHom.comp_apply, Units.coeHom_apply, charAt, MonoidHom.finsetProd_apply]
    congr 2
    apply prod_congr rfl
    intro q hq
    rw [dite_eq_left (hu q hq), dite_eq_left ((hu q hq).trans h), MonoidHom.comp_apply,
      MonoidHom.comp_apply]
    exact congrArg (χ q) (DFunLike.congr_fun (ZMod.unitsMap_comp (hu q hq) h).symm v)

private theorem char_frob {m i : ℕ} (hi : Nat.Coprime i m)
    (u : Finset ℕ) (hu : ∀ q ∈ u, q ∣ m) :
    charAt χ m u (ZMod.unitOfCoprime i hi) = ∏ q ∈ u, cross χ q i := by
  rw [charAt, MonoidHom.finsetProd_apply]
  refine prod_congr rfl fun q hq ↦ ?_
  rw [dite_eq_left (hu q hq), MonoidHom.comp_apply, cross, dite_eq_left (hi.of_dvd_right (hu q hq))]
  apply congrArg (χ q)
  apply Units.ext
  rw [reduceConductor, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast (hu q hq)]

private theorem eval_norm (a : ℕ → R) (i m : ℕ) [Fact i.Prime] [NeZero m]
    (hN : Nat.Coprime N i) (him : Nat.Coprime i m)
    (he : φ.comp (weightTwoHecke N i (Fact.out : i.Prime).pos hN) = a i • φ)
    (u : Finset ℕ) (hu : ∀ q ∈ u, q ∣ m) :
    evaluate χ (i * m) u (thetaAtConductor R N (i * m) φ) =
      euler χ a i u * evaluate χ m u (thetaAtConductor R N m φ) := by
  have hh : thetaAtConductor R N m (a i • φ) = a i • thetaAtConductor R N m φ := by
    ext v
    simp [symbolAt]
  rw [eval_reduce χ (dvd_mul_left m i) u hu, projectTheta_good_coprimeConductor R i m N hN him,
    he, hh, map_sub, map_sub, map_smul, map_mul, map_mul]
  unfold evaluate euler
  rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, map_inv, char_frob χ him u hu,
    smul_eq_mul, one_mul]
  ring

private def partialValue (m : ℕ) (u : Finset ℕ) : R :=
  if h : m ≠ 0 then
    letI : NeZero m := ⟨h⟩
    evaluate χ m u (thetaAtConductor R N m φ)
  else 0

private theorem partial_eq (s : Finset ℕ) :
    partialValue φ χ (conductor s) s = moment φ (fun q v ↦ (χ q v : R)) s := by
  unfold partialValue moment
  split
  next h =>
    let : NeZero (conductor s) := ⟨h⟩
    exact eval_sum χ s _
  next => rfl

private theorem cond_ne {s : Finset ℕ} (h : ∀ i ∈ s, Nat.Prime i) :
    conductor s ≠ 0 := prod_ne_zero_iff.mpr fun i hi ↦ (h i hi).ne_zero

private theorem partial_norm (a : ℕ → R) (s u : Finset ℕ) (hu : u ⊆ s)
    (hp : ∀ i ∈ s, Nat.Prime i)
    (hn : ∀ i ∈ s, Nat.Coprime N i)
    (he : ∀ i ∈ s, ∀ (hi : 0 < i) (hc : Nat.Coprime N i),
      φ.comp (weightTwoHecke N i hi hc) = a i • φ) :
    partialValue φ χ (conductor s) u =
      (∏ i ∈ s \ u, euler χ a i u) * moment φ (fun q v ↦ (χ q v : R)) u := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : u = s
    · subst u
      simp [partial_eq]
    obtain ⟨i, hi, hiu⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hu,h⟩)
    have hsub : u ⊆ s.erase i := subset_erase.mpr ⟨hu,hiu⟩
    have hps : ∀ q ∈ s.erase i, Nat.Prime q := fun q hq ↦ hp q (mem_erase.mp hq).2
    have hc : Nat.Coprime i (conductor (s.erase i)) :=
      Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes (hp i hi) (hps q hq)).mpr
        (Ne.symm (mem_erase.mp hq).1)
    have hstep : partialValue φ χ (conductor s) u = euler χ a i u * partialValue φ χ (conductor (s.erase i)) u := by
      let : Fact i.Prime := ⟨hp i hi⟩
      let : NeZero (conductor (s.erase i)) := ⟨cond_ne hps⟩
      have eq : conductor s = i * conductor (s.erase i) := (mul_prod_erase s (fun q ↦ q) hi).symm
      unfold partialValue
      rw [eq, dite_eq_left (cond_ne hps), dite_eq_left (mul_ne_zero (hp i hi).ne_zero (cond_ne hps))]
      exact eval_norm φ χ a i _ (hn i hi) hc (he i hi _ _) u
        (fun q hq ↦ dvd_prod_of_mem (fun x ↦ x) (hsub hq))
    have hs : s \ u = insert i (s.erase i \ u) := by
      ext j
      by_cases hj : j = i
      · simp [hj, hi, hiu]
      · simp [hj]
    rw [hstep, ih _ (erase_ssubset hi) hsub hps
      (fun q hq ↦ hn q (mem_erase.mp hq).2) (fun q hq ↦ he q (mem_erase.mp hq).2),
      hs, prod_insert (by simp), mul_assoc]

/-- Before any precision truncation, alternating projection is the product of the
local character differences, integrated against the weight-two symbol. -/
public theorem mixedDifference (a : ℕ → R) (s : Finset ℕ)
    (hp : ∀ i ∈ s, Nat.Prime i)
    (hn : ∀ i ∈ s, Nat.Coprime N i)
    (he : ∀ i ∈ s, ∀ (hi : 0 < i) (hc : Nat.Coprime N i),
      φ.comp (weightTwoHecke N i hi hc) = a i • φ)
    (π : R) (L : ∀ q : ℕ, (ZMod q)ˣ → R) (w : ℕ → ℕ)
    (hl : ∀ q ∈ s, ∀ u, (χ q u : R) - 1 = π ^ w q * L q u) :
    (∑ u ∈ s.powerset, (-1 : R) ^ (s \ u).card * (∏ i ∈ s \ u, euler χ a i u) *
      moment φ (fun q v ↦ (χ q v : R)) u) =
        π ^ (∑ i ∈ s, w i) * moment φ L s := by
  let : NeZero (conductor s) := ⟨cond_ne hp⟩
  calc
    _ = ∑ u ∈ s.powerset, (-1 : R) ^ (s \ u).card * partialValue φ χ (conductor s) u := by
      apply sum_congr rfl
      intro u hu
      rw [partial_norm φ χ a s u (mem_powerset.mp hu) hp hn he, mul_assoc]
    _ = _ := by
      simp only [partialValue, moment, dite_eq_left (cond_ne hp), eval_sum, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      let f := fun q ↦ if h : q ∣ conductor s then (χ q (reduceConductor h v) : R) else 1
      let g := fun q ↦ if h : q ∣ conductor s then L q (reduceConductor h v) else 1
      let c := (thetaAtConductor R N (conductor s) φ).coeff v
      calc
        _ = c * ∏ i ∈ s, (f i + -1) := by
          rw [prod_add, mul_sum]
          refine sum_congr rfl fun u _ ↦ ?_
          rw [prod_const]
          change _ * (c * ∏ i ∈ u, f i) = _
          ring
        _ = c * ∏ i ∈ s, (π ^ w i * g i) := by
          congr 1
          refine prod_congr rfl fun i hi ↦ ?_
          have h : i ∣ conductor s := dvd_prod_of_mem (fun j ↦ j) hi
          simp only [f, g, dite_eq_left h, ← sub_eq_add_neg, hl i hi]
        _ = _ := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum]
          change c * (_ * ∏ i ∈ s, g i) = _ * (c * ∏ i ∈ s, g i)
          ring

end TruthMines.Results.MixedOrderMazurTate
