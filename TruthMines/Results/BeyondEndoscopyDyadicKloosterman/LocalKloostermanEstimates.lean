-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.LocalKloostermanSum
import Mathlib.Tactic.Ring

/-! Absolute local mass bounds: for a prime avoiding twice the determinant,
the positive even index restricts traces to two simple-root classes. -/
@[expose] public noncomputable section

open IsDiscreteValuationRing IsLocalRing NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

theorem localHilbertTerm_norm_le_one (p Δ : LocalIntegers v) (r ν : ℕ) :
    ‖(localHilbertTerm v p Δ r ν : ℂ)‖ ≤ 1 := by
  unfold localHilbertTerm
  split
  · unfold restrictedHilbertSymbol localHilbertSymbol
    split
    · split
      · cases ν <;> simp
      · split <;> simp
    · cases ν <;> simp
  · simp

theorem localKloostermanSum_norm_crude (p c : LocalIntegers v) (r ν : ℕ) :
    ‖(localKloostermanSum v p c r ν : ℂ)‖ ≤
      (v.asIdeal.absNorm : ℝ) ^ (fourExponent v + ν + 2*r) := by
  let : Finite (LocalModQuot v r ν) := powQuot_finite _ _
  let := Fintype.ofFinite (LocalModQuot v r ν)
  unfold localKloostermanSum
  rw [tsum_fintype,Int.cast_sum]
  calc
    _ ≤ ∑ x : LocalModQuot v r ν, ‖(localHilbertTerm v p (quadDisc (powRep _ x) c) r ν : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _x : LocalModQuot v r ν, (1:ℝ) :=
      Finset.sum_le_sum (fun x _ => localHilbertTerm_norm_le_one v _ _ _ _)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card,
        card_quot_maxIdeal_pow,local_residueCard,Nat.cast_pow]

/-- At a prime avoiding twice the determinant, divisibility by the
positive even uniformizer power restricts the trace to at most two
root classes, before the remaining trace digits are counted. -/
theorem localKloostermanSum_norm_positive_index (p c : LocalIntegers v)
    (hp : Irreducible p) (hc : IsUnit c) (h4 : fourExponent v = 0)
    (r ν : ℕ) (hr : 0 < r) :
    ‖(localKloostermanSum v p c r ν : ℂ)‖ ≤ 2*(v.asIdeal.absNorm : ℝ)^ν := by
  let R:=LocalIntegers v
  let : CharZero R := localIntegers_charZero v
  let := adic_integer_henselian v
  have hfour : IsUnit (4:R) := by
    rw [←Ideal.span_singleton_eq_top,local_four_ideal v hp,h4,pow_zero,Ideal.one_eq_top]
  have hd : IsUnit (quadDisc (0:R) (-4*c)) := by
    have e : quadDisc (0:R) (-4*c)=4*4*c := by unfold quadDisc;ring
    rw [e]
    exact (hfour.mul hfour).mul hc
  let e : 2*r ≤ fourExponent v+ν+2*r := by omega
  let : Finite (LocalModQuot v r ν) := powQuot_finite _ _
  let := Fintype.ofFinite (LocalModQuot v r ν)
  let : Finite (PowQuot R (2*r)) := powQuot_finite _ _
  let T := Finset.univ.filter (fun x : LocalModQuot v r ν =>
    LocalOverorder v p (quadDisc (powRep _ x) c) r)
  have hmem (x : T) : quadEval (Ideal.Quotient.mk _ (0:R)) (Ideal.Quotient.mk _ (-4*c))
      (powFactor e x.1)=0 := by
    have E : LocalOverorder v p (quadDisc (powRep _ x.1) c) r :=
      (Finset.mem_filter.mp x.2).2
    obtain ⟨β,hβ,_⟩:=E
    have h : quadDisc (powRep _ x.1) c ∈ maximalIdeal R ^ (2*r) := by
      rw [hβ,hp.maximalIdeal_eq,Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.mpr ⟨β,rfl⟩
    have F : quadEval (0:R) (-4*c) (powRep _ x.1) = quadDisc (powRep _ x.1) c := by
      unfold quadEval quadDisc;ring
    have H := congrArg (powFactor e) (powRep_spec _ x.1)
    rw [powFactor_mk] at H
    rw [←H]
    have E : quadEval (Ideal.Quotient.mk (maximalIdeal R^(2*r)) 0)
        (Ideal.Quotient.mk _ (-4*c)) (Ideal.Quotient.mk _ (powRep _ x.1)) =
        Ideal.Quotient.mk _ (quadDisc (powRep _ x.1) c) := by
      rw [←F]
      simp only [quadEval,map_pow,map_mul,map_sub,map_add]
    rw [E]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have ht : T.card ≤ Nat.card (liftedRootFiber (0:R) (-4*c) e) := by
    let : Finite (liftedRootFiber (0:R) (-4*c) e) := by unfold liftedRootFiber;infer_instance
    let f : T → liftedRootFiber (0:R) (-4*c) e := fun x=>⟨x.1,hmem x⟩
    have hf : Function.Injective f := fun x y h=>Subtype.ext (congrArg
      (fun a:liftedRootFiber (0:R) (-4*c) e=>a.1) h)
    calc
      _ = Nat.card T := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.card_le_card_of_injective f hf
  have hroots : rootCount (0:R) (-4*c) (2*r) ≤ 2 := by
    rw [rootCount_unit_disc _ _ hd _ (by omega)]
    split <;> omega
  rw [liftedRootFiber_card,show fourExponent v+ν+2*r-2*r=ν by omega,local_residueCard] at ht
  unfold localKloostermanSum
  rw [tsum_fintype, Int.cast_sum]
  calc
    _ ≤ ∑ x : LocalModQuot v r ν, ‖(localHilbertTerm v p (quadDisc (powRep _ x) c) r ν : ℂ)‖ :=
      norm_sum_le _ _
    _ = ∑ x ∈ T, ‖(localHilbertTerm v p (quadDisc (powRep _ x) c) r ν : ℂ)‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hx
      have h : ¬LocalOverorder v p (quadDisc (powRep _ x) c) r :=
        fun H=>hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
      simp [localHilbertTerm,h]
    _ ≤ ∑ _x ∈ T, (1:ℝ) := Finset.sum_le_sum (fun _ _=>localHilbertTerm_norm_le_one v _ _ _ _)
    _ = (T.card:ℝ) := by simp
    _ ≤ 2*(v.asIdeal.absNorm : ℝ)^ν := by
      have E:=ht.trans (Nat.mul_le_mul_left _ hroots)
      exact_mod_cast (show T.card ≤ 2*v.asIdeal.absNorm^ν by simpa [mul_comm] using E)

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
