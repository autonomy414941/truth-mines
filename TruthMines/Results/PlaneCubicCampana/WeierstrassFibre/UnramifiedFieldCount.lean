-- SPDX-License-Identifier: Apache-2.0
-- Portions adapted from AndrewVSutherland/alpoge-anon-claude under the Apache License 2.0
-- (Copyright 2026 Levent Alpöge; readable edition Copyright 2026 Andrew V. Sutherland).


module

public import Mathlib.Algebra.Module.Lattice
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Int
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Operations
public import TruthMines.Core.NumberTheory.Arith.Place.Padic
public import TruthMines.Core.NumberTheory.Arith.Place.Product
public import TruthMines.Core.NumberTheory.Arith.Place.QBot
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Kaehler
public import TruthMines.Core.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.RelativeJacobian
public import TruthMines.Results.PlaneCubicCampana.WeierstrassFibre.DualNumberMinpolyRigidity

/-!
# Qualitative Sub-Polynomial Counting of Number Fields Unramified Outside `m`

This module combines:
1. the lattice-index / `$D^s$`-cancellation linear-forms pigeonhole and logarithmic-box cluster
   rigidity adapted from `ClassGroupsAndFields` (`AndrewVSutherland/alpoge-anon-claude`, Apache-2.0),
2. an ultrafilter algebraic-independence bridge to `TruthMines.Core.NumberTheory.Vojta.Unbounded.relativeJacobianBound`
   over `ℚ` (eliminating quantitative tower-constant and Siegel-avoidance bookkeeping), and
3. the dual-number minimal-polynomial rigidity and short fiber generators from
   `DualNumberMinpolyRigidity.lean`,

to prove the internal qualitative field-counting helper `card_subfields_unramified_outside_le_rpow`
(a qualitative consequence over `ℚ` of the published arbitrary-degree field-counting theorem
`UnramifiedOutsideWith` in `statements/ClassGroupsAndFields.lean`, project 11 of
`AndrewVSutherland/alpoge-anon-claude`):
for every degree bound `d ≥ 1` and `ε > 0`, there exists `C > 0` such that for every `m ≥ 1` and
every characteristic-zero field `Ω`, the set of finite-dimensional subextensions
`K : IntermediateField ℚ Ω` of degree `[K : ℚ] ≤ d` unramified outside `m` is finite of cardinality
at most `C * (m : ℝ) ^ ε`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

@[expose] public section

noncomputable section

namespace TruthMines.Results.PlaneCubicCampana.WeierstrassFibre

open Polynomial MvPolynomial NumberField Module Finset Filter Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Vojta.Geometry
open TruthMines.Core.NumberTheory.Vojta.Unbounded

/-! ## Section 1: `Place ℚ` Product Formula & `$D^s$`-Cancellation Lattice Pigeonhole -/

section RatPlacesAndLatticePigeonhole

/-- `FinPlace ℚ` corresponds bijectively to `Nat.Primes` via `FinPlace.resPrime`. -/
private def ratFinPlaceEquiv : FinPlace ℚ ≃ Nat.Primes :=
  Equiv.ofBijective FinPlace.resPrime
    ⟨FinPlace.resPrime_injective (Module.finrank_self ℚ), FinPlace.resPrime_surjective⟩

private lemma ratFinPlace_abv (v : FinPlace ℚ) (x : ℚ) :
    v.abv x = ((padicNorm v.resPrime.val x : ℚ) : ℝ) := by
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have h : v.abv x = ‖(x : ℚ_[v.resPrime.val])‖ :=
    PPlace.abv_ratCast (⟨v, rfl⟩ : PPlace ℚ v.resPrime.val) x
  rw [h, Padic.eq_padicNorm]

private lemma ratFinPlaceEquiv_symm_abv (q : Nat.Primes) (x : ℚ) :
    (ratFinPlaceEquiv.symm q).abv x = ((padicNorm (q : ℕ) x : ℚ) : ℝ) := by
  rw [ratFinPlace_abv]
  have hq : (ratFinPlaceEquiv.symm q).resPrime = q :=
    ratFinPlaceEquiv.apply_symm_apply q
  rw [hq]

private lemma ratFinPlace_deg (v : FinPlace ℚ) : v.deg = 1 :=
  v.deg_one (Module.finrank_self ℚ)

private lemma ratFinPlace_e (v : FinPlace ℚ) : v.e = 1 :=
  (mul_eq_one.mp (ratFinPlace_deg v)).1

private lemma ratPlace_fin_weight (v : FinPlace ℚ) : (Place.fin v).weight = 1 := by
  simp [Place.weight, Place.deg_fin, ratFinPlace_deg]

private lemma ratPlace_fin_step (v : FinPlace ℚ) :
    ArithmeticJacobian.step (Place.fin v) = Real.log (v.resPrime.val : ℝ) := by
  simp [ArithmeticJacobian.step, ratFinPlace_e]

private lemma ratPlace_inf_weight (w : InfinitePlace ℚ) : (Place.inf w).weight = 1 := by
  have hdef : (Place.inf (default : InfinitePlace ℚ)).weight = 1 := by
    have h := InfinitePlace.sum_mult_eq (K := ℚ)
    simp only [Module.finrank_self, Fintype.sum_unique] at h
    rw [Place.weight, Place.deg_inf, h]
    norm_num
  rwa [Subsingleton.elim w default]

private lemma ratPlace_inf_abv (w : InfinitePlace ℚ) (x : ℚ) :
    (Place.inf w).abv x = |(x : ℝ)| := by
  obtain ⟨φ, hφ⟩ := w.2
  have h : ‖φ x‖ = (Place.inf w).abv x := DFunLike.congr_fun hφ x
  rw [← h, eq_ratCast φ, Complex.norm_ratCast]

private lemma support_log_padicNorm_finite {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes =>
      Real.log ((padicNorm (q : ℕ) x : ℚ) : ℝ)).Finite := by
  have hfin : (Function.support fun v : FinPlace ℚ => Real.log (v.abv x)).Finite := by
    refine ((Place.hasFiniteMulSupport hx).preimage Place.fin_injective.injOn).subset ?_
    intro v hv
    rw [Function.mem_support] at hv
    rw [Set.mem_preimage, Function.mem_mulSupport, Place.abv_fin]
    intro h1
    exact hv (by rw [h1, Real.log_one])
  refine (hfin.image ratFinPlaceEquiv).subset ?_
  intro q hq
  refine ⟨ratFinPlaceEquiv.symm q, ?_, ratFinPlaceEquiv.apply_symm_apply q⟩
  rw [Function.mem_support, ratFinPlaceEquiv_symm_abv]
  exact hq

private lemma finsum_log_padicNorm {x : ℚ} (hx : x ≠ 0) :
    ∑ᶠ q : Nat.Primes, Real.log ((padicNorm (q : ℕ) x : ℚ) : ℝ) = -Real.log |(x : ℝ)| := by
  have hpf := Place.product_formula x
  have hsupp : Function.HasFiniteSupport
      (fun v : Place ℚ => v.weight * Real.log (v.abv x)) := by
    refine (Place.hasFiniteMulSupport hx).subset ?_
    intro v hv
    rw [Function.mem_support] at hv
    rw [Function.mem_mulSupport]
    intro h1
    exact hv (by rw [h1, Real.log_one, mul_zero])
  rw [Place.finsum_split hsupp] at hpf
  have hinf : (∑ w : InfinitePlace ℚ, (Place.inf w).weight * Real.log ((Place.inf w).abv x)) =
      Real.log |(x : ℝ)| := by
    rw [Fintype.sum_unique, ratPlace_inf_weight, one_mul, ratPlace_inf_abv]
  have hfin_eq : (∑ᶠ v : FinPlace ℚ, (Place.fin v).weight * Real.log ((Place.fin v).abv x)) =
      ∑ᶠ q : Nat.Primes, Real.log ((padicNorm (q : ℕ) x : ℚ) : ℝ) := by
    rw [← finsum_comp_equiv ratFinPlaceEquiv.symm]
    refine finsum_congr fun q => ?_
    rw [ratPlace_fin_weight, one_mul, Place.abv_fin, ratFinPlaceEquiv_symm_abv]
  rw [hinf, hfin_eq] at hpf
  linarith

/-- `s × s` minor determinant of `μ : Φ → Fin s → ℚ` along column tuple `I : Fin s → Φ`. -/
private def minorDet {s : ℕ} {Φ : Type*} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : ℚ :=
  (Matrix.of fun a k => μ (I k) a).det

private lemma intVec_mem_stdLattice {s : ℕ} (z : Fin s → ℤ) :
    (fun a => (z a : ℚ)) ∈ AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin s))) := by
  have h : (fun a => (z a : ℚ)) = ∑ a, z a • Pi.basisFun ℚ (Fin s) a := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact AddSubgroup.sum_mem _ fun a _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self a)) _

private lemma det_intComb_eq_sum_minorDet {s : ℕ} {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (ν : Φ → Fin s → ℚ) (P : Fin s → Φ → ℤ) :
    (Matrix.of fun a k => ∑ φ, (P k φ : ℚ) * ν φ a).det =
      ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * minorDet ν I := by
  rw [← Matrix.det_transpose]
  have h : (Matrix.of fun a k => ∑ φ, (P k φ : ℚ) * ν φ a)ᵀ =
      fun k => ∑ φ, (P k φ : ℚ) • ν φ := by
    ext k a; simp [Finset.sum_apply]
  rw [h]
  change (Matrix.detRowAlternating : (Fin s → ℚ) [⋀^Fin s]→ₗ[ℚ] ℚ).toMultilinearMap
    (fun k => ∑ φ, (P k φ : ℚ) • ν φ) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  unfold minorDet
  rw [← Matrix.det_transpose]
  rfl

/-- Lattice-index coset bound: if the `ℤ`-span of `{ν φ}` contains `ℤ^s` and every `p`-adic
minor selection satisfies `∑_q log |det ν_{J(q)}|_q ≤ V`, then `ℤ^s` is partitioned into `C' ≤ exp V`
classes on whose differences every `ν φ` takes integer dot-products. -/
private theorem submodule_lattice_index_cover (s : ℕ) (Φ : Type) [Fintype Φ]
    (ν : Φ → Fin s → ℚ) (V : ℝ)
    (h1 : ∀ a : Fin s, (Pi.single a 1 : Fin s → ℚ) ∈ Submodule.span ℤ (Set.range ν))
    (h2 : ∀ J : Nat.Primes → Fin s → Φ, (∀ q, minorDet ν (J q) ≠ 0) →
      ∑ᶠ q : Nat.Primes, Real.log ((padicNorm (q : ℕ) (minorDet ν (J q)) : ℚ) : ℝ) ≤ V) :
    ∃ (C' : ℕ) (cl : (Fin s → ℤ) → Fin C'),
      (C' : ℝ) ≤ Real.exp V ∧
      ∀ y y' : Fin s → ℤ, cl y = cl y' →
        ∀ φ : Φ, ∃ t : ℤ, (fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ = (t : ℚ) := by
  classical
  set M : Submodule ℤ (Fin s → ℚ) := Submodule.span ℤ (Set.range ν)
  have hν : ∀ φ, ν φ ∈ M := fun φ => Submodule.subset_span ⟨φ, rfl⟩
  have hlat : M.IsLattice ℚ := by
    refine ⟨Submodule.fg_span (Set.finite_range ν), eq_top_iff.2 fun x _ => ?_⟩
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun a _ => ?_
    have h : Pi.single a (x a) = x a • (Pi.single a (1 : ℚ) : Fin s → ℚ) := by
      ext i; by_cases hi : i = a <;> simp [hi]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (h1 a))
  let freeBasis := Module.Free.chooseBasis ℤ M
  let bQ := freeBasis.extendOfIsLattice ℚ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = s := by
    have h := Module.finrank_eq_card_basis bQ
    simpa using h.symm
  let e := Fintype.equivFinOfCardEq hcard
  let b : Fin s → Fin s → ℚ := fun k => (freeBasis (e.symm k) : Fin s → ℚ)
  have hb : ∀ k, b k ∈ M := fun k => (freeBasis (e.symm k)).2
  have hcoord : ∀ m (hm : m ∈ M) a',
      ∑ k, ((freeBasis.repr ⟨m, hm⟩ (e.symm k) : ℤ) : ℚ) * b k a' = m a' := by
    intro m hm a'
    have h := congrArg (fun y : M => (y : Fin s → ℚ) a') (freeBasis.sum_repr ⟨m, hm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, zsmul_eq_mul] at h
    rw [← h]
    exact Equiv.sum_comp e.symm fun i =>
      ((freeBasis.repr ⟨m, hm⟩ i : ℤ) : ℚ) * (freeBasis i : Fin s → ℚ) a'
  let c : Fin s → Fin s → ℤ := fun a k => freeBasis.repr ⟨Pi.single a 1, h1 a⟩ (e.symm k)
  let r : Φ → Fin s → ℤ := fun φ k => freeBasis.repr ⟨ν φ, hν φ⟩ (e.symm k)
  choose P hP using fun k => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hb k)
  let Bmat : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => b k a
  let Cmat : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => (c a k : ℚ)
  have hCB : Cmat * Bmatᵀ = 1 := by
    ext a a'
    have h := hcoord _ (h1 a) a'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Bmat, Cmat, c,
      Matrix.one_apply]
    rw [h, Pi.single_apply]
    by_cases ha : a = a'
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  have hBC : Bmatᵀ * Cmat = 1 := mul_eq_one_comm.1 hCB
  have hentry : ∀ k j, ∑ a, b k a * (c a j : ℚ) = if k = j then 1 else 0 := by
    intro k j
    have h := congrFun (congrFun hBC k) j
    simpa [Matrix.mul_apply, Matrix.one_apply, Bmat, Cmat] using h
  have hdet_mul : Cmat.det * Bmat.det = 1 := by
    have h := congrArg Matrix.det hCB
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  set x := Bmat.det with hx
  have hx0 : x ≠ 0 := fun h => by rw [h, mul_zero] at hdet_mul; exact zero_ne_one hdet_mul
  have hgen : ∀ j φ, (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = r φ j := by
    intro j φ
    have h1' : ∀ a, ∑ k, (r φ k : ℚ) * b k a = ν φ a := hcoord _ (hν φ)
    calc (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = ∑ a, (c a j : ℚ) * ∑ k, (r φ k : ℚ) * b k a := by
          simp only [dotProduct, h1']
      _ = ∑ k, (r φ k : ℚ) * ∑ a, b k a * (c a j : ℚ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      _ = r φ j := by simp [hentry]
  have hli : LinearIndependent ℚ fun j => Cmatᵀ j :=
    Matrix.linearIndependent_rows_of_det_ne_zero
      (by rw [Matrix.det_transpose]; exact left_ne_zero_of_mul_eq_one hdet_mul)
  let b₁ := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb₁ : ∀ j, b₁ j = fun a => (c a j : ℚ) := fun j => by ext a; simp [b₁, Cmat]
  let L₁ := AddSubgroup.closure (Set.range b₁)
  let L₂ := AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin s)))
  have hL₁ : ∀ y ∈ L₁, ∀ φ, ∃ t : ℤ, y ⬝ᵥ ν φ = t := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact fun φ => ⟨r φ j, by rw [hb₁, hgen]⟩
    | zero => exact fun _ => ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      intro φ
      obtain ⟨t, ht⟩ := hy φ; obtain ⟨u, hu⟩ := hz φ
      exact ⟨t + u, by rw [add_dotProduct, ht, hu]; push_cast; ring⟩
    | neg y _ hy =>
      intro φ
      obtain ⟨t, ht⟩ := hy φ
      exact ⟨-t, by rw [neg_dotProduct, ht]; push_cast; ring⟩
  have H : L₁ ≤ L₂ := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩; rw [hb₁]; exact intVec_mem_stdLattice fun a => c a j
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ H b₁ (Pi.basisFun ℚ (Fin s)) rfl rfl
  have hdb : (Pi.basisFun ℚ (Fin s)).det b₁ = Cmat.det := by
    rw [Pi.basisFun_det_apply, ← Matrix.det_transpose Cmat]
    congr 1; ext j a; simp [hb₁, Cmat]
  rw [hdb, eq_inv_of_mul_eq_one_left hdet_mul] at hidx
  have hR : ((L₁.relIndex L₂ : ℕ) : ℝ) = |(x : ℝ)|⁻¹ := by
    have h := congrArg (fun t : ℚ => (t : ℝ)) hidx
    push_cast at h; rw [h, abs_inv]
  have hC0 : L₁.relIndex L₂ ≠ 0 := fun h => by
    rw [h] at hR; simp at hR; exact hx0 (abs_eq_zero.1 (by exact_mod_cast hR.symm))
  let ι₂ : (Fin s → ℤ) → L₂ := fun y => ⟨fun a => (y a : ℚ), intVec_mem_stdLattice y⟩
  let Q := L₂ ⧸ L₁.addSubgroupOf L₂
  have : Finite Q := Nat.finite_of_card_ne_zero hC0
  refine ⟨Nat.card Q, fun y => Finite.equivFin Q (QuotientAddGroup.mk (ι₂ y)), ?_, ?_⟩
  · show ((L₁.relIndex L₂ : ℕ) : ℝ) ≤ Real.exp V
    rw [← Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero hC0)), hR, Real.log_inv,
      ← finsum_log_padicNorm hx0]
    have hxsum : x = ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * minorDet ν I := by
      rw [hx, ← det_intComb_eq_sum_minorDet ν P]
      congr 1; ext a k; show b k a = _; rw [← hP k]; simp [Finset.sum_apply]
    let S := Finset.univ.filter fun I : Fin s → Φ => minorDet ν I ≠ 0
    have hS : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      exact hx0 (hxsum.trans (Finset.sum_eq_zero fun I _ => by
        rw [not_not.1 (hne (Finset.mem_univ I)), mul_zero]))
    choose Jmax hJmem hJle using fun q : Nat.Primes =>
      S.exists_max_image (fun I => padicNorm (q : ℕ) (minorDet ν I)) hS
    have hJnz : ∀ q, minorDet ν (Jmax q) ≠ 0 := fun q => (Finset.mem_filter.1 (hJmem q)).2
    have hpt : ∀ q : Nat.Primes,
        Real.log ((padicNorm (q : ℕ) x : ℚ) : ℝ) ≤
          Real.log ((padicNorm (q : ℕ) (minorDet ν (Jmax q)) : ℚ) : ℝ) := by
      intro q
      have := Fact.mk q.2
      have hle : padicNorm (q : ℕ) x ≤ padicNorm (q : ℕ) (minorDet ν (Jmax q)) := by
        rw [hxsum]
        refine padicNorm.sum_le' (fun I _ => ?_) (padicNorm.nonneg _)
        rw [padicNorm.mul]
        have ha : padicNorm (q : ℕ) (∏ k, (P k (I k) : ℚ)) ≤ 1 := by
          rw [← Int.cast_prod]; exact padicNorm.of_int _
        have hb' : padicNorm (q : ℕ) (minorDet ν I) ≤
            padicNorm (q : ℕ) (minorDet ν (Jmax q)) := by
          by_cases hI : minorDet ν I = 0
          · rw [hI, padicNorm.zero]; exact padicNorm.nonneg _
          · exact hJle q I (Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩)
        calc _ ≤ 1 * padicNorm (q : ℕ) (minorDet ν (Jmax q)) :=
              mul_le_mul ha hb' (padicNorm.nonneg _) zero_le_one
          _ = _ := one_mul _
      have hpos : 0 < padicNorm (q : ℕ) x :=
        lt_of_le_of_ne (padicNorm.nonneg _) fun h =>
          hx0 (padicNorm.zero_of_padicNorm_eq_zero h.symm)
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    have hfin2 : (Function.support fun q : Nat.Primes =>
        Real.log ((padicNorm (q : ℕ) (minorDet ν (Jmax q)) : ℚ) : ℝ)).Finite := by
      refine (S.finite_toSet.biUnion fun I hI =>
        support_log_padicNorm_finite (Finset.mem_filter.1 hI).2).subset ?_
      intro q hq
      exact Set.mem_iUnion₂.2 ⟨Jmax q, hJmem q, hq⟩
    exact (finsum_le_finsum (support_log_padicNorm_finite hx0) hfin2 hpt).trans (h2 Jmax hJnz)
  · intro y y' hyy φ
    have hq := (Finite.equivFin Q).injective hyy
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨t, ht⟩ := hL₁ _ hq φ
    have key : ((-(ι₂ y) + ι₂ y' : L₂) : Fin s → ℚ) = -fun a => ((y a - y' a : ℤ) : ℚ) := by
      ext a; simp [ι₂]; ring
    rw [key, neg_dotProduct] at ht
    exact ⟨-t, by rw [← neg_neg ((fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ), ht]; push_cast; ring⟩
private def badPrimeSet (M : ℕ) (x : ℚ) : Finset ℕ := by
  classical
  exact (Finset.range (x.num.natAbs * x.den + 1)).filter fun q =>
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1

private def badPrimeProd (M : ℕ) (x : ℚ) : ℕ :=
  ∏ q ∈ badPrimeSet M x, q

private lemma mem_badPrimeSet_elim {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ badPrimeSet M x) :
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1 := by
  classical
  exact (Finset.mem_filter.1 h).2

private lemma mem_badPrimeSet_of {M : ℕ} {x : ℚ} (hx : x ≠ 0) {q : ℕ}
    (hq : q.Prime) (hM : ¬ q ∣ M) (hn : padicNorm q x ≠ 1) :
    q ∈ badPrimeSet M x := by
  classical
  have := Fact.mk hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd ?_ ?_)),
    hq, hM, hn⟩
  · exact Nat.mul_pos (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) x.den_pos
  · by_contra hd
    apply hn
    rw [hq.dvd_mul, not_or] at hd
    have h1 : padicNorm q (x.num : ℚ) = 1 :=
      (padicNorm.int_eq_one_iff _).2 fun h => hd.1 (Int.natCast_dvd.1 h)
    have h2 : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hd.2
    rw [← Rat.num_div_den x, padicNorm.div, h1, h2, div_one]

private lemma badPrimeProd_pos (M : ℕ) (x : ℚ) : 0 < badPrimeProd M x :=
  Finset.prod_pos fun _ hq => (mem_badPrimeSet_elim hq).1.pos

private lemma mem_badPrimeSet_of_dvd {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime)
    (h : q ∣ badPrimeProd M x) : q ∈ badPrimeSet M x := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (mem_badPrimeSet_elim hp).1).1 hqp]

private lemma padicNorm_badPrimeProd_of_mem {M : ℕ} {x : ℚ} {q : ℕ}
    (h : q ∈ badPrimeSet M x) :
    padicNorm q (badPrimeProd M x : ℚ) = (q : ℚ)⁻¹ := by
  classical
  have hq := (mem_badPrimeSet_elim h).1
  have := Fact.mk hq
  have hnd : ¬ q ∣ ∏ p ∈ (badPrimeSet M x).erase q, p := by
    intro hd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
    exact Finset.ne_of_mem_erase hp
      ((Nat.prime_dvd_prime_iff_eq hq (mem_badPrimeSet_elim (Finset.mem_of_mem_erase hp)).1).1 hqp).symm
  rw [badPrimeProd, ← Finset.mul_prod_erase _ _ h, Nat.cast_mul, padicNorm.mul,
    padicNorm.padicNorm_p_of_prime, (padicNorm.nat_eq_one_iff _).2 hnd, mul_one]

private lemma padicNorm_div_badPrimeProd_le {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (t : ℤ) :
    padicNorm q ((t : ℚ) / badPrimeProd M x) ≤
      if q ∣ M ∨ padicNorm q x = 1 then 1 else (q : ℚ) := by
  classical
  have := Fact.mk hq
  have ht : padicNorm q (t : ℚ) ≤ 1 := padicNorm.of_int t
  rw [padicNorm.div]
  by_cases hS : q ∈ badPrimeSet M x
  · have h := mem_badPrimeSet_elim hS
    rw [padicNorm_badPrimeProd_of_mem hS, ite_eq_right (by tauto), div_inv_eq_mul]
    calc padicNorm q (t : ℚ) * q ≤ 1 * q := by gcongr
      _ = q := one_mul _
  · have hnd : ¬ q ∣ badPrimeProd M x := fun h => hS (mem_badPrimeSet_of_dvd hq h)
    rw [(padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    split_ifs
    · exact ht
    · exact ht.trans (by exact_mod_cast hq.one_lt.le)

private lemma exists_nonzero_perp_of_all_minorDet_zero {s : ℕ} {Φ : Type*}
    (μ : Φ → Fin s → ℚ) (h : ∀ I : Fin s → Φ, minorDet μ I = 0) :
    ∃ v₀ : Fin s → ℚ, v₀ ≠ 0 ∧ ∀ φ, v₀ ⬝ᵥ μ φ = 0 := by
  classical
  have hspan : Submodule.span ℚ (Set.range μ) ≠ ⊤ := by
    intro htop
    obtain ⟨t, hts, hspan_t, hli⟩ := exists_linearIndependent ℚ (Set.range μ)
    let b : Module.Basis t ℚ (Fin s → ℚ) :=
      Module.Basis.mk hli (by rw [Subtype.range_coe, hspan_t, htop])
    let e : Fin s ≃ t := (Pi.basisFun ℚ (Fin s)).indexEquiv b
    choose I hI using fun k => hts (e k).2
    have hli_cols : LinearIndependent ℚ (Matrix.of fun a k => μ (I k) a).col := by
      have heq : (Matrix.of fun a k => μ (I k) a).col = fun k => ((e k : t) : Fin s → ℚ) := by
        ext k a; simp [Matrix.col, hI]
      rw [heq]; exact hli.comp e e.injective
    have hd := (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_col_iff_isUnit.1 hli_cols)
    exact hd.ne_zero (h I)
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hspan)
  have key : ∀ x, (fun a => g fun j => if a = j then 1 else 0) ⬝ᵥ x = g x := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ g x]; simp [dotProduct, mul_comm]
  refine ⟨fun a => g fun j => if a = j then 1 else 0,
    fun h0 => hg0 (LinearMap.ext fun x => ?_), fun φ => ?_⟩
  · rw [← key x, h0, zero_dotProduct, LinearMap.zero_apply]
  · rw [key]; exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨φ, rfl⟩))

private def minorMat {s : ℕ} {Φ : Type*} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) :
    Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a k => μ (I k) a

private lemma cramer_inv_mulVec_abs_le_one {s : ℕ} {Φ : Type*} (μ : Φ → Fin s → ℚ)
    {I₀ : Fin s → Φ} (hm : minorDet μ I₀ ≠ 0)
    (hmax : ∀ I, |minorDet μ I| ≤ |minorDet μ I₀|) (φ : Φ) (k : Fin s) :
    |((minorMat μ I₀)⁻¹ *ᵥ μ φ) k| ≤ 1 := by
  classical
  have hc : (minorMat μ I₀).updateCol k (μ φ) = minorMat μ (Function.update I₀ k φ) := by
    ext a k'
    by_cases hk : k' = k
    · subst hk; simp [minorMat]
    · simp [minorMat, Matrix.updateCol_ne hk, Function.update_of_ne hk]
  have h1 : ((minorMat μ I₀)⁻¹ *ᵥ μ φ) k =
      minorDet μ (Function.update I₀ k φ) / minorDet μ I₀ := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
      Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, hc, Ring.inverse_eq_inv,
      minorDet, minorDet, minorMat, minorMat, div_eq_inv_mul]
  rw [h1, abs_div]
  exact (div_le_one (abs_pos.2 hm)).2 (hmax _)

private lemma minorMat_inv_mulVec_self {s : ℕ} {Φ : Type*} (μ : Φ → Fin s → ℚ)
    {I₀ : Fin s → Φ} (hm : minorDet μ I₀ ≠ 0) (k : Fin s) :
    (minorMat μ I₀)⁻¹ *ᵥ μ (I₀ k) = Pi.single k 1 := by
  have h1 : μ (I₀ k) = minorMat μ I₀ *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_single_one]; ext a; simp [minorMat, Matrix.col]
  rw [h1, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (minorMat μ I₀) (isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]

private lemma minorDet_scaled_inv {s : ℕ} {Φ : Type*} (μ : Φ → Fin s → ℚ)
    (I₀ : Fin s → Φ) (r : Φ → ℚ) (J : Fin s → Φ) :
    minorDet (fun φ a => r φ * ((minorMat μ I₀)⁻¹ *ᵥ μ φ) a) J =
      (∏ k, r (J k)) * ((minorDet μ I₀)⁻¹ * minorDet μ J) := by
  have hJ : (Matrix.of fun a k => ((minorMat μ I₀)⁻¹ *ᵥ μ (J k)) a) =
      (minorMat μ I₀)⁻¹ * minorMat μ J := by
    ext a k; simp [minorMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h1 := Matrix.det_mul_row (fun k => r (J k))
    (Matrix.of fun a k => ((minorMat μ I₀)⁻¹ *ᵥ μ (J k)) a)
  simp only [Matrix.of_apply] at h1
  rw [minorDet, h1, hJ, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  rfl

/-- **`$D^s$`-Cancellation Linear-Forms Lattice Pigeonhole (`bGtDual`)**:
If `μ : Φ → Fin s → ℚ` satisfies the local-global logarithmic minor bound `≤ V` and
`(C : ℝ) * (M : ℝ) * exp V < ρ ^ s`, then any `C`-coloring of `ℚ^s` admits two distinct points
`v ≠ v'` in the same color class with `|v ⬝ᵥ μ φ|, |v' ⬝ᵥ μ φ| ≤ s * ρ` and `p`-adic slack
`|(v - v') ⬝ᵥ μ φ|_p ≤ 1` (at primes dividing `M` or where `|f φ|_p = 1`) and `≤ p` otherwise. -/
private theorem linear_forms_pigeonhole (s : ℕ) (Φ : Type) [Fintype Φ]
    (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) (M ρ C : ℕ)
    (col : (Fin s → ℚ) → Fin C) (hf : ∀ φ, f φ ≠ 0) (hM : 0 < M)
    (hV : ∀ (I₀ : Fin s → Φ) (J : Nat.Primes → Fin s → Φ),
      minorDet μ I₀ ≠ 0 → (∀ q, minorDet μ (J q) ≠ 0) →
        Real.log |(minorDet μ I₀ : ℝ)| +
          (∑ᶠ q : Nat.Primes,
            (Real.log ((padicNorm (q : ℕ) (minorDet μ (J q)) : ℚ) : ℝ) -
              if ∃ k, ((padicNorm (q : ℕ) (f (J q k)) : ℚ) : ℝ) ≠ 1 then
                Real.log (q : ℕ) else 0)) ≤ V)
    (hC : (C : ℝ) * (M : ℝ) * Real.exp V < (ρ : ℝ) ^ s) :
    ∃ v v' : Fin s → ℚ, v ≠ v' ∧ col v = col v' ∧
      (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
      ∀ (φ : Φ) (q : ℕ), q.Prime →
        padicNorm q ((v - v') ⬝ᵥ μ φ) ≤
          if q ∣ M ∨ padicNorm q (f φ) = 1 then 1 else (q : ℚ) := by
  classical
  by_cases hdeg : ∀ I : Fin s → Φ, minorDet μ I = 0
  · obtain ⟨v₀, hv₀, hperp⟩ := exists_nonzero_perp_of_all_minorDet_zero μ hdeg
    obtain ⟨t, t', htt, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun t : Fin (C + 1) => col (((t : ℕ) : ℚ) • v₀)) (by simp)
    refine ⟨((t : ℕ) : ℚ) • v₀, ((t' : ℕ) : ℚ) • v₀,
      fun heq => htt (Fin.ext (by exact_mod_cast smul_left_injective ℚ hv₀ heq)),
      hcol, fun φ => ?_, fun φ q _ => ?_⟩
    · simp only [smul_dotProduct, hperp, smul_zero, abs_zero, and_self]; positivity
    · simp only [sub_dotProduct, smul_dotProduct, hperp, smul_zero, sub_self, padicNorm.zero]
      split_ifs <;> positivity
  push Not at hdeg
  obtain ⟨I₁, hI₁⟩ := hdeg
  have : Nonempty (Fin s → Φ) := ⟨I₁⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun I : Fin s → Φ => |minorDet μ I|
  have hm : minorDet μ I₀ ≠ 0 := fun h0 =>
    hI₁ (abs_eq_zero.1 (le_antisymm (by simpa [h0] using hI₀ I₁) (abs_nonneg _)))
  set D : ℕ := ∏ φ, badPrimeProd M (f φ)
  have hD_pos : 0 < D := Finset.prod_pos fun φ _ => badPrimeProd_pos M (f φ)
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  set ν : Φ → Fin s → ℚ := fun φ a =>
    (badPrimeProd M (f φ) : ℚ) / D * ((minorMat μ I₀)⁻¹ *ᵥ μ φ) a
  have hν_det : ∀ J, minorDet ν J =
      (∏ k, ((badPrimeProd M (f (J k)) : ℚ) / D)) * ((minorDet μ I₀)⁻¹ * minorDet μ J) :=
    fun J => minorDet_scaled_inv μ I₀ (fun φ => (badPrimeProd M (f φ) : ℚ) / D) J
  have hspan : ∀ a : Fin s, (Pi.single a 1 : Fin s → ℚ) ∈ Submodule.span ℤ (Set.range ν) := by
    intro a
    have hc0 : (badPrimeProd M (f (I₀ a)) : ℚ) ≠ 0 :=
      by exact_mod_cast (badPrimeProd_pos M (f (I₀ a))).ne'
    have hdvd : badPrimeProd M (f (I₀ a)) ∣ D :=
      Finset.dvd_prod_of_mem (fun φ => badPrimeProd M (f φ)) (Finset.mem_univ _)
    have h1 : (Pi.single a 1 : Fin s → ℚ) =
        ((D / badPrimeProd M (f (I₀ a)) : ℕ) : ℤ) • ν (I₀ a) := by
      ext b
      simp only [ν, minorMat_inv_mulVec_self μ hm, Pi.smul_apply, zsmul_eq_mul,
        Int.cast_natCast, Nat.cast_div hdvd hc0]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (D : ℚ) _,
        div_self (mul_ne_zero hc0 hD0), one_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ a, rfl⟩)
  have hν_sum : ∀ J : Nat.Primes → Fin s → Φ, (∀ q, minorDet ν (J q) ≠ 0) →
      ∑ᶠ q : Nat.Primes, Real.log ((padicNorm (q : ℕ) (minorDet ν (J q)) : ℚ) : ℝ) ≤
        V + Real.log M + Real.log ((D : ℝ) ^ s) := by
    intro J hJnz
    have hμ_nz : ∀ q, minorDet μ (J q) ≠ 0 :=
      fun q h0 => hJnz q (by rw [hν_det, h0, mul_zero, mul_zero])
    let X_prod : ℚ := (M : ℚ) * (D : ℚ) ^ s * minorDet μ I₀
    have hX0 : X_prod ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
    let term_μ : Nat.Primes → ℝ := fun q =>
      Real.log ((padicNorm (q : ℕ) (minorDet μ (J q)) : ℚ) : ℝ) -
        if ∃ k, ((padicNorm (q : ℕ) (f (J q k)) : ℚ) : ℝ) ≠ 1 then Real.log (q : ℕ) else 0
    have hpt : ∀ q : Nat.Primes,
        Real.log ((padicNorm (q : ℕ) (minorDet ν (J q)) : ℚ) : ℝ) ≤
          term_μ q + -Real.log ((padicNorm (q : ℕ) X_prod : ℚ) : ℝ) := by
      intro q
      have hq := q.2
      have := Fact.mk hq
      let P_nat : ℕ := M * ∏ k, badPrimeProd M (f (J q k))
      have hP_pos : 0 < P_nat :=
        Nat.mul_pos hM (Finset.prod_pos fun k _ => badPrimeProd_pos _ _)
      have hP0 : (P_nat : ℚ) ≠ 0 := by exact_mod_cast hP_pos.ne'
      have hid : minorDet ν (J q) * X_prod = (P_nat : ℚ) * minorDet μ (J q) := by
        dsimp only [X_prod, P_nat]
        rw [hν_det, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast; field_simp
      have habs : ((padicNorm (q : ℕ) (minorDet ν (J q)) : ℚ) : ℝ) *
          ((padicNorm (q : ℕ) X_prod : ℚ) : ℝ) =
          ((padicNorm (q : ℕ) (P_nat : ℚ) : ℚ) : ℝ) *
          ((padicNorm (q : ℕ) (minorDet μ (J q)) : ℚ) : ℝ) := by
        have h1 := congrArg (fun z : ℚ => ((padicNorm (q : ℕ) z : ℚ) : ℝ)) hid
        simpa only [padicNorm.mul, Rat.cast_mul] using h1
      have pos_of : ∀ {z : ℚ}, z ≠ 0 → (0 : ℝ) < ((padicNorm (q : ℕ) z : ℚ) : ℝ) := fun hz => by
        have hp : 0 < padicNorm (q : ℕ) _ := lt_of_le_of_ne (padicNorm.nonneg _)
          fun h => hz (padicNorm.zero_of_padicNorm_eq_zero h.symm)
        exact_mod_cast hp
      have hlog_eq := congrArg Real.log habs
      rw [Real.log_mul (pos_of (hJnz q)).ne' (pos_of hX0).ne',
        Real.log_mul (pos_of hP0).ne' (pos_of (hμ_nz q)).ne'] at hlog_eq
      have hP_log : Real.log ((padicNorm (q : ℕ) (P_nat : ℚ) : ℚ) : ℝ) ≤
          if ∃ k, ((padicNorm (q : ℕ) (f (J q k)) : ℚ) : ℝ) ≠ 1 then -Real.log (q : ℕ) else 0 := by
        split_ifs with hk
        · obtain ⟨k, hk⟩ := hk
          have hdvd : (q : ℕ) ∣ P_nat := by
            by_cases hqM : (q : ℕ) ∣ M
            · exact hqM.mul_right _
            · have hmem : (q : ℕ) ∈ badPrimeSet M (f (J q k)) :=
                mem_badPrimeSet_of (hf _) hq hqM fun h1 => hk (by rw [h1, Rat.cast_one])
              exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem).trans
                (Finset.dvd_prod_of_mem (fun k => badPrimeProd M (f (J q k)))
                  (Finset.mem_univ k))) _
          have hpn : padicNorm (q : ℕ) (P_nat : ℚ) ≤ ((q : ℕ) : ℚ)⁻¹ := by
            have := (padicNorm.dvd_iff_norm_le (p := (q : ℕ)) (n := 1) (z := (P_nat : ℤ))).1
              (by simpa using Int.natCast_dvd_natCast.2 hdvd)
            simpa using this
          rw [← Real.log_inv]
          refine Real.log_le_log (pos_of hP0) ?_
          have h4 := (Rat.cast_le (K := ℝ)).2 hpn
          rwa [Rat.cast_inv, Rat.cast_natCast] at h4
        · refine Real.log_nonpos (pos_of hP0).le ?_
          exact ((Rat.cast_le (K := ℝ)).2 (padicNorm.of_nat _)).trans_eq Rat.cast_one
      dsimp only [term_μ]
      split_ifs at hP_log ⊢ <;> linarith
    have hfin_fun : ∀ {B : Type} [Finite B] (g : B → ℚ) (sel : Nat.Primes → B),
        (Function.support fun q : Nat.Primes =>
          Real.log ((padicNorm (q : ℕ) (g (sel q)) : ℚ) : ℝ)).Finite := by
      intro B _ g sel
      let S_b : B → Set Nat.Primes := fun b =>
        Function.support fun q : Nat.Primes =>
          Real.log ((padicNorm (q : ℕ) (g b) : ℚ) : ℝ)
      refine (Set.finite_iUnion (f := S_b) fun b : B => ?_).subset fun q hq =>
        Set.mem_iUnion.2 ⟨sel q, show q ∈ S_b (sel q) from hq⟩
      by_cases hb0 : g b = 0
      · convert Set.finite_empty; ext q; simp [S_b, hb0]
      · exact support_log_padicNorm_finite hb0
    have hsupp_ν : (Function.support fun q : Nat.Primes =>
        Real.log ((padicNorm (q : ℕ) (minorDet ν (J q)) : ℚ) : ℝ)).Finite :=
      hfin_fun (minorDet ν) J
    have hsupp_μ : (Function.support term_μ).Finite := by
      refine ((hfin_fun (minorDet μ) J).union
        (Set.finite_iUnion fun k : Fin s => hfin_fun (fun I : Fin s → Φ => f (I k)) J)).subset ?_
      intro q hq
      rw [Function.mem_support] at hq
      by_contra hno
      simp only [Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists,
        not_not] at hno
      have hk : ¬ ∃ k, ((padicNorm (q : ℕ) (f (J q k)) : ℚ) : ℝ) ≠ 1 := by
        push Not
        intro k
        have := Fact.mk q.2
        have hpos : (0 : ℝ) < ((padicNorm (q : ℕ) (f (J q k)) : ℚ) : ℝ) := by
          have hp : 0 < padicNorm (q : ℕ) (f (J q k)) :=
            lt_of_le_of_ne (padicNorm.nonneg _) fun h =>
              hf (J q k) (padicNorm.zero_of_padicNorm_eq_zero h.symm)
          exact_mod_cast hp
        exact Real.eq_one_of_pos_of_log_eq_zero hpos (hno.2 k)
      exact hq (by dsimp only [term_μ]; rw [ite_eq_right hk, hno.1, sub_zero])
    have hsupp_X : (Function.support fun q : Nat.Primes =>
        -Real.log ((padicNorm (q : ℕ) X_prod : ℚ) : ℝ)).Finite :=
      (support_log_padicNorm_finite hX0).subset fun q hq => by simpa using hq
    have hlogX : Real.log |(X_prod : ℝ)| =
        Real.log M + Real.log ((D : ℝ) ^ s) + Real.log |(minorDet μ I₀ : ℝ)| := by
      have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      have hD' : (D : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD_pos.ne')
      have h1 : |(X_prod : ℝ)| = (M : ℝ) * (D : ℝ) ^ s * |(minorDet μ I₀ : ℝ)| := by
        dsimp only [X_prod]; push_cast
        rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
      rw [h1, Real.log_mul (mul_ne_zero hM' hD') (abs_ne_zero.2 (Rat.cast_ne_zero.2 hm)),
        Real.log_mul hM' hD']
    have hv_bound := hV I₀ J hm hμ_nz
    calc ∑ᶠ q : Nat.Primes, Real.log ((padicNorm (q : ℕ) (minorDet ν (J q)) : ℚ) : ℝ)
        ≤ ∑ᶠ q : Nat.Primes, (term_μ q + -Real.log ((padicNorm (q : ℕ) X_prod : ℚ) : ℝ)) :=
          finsum_le_finsum hsupp_ν ((hsupp_μ.union hsupp_X).subset (Function.support_add _ _)) hpt
      _ = (∑ᶠ q : Nat.Primes, term_μ q) +
            (∑ᶠ q : Nat.Primes, -Real.log ((padicNorm (q : ℕ) X_prod : ℚ) : ℝ)) :=
          finsum_add_distrib hsupp_μ hsupp_X
      _ = (∑ᶠ q : Nat.Primes, term_μ q) + Real.log |(X_prod : ℝ)| := by
          rw [finsum_neg_distrib, finsum_log_padicNorm hX0, neg_neg]
      _ ≤ V + Real.log M + Real.log ((D : ℝ) ^ s) := by rw [hlogX]; linarith
  obtain ⟨C', cl, hC', hcl⟩ := submodule_lattice_index_cover s Φ ν
    (V + Real.log M + Real.log ((D : ℝ) ^ s)) hspan hν_sum
  let w : (Fin s → Fin (ρ * D)) → Fin s → ℚ := fun y k => ((y k : ℕ) : ℚ) / D
  have hdot : ∀ y φ, (w y ᵥ* (minorMat μ I₀)⁻¹) ⬝ᵥ μ φ = w y ⬝ᵥ ((minorMat μ I₀)⁻¹ *ᵥ μ φ) :=
    fun y φ => (Matrix.dotProduct_mulVec _ _ _).symm
  have hcard : Fintype.card (Fin C' × Fin C) < Fintype.card (Fin s → Fin (ρ * D)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hDr : (0 : ℝ) < (D : ℝ) ^ s := pow_pos (by exact_mod_cast hD_pos) s
    have hE : Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) =
        M * Real.exp V * (D : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hMr, Real.exp_log hDr]; ring
    have h1 : (C' : ℝ) * C < ((ρ * D : ℕ) : ℝ) ^ s :=
      calc (C' : ℝ) * C ≤ Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) * C := by gcongr
        _ = (C * M * Real.exp V) * (D : ℝ) ^ s := by rw [hE]; ring
        _ < (ρ : ℝ) ^ s * (D : ℝ) ^ s := mul_lt_mul_of_pos_right hC hDr
        _ = ((ρ * D : ℕ) : ℝ) ^ s := by push_cast; ring
    exact_mod_cast h1
  obtain ⟨y, y', hyy, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => (cl fun a => ((y a : ℕ) : ℤ), col (w y ᵥ* (minorMat μ I₀)⁻¹))) hcard
  have hcl' : cl (fun a => ((y a : ℕ) : ℤ)) = cl fun a => ((y' a : ℕ) : ℤ) := congrArg Prod.fst hF
  have hcol' : col (w y ᵥ* (minorMat μ I₀)⁻¹) = col (w y' ᵥ* (minorMat μ I₀)⁻¹) :=
    congrArg Prod.snd hF
  have hself : ∀ y k, (w y ᵥ* (minorMat μ I₀)⁻¹) ⬝ᵥ μ (I₀ k) = w y k := fun y k => by
    rw [hdot, minorMat_inv_mulVec_self μ hm, dotProduct_single, mul_one]
  have hbd : ∀ y φ, |(w y ᵥ* (minorMat μ I₀)⁻¹) ⬝ᵥ μ φ| ≤ s * ρ := fun y φ => by
    rw [hdot, dotProduct]
    calc |∑ k, w y k * ((minorMat μ I₀)⁻¹ *ᵥ μ φ) k|
        ≤ ∑ k, |w y k * ((minorMat μ I₀)⁻¹ *ᵥ μ φ) k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin s, (ρ : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |w y k| ≤ ρ := by
            dsimp only [w]
            rw [abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast hD_pos)]
            exact_mod_cast (y k).isLt.le
          calc |w y k| * |((minorMat μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ρ * 1 :=
                mul_le_mul h1 (cramer_inv_mulVec_abs_le_one μ hm hI₀ φ k)
                  (abs_nonneg _) (by positivity)
            _ = ρ := mul_one _
      _ = s * ρ := by simp
  refine ⟨w y ᵥ* (minorMat μ I₀)⁻¹, w y' ᵥ* (minorMat μ I₀)⁻¹,
    fun heq => hyy (funext fun k => Fin.ext ?_), hcol', fun φ => ⟨hbd y φ, hbd y' φ⟩,
    fun φ q hq => ?_⟩
  · have h1 := congrArg (· ⬝ᵥ μ (I₀ k)) heq
    simp only [hself, w] at h1
    exact_mod_cast (div_left_inj' hD0).1 h1
  · obtain ⟨t, ht⟩ := hcl _ _ hcl' φ
    have hc0 : (badPrimeProd M (f φ) : ℚ) ≠ 0 :=
      by exact_mod_cast (badPrimeProd_pos M (f φ)).ne'
    have heq : (w y ᵥ* (minorMat μ I₀)⁻¹ - w y' ᵥ* (minorMat μ I₀)⁻¹) ⬝ᵥ μ φ =
        (t : ℚ) / badPrimeProd M (f φ) := by
      rw [eq_div_iff hc0, sub_dotProduct, hdot, hdot, ← ht]
      simp only [dotProduct, ν, w]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast; ring
    rw [heq]
    exact padicNorm_div_badPrimeProd_le hq t

end RatPlacesAndLatticePigeonhole

/-! ## Section 2: Logarithmic-Box Clustering & Dual-Number Cluster Rigidity -/

section LogBoxAndClusterRigidity

/-- Degree and `ℓ¹`-coefficient height bound `g` on `P ∈ ℤ[X_σ]`. -/
def BoundedPoly (g : ℕ) {σ : Type*} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ d ∈ P.support, (P.coeff d).natAbs) ≤ 2 ^ g

/-- Any finite family `ξ : Φ → MvPolynomial σ ℤ` satisfies `BoundedPoly (polyBoundOf ξ) (ξ φ)`. -/
def polyBoundOf {σ Φ : Type*} [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) : ℕ :=
  Finset.univ.sup fun φ => (ξ φ).totalDegree + ∑ d ∈ (ξ φ).support, ((ξ φ).coeff d).natAbs

private lemma boundedPoly_polyBoundOf {σ Φ : Type*} [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) (φ : Φ) :
    BoundedPoly (polyBoundOf ξ) (ξ φ) := by
  have hle : (ξ φ).totalDegree + ∑ d ∈ (ξ φ).support, ((ξ φ).coeff d).natAbs ≤ polyBoundOf ξ :=
    Finset.le_sup (f := fun i => (ξ i).totalDegree + ∑ d ∈ (ξ i).support, ((ξ i).coeff d).natAbs)
      (Finset.mem_univ φ)
  refine ⟨le_trans (Nat.le_add_right _ _) hle, ?_⟩
  exact (le_trans (Nat.le_add_left _ _) hle).trans (Nat.lt_two_pow_self).le

/-- Rigid tangent-vector vanishing criterion for `e : σ → ℚ` along `ξ` with parameters `(c, M)`. -/
def RigidAt {σ Φ : Type*} [Fintype σ] (ξ : Φ → MvPolynomial σ ℤ) (c M : ℕ) (e : σ → ℚ) : Prop :=
  ∀ v : σ → ℚ,
    (∀ i : Φ, (c : ℚ) * |derivEval e v (ξ i)| ≤ |MvPolynomial.aeval e (ξ i)| ∧
      PrimePadicDerivCond M e v (ξ i)) → v = 0

private def logBoxTop (g : ℕ) (L Λ : ℝ) : ℕ :=
  ⌊2 * Real.exp Λ * ((g : ℝ) * (L + 1))⌋₊

private def logBoxLabel (N : ℕ) (Λ : ℝ) (z : ℤ) : Option (Bool × Fin (N + 1)) :=
  if z = 0 then none else
    some (decide (0 < z),
      ⟨min N ⌊2 * Real.exp Λ * Real.log |(z : ℝ)|⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩)

private lemma logBoxLabel_close {g : ℕ} {L Λ : ℝ} (hΛ : 0 ≤ Λ) {z z' : ℤ}
    (hz : |(z : ℝ)| ≤ Real.exp ((g : ℝ) * (L + 1)))
    (hz' : |(z' : ℝ)| ≤ Real.exp ((g : ℝ) * (L + 1)))
    (h : logBoxLabel (logBoxTop g L Λ) Λ z = logBoxLabel (logBoxTop g L Λ) Λ z') :
    |(z : ℝ) - z'| ≤ Real.exp (-Λ) * |(z : ℝ)| := by
  by_cases h0 : z = 0
  · have h0' : z' = 0 := by
      by_contra hne; simp [logBoxLabel, h0, hne] at h
    simp [h0, h0']
  have h0' : z' ≠ 0 := fun hne => by simp [logBoxLabel, h0, hne] at h
  simp only [logBoxLabel, h0, h0', ite_false, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨hs, hb⟩ := h
  have ha : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  have ha' : (1 : ℝ) ≤ |(z' : ℝ)| := by exact_mod_cast Int.one_le_abs h0'
  have hp : 0 < |(z : ℝ)| := by linarith
  have hp' : 0 < |(z' : ℝ)| := by linarith
  have hc : 0 < 2 * Real.exp Λ := by positivity
  have hcu : 0 ≤ 2 * Real.exp Λ * Real.log |(z : ℝ)| :=
    mul_nonneg hc.le (Real.log_nonneg ha)
  have hcu' : 0 ≤ 2 * Real.exp Λ * Real.log |(z' : ℝ)| :=
    mul_nonneg hc.le (Real.log_nonneg ha')
  have htop : ∀ y : ℝ, 0 < y → y ≤ Real.exp ((g : ℝ) * (L + 1)) →
      ⌊2 * Real.exp Λ * Real.log y⌋₊ ≤ logBoxTop g L Λ := fun y hy hyb =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hy).2 hyb) hc.le)
  rw [min_eq_right (htop _ hp hz), min_eq_right (htop _ hp' hz')] at hb
  have f1 := Nat.floor_le hcu
  have f2 := Nat.lt_floor_add_one (2 * Real.exp Λ * Real.log |(z : ℝ)|)
  have f3 := Nat.floor_le hcu'
  have f4 := Nat.lt_floor_add_one (2 * Real.exp Λ * Real.log |(z' : ℝ)|)
  rw [hb] at f1 f2
  set d := Real.log |(z' : ℝ)| - Real.log |(z : ℝ)|
  have key : 2 * Real.exp Λ * |d| < 1 := by
    rw [show 2 * Real.exp Λ * |d| = |2 * Real.exp Λ * d| by rw [abs_mul, abs_of_pos hc], mul_sub]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hE : Real.exp (-Λ) * Real.exp Λ = 1 := by rw [← Real.exp_add]; simp
  have hd2 : 2 * |d| ≤ Real.exp (-Λ) := by
    have h1 := mul_lt_mul_of_pos_left key (Real.exp_pos (-Λ))
    have h2 : Real.exp (-Λ) * (2 * Real.exp Λ * |d|) = 2 * |d| := by
      rw [show Real.exp (-Λ) * (2 * Real.exp Λ * |d|) =
        2 * |d| * (Real.exp (-Λ) * Real.exp Λ) by ring, hE, mul_one]
    linarith
  have hd1 : |d| ≤ 1 := by
    have : Real.exp (-Λ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [abs_nonneg d]
  have hexp_d : |(z' : ℝ)| = |(z : ℝ)| * Real.exp d := by
    dsimp only [d]; rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hp']; field_simp
  have hsign : |(z : ℝ) - z'| = |(|(z : ℝ)| - |(z' : ℝ)|)| := by
    rcases lt_or_gt_of_ne h0 with hn | hpos
    · have hn' : z' < 0 := by
        have : ¬ 0 < z' := fun hz1 => by
          have hd_true : decide (0 < z) = true := by rw [hs]; exact decide_eq_true hz1
          exact absurd (of_decide_eq_true hd_true) (by omega)
        omega
      have r1 : (z : ℝ) < 0 := by exact_mod_cast hn
      have r2 : (z' : ℝ) < 0 := by exact_mod_cast hn'
      rw [abs_of_neg r1, abs_of_neg r2, ← abs_neg]; ring_nf
    · have hp2 : 0 < z' := of_decide_eq_true (by rw [← hs]; exact decide_eq_true hpos)
      have r1 : (0 : ℝ) < z := by exact_mod_cast hpos
      have r2 : (0 : ℝ) < z' := by exact_mod_cast hp2
      rw [abs_of_pos r1, abs_of_pos r2]
  rw [hsign, hexp_d]
  calc |(|(z : ℝ)| - |(z : ℝ)| * Real.exp d)| = |(z : ℝ)| * |Real.exp d - 1| := by
        rw [show |(z : ℝ)| - |(z : ℝ)| * Real.exp d =
          -(|(z : ℝ)| * (Real.exp d - 1)) by ring, abs_neg, abs_mul, abs_abs]
    _ ≤ |(z : ℝ)| * (2 * |d|) :=
        mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le hd1) (abs_nonneg _)
    _ ≤ |(z : ℝ)| * Real.exp (-Λ) := mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
    _ = Real.exp (-Λ) * |(z : ℝ)| := mul_comm _ _

private lemma aeval_abs_le_exp_of_boundedPoly {σ : Type*} {g : ℕ} {f : MvPolynomial σ ℤ}
    (hf : BoundedPoly g f) {L : ℝ} (hL : 0 ≤ L) {x : σ → ℝ}
    (hx : ∀ l, |x l| ≤ Real.exp L) :
    |MvPolynomial.aeval x f| ≤ Real.exp ((g : ℝ) * (L + 1)) := by
  have hE : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hmon : ∀ d ∈ f.support, |∏ i ∈ d.support, x i ^ d i| ≤ Real.exp L ^ g := by
    intro d hd
    rw [Finset.abs_prod]
    calc (∏ i ∈ d.support, |x i ^ d i|) ≤ ∏ i ∈ d.support, Real.exp L ^ d i :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
      _ = Real.exp L ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ Real.exp L ^ g := pow_le_pow_right₀ hE ((MvPolynomial.le_totalDegree hd).trans hf.1)
  have hsum : (∑ d ∈ f.support, |((f.coeff d : ℤ) : ℝ)|) ≤ (2 : ℝ) ^ g := by
    have h2 : ((∑ d ∈ f.support, (f.coeff d).natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ g := by
      exact_mod_cast hf.2
    simpa [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs] using h2
  calc |MvPolynomial.aeval x f|
      = |∑ d ∈ f.support, ((f.coeff d : ℤ) : ℝ) * ∏ i ∈ d.support, x i ^ d i| := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
        simp only [algebraMap_int_eq, eq_intCast]
    _ ≤ ∑ d ∈ f.support, |((f.coeff d : ℤ) : ℝ)| * Real.exp L ^ g := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmon d hd) (abs_nonneg _)
    _ = (∑ d ∈ f.support, |((f.coeff d : ℤ) : ℝ)|) * Real.exp L ^ g := by rw [Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ g * Real.exp L ^ g := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ Real.exp 1 ^ g * Real.exp L ^ g := by
        gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
    _ = Real.exp ((g : ℝ) * (L + 1)) := by
        rw [← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, add_comm 1 L]

/-- Logarithmic-box partition of `(σ → ℤ)` on `[-exp L, exp L]^σ` achieving relative closeness
`exp (-Λ)` across `ξ : Φ → MvPolynomial σ ℤ`. -/
private theorem card_log_boxes (g : ℕ) (σ Φ : Type) [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ)
    (L Λ : ℝ) (hξ : ∀ i, BoundedPoly g (ξ i)) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    ∃ (C : ℕ) (cell : (σ → ℤ) → Fin C),
      (C : ℝ) ≤ ((4 * (g : ℝ) * (L + 1) + 3) * Real.exp Λ) ^ Fintype.card Φ ∧
      ∀ e e' : σ → ℤ,
        (∀ l, |(e l : ℝ)| ≤ Real.exp L ∧ |(e' l : ℝ)| ≤ Real.exp L) →
        cell e = cell e' →
        ∀ i : Φ,
          |((MvPolynomial.aeval (fun l => (e l : ℚ)) (ξ i) -
              MvPolynomial.aeval (fun l => (e' l : ℚ)) (ξ i) : ℚ) : ℝ)| ≤
            Real.exp (-Λ) * |((MvPolynomial.aeval (fun l => (e l : ℚ)) (ξ i) : ℚ) : ℝ)| := by
  classical
  let T := logBoxTop g L Λ
  refine ⟨Fintype.card (Φ → Option (Bool × Fin (T + 1))),
    fun e => Fintype.equivFin _ fun i => logBoxLabel T Λ (MvPolynomial.aeval e (ξ i)), ?_, ?_⟩
  · have hC : Fintype.card (Φ → Option (Bool × Fin (T + 1))) =
        (2 * (T + 1) + 1) ^ Fintype.card Φ := by
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin]
    rw [hC]; push_cast
    have hE : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
    have hN : (T : ℝ) ≤ 2 * Real.exp Λ * ((g : ℝ) * (L + 1)) := Nat.floor_le (by positivity)
    have hbase : (2 * ((T : ℝ) + 1) + 1) ≤ (4 * (g : ℝ) * (L + 1) + 3) * Real.exp Λ := by
      have hc : (0 : ℝ) ≤ (g : ℝ) * (L + 1) := by positivity
      nlinarith
    exact pow_le_pow_left₀ (by positivity) hbase _
  · intro e e' hbd hcell i
    have hlab := congrFun ((Fintype.equivFin _).injective hcell) i
    have haeval_Q : ∀ x : σ → ℤ,
        MvPolynomial.aeval (fun l => (x l : ℚ)) (ξ i) =
          ((MvPolynomial.aeval x (ξ i) : ℤ) : ℚ) := fun x => by
      simpa [Function.comp_def] using MvPolynomial.aeval_algebraMap_apply (B := ℚ) x (ξ i)
    have haeval_R : ∀ x : σ → ℤ,
        MvPolynomial.aeval (fun l => (x l : ℝ)) (ξ i) =
          ((MvPolynomial.aeval x (ξ i) : ℤ) : ℝ) := fun x => by
      simpa [Function.comp_def] using MvPolynomial.aeval_algebraMap_apply (B := ℝ) x (ξ i)
    have hb : ∀ x : σ → ℤ, (∀ l, |(x l : ℝ)| ≤ Real.exp L) →
        |((MvPolynomial.aeval x (ξ i) : ℤ) : ℝ)| ≤ Real.exp ((g : ℝ) * (L + 1)) := fun x hx => by
      rw [← haeval_R]; exact aeval_abs_le_exp_of_boundedPoly (hξ i) hL hx
    rw [haeval_Q, haeval_Q]; push_cast
    exact logBoxLabel_close hΛ (hb e fun l => (hbd l).1) (hb e' fun l => (hbd l).2) hlab

/-- Combined `(k + 1)`-point evaluation & difference polynomial family on `Option (Fin k) × σ`. -/
private def clusterPoly (k : ℕ) {σ Φ : Type*} (ξ : Φ → MvPolynomial σ ℤ) :
    Option (Fin k) × Φ ⊕ Fin k × Φ → MvPolynomial (Option (Fin k) × σ) ℤ :=
  Sum.elim (fun p => MvPolynomial.rename (Prod.mk p.1) (ξ p.2))
    fun p => MvPolynomial.rename (Prod.mk (some p.1)) (ξ p.2) -
      MvPolynomial.rename (Prod.mk none) (ξ p.2)

private lemma floor_clamp_sub_lt {c B t t' : ℚ} {K : ℕ} (hc : 0 < c) (hK : c * B ≤ K)
    (ht : |t| ≤ B) (ht' : |t'| ≤ B)
    (h : min (Int.toNat (⌊c * t⌋ + K)) (2 * K) = min (Int.toNat (⌊c * t'⌋ + K)) (2 * K)) :
    |t - t'| < 1 / c := by
  have bound : ∀ x : ℚ, |x| ≤ B → -(K : ℤ) ≤ ⌊c * x⌋ ∧ ⌊c * x⌋ ≤ K := fun x hx => by
    have h1 := abs_le.1 hx
    refine ⟨Int.le_floor.2 (by push_cast; nlinarith), ?_⟩
    have h2 : (⌊c * x⌋ : ℚ) ≤ K := (Int.floor_le _).trans (by nlinarith)
    exact_mod_cast h2
  obtain ⟨a1, a2⟩ := bound t ht
  obtain ⟨b1, b2⟩ := bound t' ht'
  have heq : ⌊c * t⌋ = ⌊c * t'⌋ := by omega
  have h3 := Int.abs_sub_lt_one_of_floor_eq_floor heq
  rw [← mul_sub, abs_mul, abs_of_pos hc] at h3
  rw [lt_div_iff₀ hc]
  linarith

private lemma derivEval_eq_zero_of_padic_zero {σ : Type*} [Fintype σ] {M : ℕ} {e v : σ → ℚ}
    {f : MvPolynomial σ ℤ} (h : PrimePadicDerivCond M e v f)
    (h0 : MvPolynomial.aeval e f = 0) : derivEval e v f = 0 := by
  have := Fact.mk Nat.prime_two
  have h2 := h 2 Nat.prime_two
  rw [h0, padicNorm.zero, zero_mul] at h2
  exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm h2 (padicNorm.nonneg _))

private lemma cluster_transfer_ineq {c ρ : ℕ} {η L L0 A A0 : ℝ}
    (hc : 0 < c) (hρ : 0 < ρ) (hη : 4 * (c : ℝ) * (ρ : ℝ) * η ≤ 1)
    (h1 : 4 * (c : ℝ) * |L0| ≤ |A0|) (h2 : |L - L0| ≤ 2 * (ρ : ℝ) * |A - A0|)
    (h3 : |A - A0| ≤ η * |A|) :
    (c : ℝ) * |L| ≤ |A| := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hcρ : (1 : ℝ) ≤ (c : ℝ) * ρ := one_le_mul_of_one_le_of_one_le hc1 hρ1
  have hη_le : η ≤ 1 / 4 := by
    by_contra h0
    have h : 1 / 4 < η := lt_of_not_ge h0
    have : (4 : ℝ) * η ≤ 4 * ((c : ℝ) * ρ) * η := by nlinarith
    nlinarith
  have hA0_le : |A0| ≤ |A| + |A - A0| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self (A - A0)],
      by linarith [le_abs_self A, neg_abs_le (A - A0)]⟩
  have hL_le : |L| ≤ |L0| + |L - L0| :=
    abs_le.2 ⟨by linarith [neg_abs_le L0, neg_abs_le (L - L0)],
      by linarith [le_abs_self L0, le_abs_self (L - L0)]⟩
  have hdiff : (c : ℝ) * |L - L0| ≤ |A| / 2 := by
    calc (c : ℝ) * |L - L0| ≤ (c : ℝ) * (2 * (ρ : ℝ) * (η * |A|)) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (4 * (c : ℝ) * (ρ : ℝ) * η) * |A| / 2 := by ring
      _ ≤ 1 * |A| / 2 := by gcongr
      _ = |A| / 2 := by ring
  have hmul := mul_le_mul_of_nonneg_left hL_le (by positivity : (0 : ℝ) ≤ c)
  rw [mul_add] at hmul
  have hA_quarter : η * |A| ≤ |A| / 4 := by nlinarith [abs_nonneg A]
  linarith [abs_nonneg A]

/-- **Cluster Coloring Obstruction (`IdxMin`)**:
If `e : Option (Fin k) → σ → ℚ` consists of `(k + 1)` points in an `η`-close logarithmic box all
satisfying `RigidAt ξ c M (e j)` with `4 * c * ρ * η ≤ 1`, there is a coloring of tangent vectors
into `(8 * c * ρ + 1) ^ |Φ|` colors admitting no distinct colliding pair `v ≠ v'` with
archimedean scale `ρ` and `p`-adic slack `M` across `clusterPoly k ξ`. -/
private theorem cluster_coloring_no_collision (c M k ρ : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ) (e : Option (Fin k) → σ → ℚ)
    (hc : 0 < c) (hρ : 0 < ρ) (hη : 4 * (c : ℝ) * (ρ : ℝ) * η ≤ 1)
    (hrig : ∀ j, RigidAt ξ c M (e j))
    (hclose : ∀ (j : Fin k) (i : Φ),
      |((MvPolynomial.aeval (e (some j)) (ξ i) - MvPolynomial.aeval (e none) (ξ i) : ℚ) : ℝ)| ≤
        η * |((MvPolynomial.aeval (e (some j)) (ξ i) : ℚ) : ℝ)|) :
    ∃ col : (Option (Fin k) × σ → ℚ) → Fin ((8 * c * ρ + 1) ^ Fintype.card Φ),
      ¬ ∃ v v' : Option (Fin k) × σ → ℚ,
        v ≠ v' ∧ col v = col v' ∧
        ∀ p, PrimePadicDerivCond M (fun l => e l.1 l.2) (v - v') (clusterPoly k ξ p) ∧
          (MvPolynomial.aeval (fun l => e l.1 l.2) (clusterPoly k ξ p) ≠ 0 →
            |derivEval (fun l => e l.1 l.2) v (clusterPoly k ξ p)| ≤
              (ρ : ℚ) * |MvPolynomial.aeval (fun l => e l.1 l.2) (clusterPoly k ξ p)| ∧
            |derivEval (fun l => e l.1 l.2) v' (clusterPoly k ξ p)| ≤
              (ρ : ℚ) * |MvPolynomial.aeval (fun l => e l.1 l.2) (clusterPoly k ξ p)|) := by
  classical
  set y : Option (Fin k) × σ → ℚ := fun l => e l.1 l.2
  set K : ℕ := 4 * c * ρ with hK
  have hK_lt : 2 * K < 8 * c * ρ + 1 := by rw [hK]; linarith
  let idx : ℚ → Fin (8 * c * ρ + 1) := fun t =>
    ⟨min (Int.toNat (⌊(4 * c : ℚ) * t⌋ + K)) (2 * K),
      lt_of_le_of_lt (min_le_right _ _) hK_lt⟩
  let ratio : (Option (Fin k) × σ → ℚ) → Φ → ℚ := fun w i =>
    derivEval y w (MvPolynomial.rename (Prod.mk (none : Option (Fin k))) (ξ i)) /
      MvPolynomial.aeval y (MvPolynomial.rename (Prod.mk (none : Option (Fin k))) (ξ i))
  let eqv : (Φ → Fin (8 * c * ρ + 1)) ≃ Fin ((8 * c * ρ + 1) ^ Fintype.card Φ) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun w => eqv fun i => idx (ratio w i), ?_⟩
  rintro ⟨v, v', hne, hcol, hsym⟩
  set d := v - v' with hd
  have hA : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      MvPolynomial.aeval y (MvPolynomial.rename (Prod.mk j) f) = MvPolynomial.aeval (e j) f := by
    intro j f; rw [MvPolynomial.aeval_rename]; rfl
  have hD : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      derivEval y d (MvPolynomial.rename (Prod.mk j) f) =
        derivEval (e j) (fun l => d (j, l)) f := by
    intro j f; rw [derivEval_rename (Prod.mk_right_injective j)]; rfl
  have hzero : ∀ p, MvPolynomial.aeval y (clusterPoly k ξ p) = 0 →
      derivEval y d (clusterPoly k ξ p) = 0 :=
    fun p h0 => derivEval_eq_zero_of_padic_zero (hsym p).1 h0
  have hdiff : ∀ p, |derivEval y d (clusterPoly k ξ p)| ≤
      2 * (ρ : ℚ) * |MvPolynomial.aeval y (clusterPoly k ξ p)| := by
    intro p
    by_cases h0 : MvPolynomial.aeval y (clusterPoly k ξ p) = 0
    · rw [hzero p h0, h0]; simp
    · obtain ⟨b1, b2⟩ := (hsym p).2 h0
      rw [hd, derivEval_vec_sub]
      calc |derivEval y v (clusterPoly k ξ p) - derivEval y v' (clusterPoly k ξ p)|
          ≤ |derivEval y v (clusterPoly k ξ p)| + |derivEval y v' (clusterPoly k ξ p)| :=
            abs_sub _ _
        _ ≤ 2 * (ρ : ℚ) * |MvPolynomial.aeval y (clusterPoly k ξ p)| := by linarith
  have hbase : ∀ i : Φ,
      (4 * (c : ℚ)) * |derivEval y d (MvPolynomial.rename (Prod.mk (none : Option (Fin k))) (ξ i))| ≤
        |MvPolynomial.aeval y (MvPolynomial.rename (Prod.mk (none : Option (Fin k))) (ξ i))| := by
    intro i
    have hs : clusterPoly k ξ (Sum.inl (none, i)) =
        MvPolynomial.rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
    by_cases h0 : MvPolynomial.aeval y (MvPolynomial.rename (Prod.mk (none : Option (Fin k))) (ξ i)) = 0
    · rw [← hs] at h0 ⊢; rw [hzero _ h0, h0]; simp
    · obtain ⟨b1, b2⟩ := (hsym (Sum.inl (none, i))).2 (hs ▸ h0)
      rw [hs] at b1 b2
      set f := MvPolynomial.rename (Prod.mk (none : Option (Fin k))) (ξ i)
      have hpos : 0 < |MvPolynomial.aeval y f| := abs_pos.2 h0
      have hr : ∀ w, |derivEval y w f| ≤ (ρ : ℚ) * |MvPolynomial.aeval y f| → |ratio w i| ≤ ρ := by
        intro w hw
        show |derivEval y w f / MvPolynomial.aeval y f| ≤ ρ
        rw [abs_div, div_le_iff₀ hpos]; exact hw
      have hidx : idx (ratio v i) = idx (ratio v' i) := congrFun (eqv.injective hcol) i
      have hlt := floor_clamp_sub_lt (c := 4 * (c : ℚ)) (B := (ρ : ℚ)) (K := K)
        (by positivity) (le_of_eq (by rw [hK]; push_cast; ring))
        (hr v b1) (hr v' b2) (congrArg Fin.val hidx)
      have hLr : derivEval y d f = MvPolynomial.aeval y f * (ratio v i - ratio v' i) := by
        rw [hd, derivEval_vec_sub, mul_sub]
        show _ = MvPolynomial.aeval y f * (derivEval y v f / MvPolynomial.aeval y f) -
          MvPolynomial.aeval y f * (derivEval y v' f / MvPolynomial.aeval y f)
        rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      rw [hLr, abs_mul]
      calc (4 * (c : ℚ)) * (|MvPolynomial.aeval y f| * |ratio v i - ratio v' i|)
          ≤ (4 * (c : ℚ)) * (|MvPolynomial.aeval y f| * (1 / (4 * (c : ℚ)))) := by
            gcongr
        _ = |MvPolynomial.aeval y f| := by
            have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
            field_simp
  have hsize : ∀ (j : Option (Fin k)) (i : Φ),
      (c : ℚ) * |derivEval (e j) (fun l => d (j, l)) (ξ i)| ≤ |MvPolynomial.aeval (e j) (ξ i)| := by
    rintro (_ | j) i
    · have h := hbase i
      rw [hD, hA] at h
      have hnn := abs_nonneg (derivEval (e none) (fun l => d (none, l)) (ξ i))
      nlinarith
    · have h1 := hbase i
      have h2 := hdiff (Sum.inr (j, i))
      have hs : clusterPoly k ξ (Sum.inr (j, i)) =
          MvPolynomial.rename (Prod.mk (some j)) (ξ i) -
            MvPolynomial.rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
      rw [hs, derivEval_sub, map_sub, hD, hD, hA, hA] at h2
      rw [hD, hA] at h1
      have h3 := hclose j i
      have h1R : 4 * (c : ℝ) * |((derivEval (e none) (fun l => d (none, l)) (ξ i) : ℚ) : ℝ)| ≤
          |((MvPolynomial.aeval (e none) (ξ i) : ℚ) : ℝ)| := by exact_mod_cast h1
      have h2R : |((derivEval (e (some j)) (fun l => d (some j, l)) (ξ i) : ℚ) : ℝ) -
          ((derivEval (e none) (fun l => d (none, l)) (ξ i) : ℚ) : ℝ)| ≤
          2 * (ρ : ℝ) * |((MvPolynomial.aeval (e (some j)) (ξ i) : ℚ) : ℝ) -
            ((MvPolynomial.aeval (e none) (ξ i) : ℚ) : ℝ)| := by exact_mod_cast h2
      have h3R : |((MvPolynomial.aeval (e (some j)) (ξ i) : ℚ) : ℝ) -
          ((MvPolynomial.aeval (e none) (ξ i) : ℚ) : ℝ)| ≤
          η * |((MvPolynomial.aeval (e (some j)) (ξ i) : ℚ) : ℝ)| := by
        simpa [Rat.cast_sub] using h3
      have htr := cluster_transfer_ineq hc hρ hη h1R h2R h3R
      exact_mod_cast htr
  have hall_zero : ∀ j : Option (Fin k), (fun l => d (j, l)) = 0 := fun j =>
    hrig j _ fun i => ⟨hsize j i, fun q hq => by
      have h := (hsym (Sum.inl (j, i))).1 q hq
      have hs : clusterPoly k ξ (Sum.inl (j, i)) = MvPolynomial.rename (Prod.mk j) (ξ i) := rfl
      rwa [hs, hD, hA] at h⟩
  exact hne (sub_eq_zero.1 (funext fun l => congrFun (hall_zero l.1) l.2))

end LogBoxAndClusterRigidity
/-! ## Section 3: Ultrafilter Algebraic Independence & `relativeJacobianBound` Contradiction -/

section UltrafilterJacobianCount

open TruthMines.Core.NumberTheory.Transcendence.Fields

private lemma exists_eval_ne_zero_of_totalDegree_lt :
    ∀ (k : ℕ) (Q : MvPolynomial (Fin k) ℚ) (_ : Q ≠ 0) (S : Finset ℚ),
      Q.totalDegree < S.card →
      ∃ t : Fin k → ℚ, (∀ j, t j ∈ S) ∧ MvPolynomial.eval t Q ≠ 0
  | 0, Q, hQ, S, _ => by
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    have hQ_eq : Q = MvPolynomial.C (Q.coeff 0) := by
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd; simp
    intro hev
    rw [hQ_eq, MvPolynomial.eval_C] at hev
    exact hQ (hQ_eq.trans (by rw [hev, map_zero]))
  | k + 1, Q, hQ, S, hdeg => by
    classical
    let R : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k Q
    have hR0 : R ≠ 0 := fun h => hQ ((MvPolynomial.finSuccEquiv ℚ k).injective (h.trans (map_zero _).symm))
    have hlc0 : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
    have hR_deg : R.natDegree ≤ Q.totalDegree := by
      dsimp only [R]
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact MvPolynomial.degreeOf_le_totalDegree Q 0
    have hlc_deg : R.leadingCoeff.totalDegree < S.card := by
      refine lt_of_le_of_lt (Finset.sup_le fun m hm => ?_) hdeg
      rw [MvPolynomial.mem_support_iff, Polynomial.leadingCoeff,
        MvPolynomial.finSuccEquiv_coeff_coeff] at hm
      have hmem : Finsupp.cons R.natDegree m ∈ Q.support := MvPolynomial.mem_support_iff.mpr hm
      have hle := MvPolynomial.le_totalDegree hmem
      rw [Finsupp.sum_cons] at hle
      exact le_trans (Nat.le_add_left _ _) hle
    obtain ⟨t', ht'S, hlc_ev⟩ := exists_eval_ne_zero_of_totalDegree_lt k R.leadingCoeff hlc0 S hlc_deg
    let p : ℚ[X] := R.map (MvPolynomial.eval t')
    have hp_coeff : p.coeff R.natDegree ≠ 0 := by
      dsimp only [p]; rw [Polynomial.coeff_map]; exact hlc_ev
    have hp0 : p ≠ 0 := fun h => hp_coeff (by rw [h, Polynomial.coeff_zero])
    have hp_deg : p.natDegree < S.card :=
      lt_of_le_of_lt Polynomial.natDegree_map_le (lt_of_le_of_lt hR_deg hdeg)
    have hex : ∃ x₀ ∈ S, p.eval x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : S ⊆ p.roots.toFinset := fun x hx =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hall x hx))
      have hle : S.card ≤ p.natDegree :=
        (Finset.card_le_card hsub).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
      exact Nat.lt_irrefl _ (lt_of_le_of_lt hle hp_deg)
    obtain ⟨x₀, hx₀S, hx₀_ev⟩ := hex
    refine ⟨Fin.cons x₀ t', fun j => Fin.cases hx₀S ht'S j, ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact hx₀_ev

private lemma ultrafilter_eventually_eq_of_mem_finset {α : Type*} [DecidableEq α]
    (u : Ultrafilter ℕ) (f : ℕ → α) (s : Finset α) (h : ∀ᶠ n in (u : Filter ℕ), f n ∈ s) :
    ∃ a ∈ s, ∀ᶠ n in (u : Filter ℕ), f n = a := by
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    obtain ⟨n, hn⟩ := h.exists
    exact Finset.notMem_empty (f n) hn
  | @insert a s ha ih =>
    have hor : (∀ᶠ n in (u : Filter ℕ), f n = a) ∨ (∀ᶠ n in (u : Filter ℕ), f n ∈ s) := by
      apply Ultrafilter.eventually_or.mp
      exact h.mono fun n hn => Finset.mem_insert.mp hn
    rcases hor with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hbf⟩ := ih h2
      exact ⟨b, Finset.mem_insert_of_mem hb, hbf⟩

private lemma derivation_aeval_int {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    (d : Derivation ℚ K K) (z : ι → K) (P : MvPolynomial ι ℤ) :
    d (MvPolynomial.aeval z P) = derivEval z (fun l => d (z l)) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : MvPolynomial.aeval z (MvPolynomial.C c : MvPolynomial ι ℤ) =
        algebraMap ℚ K (c : ℚ) := by simp
    rw [hc, d.map_algebraMap, derivEval_C]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, derivEval_add]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, d.leibniz, smul_eq_mul, smul_eq_mul, hp]
    have hx : ∀ x, d (z x) * MvPolynomial.aeval z (MvPolynomial.pderiv x (p * MvPolynomial.X i)) =
        d (z x) * MvPolynomial.aeval z (MvPolynomial.pderiv x p) * z i +
          if x = i then d (z i) * MvPolynomial.aeval z p else 0 := by
      intro x
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : x = i
      · subst h; simp; ring
      · simp [Ne.symm h, h]; ring
    unfold derivEval
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.sum_mul]
    simp; ring

private lemma card_le_prod_card_proj {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Finset (σ → ℤ)) :
    F.card ≤ ∏ l : σ, (F.image fun e => e l).card := by
  have hsub : F ⊆ Fintype.piFinset fun l : σ => F.image fun e => e l := fun e he =>
    Fintype.mem_piFinset.mpr fun l => Finset.mem_image_of_mem _ he
  exact (Finset.card_le_card hsub).trans (by rw [Fintype.card_piFinset])

private lemma sq_div_four_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 4 ≤ Real.exp u := by
  have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have h2 : (u / 2 + 1) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [h3] at h2
  nlinarith

private lemma ultrafield_algebraMap_rat (u : Ultrafilter ℕ) (r : ℚ) :
    algebraMap ℚ (Ultrafield u (fun _ : ℕ => ℚ)) r =
      Ultrafield.mk (fun _ : ℕ => r) := by
  have hden0 : ((r.den : ℕ) : Ultrafield u (fun _ : ℕ => ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr r.pos.ne'
  rw [← Rat.num_div_den r, map_div₀, map_intCast, map_natCast]
  apply mul_right_cancel₀ hden0
  rw [div_mul_cancel₀ _ hden0,
    ← map_natCast (Ultrafield.mk (u := u) (F := fun _ : ℕ => ℚ)),
    ← map_mul, ← map_intCast (Ultrafield.mk (u := u) (F := fun _ : ℕ => ℚ))]
  exact Ultrafield.mk_eq_mk.mpr (.of_forall fun _ =>
    (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.pos.ne')).symm)

private lemma eventually_height_adjoin_le {ι : Type*} [Fintype ι]
    (u : Ultrafilter ℕ) {H : ℕ → ℝ} (hH1 : ∀ᶠ n in (u : Filter ℕ), 1 ≤ H n)
    (y : ι → Ultrafield u (fun _ : ℕ => ℚ))
    (hy : ∀ l : ι, ∃ C : ℝ, ∀ᶠ n in (u : Filter ℕ),
      height (Ultrafield.rep (y l) n) ≤ C * H n)
    {x : Ultrafield u (fun _ : ℕ => ℚ)} (hx : x ∈ IntermediateField.adjoin ℚ (Set.range y)) :
    ∃ C : ℝ, ∀ᶠ n in (u : Filter ℕ), height (Ultrafield.rep x n) ≤ C * H n := by
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨l, rfl⟩ := hz
    exact hy l
  | algebraMap q =>
    refine ⟨height q, ?_⟩
    have heq : ∀ᶠ n in (u : Filter ℕ),
        Ultrafield.rep (algebraMap ℚ (Ultrafield u (fun _ : ℕ => ℚ)) q) n = q := by
      rw [ultrafield_algebraMap_rat u q]
      exact Ultrafield.eventually_rep_mk u (fun _ => q)
    filter_upwards [hH1, heq] with n hn1 hqn
    rw [hqn]
    have hnn : 0 ≤ height q := height_nonneg q
    nlinarith
  | add a b _ _ ha hb =>
    obtain ⟨Ca, ha⟩ := ha
    obtain ⟨Cb, hb⟩ := hb
    refine ⟨max Ca 0 + max Cb 0 + 1, ?_⟩
    have hrep : ∀ᶠ n in (u : Filter ℕ),
        Ultrafield.rep (a + b) n = Ultrafield.rep a n + Ultrafield.rep b n := by
      have h1 : a + b = Ultrafield.mk (fun n => Ultrafield.rep a n + Ultrafield.rep b n) := by
        conv_lhs => rw [← Ultrafield.mk_rep a, ← Ultrafield.mk_rep b]
        rw [← map_add]; rfl
      rw [h1]; exact Ultrafield.eventually_rep_mk u _
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    filter_upwards [hH1, ha, hb, hrep] with n hn1 hna hnb hrn
    rw [hrn]
    have hle := height_add_le (Ultrafield.rep a n) (Ultrafield.rep b n)
    have h1 : Ca * H n ≤ max Ca 0 * H n :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have h2 : Cb * H n ≤ max Cb 0 * H n :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    linarith
  | mul a b _ _ ha hb =>
    obtain ⟨Ca, ha⟩ := ha
    obtain ⟨Cb, hb⟩ := hb
    refine ⟨max Ca 0 + max Cb 0, ?_⟩
    have hrep : ∀ᶠ n in (u : Filter ℕ),
        Ultrafield.rep (a * b) n = Ultrafield.rep a n * Ultrafield.rep b n := by
      have h1 : a * b = Ultrafield.mk (fun n => Ultrafield.rep a n * Ultrafield.rep b n) := by
        conv_lhs => rw [← Ultrafield.mk_rep a, ← Ultrafield.mk_rep b]
        rw [← map_mul]; rfl
      rw [h1]; exact Ultrafield.eventually_rep_mk u _
    filter_upwards [hH1, ha, hb, hrep] with n hn1 hna hnb hrn
    rw [hrn]
    have hle := height_mul_le (Ultrafield.rep a n) (Ultrafield.rep b n)
    have h1 : Ca * H n ≤ max Ca 0 * H n :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have h2 : Cb * H n ≤ max Cb 0 * H n :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    linarith
  | inv a _ ha =>
    obtain ⟨Ca, ha⟩ := ha
    refine ⟨Ca, ?_⟩
    have hrep : ∀ᶠ n in (u : Filter ℕ), Ultrafield.rep a⁻¹ n = (Ultrafield.rep a n)⁻¹ := by
      have h1 : a⁻¹ = Ultrafield.mk (fun n => (Ultrafield.rep a n)⁻¹) := by
        conv_lhs => rw [← Ultrafield.mk_rep a]
        rw [← Ultrafield.mk_inv]; rfl
      rw [h1]; exact Ultrafield.eventually_rep_mk u _
    filter_upwards [ha, hrep] with n hna hrn
    rw [hrn, height_inv]; exact hna

private lemma ultrafield_aeval_rat_poly {ι : Type*} (u : Ultrafilter ℕ)
    (Y : ℕ → ι → ℚ) (P : MvPolynomial ι ℚ) :
    MvPolynomial.aeval (fun i => Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun N => Y N i)) P =
      Ultrafield.mk (fun N => MvPolynomial.eval (Y N) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C, ultrafield_algebraMap_rat u r]
    congr 1; funext N; simp
  | add p q hp hq =>
    rw [map_add, hp, hq, ← map_add]
    congr 1; funext N; simp
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X, hp, ← map_mul]
    congr 1; funext N; simp

private lemma ultrafield_mk_aeval_int {ι : Type*} {u : Ultrafilter ℕ}
    (K_sub : IntermediateField ℚ (Ultrafield u (fun _ : ℕ => ℚ)))
    (y_K : ι → K_sub) (Y_seq : ℕ → ι → ℚ)
    (hy : ∀ l : ι, (y_K l : Ultrafield u (fun _ : ℕ => ℚ)) = Ultrafield.mk (fun N => Y_seq N l))
    (P : MvPolynomial ι ℤ) :
    (MvPolynomial.aeval y_K P : Ultrafield u (fun _ : ℕ => ℚ)) =
      Ultrafield.mk (fun N => MvPolynomial.aeval (Y_seq N) P) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast,
      show ((z : K_sub) : Ultrafield u (fun _ : ℕ => ℚ)) = (z : Ultrafield u (fun _ : ℕ => ℚ)) from
        map_intCast K_sub.val.toRingHom z,
      ← map_intCast (Ultrafield.mk (u := u) (F := fun _ : ℕ => ℚ))]
    congr 1; funext N; simp
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, IntermediateField.coe_add, hf₁, hf₂, ← map_add]
    congr 1; funext N; simp
  | mul_X f₁ l hf₁ =>
    rw [map_mul, IntermediateField.coe_mul, MvPolynomial.aeval_X, hy l, hf₁, ← map_mul]
    congr 1; funext N; simp

private lemma ultrafield_eventually_aeval_int {ι : Type*} {u : Ultrafilter ℕ}
    (K_sub : IntermediateField ℚ (Ultrafield u (fun _ : ℕ => ℚ)))
    (y_K : ι → K_sub) (Y_seq : ℕ → ι → ℚ)
    (hy : ∀ l : ι, (y_K l : Ultrafield u (fun _ : ℕ => ℚ)) = Ultrafield.mk (fun N => Y_seq N l))
    (P : MvPolynomial ι ℤ) :
    ∀ᶠ N in (u : Filter ℕ),
      Ultrafield.rep (MvPolynomial.aeval y_K P : Ultrafield u (fun _ : ℕ => ℚ)) N =
        MvPolynomial.aeval (Y_seq N) P := by
  apply Ultrafield.mk_eq_mk.mp
  rw [Ultrafield.mk_rep]
  exact ultrafield_mk_aeval_int K_sub y_K Y_seq hy P

private lemma ultrafield_eventually_derivEval_int {ι : Type*} [Fintype ι] {u : Ultrafilter ℕ}
    (K_sub : IntermediateField ℚ (Ultrafield u (fun _ : ℕ => ℚ)))
    (y_K v_K : ι → K_sub) (Y_seq : ℕ → ι → ℚ)
    (hy : ∀ l : ι, (y_K l : Ultrafield u (fun _ : ℕ => ℚ)) = Ultrafield.mk (fun N => Y_seq N l))
    (P : MvPolynomial ι ℤ) :
    ∀ᶠ N in (u : Filter ℕ),
      Ultrafield.rep ((derivEval y_K v_K P : K_sub) : Ultrafield u (fun _ : ℕ => ℚ)) N =
        derivEval (Y_seq N)
          (fun l => Ultrafield.rep (v_K l : Ultrafield u (fun _ : ℕ => ℚ)) N) P := by
  apply Ultrafield.mk_eq_mk.mp
  rw [Ultrafield.mk_rep]
  unfold derivEval
  rw [IntermediateField.coe_sum]
  have hrhs : Ultrafield.mk (u := u) (F := fun _ => ℚ)
      (fun N => ∑ i : ι, Ultrafield.rep (v_K i : Ultrafield u (fun _ : ℕ => ℚ)) N *
        MvPolynomial.aeval (Y_seq N) (MvPolynomial.pderiv i P)) =
      ∑ i : ι, Ultrafield.mk (Ultrafield.rep (v_K i : Ultrafield u (fun _ : ℕ => ℚ))) *
        Ultrafield.mk (fun N => MvPolynomial.aeval (Y_seq N) (MvPolynomial.pderiv i P)) := by
    have hsum : (fun N => ∑ i : ι, Ultrafield.rep (v_K i : Ultrafield u (fun _ : ℕ => ℚ)) N *
          MvPolynomial.aeval (Y_seq N) (MvPolynomial.pderiv i P)) =
        ∑ i : ι, ((fun N => Ultrafield.rep (v_K i : Ultrafield u (fun _ : ℕ => ℚ)) N) *
          (fun N => MvPolynomial.aeval (Y_seq N) (MvPolynomial.pderiv i P))) := by
      funext N; simp [Finset.sum_apply]
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_mul, Ultrafield.mk_rep,
    ultrafield_mk_aeval_int K_sub y_K Y_seq hy (MvPolynomial.pderiv i P)]

private lemma ultrafield_eventually_det {s : ℕ} {u : Ultrafilter ℕ}
    (K_sub : IntermediateField ℚ (Ultrafield u (fun _ : ℕ => ℚ)))
    (M : Fin s → Fin s → K_sub) :
    ∀ᶠ N in (u : Filter ℕ),
      Ultrafield.rep (((Matrix.of M).det : K_sub) : Ultrafield u (fun _ : ℕ => ℚ)) N =
        (Matrix.of fun r r' =>
          Ultrafield.rep (M r r' : Ultrafield u (fun _ : ℕ => ℚ)) N).det := by
  apply Ultrafield.mk_eq_mk.mp
  rw [Ultrafield.mk_rep, Matrix.det_apply, IntermediateField.coe_sum]
  have hrhs : Ultrafield.mk (u := u) (F := fun _ => ℚ)
      (fun N => (Matrix.of fun r r' =>
        Ultrafield.rep (M r r' : Ultrafield u (fun _ : ℕ => ℚ)) N).det) =
      ∑ σ_p : Equiv.Perm (Fin s),
        ((Equiv.Perm.sign σ_p : ℤ) : Ultrafield u (fun _ => ℚ)) *
          ∏ r : Fin s, Ultrafield.mk (Ultrafield.rep (M (σ_p r) r : Ultrafield u (fun _ : ℕ => ℚ))) := by
    have hfn : (fun N => (Matrix.of fun r r' =>
          Ultrafield.rep (M r r' : Ultrafield u (fun _ : ℕ => ℚ)) N).det) =
        ∑ σ_p : Equiv.Perm (Fin s),
          (fun _ : ℕ => ((Equiv.Perm.sign σ_p : ℤ) : ℚ)) *
            ∏ r : Fin s, Ultrafield.rep (M (σ_p r) r : Ultrafield u (fun _ : ℕ => ℚ)) := by
      funext N
      simp [Matrix.det_apply, Finset.sum_apply, Finset.prod_apply, Units.smul_def, zsmul_eq_mul]
    rw [hfn, map_sum]
    refine Finset.sum_congr rfl fun σ_p _ => ?_
    rw [map_mul, map_prod,
      ← map_intCast (Ultrafield.mk (u := u) (F := fun _ : ℕ => ℚ))]
    rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun σ_p _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, IntermediateField.coe_mul,
    show (((Equiv.Perm.sign σ_p : ℤ) : K_sub) : Ultrafield u (fun _ : ℕ => ℚ)) =
      ((Equiv.Perm.sign σ_p : ℤ) : Ultrafield u (fun _ : ℕ => ℚ)) from
      map_intCast K_sub.val.toRingHom _,
    IntermediateField.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ => by rw [Ultrafield.mk_rep]; rfl

private lemma ultrafield_eventually_div {u : Ultrafilter ℕ}
    (K_sub : IntermediateField ℚ (Ultrafield u (fun _ : ℕ => ℚ)))
    (a b : K_sub) (hb : b ≠ 0) :
    ∀ᶠ N in (u : Filter ℕ),
      Ultrafield.rep ((a / b : K_sub) : Ultrafield u (fun _ : ℕ => ℚ)) N =
        Ultrafield.rep (a : Ultrafield u (fun _ : ℕ => ℚ)) N /
          Ultrafield.rep (b : Ultrafield u (fun _ : ℕ => ℚ)) N := by
  let aU : Ultrafield u (fun _ : ℕ => ℚ) := a
  let bU : Ultrafield u (fun _ : ℕ => ℚ) := b
  have hbU : bU ≠ 0 := Subtype.coe_ne_coe.mpr hb
  have hnz : ∀ᶠ N in (u : Filter ℕ), Ultrafield.rep bU N ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by rwa [Ultrafield.mk_rep])
  let q_fn : ℕ → ℚ := fun N => Ultrafield.rep aU N / Ultrafield.rep bU N
  have hmul : Ultrafield.mk (u := u) q_fn * bU = aU := by
    have h1 : Ultrafield.mk (u := u) q_fn * Ultrafield.mk (u := u) (Ultrafield.rep bU) =
        Ultrafield.mk (u := u) (Ultrafield.rep aU) := by
      rw [← map_mul]
      exact Ultrafield.mk_eq_mk.mpr (hnz.mono fun N hN => div_mul_cancel₀ _ hN)
    rwa [Ultrafield.mk_rep bU, Ultrafield.mk_rep aU] at h1
  apply Ultrafield.mk_eq_mk.mp
  rw [Ultrafield.mk_rep, IntermediateField.coe_div]
  exact mul_right_cancel₀ hbU ((div_mul_cancel₀ aU hbU).trans hmul.symm)

set_option maxHeartbeats 800000 in
/-- **Qualitative Sub-Polynomial Count of Rigid Integer Tuples**:
For any finite index types `σ, Φ`, any polynomial family `ξ : Φ → MvPolynomial σ ℤ` containing all
coordinate variables `X l`, any rigidity constants `c, kRig > 0`, any box bound `K_pref * m ^ B_exp`,
and any `ε > 0`, there exists `C > 0` such that for every `m ≥ 1` and every `T : Finset (σ → ℤ)`
of `(c, m * kRig)`-rigid integer tuples in `[-K_pref * m ^ B_exp, K_pref * m ^ B_exp]^σ`,
`(T.card : ℝ) ≤ C * (m : ℝ) ^ ε`. -/
private theorem card_rigid_int_tuples_le_rpow (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (hcoord : ∀ l : σ, ∃ φ : Φ, ξ φ = MvPolynomial.X l)
    (c kRig B_exp : ℕ) (K_pref : ℝ) (hc : 0 < c) (hkRig : 0 < kRig) (hK_pref : 1 ≤ K_pref)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (T : Finset (σ → ℤ)),
      (∀ e ∈ T, (∀ l : σ, |(e l : ℝ)| ≤ K_pref * (m : ℝ) ^ B_exp) ∧
        RigidAt ξ c (m * kRig) (fun l => (e l : ℚ))) →
      (T.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with hσ0 | hσ_pos
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ0
    refine ⟨1, one_pos, fun m hm T _ => ?_⟩
    have h1 : T.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => funext fun l => isEmptyElim l
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast hm) hε.le
    calc (T.card : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ 1 * (m : ℝ) ^ ε := by linarith
  have : Nonempty σ := Fintype.card_pos_iff.mp hσ_pos
  let a : ℕ := max 1 (max (Fintype.card σ + Fintype.card Φ) (⌈1 / ε⌉₊ + 1))
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha_card : Fintype.card σ + Fintype.card Φ ≤ a :=
    (le_max_left _ _).trans (le_max_right _ _)
  have ha_eps : (1 : ℝ) / (a : ℝ) ≤ ε := by
    have h1 : 1 / ε < (a : ℝ) := by
      have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
      have hlt : ⌈1 / ε⌉₊ + 1 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
      have hltR : (⌈1 / ε⌉₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
      linarith
    rw [div_le_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < a)]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  suffices hmain : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (T : Finset (σ → ℤ)),
      (∀ e ∈ T, (∀ l : σ, |(e l : ℝ)| ≤ K_pref * (m : ℝ) ^ B_exp) ∧
        RigidAt ξ c (m * kRig) (fun l => (e l : ℚ))) →
      (T.card : ℝ) ≤ C * Real.exp (Real.log (m : ℝ) / (a : ℝ)) by
    obtain ⟨C, hC0, hC⟩ := hmain
    refine ⟨C, hC0, fun m hm T hT => (hC m hm T hT).trans ?_⟩
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hexp_eq : Real.exp (Real.log (m : ℝ) / (a : ℝ)) = (m : ℝ) ^ ((1 : ℝ) / (a : ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hmR ha_eps) hC0.le
  by_contra hnot
  push Not at hnot
  let g : ℕ := polyBoundOf ξ
  have hg_ξ : ∀ i : Φ, BoundedPoly g (ξ i) := boundedPoly_polyBoundOf ξ
  let k : ℕ := 40 * a ^ 2
  have hk_pos : 0 < k := by positivity
  have hne_nz : Nonempty {P : MvPolynomial (Fin k) ℚ // P ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  haveI : Countable (MvPolynomial (Fin k) ℚ) :=
    (show Function.Injective (fun P : MvPolynomial (Fin k) ℚ => (P.coeff : (Fin k →₀ ℕ) →₀ ℚ)) from
      fun _ _ h => MvPolynomial.ext _ _ fun m => by simpa using congrArg (fun f => f m) h).countable
  obtain ⟨enum, henum⟩ := exists_surjective_nat {P : MvPolynomial (Fin k) ℚ // P ≠ 0}
  let Q : ℕ → MvPolynomial (Fin k) ℚ := fun N => ∏ j ∈ Finset.range (N + 1), (enum j).1
  have hQ_ne : ∀ N, Q N ≠ 0 := fun N => Finset.prod_ne_zero_iff.mpr fun j _ => (enum j).2
  let C_req : ℕ → ℝ := fun N => (((Q N).totalDegree + N + 2 : ℕ) : ℝ) ^ a
  have hC_req_pos : ∀ N, 0 < C_req N := fun N => by dsimp only [C_req]; positivity
  choose m_seq hm_ge1 T_seq hT_cond hT_gt using fun N => hnot (C_req N) (hC_req_pos N)
  let H : ℕ → ℝ := fun N => Real.log (m_seq N : ℝ)
  have hH_nn : ∀ N, 0 ≤ H N := fun N => Real.log_nonneg (by exact_mod_cast hm_ge1 N)
  have hm_tendsto : Tendsto m_seq atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M₀
    let B_cap : ℕ := (2 * (⌈K_pref⌉₊ * (M₀ + 1) ^ B_exp) + 1) ^ Fintype.card σ
    refine ⟨B_cap + 1, fun N hN => ?_⟩
    by_contra hlt
    push Not at hlt
    have hR_box : ∀ e ∈ T_seq N, ∀ l : σ,
        (e l).natAbs ≤ ⌈K_pref⌉₊ * (M₀ + 1) ^ B_exp := by
      intro e he l
      have h1 := ((hT_cond N) e he).1 l
      have h2 : K_pref * (m_seq N : ℝ) ^ B_exp ≤ (⌈K_pref⌉₊ : ℝ) * ((M₀ + 1 : ℕ) : ℝ) ^ B_exp := by
        refine mul_le_mul (Nat.le_ceil K_pref) ?_ (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : m_seq N ≤ M₀ + 1)) B_exp
      have h3 : (((e l).natAbs : ℕ) : ℝ) ≤ ((⌈K_pref⌉₊ * (M₀ + 1) ^ B_exp : ℕ) : ℝ) := by
        simpa [Int.cast_abs] using h1.trans h2
      exact_mod_cast h3
    let box : Finset ℤ :=
      Finset.Icc (-((⌈K_pref⌉₊ * (M₀ + 1) ^ B_exp : ℕ) : ℤ))
        ((⌈K_pref⌉₊ * (M₀ + 1) ^ B_exp : ℕ) : ℤ)
    have hbox_card : box.card = 2 * (⌈K_pref⌉₊ * (M₀ + 1) ^ B_exp) + 1 := by
      dsimp only [box]; rw [Int.card_Icc]; omega
    have hsub : T_seq N ⊆ Fintype.piFinset fun _ : σ => box := fun e he =>
      Fintype.mem_piFinset.mpr fun l => by
        have hle_abs : |e l| ≤ ((⌈K_pref⌉₊ * (M₀ + 1) ^ B_exp : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr (hR_box e he l)
        exact Finset.mem_Icc.mpr (abs_le.mp hle_abs)
    have hcard_le : (T_seq N).card ≤ B_cap := by
      calc (T_seq N).card ≤ (Fintype.piFinset fun _ : σ => box).card := Finset.card_le_card hsub
        _ = box.card ^ Fintype.card σ := by simp [Fintype.card_piFinset]
        _ = B_cap := by rw [hbox_card]
    have hgt := hT_gt N
    have hexp1 : 1 ≤ Real.exp (H N / (a : ℝ)) := Real.one_le_exp (div_nonneg (hH_nn N) (by positivity))
    have hC_ge : ((N + 2 : ℕ) : ℝ) ≤ C_req N := by
      dsimp only [C_req]
      calc ((N + 2 : ℕ) : ℝ) ≤ (((Q N).totalDegree + N + 2 : ℕ) : ℝ) ^ 1 := by
            rw [pow_one]; exact_mod_cast Nat.le_add_left (N + 2) _
        _ ≤ (((Q N).totalDegree + N + 2 : ℕ) : ℝ) ^ a :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ (Q N).totalDegree + N + 2)) ha1
    have hcontra : ((B_cap + 2 : ℕ) : ℝ) < (B_cap : ℝ) := by
      have hN' : ((B_cap + 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : B_cap + 2 ≤ N + 2)
      have hcardR : ((T_seq N).card : ℝ) ≤ (B_cap : ℝ) := by exact_mod_cast hcard_le
      have hprod_ge : ((N + 2 : ℕ) : ℝ) * 1 ≤ C_req N * Real.exp (H N / (a : ℝ)) :=
        mul_le_mul hC_ge hexp1 zero_le_one (hC_req_pos N).le
      linarith
    norm_cast at hcontra; omega
  have hH_tendsto : Tendsto H atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_tendsto)
  let L_seq : ℕ → ℝ := fun N => Real.log K_pref + (B_exp : ℝ) * H N
  have hL_nn : ∀ N, 0 ≤ L_seq N := fun N =>
    add_nonneg (Real.log_nonneg hK_pref) (mul_nonneg (by positivity) (hH_nn N))
  let Λ_seq : ℕ → ℝ := fun N => H N / (4 * (a : ℝ) ^ 2)
  have hΛ_nn : ∀ N, 0 ≤ Λ_seq N := fun N => div_nonneg (hH_nn N) (by positivity)
  have hbox_e : ∀ N, ∀ e ∈ T_seq N, ∀ l : σ, |(e l : ℝ)| ≤ Real.exp (L_seq N) := by
    intro N e he l
    have h1 := ((hT_cond N) e he).1 l
    have hK0 : 0 < K_pref := by linarith
    have hm0 : (0 : ℝ) < m_seq N := by exact_mod_cast (hm_ge1 N)
    calc |(e l : ℝ)| ≤ K_pref * (m_seq N : ℝ) ^ B_exp := h1
      _ = Real.exp (L_seq N) := by
          dsimp only [L_seq, H]
          rw [Real.exp_add, Real.exp_log hK0, Real.exp_nat_mul, Real.exp_log hm0]
  choose C_box cell hC_box hcell_close using fun N =>
    card_log_boxes g σ Φ ξ (L_seq N) (Λ_seq N) hg_ξ (hL_nn N) (hΛ_nn N)
  have hev_box_small : ∀ᶠ N in atTop, (C_box N : ℝ) ≤ Real.exp (H N / (a : ℝ)) := by
    let α_lin : ℝ := 4 * (g : ℝ) * ((B_exp : ℝ) + Real.log K_pref + 1) + 3
    let δ_exp : ℝ := 1 / (4 * (a : ℝ) ^ 2)
    have hδ_pos : 0 < δ_exp := by dsimp only [δ_exp]; positivity
    filter_upwards [hH_tendsto.eventually_ge_atTop (max 1 (8 * α_lin / δ_exp ^ 2))] with N hN
    have hH1 : 1 ≤ H N := (le_max_left _ _).trans hN
    have hH_big : 8 * α_lin / δ_exp ^ 2 ≤ H N := (le_max_right _ _).trans hN
    have hlin_le : 4 * (g : ℝ) * (L_seq N + 1) + 3 ≤ α_lin * H N := by
      dsimp only [L_seq, α_lin]
      have hlogK : 0 ≤ Real.log K_pref := Real.log_nonneg hK_pref
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      calc 4 * (g : ℝ) * (Real.log K_pref + (B_exp : ℝ) * H N + 1) + 3
          ≤ 4 * (g : ℝ) * (Real.log K_pref * H N + (B_exp : ℝ) * H N + 1 * H N) + 3 * H N := by
            have h1 : Real.log K_pref ≤ Real.log K_pref * H N :=
              le_mul_of_one_le_right hlogK hH1
            have h2 : (1 : ℝ) ≤ 1 * H N := by linarith
            have h3 : Real.log K_pref + (B_exp : ℝ) * H N + 1 ≤
                Real.log K_pref * H N + (B_exp : ℝ) * H N + 1 * H N := by linarith
            have h4 : 4 * (g : ℝ) * (Real.log K_pref + (B_exp : ℝ) * H N + 1) ≤
                4 * (g : ℝ) * (Real.log K_pref * H N + (B_exp : ℝ) * H N + 1 * H N) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
            linarith
        _ = (4 * (g : ℝ) * ((B_exp : ℝ) + Real.log K_pref + 1) + 3) * H N := by ring
    have hsq := sq_div_four_le_exp (mul_nonneg hδ_pos.le (hH_nn N))
    have hα_le_exp : α_lin * H N ≤ Real.exp (Λ_seq N) := by
      have h1 : 8 * α_lin ≤ H N * δ_exp ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hH_big
      have h2 : α_lin * H N ≤ (δ_exp * H N) ^ 2 / 4 := by
        have hα0 : 0 ≤ α_lin := by
          dsimp only [α_lin]
          have := Real.log_nonneg hK_pref
          positivity
        nlinarith [hH_nn N]
      have h3 : δ_exp * H N = Λ_seq N := by dsimp only [δ_exp, Λ_seq]; ring
      rw [← h3]; exact h2.trans hsq
    have hbase : (4 * (g : ℝ) * (L_seq N + 1) + 3) * Real.exp (Λ_seq N) ≤
        Real.exp (2 * Λ_seq N) := by
      have hprod : Real.exp (Λ_seq N) * Real.exp (Λ_seq N) = Real.exp (2 * Λ_seq N) := by
        rw [← Real.exp_add]; ring_nf
      rw [← hprod]
      exact mul_le_mul (hlin_le.trans hα_le_exp) le_rfl (Real.exp_pos _).le (Real.exp_pos _).le
    calc (C_box N : ℝ)
        ≤ ((4 * (g : ℝ) * (L_seq N + 1) + 3) * Real.exp (Λ_seq N)) ^ Fintype.card Φ := hC_box N
      _ ≤ Real.exp (2 * Λ_seq N) ^ Fintype.card Φ :=
          pow_le_pow_left₀ (by have := hL_nn N; positivity) hbase _
      _ ≤ Real.exp (2 * Λ_seq N) ^ a :=
          pow_le_pow_right₀ (Real.one_le_exp (mul_nonneg zero_le_two (hΛ_nn N))) (by omega)
      _ = Real.exp ((a : ℝ) * (2 * Λ_seq N)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (H N / (a : ℝ)) := by
          apply Real.exp_le_exp.mpr
          dsimp only [Λ_seq]
          have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
          rw [show (a : ℝ) * (2 * (H N / (4 * (a : ℝ) ^ 2))) = H N / (2 * (a : ℝ)) by
            field_simp; ring]
          exact div_le_div_of_nonneg_left (hH_nn N) ha_pos (by linarith)
  have hev_cluster : ∀ᶠ N in atTop,
      ∃ (c' : Fin (C_box N)) (i : σ),
        (Q N).totalDegree <
          (((T_seq N).filter fun e => cell N e = c').image fun e => e i).card := by
    filter_upwards [hev_box_small] with N hCN
    have hC_pos : 0 < C_box N := by
      by_contra h0
      have h0' : C_box N = 0 := by omega
      obtain ⟨e, he⟩ : (T_seq N).Nonempty := Finset.card_pos.mp (by
        have hgt := hT_gt N
        have : (0 : ℝ) < ((T_seq N).card : ℝ) := lt_trans (by positivity) hgt
        exact_mod_cast this)
      exact Fin.elim0 (h0' ▸ cell N e)
    have hbig : ((Q N).totalDegree + 1) ^ Fintype.card σ * C_box N < (T_seq N).card := by
      have hR : ((((Q N).totalDegree + 1) ^ Fintype.card σ * C_box N : ℕ) : ℝ) <
          ((T_seq N).card : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow]
        have h1 : (((Q N).totalDegree + 1 : ℕ) : ℝ) ^ Fintype.card σ ≤ C_req N := by
          dsimp only [C_req]
          calc (((Q N).totalDegree + 1 : ℕ) : ℝ) ^ Fintype.card σ
              ≤ (((Q N).totalDegree + N + 2 : ℕ) : ℝ) ^ Fintype.card σ :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : (Q N).totalDegree + 1 ≤ _)) _
            _ ≤ (((Q N).totalDegree + N + 2 : ℕ) : ℝ) ^ a :=
                pow_le_pow_right₀
                  (by exact_mod_cast (by omega : 1 ≤ (Q N).totalDegree + N + 2)) (by omega)
        calc (((Q N).totalDegree + 1 : ℕ) : ℝ) ^ Fintype.card σ * (C_box N : ℝ)
            ≤ C_req N * Real.exp (H N / (a : ℝ)) :=
              mul_le_mul h1 hCN (Nat.cast_nonneg _) (hC_req_pos N).le
          _ < ((T_seq N).card : ℝ) := hT_gt N
      exact_mod_cast hR
    have hex_c : ∃ c' : Fin (C_box N),
        ((Q N).totalDegree + 1) ^ Fintype.card σ <
          ((T_seq N).filter fun e => cell N e = c').card := by
      by_contra hno
      push Not at hno
      have hle : (T_seq N).card ≤ ((Q N).totalDegree + 1) ^ Fintype.card σ * C_box N :=
        calc (T_seq N).card
            ≤ ((Q N).totalDegree + 1) ^ Fintype.card σ * ((T_seq N).image (cell N)).card :=
              Finset.card_le_mul_card_image _ _ fun c' _ => hno c'
          _ ≤ ((Q N).totalDegree + 1) ^ Fintype.card σ * C_box N :=
              Nat.mul_le_mul_left _ (by simpa using Finset.card_le_univ ((T_seq N).image (cell N)))
      omega
    obtain ⟨c', hc'⟩ := hex_c
    let F := (T_seq N).filter fun e => cell N e = c'
    have hex_i : ∃ i : σ, (Q N).totalDegree < (F.image fun e => e i).card := by
      by_contra hno
      push Not at hno
      have hprod : F.card ≤ ((Q N).totalDegree + 1) ^ Fintype.card σ :=
        calc F.card ≤ ∏ i : σ, (F.image fun e => e i).card := card_le_prod_card_proj F
          _ ≤ ∏ _i : σ, ((Q N).totalDegree + 1) :=
              Finset.prod_le_prod fun i _ => Nat.le_succ_of_le (hno i)
          _ = ((Q N).totalDegree + 1) ^ Fintype.card σ := by simp
      exact absurd hprod (not_le_of_gt hc')
    obtain ⟨i, hi⟩ := hex_i
    exact ⟨c', i, hi⟩
  let goodN : ℕ → Prop := fun N =>
    ∃ (c' : Fin (C_box N)) (i : σ),
      (Q N).totalDegree < (((T_seq N).filter fun e => cell N e = c').image fun e => e i).card
  obtain ⟨i_sel, e_seq, he_prop⟩ :
      ∃ (i_sel : ℕ → σ) (e_seq : ℕ → Option (Fin k) → σ → ℤ),
        ∀ N, goodN N →
          (∀ j : Option (Fin k), e_seq N j ∈ T_seq N) ∧
          (∀ j : Fin k, cell N (e_seq N (some j)) = cell N (e_seq N none)) ∧
          MvPolynomial.eval (fun j : Fin k => ((e_seq N (some j) (i_sel N) : ℤ) : ℚ)) (Q N) ≠ 0 := by
    let i_sel : ℕ → σ := fun N =>
      if h : goodN N then Classical.choose (Classical.choose_spec h) else Classical.arbitrary σ
    let e_seq : ℕ → Option (Fin k) → σ → ℤ := fun N =>
      if h : goodN N then
        let c' := Classical.choose h
        let i := Classical.choose (Classical.choose_spec h)
        let hi : (Q N).totalDegree <
            (((T_seq N).filter fun e => cell N e = c').image fun e => e i).card :=
          Classical.choose_spec (Classical.choose_spec h)
        let F := (T_seq N).filter fun e => cell N e = c'
        let S_rat : Finset ℚ := (F.image fun e => e i).image (Int.cast : ℤ → ℚ)
        have hS_card : (Q N).totalDegree < S_rat.card := by
          dsimp only [S_rat]
          rwa [Finset.card_image_of_injective _ Int.cast_injective]
        let t := Classical.choose (exists_eval_ne_zero_of_totalDegree_lt k (Q N) (hQ_ne N) S_rat hS_card)
        have ht_mem : ∀ j : Fin k, ∃ p ∈ F, ((p i : ℤ) : ℚ) = t j := fun j => by
          have hj := (Classical.choose_spec
            (exists_eval_ne_zero_of_totalDegree_lt k (Q N) (hQ_ne N) S_rat hS_card)).1 j
          obtain ⟨z, hz, hzt⟩ := Finset.mem_image.mp hj
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
          exact ⟨p, hp, hzt⟩
        have hF_ne : F.Nonempty := by
          have hpos : 0 < (F.image fun e => e i).card := Nat.zero_le _ |>.trans_lt hi
          exact Finset.image_nonempty.mp (Finset.card_pos.mp hpos)
        fun o => o.elim (Classical.choose hF_ne) fun j => Classical.choose (ht_mem j)
      else fun _ _ => 0
    refine ⟨i_sel, e_seq, fun N h => ?_⟩
    let c' := Classical.choose h
    let i := Classical.choose (Classical.choose_spec h)
    let hi : (Q N).totalDegree <
        (((T_seq N).filter fun e => cell N e = c').image fun e => e i).card :=
      Classical.choose_spec (Classical.choose_spec h)
    let F := (T_seq N).filter fun e => cell N e = c'
    let S_rat : Finset ℚ := (F.image fun e => e i).image (Int.cast : ℤ → ℚ)
    have hS_card : (Q N).totalDegree < S_rat.card := by
      dsimp only [S_rat]; rwa [Finset.card_image_of_injective _ Int.cast_injective]
    have ht_spec := Classical.choose_spec
      (exists_eval_ne_zero_of_totalDegree_lt k (Q N) (hQ_ne N) S_rat hS_card)
    let t := Classical.choose (exists_eval_ne_zero_of_totalDegree_lt k (Q N) (hQ_ne N) S_rat hS_card)
    have ht_mem : ∀ j : Fin k, ∃ p ∈ F, ((p i : ℤ) : ℚ) = t j := fun j => by
      obtain ⟨z, hz, hzt⟩ := Finset.mem_image.mp (ht_spec.1 j)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨p, hp, hzt⟩
    have hF_ne : F.Nonempty :=
      Finset.image_nonempty.mp (Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hi))
    have he0 : e_seq N none = Classical.choose hF_ne := by
      simp only [e_seq, h, ↓reduceDIte, Option.elim_none]
    have hej : ∀ j, e_seq N (some j) = Classical.choose (ht_mem j) := fun j => by
      simp only [e_seq, h, ↓reduceDIte, Option.elim_some]
    have hi_eq : i_sel N = i := by
      simp only [i_sel, h, ↓reduceDIte]; rfl
    have h0_mem : Classical.choose hF_ne ∈ F := Classical.choose_spec hF_ne
    have hj_mem : ∀ j, Classical.choose (ht_mem j) ∈ F ∧
        ((Classical.choose (ht_mem j) i : ℤ) : ℚ) = t j :=
      fun j => Classical.choose_spec (ht_mem j)
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | j)
      · rw [he0]; exact (Finset.mem_filter.mp h0_mem).1
      · rw [hej]; exact (Finset.mem_filter.mp (hj_mem j).1).1
    · intro j
      rw [he0, hej, (Finset.mem_filter.mp (hj_mem j).1).2, (Finset.mem_filter.mp h0_mem).2]
    · have hfun : (fun j : Fin k => ((e_seq N (some j) (i_sel N) : ℤ) : ℚ)) = t := by
        funext j; rw [hej, hi_eq]; exact (hj_mem j).2
      rw [hfun]; exact ht_spec.2
  haveI : (atTop : Filter ℕ).NeBot := Filter.atTop_neBot
  let u : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have hu_le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)
  have hu_good : ∀ᶠ N in (u : Filter ℕ), goodN N := hev_cluster.filter_mono hu_le
  obtain ⟨i₀, -, hi₀⟩ := ultrafilter_eventually_eq_of_mem_finset u i_sel Finset.univ
    (Eventually.of_forall fun _ => Finset.mem_univ _)
  let U := Ultrafield u (fun _ : ℕ => ℚ)
  let Y_seq : ℕ → Option (Fin k) × σ → ℚ := fun N l => (e_seq N l.1 l.2 : ℚ)
  let y_U : Option (Fin k) × σ → U := fun l => Ultrafield.mk (fun N => Y_seq N l)
  have halg_indep_U : AlgebraicIndependent ℚ (fun j : Fin k => y_U (some j, i₀)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    obtain ⟨m₀, hm₀⟩ := henum ⟨P, hP0⟩
    have hP_eq : (enum m₀).1 = P := congrArg Subtype.val hm₀
    have hev_aeval : MvPolynomial.aeval (fun j : Fin k => y_U (some j, i₀)) P =
        Ultrafield.mk (fun N => MvPolynomial.eval (fun j : Fin k => Y_seq N (some j, i₀)) P) :=
      ultrafield_aeval_rat_poly u (fun N j => Y_seq N (some j, i₀)) P
    rw [hev_aeval, Ultrafield.mk_eq_zero] at hP
    have hge : ∀ᶠ N in (u : Filter ℕ), m₀ ≤ N := (eventually_ge_atTop m₀).filter_mono hu_le
    have hfalse : ∀ᶠ N in (u : Filter ℕ), False := by
      filter_upwards [hP, hu_good, hi₀, hge] with N hPN hgoodN hiN hgeN
      have hQ_ev := (he_prop N hgoodN).2.2
      rw [hiN] at hQ_ev
      have hmem_range : m₀ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hzero_prod : MvPolynomial.eval (fun j : Fin k => Y_seq N (some j, i₀)) (Q N) = 0 := by
        dsimp only [Q]
        rw [map_prod]
        exact Finset.prod_eq_zero hmem_range (by rw [hP_eq]; exact hPN)
      exact hQ_ev hzero_prod
    exact hfalse.exists.choose_spec
  let K_sub : IntermediateField ℚ U := IntermediateField.adjoin ℚ (Set.range y_U)
  haveI : Algebra.EssFiniteType ℚ K_sub :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range y_U))
  let y_K : Option (Fin k) × σ → K_sub :=
    fun l => ⟨y_U l, IntermediateField.subset_adjoin ℚ (Set.range y_U) ⟨l, rfl⟩⟩
  have hadj_K : IntermediateField.adjoin ℚ (Set.range y_K) = ⊤ := by
    have hall : ∀ z (hz : z ∈ K_sub),
        (⟨z, hz⟩ : K_sub) ∈ IntermediateField.adjoin ℚ (Set.range y_K) := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        exact IntermediateField.subset_adjoin ℚ (Set.range y_K) ⟨l, rfl⟩
      | algebraMap q => exact (IntermediateField.adjoin ℚ (Set.range y_K)).algebraMap_mem q
      | add x y hx_m hy_m hx hy => exact add_mem hx hy
      | mul x y hx_m hy_m hx hy => exact mul_mem hx hy
      | inv x hx_m hx => exact inv_mem hx
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    exact hall z hz
  have halg_indep_K : AlgebraicIndependent ℚ (fun j : Fin k => y_K (some j, i₀)) :=
    halg_indep_U.of_comp K_sub.val
  have hspan_D : Submodule.span K_sub
      (Set.range fun l : Option (Fin k) × σ => KaehlerDifferential.D ℚ K_sub (y_K l)) = ⊤ := by
    rw [show (Set.range fun l : Option (Fin k) × σ => KaehlerDifferential.D ℚ K_sub (y_K l)) =
        (KaehlerDifferential.D ℚ K_sub) '' Set.range y_K by ext x; simp]
    change dSpan ℚ (Set.range y_K) = ⊤
    rw [← dSpan_adjoin, hadj_K]
    exact dSpan_univ ℚ
  haveI : Module.Finite K_sub Ω[K_sub⁄ℚ] :=
    Module.Finite.of_surjective
      (Finsupp.linearCombination K_sub fun l : Option (Fin k) × σ =>
        KaehlerDifferential.D ℚ K_sub (y_K l))
      (LinearMap.range_eq_top.mp (by rw [Finsupp.range_linearCombination, hspan_D]))
  let s : ℕ := Module.finrank K_sub Ω[K_sub⁄ℚ]
  have hli_D : LinearIndependent K_sub
      (fun j : Fin k => KaehlerDifferential.D ℚ K_sub (y_K (some j, i₀))) :=
    ai_iff_li_differential.mp halg_indep_K
  have hks : k ≤ s := by
    have h1 := LinearIndependent.fintype_card_le_finrank (R := K_sub) (M := Ω[K_sub⁄ℚ]) hli_D
    simpa [s] using h1
  have hs_pos : 0 < s := lt_of_lt_of_le hk_pos hks
  let A_dim : ℕ := Fintype.card (Option (Fin k) × σ)
  have hs_le : s ≤ A_dim := by
    have h1 := finrank_span_le_card (R := K_sub)
      (Set.range fun l : Option (Fin k) × σ => KaehlerDifferential.D ℚ K_sub (y_K l))
    rw [hspan_D, finrank_top, Set.toFinset_range] at h1
    exact h1.trans (Finset.card_image_le.trans (by simp [A_dim]))
  let b_Ω : Module.Basis (Fin s) K_sub Ω[K_sub⁄ℚ] := Module.finBasis K_sub Ω[K_sub⁄ℚ]
  let der : Fin s → Derivation ℚ K_sub K_sub :=
    fun r => (b_Ω.coord r).compDer (KaehlerDifferential.D ℚ K_sub)
  have hder_repr : ∀ (x : K_sub) (r : Fin s),
      b_Ω.repr (KaehlerDifferential.D ℚ K_sub x) r = der r x := fun _ _ => rfl
  have hli_der : LinearIndependent K_sub (fun (r : Fin s) (l : Option (Fin k) × σ) => der r (y_K l)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hker : ∀ ω : Ω[K_sub⁄ℚ], (∑ r : Fin s, c r • b_Ω.coord r) ω = 0 := by
      have hle_ker : (⊤ : Submodule K_sub Ω[K_sub⁄ℚ]) ≤
          LinearMap.ker (∑ r : Fin s, c r • b_Ω.coord r) := by
        rw [← hspan_D, Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sum_apply]
        have hcl := congrFun hc l
        simpa [Finset.sum_apply, der] using hcl
      intro ω
      exact hle_ker trivial
    intro r₀
    have hb0 := hker (b_Ω r₀)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hb0
    exact hb0
  obtain ⟨sub_cols, hsub_li⟩ : ∃ sub_cols : Fin s → Option (Fin k) × σ,
      (Matrix.of fun (r r' : Fin s) => der r (y_K (sub_cols r'))).det ≠ 0 := by
    let rowSet : Set (Fin s → K_sub) := Set.range fun l : Option (Fin k) × σ => fun r => der r (y_K l)
    have hspan_rows : Submodule.span K_sub rowSet = ⊤ := by
      by_contra hlt
      obtain ⟨φ, hφ0, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hlt)
      let c : Fin s → K_sub := fun r => φ (Pi.single r (1 : K_sub) : Fin s → K_sub)
      have hc_eq : ∀ v : Fin s → K_sub, φ v = ∑ r : Fin s, c r * v r := fun v => by
        conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hs_single : (Pi.single r (v r) : Fin s → K_sub) =
            v r • (Pi.single r (1 : K_sub) : Fin s → K_sub) := by
          ext r'; by_cases h : r' = r <;> simp [h]
        rw [hs_single, map_smul, smul_eq_mul, mul_comm]
      have hzero_vec : (∑ r : Fin s, c r • fun l : Option (Fin k) × σ => der r (y_K l)) = 0 := by
        funext l
        have hmem : (fun r => der r (y_K l)) ∈ rowSet := ⟨l, rfl⟩
        have hz := LinearMap.mem_ker.mp (hφ_ker (Submodule.subset_span hmem))
        rw [hc_eq] at hz
        simpa [Finset.sum_apply] using hz
      have hc0 : ∀ r, c r = 0 := Fintype.linearIndependent_iff.mp hli_der c hzero_vec
      apply hφ0
      apply LinearMap.ext
      intro v; rw [hc_eq]; simp [hc0]
    obtain ⟨t, hts, hspan_t, hli_t⟩ := exists_linearIndependent K_sub rowSet
    let bt : Module.Basis t K_sub (Fin s → K_sub) :=
      Module.Basis.mk hli_t (by rw [Subtype.range_coe, hspan_t, hspan_rows])
    let eqv_t : Fin s ≃ t := (Pi.basisFun K_sub (Fin s)).indexEquiv bt
    choose sub_cols hsub_cols using fun r' : Fin s => hts (eqv_t r').2
    refine ⟨sub_cols, ?_⟩
    have hcols : LinearIndependent K_sub
        (Matrix.of fun (r r' : Fin s) => der r (y_K (sub_cols r'))).col := by
      have heq : (Matrix.of fun (r r' : Fin s) => der r (y_K (sub_cols r'))).col =
          fun r' => ((eqv_t r' : t) : Fin s → K_sub) := by
        funext r' r
        simp only [Matrix.col, Matrix.transpose_apply, Matrix.of_apply]
        exact congrFun (hsub_cols r') r
      rw [heq]; exact hli_t.comp eqv_t eqv_t.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hcols)).ne_zero
  let eval : K_sub → ∀ _ : ℕ, ℚ := fun x => Ultrafield.rep (x : U)
  have heval : ArithmeticJacobian.IsEval u eval :=
    { zero := Ultrafield.mk_eq_zero.mp (by dsimp only [eval]; exact Ultrafield.mk_rep (0 : U))
      one := Ultrafield.mk_eq_mk.mp (by
        dsimp only [eval]
        rw [Ultrafield.mk_rep]
        exact (map_one (Ultrafield.mk (u := u) (F := fun _ => ℚ))).symm)
      add := fun x y => Ultrafield.mk_eq_mk.mp (by
        dsimp only [eval]
        rw [Ultrafield.mk_rep]
        change (x : U) + (y : U) = Ultrafield.mk (Ultrafield.rep (x : U) + Ultrafield.rep (y : U))
        rw [map_add, Ultrafield.mk_rep, Ultrafield.mk_rep])
      mul := fun x y => Ultrafield.mk_eq_mk.mp (by
        dsimp only [eval]
        rw [Ultrafield.mk_rep]
        change (x : U) * (y : U) = Ultrafield.mk (Ultrafield.rep (x : U) * Ultrafield.rep (y : U))
        rw [map_mul, Ultrafield.mk_rep, Ultrafield.mk_rep]) }
  have heval_mk : ∀ x : K_sub, Ultrafield.mk (eval x) = (x : U) :=
    fun x => Ultrafield.mk_rep (x : U)
  have hH_u : Tendsto H (u : Filter ℕ) atTop := hH_tendsto.mono_left hu_le
  have hH1_u : ∀ᶠ N in (u : Filter ℕ), 1 ≤ H N :=
    (hH_tendsto.eventually_ge_atTop 1).filter_mono hu_le
  have hcheap : NegligibleFieldCost u H (fun _ : ℕ => ℚ) := by
    refine ⟨fun _ => 1, fun _ => one_pos, fun C_fn => ?_⟩
    exact (hH_u.eventually_ge_atTop (C_fn 1 * cost 1 ℚ))
  have hy_ht : ∀ l : Option (Fin k) × σ,
      ∃ C_l : ℝ, ∀ᶠ N in (u : Filter ℕ), height (Ultrafield.rep (y_U l) N) ≤ C_l * H N := by
    intro l
    refine ⟨Real.log K_pref + (B_exp : ℝ) + 1, ?_⟩
    filter_upwards [hH1_u, hu_good, Ultrafield.eventually_rep_mk u (fun N => Y_seq N l)]
      with N hH1 hgood hrep
    rw [hrep]
    dsimp only [Y_seq]
    rw [height_intCast]
    have hmem : e_seq N l.1 ∈ T_seq N := (he_prop N hgood).1 l.1
    have hbd := hbox_e N (e_seq N l.1) hmem l.2
    have hmax : max (1 : ℝ) ‖e_seq N l.1 l.2‖ ≤ Real.exp (L_seq N) :=
      max_le (Real.one_le_exp (hL_nn N)) (by simpa [Int.norm_eq_abs] using hbd)
    calc Real.log (max 1 ‖e_seq N l.1 l.2‖)
        ≤ Real.log (Real.exp (L_seq N)) := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
      _ = Real.log K_pref + (B_exp : ℝ) * H N := Real.log_exp _
      _ ≤ (Real.log K_pref + (B_exp : ℝ) + 1) * H N := by
          have := Real.log_nonneg hK_pref
          nlinarith
  have hht : ∀ x : K_sub, ∃ C_x : ℝ, ∀ᶠ N in (u : Filter ℕ), height (eval x N) ≤ C_x * H N :=
    fun x => eventually_height_adjoin_le u hH1_u y_U hy_ht x.2
  let Ψ := Option (Fin k) × Φ ⊕ Fin k × Φ
  let ψ : Ψ → MvPolynomial (Option (Fin k) × σ) ℤ := clusterPoly k ξ
  let Ψ_nz := {p : Ψ // MvPolynomial.aeval y_K (ψ p) ≠ 0}
  let g_K : Ψ_nz → K_sub := fun q => MvPolynomial.aeval y_K (ψ q.1)
  have hg_K_ne : ∀ q : Ψ_nz, g_K q ≠ 0 := fun q => q.2
  let J_all : (Fin s → Ψ_nz) → K_sub := fun I => b_Ω.det (fun r' => dlog ℚ (g_K (I r')))
  have hJ_det_eq : ∀ I : Fin s → Ψ_nz,
      J_all I = (Matrix.of fun r r' : Fin s => der r (g_K (I r')) / g_K (I r')).det := by
    intro I
    dsimp only [J_all]
    rw [Module.Basis.det_apply]
    congr 1
    refine Matrix.ext fun r r' => ?_
    rw [Module.Basis.toMatrix_apply, Matrix.of_apply, dlog, map_smul, Finsupp.smul_apply,
      hder_repr, smul_eq_mul, div_eq_inv_mul]
  let A_type := {I : Fin s → Ψ_nz // J_all I ≠ 0}
  have hA_nonempty : Nonempty A_type := by
    have hy_sub_ne : ∀ r' : Fin s, y_K (sub_cols r') ≠ 0 := by
      intro r' hy0
      apply hsub_li
      refine Matrix.det_eq_zero_of_column_eq_zero r' fun r => ?_
      simp [hy0]
    choose φ_c hφ_c using hcoord
    let p_sub : Fin s → Ψ := fun r' => Sum.inl ((sub_cols r').1, φ_c (sub_cols r').2)
    have hp_sub : ∀ r' : Fin s, MvPolynomial.aeval y_K (ψ (p_sub r')) = y_K (sub_cols r') := by
      intro r'
      dsimp only [ψ, clusterPoly, p_sub]
      rw [Sum.elim_inl, hφ_c, MvPolynomial.rename_X, MvPolynomial.aeval_X]
    let I₀ : Fin s → Ψ_nz := fun r' => ⟨p_sub r', (hp_sub r').symm ▸ hy_sub_ne r'⟩
    refine ⟨⟨I₀, ?_⟩⟩
    rw [hJ_det_eq]
    have hmat_eq : (Matrix.of fun r r' : Fin s => der r (g_K (I₀ r')) / g_K (I₀ r')) =
        (Matrix.of fun r r' : Fin s => der r (y_K (sub_cols r'))) *
          Matrix.diagonal (fun r' : Fin s => (y_K (sub_cols r'))⁻¹) := by
      refine Matrix.ext fun r r' => ?_
      rw [Matrix.mul_diagonal, Matrix.of_apply, Matrix.of_apply]
      dsimp only [g_K, I₀]
      rw [hp_sub, div_eq_mul_inv]
    rw [hmat_eq, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hsub_li (Finset.prod_ne_zero_iff.mpr fun r' _ => inv_ne_zero (hy_sub_ne r'))
  have hjac := relativeJacobianBound (F := fun _ : ℕ => ℚ) (E := fun _ : ℕ => ℚ)
    heval ⟨1, fun _ => by simp⟩ hH_u hcheap hht b_Ω
    (A := A_type) (fun I r' => g_K (I.1 r')) (fun I r' => hg_K_ne (I.1 r'))
    (fun I => J_all I.1) (fun _ => rfl) (fun I => I.2) (ε := (1 : ℝ)) one_pos
  let v_seq : ℕ → Fin s → Option (Fin k) × σ → ℚ :=
    fun N r l => eval (der r (y_K l)) N
  have hy_val : ∀ l : Option (Fin k) × σ,
      (y_K l : U) = Ultrafield.mk (fun N => Y_seq N l) := fun _ => rfl
  have hev_aeval_ψ : ∀ᶠ N in (u : Filter ℕ), ∀ p : Ψ,
      eval (MvPolynomial.aeval y_K (ψ p)) N = MvPolynomial.aeval (Y_seq N) (ψ p) :=
    eventually_all.mpr fun p =>
      ultrafield_eventually_aeval_int K_sub y_K Y_seq hy_val (ψ p)
  have hev_deriv_ψ : ∀ᶠ N in (u : Filter ℕ), ∀ (r : Fin s) (p : Ψ),
      eval (der r (MvPolynomial.aeval y_K (ψ p))) N =
        derivEval (Y_seq N) (v_seq N r) (ψ p) := by
    refine eventually_all.mpr fun r => eventually_all.mpr fun p => ?_
    rw [derivation_aeval_int (der r) y_K (ψ p)]
    exact ultrafield_eventually_derivEval_int K_sub y_K (fun l => der r (y_K l)) Y_seq hy_val (ψ p)
  have hev_nz : ∀ᶠ N in (u : Filter ℕ), ∀ q : Ψ_nz, MvPolynomial.aeval (Y_seq N) (ψ q.1) ≠ 0 := by
    refine eventually_all.mpr fun q => ?_
    have h1 : ∀ᶠ N in (u : Filter ℕ), eval (g_K q) N ≠ 0 :=
      Ultrafield.mk_ne_zero.mp (by rw [heval_mk]; exact Subtype.coe_ne_coe.mpr q.2)
    filter_upwards [h1, hev_aeval_ψ] with N hN1 hN2
    rwa [← hN2 q.1]
  have hev_zero : ∀ᶠ N in (u : Filter ℕ), ∀ p : Ψ,
      MvPolynomial.aeval y_K (ψ p) = 0 →
      MvPolynomial.aeval (Y_seq N) (ψ p) = 0 ∧ ∀ r : Fin s, derivEval (Y_seq N) (v_seq N r) (ψ p) = 0 := by
    refine eventually_all.mpr fun p => ?_
    by_cases hp0 : MvPolynomial.aeval y_K (ψ p) = 0
    · have h1 : ∀ᶠ N in (u : Filter ℕ), eval (MvPolynomial.aeval y_K (ψ p)) N = 0 := by
        rw [hp0]; exact heval.zero
      have h2 : ∀ᶠ N in (u : Filter ℕ), ∀ r : Fin s,
          eval (der r (MvPolynomial.aeval y_K (ψ p))) N = 0 :=
        eventually_all.mpr fun r => by rw [hp0, map_zero]; exact heval.zero
      filter_upwards [h1, h2, hev_aeval_ψ, hev_deriv_ψ] with N h1N h2N haN hdN _
      exact ⟨(haN p).symm.trans h1N, fun r => (hdN r p).symm.trans (h2N r)⟩
    · exact Eventually.of_forall fun _ h => absurd h hp0
  have hev_v_li : ∀ᶠ N in (u : Filter ℕ), LinearIndependent ℚ (v_seq N) := by
    let D_sub : K_sub := (Matrix.of fun (r r' : Fin s) => der r (y_K (sub_cols r'))).det
    have hD_ne : ∀ᶠ N in (u : Filter ℕ), eval D_sub N ≠ 0 :=
      Ultrafield.mk_ne_zero.mp (by rw [heval_mk]; exact Subtype.coe_ne_coe.mpr hsub_li)
    have hD_eq : ∀ᶠ N in (u : Filter ℕ),
        eval D_sub N = (Matrix.of fun (r r' : Fin s) => v_seq N r (sub_cols r')).det :=
      ultrafield_eventually_det K_sub (fun r r' => der r (y_K (sub_cols r')))
    filter_upwards [hD_ne, hD_eq] with N hne heq
    rw [heq] at hne
    have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hne
    exact LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ sub_cols) hrows
  let μ_seq : ℕ → Ψ_nz → Fin s → ℚ := fun N q r =>
    derivEval (Y_seq N) (v_seq N r) (ψ q.1) / MvPolynomial.aeval (Y_seq N) (ψ q.1)
  have hev_J : ∀ᶠ N in (u : Filter ℕ), ∀ I : Fin s → Ψ_nz,
      eval (J_all I) N = minorDet (μ_seq N) I ∧ (minorDet (μ_seq N) I ≠ 0 ↔ J_all I ≠ 0) := by
    refine eventually_all.mpr fun I => ?_
    have hentry : ∀ r r' : Fin s,
        ∀ᶠ N in (u : Filter ℕ),
          eval (der r (g_K (I r')) / g_K (I r')) N = μ_seq N (I r') r := by
      intro r r'
      have hdiv := ultrafield_eventually_div K_sub (der r (g_K (I r'))) (g_K (I r')) (I r').2
      filter_upwards [hdiv, hev_aeval_ψ, hev_deriv_ψ] with N h1 ha hd
      have ha' : Ultrafield.rep ((g_K (I r') : K_sub) : U) N =
          MvPolynomial.aeval (Y_seq N) (ψ (I r').1) := ha (I r').1
      have hd' : Ultrafield.rep ((der r (g_K (I r')) : K_sub) : U) N =
          derivEval (Y_seq N) (v_seq N r) (ψ (I r').1) := hd r (I r').1
      change Ultrafield.rep (((der r (g_K (I r')) / g_K (I r') : K_sub)) : U) N = μ_seq N (I r') r
      rw [h1, hd', ha']
    have hall_entry : ∀ᶠ N in (u : Filter ℕ), ∀ r r' : Fin s,
        eval (der r (g_K (I r')) / g_K (I r')) N = μ_seq N (I r') r :=
      eventually_all.mpr fun r => eventually_all.mpr fun r' => hentry r r'
    have hdet_ev : ∀ᶠ N in (u : Filter ℕ),
        eval (J_all I) N = minorDet (μ_seq N) I := by
      have hd0 := ultrafield_eventually_det K_sub
        (fun r r' : Fin s => der r (g_K (I r')) / g_K (I r'))
      filter_upwards [hd0, hall_entry] with N hd he
      rw [hJ_det_eq I]
      change Ultrafield.rep
        (((Matrix.of fun r r' : Fin s => der r (g_K (I r')) / g_K (I r')).det : K_sub) : U) N =
          minorDet (μ_seq N) I
      rw [hd]
      unfold minorDet
      congr 1
      refine Matrix.ext fun r r' => ?_
      exact he r r'
    by_cases hJ0 : J_all I = 0
    · have hz : ∀ᶠ N in (u : Filter ℕ), eval (J_all I) N = 0 := by rw [hJ0]; exact heval.zero
      filter_upwards [hdet_ev, hz] with N he h0
      have hm0 : minorDet (μ_seq N) I = 0 := he.symm.trans h0
      exact ⟨he, by simp [hm0, hJ0]⟩
    · have hnz : ∀ᶠ N in (u : Filter ℕ), eval (J_all I) N ≠ 0 :=
        Ultrafield.mk_ne_zero.mp (by rw [heval_mk]; exact Subtype.coe_ne_coe.mpr hJ0)
      filter_upwards [hdet_ev, hnz] with N he hn0
      have hmn0 : minorDet (μ_seq N) I ≠ 0 := he ▸ hn0
      exact ⟨he, by simp [hmn0, hJ0]⟩
  have hev_big_H : ∀ᶠ N in (u : Filter ℕ),
      let u_N := H N / (8 * (a : ℝ) ^ 2)
      let ρ_N := ⌈Real.exp u_N⌉₊
      let ρ_eff := s * ρ_N
      4 * (c : ℝ) * (ρ_eff : ℝ) * Real.exp (-Λ_seq N) ≤ 1 ∧
      ((((8 * c * ρ_eff + 1) ^ Fintype.card Φ : ℕ) : ℝ) *
        ((m_seq N * kRig : ℕ) : ℝ) * Real.exp (H N) < (ρ_N : ℝ) ^ s) := by
    let K₁ : ℝ := 8 * (c : ℝ) * (A_dim : ℝ) + 1
    let K₂ : ℝ := (16 * (c : ℝ) * (A_dim : ℝ) + 1) ^ Fintype.card Φ * (kRig : ℝ) + 1
    have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
    have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
    let H_thresh : ℝ := max 1
      (max (8 * (a : ℝ) ^ 2 * Real.log K₁) (8 * (a : ℝ) ^ 2 * Real.log K₂))
    filter_upwards [(hH_tendsto.eventually_ge_atTop H_thresh).filter_mono hu_le] with N hN
    have hH_pos : 0 < H N := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hN)
    have hH_K₁ : 8 * (a : ℝ) ^ 2 * Real.log K₁ ≤ H N :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hH_K₂ : 8 * (a : ℝ) ^ 2 * Real.log K₂ ≤ H N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    dsimp only
    set u_N := H N / (8 * (a : ℝ) ^ 2)
    have hu_pos : 0 < u_N := div_pos hH_pos (by positivity)
    set ρ_N := ⌈Real.exp u_N⌉₊
    have hρ_lo : Real.exp u_N ≤ (ρ_N : ℝ) := Nat.le_ceil _
    have hρ_hi : (ρ_N : ℝ) ≤ 2 * Real.exp u_N := by
      have := Nat.ceil_lt_add_one (Real.exp_pos u_N).le
      have := Real.one_le_exp hu_pos.le
      linarith
    have hΛ_eq : Λ_seq N = 2 * u_N := by dsimp only [Λ_seq, u_N]; field_simp; ring
    have hu_K₁ : Real.log K₁ ≤ u_N := by
      dsimp only [u_N]; rw [le_div_iff₀ (by positivity)]; linarith
    have hK₁_le : K₁ ≤ Real.exp u_N := (Real.log_le_iff_le_exp hK₁_pos).mp hu_K₁
    have hu_K₂ : Real.log K₂ ≤ u_N := by
      dsimp only [u_N]; rw [le_div_iff₀ (by positivity)]; linarith
    have hK₂_le : K₂ ≤ Real.exp u_N := (Real.log_le_iff_le_exp hK₂_pos).mp hu_K₂
    have hs_leR : (s : ℝ) ≤ (A_dim : ℝ) := by exact_mod_cast hs_le
    constructor
    · rw [hΛ_eq]
      have hexp_cancel : Real.exp u_N * Real.exp (-(2 * u_N)) = Real.exp (-u_N) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod1 : Real.exp u_N * Real.exp (-u_N) = 1 := by rw [← Real.exp_add]; simp
      have h1 : 4 * (c : ℝ) * ((s * ρ_N : ℕ) : ℝ) ≤ K₁ * Real.exp u_N := by
        push_cast
        have hE0 := (Real.exp_pos u_N).le
        have hsρ : (s : ℝ) * (ρ_N : ℝ) ≤ (A_dim : ℝ) * (2 * Real.exp u_N) :=
          mul_le_mul hs_leR hρ_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        dsimp only [K₁]
        nlinarith
      calc 4 * (c : ℝ) * ((s * ρ_N : ℕ) : ℝ) * Real.exp (-(2 * u_N))
          ≤ K₁ * Real.exp u_N * Real.exp (-(2 * u_N)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = K₁ * Real.exp (-u_N) := by rw [mul_assoc, hexp_cancel]
        _ ≤ Real.exp u_N * Real.exp (-u_N) :=
            mul_le_mul_of_nonneg_right hK₁_le (Real.exp_pos _).le
        _ = 1 := hprod1
    · have hbase_col : (((8 * c * (s * ρ_N) + 1) ^ Fintype.card Φ : ℕ) : ℝ) ≤
          ((16 * (c : ℝ) * (A_dim : ℝ) + 1) ^ Fintype.card Φ) *
            Real.exp u_N ^ Fintype.card Φ := by
        push_cast
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have hE1 : 1 ≤ Real.exp u_N := Real.one_le_exp hu_pos.le
        have hsρ : (s : ℝ) * (ρ_N : ℝ) ≤ (A_dim : ℝ) * (2 * Real.exp u_N) :=
          mul_le_mul hs_leR hρ_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        nlinarith
      have hM_eq : ((m_seq N * kRig : ℕ) : ℝ) = (kRig : ℝ) * Real.exp (H N) := by
        push_cast
        have hm0 : (0 : ℝ) < m_seq N := by exact_mod_cast hm_ge1 N
        rw [show (m_seq N : ℝ) = Real.exp (H N) from (Real.exp_log hm0).symm]; ring
      have hΦ_le : Real.exp u_N ^ Fintype.card Φ ≤ Real.exp u_N ^ a :=
        pow_le_pow_right₀ (Real.one_le_exp hu_pos.le) (by omega)
      have ha_le_sq : a + 1 ≤ 8 * a ^ 2 := by nlinarith
      have hu_pow : Real.exp u_N ^ (a + 1) ≤ Real.exp (H N) := by
        calc Real.exp u_N ^ (a + 1) ≤ Real.exp u_N ^ (8 * a ^ 2) :=
              pow_le_pow_right₀ (Real.one_le_exp hu_pos.le) ha_le_sq
          _ = Real.exp (((8 * a ^ 2 : ℕ) : ℝ) * u_N) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (H N) := by
              congr 1; dsimp only [u_N]; push_cast
              have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
              field_simp
      have hlhs : ((((8 * c * (s * ρ_N) + 1) ^ Fintype.card Φ : ℕ) : ℝ) *
          ((m_seq N * kRig : ℕ) : ℝ) * Real.exp (H N)) ≤ Real.exp (3 * H N) := by
        rw [hM_eq]
        have hstep1 : (((8 * c * (s * ρ_N) + 1) ^ Fintype.card Φ : ℕ) : ℝ) * (kRig : ℝ) ≤
            ((16 * (c : ℝ) * (A_dim : ℝ) + 1) ^ Fintype.card Φ * (kRig : ℝ)) *
              Real.exp u_N ^ Fintype.card Φ := by
          have h1 := mul_le_mul_of_nonneg_right hbase_col (by positivity : (0 : ℝ) ≤ kRig)
          linarith
        have hstep2 : ((16 * (c : ℝ) * (A_dim : ℝ) + 1) ^ Fintype.card Φ * (kRig : ℝ)) *
            Real.exp u_N ^ Fintype.card Φ ≤ K₂ * Real.exp u_N ^ a := by
          have hK₂_ge : (16 * (c : ℝ) * (A_dim : ℝ) + 1) ^ Fintype.card Φ * (kRig : ℝ) ≤ K₂ := by
            dsimp only [K₂]; linarith
          exact mul_le_mul hK₂_ge hΦ_le (by positivity) hK₂_pos.le
        have hstep3 : K₂ * Real.exp u_N ^ a ≤ Real.exp (H N) := by
          calc K₂ * Real.exp u_N ^ a
              ≤ Real.exp u_N * Real.exp u_N ^ a :=
                mul_le_mul_of_nonneg_right hK₂_le (by positivity)
            _ = Real.exp u_N ^ (a + 1) := (pow_succ' (Real.exp u_N) a).symm
            _ ≤ Real.exp (H N) := hu_pow
        have hcoef : (((8 * c * (s * ρ_N) + 1) ^ Fintype.card Φ : ℕ) : ℝ) * (kRig : ℝ) ≤
            Real.exp (H N) := hstep1.trans (hstep2.trans hstep3)
        calc ((((8 * c * (s * ρ_N) + 1) ^ Fintype.card Φ : ℕ) : ℝ) *
              ((kRig : ℝ) * Real.exp (H N)) * Real.exp (H N))
            = ((((8 * c * (s * ρ_N) + 1) ^ Fintype.card Φ : ℕ) : ℝ) * (kRig : ℝ)) *
                (Real.exp (H N) * Real.exp (H N)) := by ring
          _ ≤ Real.exp (H N) * (Real.exp (H N) * Real.exp (H N)) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = Real.exp (3 * H N) := by
              rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hrhs : Real.exp (5 * H N) ≤ (ρ_N : ℝ) ^ s := by
        calc Real.exp (5 * H N)
            = Real.exp (((40 * a ^ 2 : ℕ) : ℝ) * u_N) := by
              congr 1; dsimp only [u_N]; push_cast
              have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
              field_simp; ring
          _ = Real.exp u_N ^ k := Real.exp_nat_mul u_N k
          _ ≤ Real.exp u_N ^ s := pow_le_pow_right₀ (Real.one_le_exp hu_pos.le) hks
          _ ≤ (ρ_N : ℝ) ^ s := pow_le_pow_left₀ (Real.exp_pos _).le hρ_lo s
      exact lt_of_le_of_lt hlhs (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) hrhs)
  obtain ⟨N, hgood, hjacN, haevalN, hnzN, hzeroN, hvliN, hJN, hbigN⟩ :=
    (hu_good.and (hjac.and (hev_aeval_ψ.and (hev_nz.and (hev_zero.and
      (hev_v_li.and (hev_J.and hev_big_H))))))).exists
  let u_N := H N / (8 * (a : ℝ) ^ 2)
  let ρ_N := ⌈Real.exp u_N⌉₊
  have hρ_pos : 0 < ρ_N := Nat.ceil_pos.mpr (Real.exp_pos u_N)
  let ρ_eff := s * ρ_N
  have hρ_eff_pos : 0 < ρ_eff := Nat.mul_pos hs_pos hρ_pos
  have he_memT : ∀ j : Option (Fin k), e_seq N j ∈ T_seq N := (he_prop N hgood).1
  have he_rig : ∀ j : Option (Fin k),
      RigidAt ξ c (m_seq N * kRig) (fun l => (e_seq N j l : ℚ)) :=
    fun j => ((hT_cond N) _ (he_memT j)).2
  have he_close : ∀ (j : Fin k) (i : Φ),
      |((MvPolynomial.aeval (fun l => (e_seq N (some j) l : ℚ)) (ξ i) -
          MvPolynomial.aeval (fun l => (e_seq N none l : ℚ)) (ξ i) : ℚ) : ℝ)| ≤
        Real.exp (-Λ_seq N) *
          |((MvPolynomial.aeval (fun l => (e_seq N (some j) l : ℚ)) (ξ i) : ℚ) : ℝ)| := by
    intro j i
    exact hcell_close N (e_seq N (some j)) (e_seq N none)
      (fun l => ⟨hbox_e N _ (he_memT (some j)) l, hbox_e N _ (he_memT none) l⟩)
      ((he_prop N hgood).2.1 j) i
  obtain ⟨col_big, hno_coll⟩ := cluster_coloring_no_collision c (m_seq N * kRig) k ρ_eff
    σ Φ ξ (Real.exp (-Λ_seq N)) (fun j l => (e_seq N j l : ℚ))
    hc hρ_eff_pos hbigN.1 he_rig he_close
  let col_small : (Fin s → ℚ) → Fin ((8 * c * ρ_eff + 1) ^ Fintype.card Φ) :=
    fun x => col_big (∑ r : Fin s, x r • v_seq N r)
  have hV_local : ∀ (I₀ : Fin s → Ψ_nz) (J_sel : Nat.Primes → Fin s → Ψ_nz),
      minorDet (μ_seq N) I₀ ≠ 0 → (∀ q, minorDet (μ_seq N) (J_sel q) ≠ 0) →
        Real.log |(minorDet (μ_seq N) I₀ : ℝ)| +
          (∑ᶠ q : Nat.Primes,
            (Real.log ((padicNorm (q : ℕ) (minorDet (μ_seq N) (J_sel q)) : ℚ) : ℝ) -
              if ∃ r', ((padicNorm (q : ℕ) (MvPolynomial.aeval (Y_seq N) (ψ (J_sel q r').1)) : ℚ) : ℝ) ≠ 1
                then Real.log (q : ℕ) else 0)) ≤ H N := by
    intro I₀ J_sel hI₀ hJ_sel
    let a₀ : A_type := ⟨I₀, (hJN I₀).2.mp hI₀⟩
    let a_q : Nat.Primes → A_type := fun q => ⟨J_sel q, (hJN (J_sel q)).2.mp (hJ_sel q)⟩
    let sel : Place ℚ → A_type
      | .inf _ => a₀
      | .fin v => a_q (ratFinPlaceEquiv v)
    have hstep_jac := hjacN sel
    rw [charge_self ℚ, zero_add, one_mul] at hstep_jac
    let F_place : Place ℚ → ℝ := fun v =>
      v.weight * (Real.log (v.abv (eval (J_all (sel v).1) N)) -
        ArithmeticJacobian.penalty v (fun r' => eval (g_K ((sel v).1 r')) N))
    have hsupp_F : Function.HasFiniteSupport F_place := by
      have hA_supp : ∀ a_el : A_type,
          (Function.mulSupport fun v : Place ℚ => v.abv (eval (J_all a_el.1) N)).Finite ∧
          ∀ r' : Fin s,
            (Function.mulSupport fun v : Place ℚ => v.abv (eval (g_K (a_el.1 r')) N)).Finite := by
        intro a_el
        refine ⟨Place.hasFiniteMulSupport ?_, fun r' => Place.hasFiniteMulSupport ?_⟩
        · rw [(hJN a_el.1).1]; exact (hJN a_el.1).2.mpr a_el.2
        · rw [haevalN (a_el.1 r').1]; exact hnzN (a_el.1 r')
      refine ((Set.finite_iUnion fun a_el : A_type => (hA_supp a_el).1).union
        (Set.finite_iUnion fun a_el : A_type =>
          Set.finite_iUnion fun r' : Fin s => (hA_supp a_el).2 r')).subset ?_
      intro v hv
      rw [Function.mem_support] at hv
      by_contra hno
      simp only [Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or, not_exists,
        not_not] at hno
      have h1 : v.abv (eval (J_all (sel v).1) N) = 1 := hno.1 (sel v)
      have h2 : ∀ r', v.abv (eval (g_K ((sel v).1 r')) N) = 1 := fun r' => hno.2 (sel v) r'
      exact hv (by
        dsimp only [F_place]
        rw [h1, Real.log_one, ArithmeticJacobian.penalty_of_unit h2, sub_self, mul_zero])
    change ∑ᶠ v : Place ℚ, F_place v ≤ H N at hstep_jac
    rw [Place.finsum_split hsupp_F] at hstep_jac
    have hinf_eq : (∑ w : InfinitePlace ℚ, F_place (Place.inf w)) =
        Real.log |(minorDet (μ_seq N) I₀ : ℝ)| := by
      rw [Fintype.sum_unique]
      dsimp only [F_place, sel, a₀]
      have hpen0 : ArithmeticJacobian.penalty (Place.inf (default : InfinitePlace ℚ))
          (fun r' => eval (g_K (I₀ r')) N) = 0 := by
        unfold ArithmeticJacobian.penalty
        split <;> rfl
      rw [ratPlace_inf_weight, one_mul, hpen0, sub_zero, ratPlace_inf_abv, (hJN I₀).1]
    have hfin_eq : (∑ᶠ v : FinPlace ℚ, F_place (Place.fin v)) =
        ∑ᶠ q : Nat.Primes,
          (Real.log ((padicNorm (q : ℕ) (minorDet (μ_seq N) (J_sel q)) : ℚ) : ℝ) -
            if ∃ r', ((padicNorm (q : ℕ) (MvPolynomial.aeval (Y_seq N) (ψ (J_sel q r').1)) : ℚ) : ℝ) ≠ 1
              then Real.log (q : ℕ) else 0) := by
      rw [← finsum_comp_equiv ratFinPlaceEquiv.symm]
      refine finsum_congr fun q => ?_
      dsimp only [F_place, sel]
      rw [ratFinPlaceEquiv.apply_symm_apply, ratPlace_fin_weight, one_mul, Place.abv_fin,
        ratFinPlaceEquiv_symm_abv]
      dsimp only [a_q]
      rw [(hJN (J_sel q)).1]
      congr 1
      unfold ArithmeticJacobian.penalty
      have hres : (ratFinPlaceEquiv.symm q).resPrime = q := ratFinPlaceEquiv.apply_symm_apply q
      rw [ratPlace_fin_step, hres]
      have hcond_iff : (∀ r', (Place.fin (ratFinPlaceEquiv.symm q)).abv
            (eval (g_K (J_sel q r')) N) = 1) ↔
          ¬ ∃ r', ((padicNorm (q : ℕ) (MvPolynomial.aeval (Y_seq N) (ψ (J_sel q r').1)) : ℚ) : ℝ) ≠ 1 := by
        push Not
        refine forall_congr' fun r' => ?_
        rw [Place.abv_fin, ratFinPlaceEquiv_symm_abv, haevalN (J_sel q r').1]
      by_cases hex : ∃ r',
          ((padicNorm (q : ℕ) (MvPolynomial.aeval (Y_seq N) (ψ (J_sel q r').1)) : ℚ) : ℝ) ≠ 1
      · have hnot_cond : ¬ (∀ r', (Place.fin (ratFinPlaceEquiv.symm q)).abv
            (eval (g_K (J_sel q r')) N) = 1) := fun hc => hcond_iff.mp hc hex
        rw [ite_eq_left hex, ite_eq_right hnot_cond]
      · have hcond : ∀ r', (Place.fin (ratFinPlaceEquiv.symm q)).abv
            (eval (g_K (J_sel q r')) N) = 1 := hcond_iff.mpr hex
        rw [ite_eq_right hex, ite_eq_left hcond]
    rw [hinf_eq, hfin_eq] at hstep_jac
    exact hstep_jac
  obtain ⟨x, x', hxx', hcol_eq, hbd_x, hpadic_x⟩ := linear_forms_pigeonhole s Ψ_nz
    (fun q => MvPolynomial.aeval (Y_seq N) (ψ q.1)) (μ_seq N) (H N)
    (m_seq N * kRig) ρ_N ((8 * c * ρ_eff + 1) ^ Fintype.card Φ)
    col_small hnzN (Nat.mul_pos (Nat.pos_of_ne_zero (by have := hm_ge1 N; omega)) hkRig)
    hV_local hbigN.2
  let V₁ : Option (Fin k) × σ → ℚ := ∑ r : Fin s, x r • v_seq N r
  let V₂ : Option (Fin k) × σ → ℚ := ∑ r : Fin s, x' r • v_seq N r
  have hV_ne : V₁ ≠ V₂ := fun h => by
    have h0 : ∑ r : Fin s, (x r - x' r) • v_seq N r = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, V₁, V₂, h, sub_self]
    have hcoeff0 := Fintype.linearIndependent_iff.mp hvliN (fun r => x r - x' r) h0
    exact hxx' (funext fun r => sub_eq_zero.mp (hcoeff0 r))
  have hdot_μ : ∀ (w : Fin s → ℚ) (q : Ψ_nz),
      w ⬝ᵥ μ_seq N q =
        derivEval (Y_seq N) (∑ r : Fin s, w r • v_seq N r) (ψ q.1) /
          MvPolynomial.aeval (Y_seq N) (ψ q.1) := by
    intro w q
    rw [derivEval_vec_sum, Finset.sum_div]
    simp only [dotProduct, μ_seq, mul_div_assoc]
  apply hno_coll
  refine ⟨V₁, V₂, hV_ne, hcol_eq, fun p => ?_⟩
  by_cases hpK : MvPolynomial.aeval y_K (ψ p) = 0
  · obtain ⟨ha0, hd0⟩ := hzeroN p hpK
    have hV_sub_d0 : derivEval (Y_seq N) (V₁ - V₂) (ψ p) = 0 := by
      have hsub : V₁ - V₂ = ∑ r : Fin s, (x r - x' r) • v_seq N r := by
        simp only [V₁, V₂, sub_smul, Finset.sum_sub_distrib]
      rw [hsub, derivEval_vec_sum]
      exact Finset.sum_eq_zero fun r _ => by rw [hd0 r, mul_zero]
    refine ⟨fun q hq => by rw [hV_sub_d0, ha0]; simp, fun h => absurd ha0 h⟩
  · let q_nz : Ψ_nz := ⟨p, hpK⟩
    have hfnz : MvPolynomial.aeval (Y_seq N) (ψ p) ≠ 0 := hnzN q_nz
    refine ⟨fun q hq => ?_, fun _ => ?_⟩
    · have := Fact.mk hq
      have hp1 := hpadic_x q_nz q hq
      have hsub : V₁ - V₂ = ∑ r : Fin s, (x r - x' r) • v_seq N r := by
        simp only [V₁, V₂, sub_smul, Finset.sum_sub_distrib]
      have hdot_diff : (x - x') ⬝ᵥ μ_seq N q_nz =
          derivEval (Y_seq N) (V₁ - V₂) (ψ p) / MvPolynomial.aeval (Y_seq N) (ψ p) := by
        rw [hsub]; exact hdot_μ (x - x') q_nz
      rw [hdot_diff] at hp1
      rw [show derivEval (Y_seq N) (V₁ - V₂) (ψ p) =
          MvPolynomial.aeval (Y_seq N) (ψ p) *
            (derivEval (Y_seq N) (V₁ - V₂) (ψ p) / MvPolynomial.aeval (Y_seq N) (ψ p)) by
        field_simp, padicNorm.mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hp1) (padicNorm.nonneg _)
    · obtain ⟨hb1, hb2⟩ := hbd_x q_nz
      rw [hdot_μ x q_nz, abs_div, div_le_iff₀ (abs_pos.mpr hfnz)] at hb1
      rw [hdot_μ x' q_nz, abs_div, div_le_iff₀ (abs_pos.mpr hfnz)] at hb2
      have hρ_cast : ((s : ℚ) * (ρ_N : ℚ)) = (ρ_eff : ℚ) := by dsimp only [ρ_eff]; push_cast; rfl
      rw [hρ_cast] at hb1 hb2
      exact ⟨hb1, hb2⟩

end UltrafilterJacobianCount

/-! ## Section 4: Sub-Polynomial Count of Number Fields Unramified Outside `m` -/

section UnramifiedSubfieldCount

private def monicPolyOfIntCoeffs {d₀ : ℕ} (e : Fin d₀ → ℤ) : ℚ[X] :=
  Polynomial.X ^ d₀ + ∑ i : Fin d₀, Polynomial.C (e i : ℚ) * Polynomial.X ^ (i : ℕ)

private lemma degree_sum_fin_lt {d₀ : ℕ} (_hd₀ : 0 < d₀) (e : Fin d₀ → ℤ) :
    (∑ i : Fin d₀, Polynomial.C (e i : ℚ) * Polynomial.X ^ (i : ℕ)).degree < (d₀ : WithBot ℕ) := by
  refine Finset.sum_induction _ (fun p : ℚ[X] => p.degree < (d₀ : WithBot ℕ))
    (fun a b ha hb => (Polynomial.degree_add_le a b).trans_lt (max_lt ha hb))
    (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe d₀) ?_
  intro i _
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)

private lemma monicPolyOfIntCoeffs_natDegree {d₀ : ℕ} (e : Fin d₀ → ℤ) :
    (monicPolyOfIntCoeffs e).natDegree = d₀ := by
  unfold monicPolyOfIntCoeffs
  rcases Nat.eq_zero_or_pos d₀ with rfl | hd₀
  · simp
  · have hlt : (∑ i : Fin d₀, Polynomial.C (e i : ℚ) * Polynomial.X ^ (i : ℕ)).degree <
        (Polynomial.X ^ d₀ : ℚ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact degree_sum_fin_lt hd₀ e
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma eq_monicPolyOfIntCoeffs_of_monic {P : ℚ[X]} {d₀ : ℕ}
    (hmon : P.Monic) (hdeg : P.natDegree = d₀) (e : Fin d₀ → ℤ)
    (hcoeff : ∀ i : Fin d₀, P.coeff (i : ℕ) = (e i : ℚ)) :
    P = monicPolyOfIntCoeffs e := by
  conv_lhs =>
    rw [hmon.as_sum, hdeg, ← Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i) d₀]
  unfold monicPolyOfIntCoeffs
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcoeff i]

private lemma card_unramified_exact_degree_le_rpow (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type*) [Field Ω] [CharZero Ω] (m : ℕ), 1 ≤ m →
      let S : Set (IntermediateField ℚ Ω) :=
        {K | ∃ (_ : FiniteDimensional ℚ K),
          Module.finrank ℚ K = n + 1 ∧
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr K _ ⟨⟩ → p ∣ m}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (m : ℝ) ^ ε := by
  classical
  let PermIdx := Fin (n + 1) → Fin (n + 1)
  let N_idx : ℕ := Fintype.card PermIdx
  have hN_idx_pos : 0 < N_idx := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  let δ : ℝ := ε / (N_idx : ℝ)
  have hδ : 0 < δ := div_pos hε (by exact_mod_cast hN_idx_pos)
  let B_exp : ℕ := (n + 1) * (2 * (n + 1) + 1)
  let K_pref : ℝ := Real.exp (((n + 1 : ℕ) : ℝ) * (Real.log (128 * ((n + 1 : ℕ) : ℝ)) + 1))
  have hK_pref : 1 ≤ K_pref := by
    dsimp only [K_pref]
    apply Real.one_le_exp
    have h128 : (1 : ℝ) ≤ 128 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Real.log_nonneg h128
    positivity
  have hd_bound : ∀ d₀ : ℕ,
      ∃ C_d : ℝ, 0 < C_d ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (T : Finset (Fin d₀ → ℤ)),
        (∀ e ∈ T, (∀ l : Fin d₀, |(e l : ℝ)| ≤ K_pref * (m : ℝ) ^ B_exp) ∧
          RigidAt (auxPolyFamily d₀ n) (cRig d₀ n) (m * kRig d₀ n) (fun l => (e l : ℚ))) →
        (T.card : ℝ) ≤ C_d * (m : ℝ) ^ δ := fun d₀ =>
    card_rigid_int_tuples_le_rpow (Fin d₀) (AuxIdx d₀ n) (auxPolyFamily d₀ n)
      (fun a => ⟨Sum.inl a, auxPolyFamily_contains_X d₀ n a⟩)
      (cRig d₀ n) (kRig d₀ n) B_exp K_pref (cRig_pos d₀ n) (kRig_pos d₀ n) hK_pref hδ
  choose C_d hCd_pos hCd_le using hd_bound
  let C_gen : ℝ := 1 + ∑ d₀ ∈ Finset.Icc 1 (n + 1), ((n + 1 : ℕ) : ℝ) * C_d d₀
  have hC_gen_pos : 0 < C_gen := by
    dsimp only [C_gen]
    have : 0 ≤ ∑ d₀ ∈ Finset.Icc 1 (n + 1), ((n + 1 : ℕ) : ℝ) * C_d d₀ :=
      Finset.sum_nonneg fun d₀ _ => mul_nonneg (by positivity) (hCd_pos d₀).le
    linarith
  refine ⟨C_gen ^ N_idx, pow_pos hC_gen_pos _, ?_⟩
  intro Ω _ _ m hm
  let R_int : ℤ := ⌈K_pref * (m : ℝ) ^ B_exp⌉
  let box_Z : Finset ℤ := Finset.Icc (-R_int) R_int
  let rigidTuples : ∀ d₀ : ℕ, Finset (Fin d₀ → ℤ) := fun d₀ =>
    (Fintype.piFinset fun _ : Fin d₀ => box_Z).filter fun e =>
      (∀ l : Fin d₀, |(e l : ℝ)| ≤ K_pref * (m : ℝ) ^ B_exp) ∧
      RigidAt (auxPolyFamily d₀ n) (cRig d₀ n) (m * kRig d₀ n) (fun l => (e l : ℚ))
  have hrigid_card : ∀ d₀ : ℕ, ((rigidTuples d₀).card : ℝ) ≤ C_d d₀ * (m : ℝ) ^ δ :=
    fun d₀ => hCd_le d₀ m hm (rigidTuples d₀) fun e he => (Finset.mem_filter.mp he).2
  let candRoots : Finset Ω :=
    insert 0 ((Finset.Icc 1 (n + 1)).biUnion fun d₀ =>
      (rigidTuples d₀).biUnion fun e =>
        (((monicPolyOfIntCoeffs e).map (algebraMap ℚ Ω)).roots).toFinset)
  have hcand_card : (candRoots.card : ℝ) ≤ C_gen * (m : ℝ) ^ δ := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hm) hδ.le
    have hcard_nat : candRoots.card ≤
        1 + ∑ d₀ ∈ Finset.Icc 1 (n + 1), (n + 1) * (rigidTuples d₀).card := by
      dsimp only [candRoots]
      refine (Finset.card_insert_le _ _).trans ?_
      rw [Nat.add_comm _ 1]
      refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) 1
      refine Finset.sum_le_sum fun d₀ hd₀ => ?_
      refine Finset.card_biUnion_le.trans ?_
      calc (∑ e ∈ rigidTuples d₀,
            (((monicPolyOfIntCoeffs e).map (algebraMap ℚ Ω)).roots).toFinset.card)
          ≤ ∑ _e ∈ rigidTuples d₀, (n + 1) := Finset.sum_le_sum fun e _ => by
              have hdeg : ((monicPolyOfIntCoeffs e).map (algebraMap ℚ Ω)).natDegree ≤ n + 1 := by
                refine Polynomial.natDegree_map_le.trans ?_
                rw [monicPolyOfIntCoeffs_natDegree e]
                exact (Finset.mem_Icc.mp hd₀).2
              exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans hdeg
        _ = (n + 1) * (rigidTuples d₀).card := by simp [Nat.mul_comm]
    calc (candRoots.card : ℝ)
        ≤ 1 + ∑ d₀ ∈ Finset.Icc 1 (n + 1), ((n + 1 : ℕ) : ℝ) * ((rigidTuples d₀).card : ℝ) := by
          exact_mod_cast hcard_nat
      _ ≤ 1 * (m : ℝ) ^ δ +
            ∑ d₀ ∈ Finset.Icc 1 (n + 1), ((n + 1 : ℕ) : ℝ) * (C_d d₀ * (m : ℝ) ^ δ) := by
          refine add_le_add (by linarith) (Finset.sum_le_sum fun d₀ _ => ?_)
          exact mul_le_mul_of_nonneg_left (hrigid_card d₀) (by positivity)
      _ = C_gen * (m : ℝ) ^ δ := by
          dsimp only [C_gen]
          rw [add_mul, one_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun d₀ _ => by ring
  let tupleSet : Finset (PermIdx → Ω) := Fintype.piFinset fun _ : PermIdx => candRoots
  let fieldImg : Finset (IntermediateField ℚ Ω) :=
    tupleSet.image fun α => IntermediateField.adjoin ℚ (Set.range α)
  have hS_sub : ∀ K : IntermediateField ℚ Ω,
      (∃ (hfd : FiniteDimensional ℚ K),
        Module.finrank ℚ K = n + 1 ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr K _ ⟨⟩ → p ∣ m) →
      K ∈ fieldImg := by
    rintro K ⟨hfd, hK_deg, hdiscr⟩
    haveI : NumberField K := ⟨⟩
    have hEmb_ne : Nonempty (K →+* ℂ) := by
      apply Fintype.card_pos_iff.mp
      rw [NumberField.Embeddings.card K ℂ, hK_deg]
      omega
    let σ : K →+* ℂ := Classical.choice hEmb_ne
    let K₀ : IntermediateField ℚ ℂ := σ.toRatAlgHom.fieldRange
    let eK : K ≃ₐ[ℚ] K₀ := AlgEquiv.ofInjectiveField σ.toRatAlgHom
    haveI : FiniteDimensional ℚ K₀ := Module.Finite.equiv eK.toLinearEquiv
    haveI : NumberField K₀ := ⟨⟩
    have hK₀_deg : Module.finrank ℚ K₀ = n + 1 := by
      rw [← LinearEquiv.finrank_eq eK.toLinearEquiv, hK_deg]
    have hdiscr₀ : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr K₀ → p ∣ m := by
      intro p hp hdvd
      rw [← NumberField.discr_eq_discr_of_algEquiv K eK] at hdvd
      exact hdiscr p hp hdvd
    let σ₀ : K₀ →+* ℂ := K₀.val.toRingHom
    have hσ_comp : ∀ x : K₀, σ (eK.symm x) = σ₀ x := by
      intro x
      change σ.toRatAlgHom (eK.symm x) = (x : ℂ)
      have h1 : eK (eK.symm x) = x := eK.apply_symm_apply x
      exact congrArg Subtype.val h1
    obtain ⟨α₀, hadj_α₀, hα₀_fib⟩ :=
      exists_minimal_fibre_generators n K₀ σ₀ m hm hK₀_deg hdiscr₀
    let α : PermIdx → K := fun π => eK.symm (α₀ π)
    have hadj_α : IntermediateField.adjoin ℚ (Set.range α) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx₀ : eK x ∈ (⊤ : IntermediateField ℚ K₀) := trivial
      rw [← hadj_α₀] at hx₀
      have hall : ∀ w (hw : w ∈ IntermediateField.adjoin ℚ (Set.range α₀)),
          eK.symm w ∈ IntermediateField.adjoin ℚ (Set.range α) := by
        intro w hw
        induction hw using IntermediateField.adjoin_induction with
        | mem y hy =>
          obtain ⟨π, rfl⟩ := hy
          exact IntermediateField.subset_adjoin ℚ _ ⟨π, rfl⟩
        | algebraMap q =>
          rw [AlgEquiv.commutes]
          exact (IntermediateField.adjoin ℚ _).algebraMap_mem q
        | add y₁ y₂ _ _ h₁ h₂ =>
          rw [map_add]; exact add_mem h₁ h₂
        | mul y₁ y₂ _ _ h₁ h₂ =>
          rw [map_mul]; exact mul_mem h₁ h₂
        | inv y₁ _ h₁ =>
          rw [map_inv₀]; exact inv_mem h₁
      simpa using hall (eK x) hx₀
    have hα_fib : ∀ π : PermIdx,
        α π = 0 ∨ ∃ z : Fin (n + 1) → ℂ,
          MinimalFibreTuple m π z ∧
          ‖z‖ ≤ 128 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) ^ (2 * (n + 1) + 1) ∧
          σ (α π) = z 0 := by
      intro π
      rcases hα₀_fib π with h0 | ⟨z, hz, hz_norm, hz0⟩
      · left; simp [α, h0]
      · right; exact ⟨z, hz, by simpa using hz_norm, (hσ_comp (α₀ π)).trans hz0.symm⟩
    have hK_eq : IntermediateField.adjoin ℚ (Set.range fun π => (α π : Ω)) = K := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨π, rfl⟩; exact (α π).2
      · intro x hx
        have hx_top : (⟨x, hx⟩ : K) ∈ (⊤ : IntermediateField ℚ K) := trivial
        rw [← hadj_α] at hx_top
        have hall : ∀ w (hw : w ∈ IntermediateField.adjoin ℚ (Set.range α)),
            (w : Ω) ∈ IntermediateField.adjoin ℚ (Set.range fun π => (α π : Ω)) := by
          intro w hw
          induction hw using IntermediateField.adjoin_induction with
          | mem y hy =>
            obtain ⟨π, rfl⟩ := hy
            exact IntermediateField.subset_adjoin ℚ _ ⟨π, rfl⟩
          | algebraMap q => exact (IntermediateField.adjoin ℚ _).algebraMap_mem q
          | add y₁ y₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
          | mul y₁ y₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂
          | inv y₁ _ h₁ => exact inv_mem h₁
        exact hall ⟨x, hx⟩ hx_top
    refine Finset.mem_image.mpr ⟨fun π => (α π : Ω), Fintype.mem_piFinset.mpr fun π => ?_, hK_eq⟩
    rcases hα_fib π with h0 | ⟨z, hz, hz_norm, hz0⟩
    · rw [h0]; exact Finset.mem_insert_self 0 _
    · apply Finset.mem_insert_of_mem
      have hz0_int : IsIntegral ℚ (z 0) :=
        hz0 ▸ (Algebra.IsIntegral.isIntegral (α π)).map σ.toRatAlgHom
      let P := minpoly ℚ (z 0)
      let d₀ := P.natDegree
      have hL_val : 0 ≤ Real.log (128 * ((n + 1 : ℕ) : ℝ)) +
          ((2 * (n + 1) + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by
        have h128 : (1 : ℝ) ≤ 128 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
        exact add_nonneg (Real.log_nonneg h128)
          (mul_nonneg (by positivity) (Real.log_nonneg hmR))
      have hz_exp : ‖z‖ ≤ Real.exp (Real.log (128 * ((n + 1 : ℕ) : ℝ)) +
          ((2 * (n + 1) + 1 : ℕ) : ℝ) * Real.log (m : ℝ)) := by
        refine hz_norm.trans (le_of_eq ?_)
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
        rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log hm0]
      obtain ⟨hd₀_le, hcoeffs⟩ := minpoly_coeff_bounds_of_minimalFibre hz hL_val hz_exp
      have hd₀_pos : 1 ≤ d₀ := minpoly.natDegree_pos hz0_int
      choose a_int ha_eq ha_abs using fun i : Fin d₀ => hcoeffs (i : ℕ)
      have ha_bound : ∀ i : Fin d₀, |(a_int i : ℝ)| ≤ K_pref * (m : ℝ) ^ B_exp := by
        intro i
        refine (ha_abs i).trans (le_of_eq ?_)
        dsimp only [K_pref, B_exp]
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
        have hsplit : ((n + 1 : ℕ) : ℝ) *
            (Real.log (128 * ((n + 1 : ℕ) : ℝ)) +
              ((2 * (n + 1) + 1 : ℕ) : ℝ) * Real.log (m : ℝ) + 1) =
            ((n + 1 : ℕ) : ℝ) * (Real.log (128 * ((n + 1 : ℕ) : ℝ)) + 1) +
              ((n + 1) * (2 * (n + 1) + 1) : ℕ) * Real.log (m : ℝ) := by
          push_cast; ring
        rw [hsplit, Real.exp_add]
        congr 1
        rw [Real.exp_nat_mul, Real.exp_log hm0]
      have ha_rigid : RigidAt (auxPolyFamily d₀ n) (cRig d₀ n) (m * kRig d₀ n)
          (fun i => (a_int i : ℚ)) := by
        intro v hv
        have he_coeff : (fun i : Fin d₀ => (minpoly ℚ (z 0)).coeff (i : ℕ)) =
            fun i => (a_int i : ℚ) := funext ha_eq
        rw [← he_coeff] at hv
        exact minpoly_dual_rigidity d₀ n m π z hz rfl v hv
      have ha_mem_box : a_int ∈ rigidTuples d₀ := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ha_bound, ha_rigid⟩
        have hle_ceil : |(a_int i : ℝ)| ≤ (R_int : ℝ) :=
          (ha_bound i).trans (Int.le_ceil _)
        have hle_int : |a_int i| ≤ R_int := by exact_mod_cast hle_ceil
        exact Finset.mem_Icc.mpr (abs_le.mp hle_int)
      have hP_eq : P = monicPolyOfIntCoeffs a_int :=
        eq_monicPolyOfIntCoeffs_of_monic (minpoly.monic hz0_int)
          rfl a_int ha_eq
      have hmp_α : minpoly ℚ (α π : Ω) = P := by
        have h1 : minpoly ℚ (σ (α π)) = minpoly ℚ (α π) :=
          minpoly.algHom_eq σ.toRatAlgHom σ.injective (α π)
        have h2 : minpoly ℚ (α π : Ω) = minpoly ℚ (α π) :=
          minpoly.algHom_eq K.val K.val.injective (α π)
        rw [h2, ← h1, hz0]
      refine Finset.mem_biUnion.mpr ⟨d₀, Finset.mem_Icc.mpr ⟨hd₀_pos, hd₀_le⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨a_int, ha_mem_box, ?_⟩
      change minpoly ℚ (α π : Ω) = minpoly ℚ (z 0) at hmp_α
      rw [← hP_eq, Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_monic_ne_zero (minpoly.monic hz0_int))]
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, ← hmp_α, minpoly.aeval]
  let S : Set (IntermediateField ℚ Ω) :=
    {K | ∃ (hfd : FiniteDimensional ℚ K),
      Module.finrank ℚ K = n + 1 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr K _ ⟨⟩ → p ∣ m}
  have hS_fin : S.Finite := fieldImg.finite_toSet.subset fun K hK => hS_sub K hK
  refine ⟨hS_fin, ?_⟩
  have hncard : S.ncard ≤ candRoots.card ^ N_idx := by
    calc S.ncard ≤ (fieldImg : Set (IntermediateField ℚ Ω)).ncard :=
          Set.ncard_le_ncard (fun K hK => hS_sub K hK) fieldImg.finite_toSet
      _ = fieldImg.card := Set.ncard_coe_finset fieldImg
      _ ≤ tupleSet.card := Finset.card_image_le
      _ = candRoots.card ^ N_idx := by simp [tupleSet, N_idx]
  calc (S.ncard : ℝ)
      ≤ (candRoots.card : ℝ) ^ N_idx := by exact_mod_cast hncard
    _ ≤ (C_gen * (m : ℝ) ^ δ) ^ N_idx :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcand_card N_idx
    _ = C_gen ^ N_idx * ((m : ℝ) ^ δ) ^ N_idx := mul_pow _ _ _
    _ = C_gen ^ N_idx * (m : ℝ) ^ ε := by
        congr 1
        rw [← Real.rpow_natCast ((m : ℝ) ^ δ) N_idx,
          ← Real.rpow_mul (by exact_mod_cast Nat.zero_le m)]
        congr 1
        dsimp only [δ]
        exact div_mul_cancel₀ ε (by exact_mod_cast hN_idx_pos.ne')

private lemma ncard_biUnion_finset_le {α β : Type*} [DecidableEq α]
    (I : Finset α) (F : α → Set β) (hF : ∀ i ∈ I, (F i).Finite) :
    (⋃ i ∈ (I : Set α), F i).ncard ≤ ∑ i ∈ I, (F i).ncard := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    have hJ : ∀ i ∈ J, (F i).Finite := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hU_fin : (⋃ i ∈ (J : Set α), F i).Finite :=
      J.finite_toSet.biUnion fun i hi => hJ i hi
    have heq : (⋃ i ∈ (insert a J : Set α), F i) = F a ∪ ⋃ i ∈ (J : Set α), F i := by
      ext x; simp
    rw [Finset.coe_insert] at *
    have heq' : (⋃ i ∈ (insert a (J : Set α)), F i) = F a ∪ ⋃ i ∈ (J : Set α), F i := by
      ext x; simp
    rw [heq', Finset.sum_insert ha]
    exact (Set.ncard_union_le (F a) _).trans (Nat.add_le_add_left (ih hJ) _)

/-- **Qualitative Sub-Polynomial Count of Number Fields Unramified Outside `m`**:
For every degree bound `d ≥ 1` and every `ε > 0`, there exists `C > 0` (depending only on `d` and
`ε`, independent of the ambient field `Ω` and `m`) such that for every characteristic-zero field
`Ω` and every `m ≥ 1`, the set of finite-dimensional subextensions `K : IntermediateField ℚ Ω` of
degree `[K : ℚ] ≤ d` whose discriminant primes all divide `m` is finite of cardinality
`≤ C * (m : ℝ) ^ ε`. -/
theorem card_subfields_unramified_outside_le_rpow (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type*) [Field Ω] [CharZero Ω] (m : ℕ), 1 ≤ m →
      let S : Set (IntermediateField ℚ Ω) :=
        {K | ∃ (_ : FiniteDimensional ℚ K),
          Module.finrank ℚ K ≤ d ∧
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr K _ ⟨⟩ → p ∣ m}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (m : ℝ) ^ ε := by
  classical
  choose C_n hCn_pos hCn_le using fun n : ℕ => card_unramified_exact_degree_le_rpow n hε
  let C_tot : ℝ := ∑ n ∈ Finset.range d, C_n n
  have hC_tot_pos : 0 < C_tot := by
    dsimp only [C_tot]
    refine Finset.sum_pos (fun n _ => hCn_pos n) (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro Ω _ _ m hm
  let S_n : ℕ → Set (IntermediateField ℚ Ω) := fun n =>
    {K | ∃ (_ : FiniteDimensional ℚ K),
      Module.finrank ℚ K = n + 1 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr K _ ⟨⟩ → p ∣ m}
  let S : Set (IntermediateField ℚ Ω) :=
    {K | ∃ (_ : FiniteDimensional ℚ K),
      Module.finrank ℚ K ≤ d ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ @NumberField.discr K _ ⟨⟩ → p ∣ m}
  have hS_eq : S = ⋃ n ∈ (Finset.range d : Set ℕ), S_n n := by
    ext K
    simp only [S, S_n, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range]
    change (∃ (_ : FiniteDimensional ℚ K), Module.finrank ℚ K ≤ d ∧ _) ↔ _
    constructor
    · rintro ⟨hfd, hle, hdiscr⟩
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      refine ⟨Module.finrank ℚ K - 1, by omega, hfd, by omega, hdiscr⟩
    · rintro ⟨n, hn_lt, hfd, heq, hdiscr⟩
      exact ⟨hfd, by omega, hdiscr⟩
  have hfin_each : ∀ n ∈ Finset.range d, (S_n n).Finite :=
    fun n _ => (hCn_le n Ω m hm).1
  have hS_fin : S.Finite := by
    rw [hS_eq]
    exact (Finset.range d).finite_toSet.biUnion fun n hn => hfin_each n hn
  refine ⟨hS_fin, ?_⟩
  have hncard_le : S.ncard ≤ ∑ n ∈ Finset.range d, (S_n n).ncard := by
    rw [hS_eq]
    exact ncard_biUnion_finset_le (Finset.range d) S_n hfin_each
  calc (S.ncard : ℝ)
      ≤ ∑ n ∈ Finset.range d, ((S_n n).ncard : ℝ) := by exact_mod_cast hncard_le
    _ ≤ ∑ n ∈ Finset.range d, C_n n * (m : ℝ) ^ ε :=
        Finset.sum_le_sum fun n _ => (hCn_le n Ω m hm).2
    _ = C_tot * (m : ℝ) ^ ε := by rw [← Finset.sum_mul]

end UnramifiedSubfieldCount

end TruthMines.Results.PlaneCubicCampana.WeierstrassFibre
