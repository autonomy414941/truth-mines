module

public import TruthMines.Results.SharpBias.Powers
import Mathlib.Data.Sym.Card

/-! A finite grid bound with coefficients in a subspace U. The q-th
powers of the generating functions can be reduced modulo relations on U. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset Submodule
open scoped Pointwise

noncomputable section
variable {K A L : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype L]

def term (z : L → A) (d : L → ℕ) := ∏ l, z l ^ d l

def box (z : L → A) (q : ℕ) (U : Submodule K A) : Submodule K A :=
  lin K (fun e : L → Fin q => term z fun l => (e l).val) * U

variable {z : L → A} {q : ℕ} {U W : Submodule K A}

omit [Fintype L] in
theorem stretch {x : A}
    (h : ∀ i, ∀ u ∈ U, x * (z i * u) ∈ W) {v : A} (hv : v ∈ lin K z * U) :
    x * v ∈ W := by
  refine Submodule.mul_induction_on hv ?_ ?_
  · intro a ha u hu
    induction ha using Submodule.span_induction with
    | mem _ he => obtain ⟨i,rfl⟩ := he; exact h i _ hu
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, mul_add]; exact W.add_mem ha hb
    | smul a b _ hb => rw [smul_mul_assoc, mul_smul_comm]; exact W.smul_mem a hb
  · intro a b ha hb; rw [mul_add]; exact W.add_mem ha hb

private theorem bump [DecidableEq L] (z : L → A) (d : L → ℕ) (i : L) (n : ℕ) :
    term z (fun l => d l + if l = i then n else 0) = term z d * z i ^ n := by
  simp only [term, pow_add, prod_mul_distrib]
  congr 1
  have hh : ∀ l, z l ^ (if l = i then n else 0) = if l = i then z l ^ n else 1 := by
    intro l; split <;> simp
  simp_rw [hh]
  rw [prod_ite_eq']
  simp

theorem in_box (hq : 1 < q) (h : ∀ i, ∀ u ∈ U, z i ^ q * u ∈ lin K z * U)
    (d : L → ℕ) {u : A} (hu : u ∈ U) : term z d * u ∈ box z q U := by
  classical
  by_cases hd : ∀ l, d l < q
  · exact mul_mem_mul (lin_mem _ (fun l => (⟨d l, hd l⟩ : Fin q))) hu
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  let e := fun l => d l - if l = i then q else 0
  have he : d = fun l => e l + if l = i then q else 0 := by
    funext l
    by_cases hli : l = i <;> simp [e, hli, hi]
  have hw : (∑ l, d l) = (∑ l, e l) + q := by
    conv => lhs; rw [he]
    simp [sum_add_distrib]
  rw [he, bump, mul_assoc]
  apply stretch _ (h i _ hu)
  intro j v hv
  rw [← mul_assoc, ← pow_one (z j), ← bump]
  exact in_box hq h _ hv
termination_by ∑ l, d l
decreasing_by
  classical
  rw [sum_add_distrib]
  have h1 : (∑ l : L, if l = j then 1 else 0 : ℕ) = 1 := by
    simp
  convert (show (∑ l, e l) + 1 < ∑ l, d l by omega) using 2

theorem box_mem (hq : 0 < q) (z : L → A) : U ≤ box z q U := by
  intro u hu
  have h := mul_mem_mul
    (lin_mem (K := K) (fun e : L → Fin q => term z fun l => (e l).val) (fun _ => ⟨0,hq⟩)) hu
  simpa [box, term] using h

def acts (W : Submodule K A) : Subalgebra K A where
  carrier := {x | ∀ w ∈ W, x * w ∈ W}
  add_mem' ha hb w hw := by rw [add_mul]; exact W.add_mem (ha w hw) (hb w hw)
  mul_mem' ha hb w hw := by rw [mul_assoc]; exact ha _ (hb w hw)
  zero_mem' := by simp
  one_mem' := by simp
  algebraMap_mem' r w hw := by rw [← Algebra.smul_def]; exact W.smul_mem r hw

theorem acts_box (hq : 1 < q) (h : ∀ i, ∀ u ∈ U, z i ^ q * u ∈ lin K z * U)
    {x : A} (hx : ∀ u ∈ U, x * u ∈ lin K z * U) : x ∈ acts (box z q U) := by
  classical
  intro v hv
  apply stretch _ hv
  intro d u hu
  rw [mul_left_comm]
  apply stretch _ (hx u hu)
  intro j w hw
  rw [← mul_assoc, ← pow_one (z j), ← bump]
  exact in_box hq h _ hw

theorem box_bound {J : Type*} [Fintype J] (z : L → A) (q : ℕ) (y : J → A) (k : ℕ) :
    ∃ (B : Submodule K A), Module.Finite K B ∧ box z q (lin K y ^ k) ≤ B ∧
      Module.finrank K B ≤ q ^ Fintype.card L * (Fintype.card J + k - 1).choose k := by
  classical
  let f := fun p : (L → Fin q) × Sym J k =>
    (term z fun l => (p.1 l).val) * symprod y p.2
  refine ⟨lin K f, Module.Finite.span_of_finite K (Set.finite_range f), ?_, ?_⟩
  · let V := lin K (fun p : Sym J k => symprod y p)
    have h : box z q (lin K y ^ k) ≤ box z q V :=
      mul_le.mpr fun _ h₁ _ h₂ => mul_mem_mul h₁ (powers_le K y _ h₂)
    refine h.trans ?_
    unfold box V lin
    rw [span_mul_span, span_le]
    intro a ha
    obtain ⟨_, ⟨d,rfl⟩, _, ⟨p,rfl⟩, rfl⟩ := Set.mem_mul.mp ha
    exact subset_span ⟨(d,p),rfl⟩
  · have h := finrank_range_le_card (R := K) f
    simpa [lin, Set.finrank, Fintype.card_fun, Sym.card_sym_eq_choose] using! h

end
end TruthMines.Results.SharpBias
