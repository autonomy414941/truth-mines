/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.AlternatingWords
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order

/-! # Coefficientwise expectations and genuinely free formal series

The arguments are native PowerSeries over the actual noncommutative algebra. The ordinary free independence predicate implies vanishing of coefficientwise centered alternating series words. The geometric inverse has the exact finite coefficient expansion from the native unit inverse.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open scoped BigOperators
open Finset PowerSeries
open scoped BigOperators
noncomputable section
namespace TruthMines.Core.Probability.FreeProbability.STransform
variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*}

def seriesState (φ : A→ₗ[ℂ] ℂ) : A⟦X⟧→ₗ[ℂ] ℂ⟦X⟧ where
  toFun p := PowerSeries.mk (fun n=>φ (PowerSeries.coeff n p))
  map_add' f g := by ext n; simp [PowerSeries.coeff_mk,map_add]
  map_smul' c f := by ext n; simp [PowerSeries.coeff_mk,PowerSeries.coeff_smul]

@[simp] theorem seriesState_coeff (φ : A→ₗ[ℂ] ℂ) (p : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (seriesState φ p)=φ (PowerSeries.coeff n p) := by
  change PowerSeries.coeff n (PowerSeries.mk (fun n=>φ (PowerSeries.coeff n p)))=_
  exact PowerSeries.coeff_mk _ _

def scalarSeries (A : Type*) [Ring A] [Algebra ℂ A] : ℂ⟦X⟧→+*A⟦X⟧ :=
  PowerSeries.map (algebraMap ℂ A)

@[simp] theorem scalarSeries_coeff (p : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (scalarSeries A p)=algebraMap ℂ A (PowerSeries.coeff n p) :=
  PowerSeries.coeff_map ..

theorem scalarSeries_commute (p : ℂ⟦X⟧) (q : A⟦X⟧) :
    Commute (scalarSeries A p) q := by
  change scalarSeries A p*q=q*scalarSeries A p
  ext n
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,← Finset.Nat.sum_antidiagonal_swap]
  apply sum_congr rfl
  intro ij _
  simp only [scalarSeries_coeff]
  exact Algebra.commutes _ _

theorem seriesState_scalar_mul (φ : A→ₗ[ℂ] ℂ) (p : ℂ⟦X⟧) (q : A⟦X⟧) :
    seriesState φ (scalarSeries A p*q)=p*seriesState φ q := by
  ext n
  simp only [seriesState_coeff,PowerSeries.coeff_mul,map_sum,scalarSeries_coeff,
    ← Algebra.smul_def,LinearMap.map_smul,smul_eq_mul]

theorem seriesState_one (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) : seriesState φ 1=1 := by
  ext n
  cases n <;> simp [hφ]

def seriesShift {R : Type*} [Semiring R] (p : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (fun n=>PowerSeries.coeff (n+1) p)

theorem X_mul_shift {R : Type*} [Semiring R] (p : R⟦X⟧) (h : p.constantCoeff=0) :
    X*seriesShift p=p := by
  conv_rhs => rw [PowerSeries.eq_X_mul_shift_add_const p]
  simp [seriesShift,h]

theorem seriesState_shift (φ : A→ₗ[ℂ] ℂ) (p : A⟦X⟧) :
    seriesState φ (seriesShift p)=seriesShift (seriesState φ p) := by
  ext n
  simp [seriesShift,PowerSeries.coeff_mk]

-- A series with zero constant term has the usual two-sided geometric inverse.
def geomInv {R : Type*} [Ring R] (p : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.invOfUnit (1-p) 1

theorem geomInv_left {R : Type*} [Ring R] (p : R⟦X⟧) (hp : p.constantCoeff=0) :
    (1-p)*geomInv p=1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp [hp])

theorem geomInv_right {R : Type*} [Ring R] (p : R⟦X⟧) (hp : p.constantCoeff=0) :
    geomInv p*(1-p)=1 :=
  PowerSeries.invOfUnit_mul _ _ (by simp [hp])

theorem geomInv_constant {R : Type*} [Ring R] (p : R⟦X⟧) :
    (geomInv p).constantCoeff=1 := by simp [geomInv,PowerSeries.constantCoeff_invOfUnit]

theorem geomInv_trunc {R : Type*} [Ring R] (p : R⟦X⟧) (hp : p.constantCoeff=0) (n : ℕ) :
    geomInv p=(∑ k∈range n,p^k)+p^n*geomInv p := by
  have h := geomInv_left p hp
  have hRec : geomInv p=1+p*geomInv p := by
    rw [sub_mul,one_mul] at h
    exact eq_add_of_sub_eq h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    calc
      geomInv p = (∑ k∈range n,p^k)+p^n*geomInv p := ih
      _ = _ := by nth_rw 1 [hRec]; rw [mul_add,mul_one,mul_assoc,add_assoc]

theorem geomInv_coeff {R : Type*} [Ring R] (p : R⟦X⟧) (hp : p.constantCoeff=0) (n : ℕ) :
    PowerSeries.coeff n (geomInv p)=∑ k∈range (n+1),PowerSeries.coeff n (p^k) := by
  rw [geomInv_trunc p hp (n+1),map_add,map_sum]
  have h₁ := PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n+1) hp
  have h₂ := PowerSeries.le_order_mul (p^(n+1)) (geomInv p)
  have h₃ : (n:ℕ∞)<(p^(n+1)*geomInv p).order := by
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) (h₁.trans ((le_add_of_nonneg_right bot_le).trans h₂))
  rw [PowerSeries.coeff_of_lt_order _ h₃,add_zero]


def CoefficientChoice (p : ι×A⟦X⟧) (x : ι×A) : Prop :=
  p.1=x.1 ∧ ∃ n : ℕ,x.2=PowerSeries.coeff n p.2

theorem annihilates_coefficient_word (φ : A→ₗ[ℂ] ℂ) (w : List (ι×A⟦X⟧))
    (h : ∀ v : List (ι×A),List.Forall₂ CoefficientChoice w v→φ (v.map Prod.snd).prod=0)
    (n : ℕ) : φ (PowerSeries.coeff n (w.map Prod.snd).prod)=0 := by
  induction w generalizing φ n with
  | nil =>
    have h1 : φ 1=0 := h [] .nil
    cases n <;> simp [h1]
  | cons p w ih =>
    rw [List.map_cons,List.prod_cons,PowerSeries.coeff_mul,map_sum]
    apply sum_eq_zero
    intro ij _
    let ψ := φ.comp (LinearMap.mulLeft ℂ (PowerSeries.coeff ij.1 p.2))
    change ψ (PowerSeries.coeff ij.2 (w.map Prod.snd).prod)=0
    apply ih ψ
    intro v hv
    let x : ι×A := (p.1,PowerSeries.coeff ij.1 p.2)
    exact h (x::v) (.cons ⟨rfl,ij.1,rfl⟩ hv)

private theorem coefficientChoice_mem {w : List (ι×A⟦X⟧)} {v : List (ι×A)}
    (h : List.Forall₂ CoefficientChoice w v) (x : ι×A) (hx : x∈v) :
    ∃ p∈w,CoefficientChoice p x := by
  induction h with
  | nil => simp at hx
  | cons hp ht ih =>
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ⟨_,List.mem_cons_self, hp⟩
    · obtain ⟨p,hp,hc⟩ := ih hm
      exact ⟨p,List.mem_cons_of_mem _ hp,hc⟩

theorem series_alternating_centered_zero (φ : A→ₗ[ℂ] ℂ) (S : ι→Subalgebra ℂ A)
    (hF : FreelyIndependent φ S) (w : List (ι×A⟦X⟧)) (hne : w≠[])
    (hchain : w.IsChain (fun p q=>p.1≠q.1))
    (hmem : ∀ p∈w,∀ n,PowerSeries.coeff n p.2∈S p.1)
    (hz : ∀ p∈w,seriesState φ p.2=0) :
    seriesState φ (w.map Prod.snd).prod=0 := by
  ext n
  rw [seriesState_coeff,map_zero]
  apply annihilates_coefficient_word
  intro v hv
  have ht : w.map Prod.fst=v.map Prod.fst := by
    rw [← List.forall₂_eq_eq_eq,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    exact hv.imp (fun _ _ h=>h.1)
  apply hF v
  · intro e
    apply hne
    apply List.length_eq_zero_iff.mp
    rw [hv.length_eq,e]
    rfl
  · have hh := (List.isChain_map Prod.fst).mpr hchain
    rw [ht] at hh
    exact (List.isChain_map Prod.fst).mp hh
  · intro x hx
    obtain ⟨p,hp,hcolor,k,hxk⟩ := coefficientChoice_mem hv x hx
    rw [← hcolor,hxk]
    exact hmem p hp k
  · intro x hx
    obtain ⟨p,hp,_,k,hxk⟩ := coefficientChoice_mem hv x hx
    rw [hxk,← seriesState_coeff,hz p hp,map_zero]

end TruthMines.Core.Probability.FreeProbability.STransform
