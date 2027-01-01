/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveFermionHessian
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Massive Hessian remainder: exact lattice endpoint geometry and Schur bound

The double translation average permits use of column Frobenius estimates
on both factors, without assuming a row-moment estimate.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

section Geometry

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
theorem periodicSiteL1Distance_add_right (x y z : Site4D L) :
    periodicSiteL1Distance (x+z) (y+z) = periodicSiteL1Distance x y := by
  unfold periodicSiteL1Distance
  apply Finset.sum_congr rfl
  intro μ _
  simp [periodicAxisDistance,Pi.add_apply,add_sub_add_right_eq_sub]

omit [∀ μ, NeZero (L μ)] in
private theorem relativeDistance (x z : Site4D L) :
    periodicSiteL1Distance (x+z) x = periodicSiteL1Distance z 0 := by
  simpa only [add_comm x z,zero_add] using periodicSiteL1Distance_add_right z 0 x

private theorem relativeDistance_rev (x z : Site4D L) :
    periodicSiteL1Distance x (x+z) = periodicSiteL1Distance z 0 := by
  rw [periodicSiteL1Distance_symm,relativeDistance]

omit [∀ μ, NeZero (L μ)] in
private theorem shiftSite_eq_add_single (x : Site4D L) (μ : Fin 4) :
    shiftSite x μ = x+Pi.single μ 1 := by
  funext ν
  by_cases h : ν=μ
  · subst ν
    simp [shiftSite,Pi.add_apply]
  · simp [shiftSite,Pi.add_apply,Function.update_of_ne h,Pi.single_eq_of_ne h]

omit [∀ μ, NeZero (L μ)] in
private theorem relativeDistance_shift_same (x z : Site4D L) (μ : Fin 4) :
    periodicSiteL1Distance (shiftSite (x+z) μ) (shiftSite x μ) = periodicSiteL1Distance z 0 := by
  rw [shiftSite_eq_add_single,shiftSite_eq_add_single,periodicSiteL1Distance_add_right,relativeDistance]

private theorem relativeDistance_shift_two (hL : ∀ μ,4≤L μ) (x z : Site4D L) (μ ν : Fin 4) :
    periodicSiteL1Distance z 0 ≤
      periodicSiteL1Distance (shiftSite (x+z) ν) (shiftSite x μ)+2 := by
  have h₁ := (periodicSiteL1Distance_shift hL (x+z) x ν).2
  have h₂ := (periodicSiteL1Distance_shift hL x (shiftSite (x+z) ν) μ).2
  rw [relativeDistance] at h₁
  rw [periodicSiteL1Distance_symm x (shiftSite (x+z) ν),
    periodicSiteL1Distance_symm (shiftSite x μ) (shiftSite (x+z) ν)] at h₂
  omega

/-- The sharp uniform factor in the endpoint-distance comparison: the
two same-orientation terms have factor one; the opposite orientations
can require 4/3 off the diagonal. -/
def endpointDistanceFactor (μ ν : Fin 4) (e f : Bool) : ℝ :=
  if μ=ν ∨ e=f then 1 else 4/3

theorem endpointDistanceFactor_nonneg (μ ν : Fin 4) (e f : Bool) :
    0≤endpointDistanceFactor μ ν e f := by
  unfold endpointDistanceFactor
  split <;> norm_num

theorem endpointDistanceFactor_sum (μ ν : Fin 4) :
    (∑ e : Bool, ∑ f : Bool, endpointDistanceFactor μ ν e f) =
      if μ=ν then 4 else 14/3 := by
  by_cases h : μ=ν
  · norm_num [endpointDistanceFactor,h]
  · norm_num [endpointDistanceFactor,Fintype.sum_bool,h]

private theorem distance_two_product (d a b : ℕ) (ha : d≤a+1) (hb : d≤b+1) :
    (d:ℝ)^2 ≤ ((a:ℝ)+1)*((b:ℝ)+1) := by
  have ha' : (d:ℝ)≤(a:ℝ)+1 := by exact_mod_cast ha
  have hb' : (d:ℝ)≤(b:ℝ)+1 := by exact_mod_cast hb
  rw [pow_two]
  exact mul_le_mul ha' hb' (by positivity) (by positivity)

private theorem distance_opposite_product (d a : ℕ) (h : d≤a+2) :
    (d:ℝ)^2 ≤ (4/3:ℝ)*((d:ℝ)+1)*((a:ℝ)+1) := by
  by_cases hd : 2≤d
  · have hd' : (2:ℝ)≤d := by exact_mod_cast hd
    have h' : (d:ℝ)≤(a:ℝ)+2 := by exact_mod_cast h
    have hh := mul_nonneg (show 0≤(d:ℝ)+1 by positivity)
      (show 0≤(a:ℝ)+2-d by linarith)
    nlinarith [mul_nonneg (show 0≤(d:ℝ)-2 by linarith) (show 0≤(d:ℝ)+2 by positivity)]
  · have hd0 : d=0 ∨ d=1 := by omega
    rcases hd0 with rfl | rfl <;> norm_num <;> nlinarith [(show 0≤(a:ℝ) by positivity)]

/-- The literal four directed endpoint pairs for p=(x,μ), q=(x+z,ν). -/
theorem endpointDistance_ratio (hL : ∀ μ,4≤L μ) (x z : Site4D L)
    (μ ν : Fin 4) (e f : Bool) :
    (periodicSiteL1Distance z 0:ℝ)^2 ≤ endpointDistanceFactor μ ν e f *
      ((periodicSiteL1Distance
        (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e):ℝ)+1) *
      ((periodicSiteL1Distance
        (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f):ℝ)+1) := by
  have h₁ := (periodicSiteL1Distance_shift hL (x+z) x ν).2
  have h₂ := (periodicSiteL1Distance_shift hL x (x+z) μ).2
  rw [relativeDistance] at h₁
  rw [relativeDistance_rev] at h₂
  have h₃ := relativeDistance_shift_two hL x z μ ν
  cases e <;> cases f
  · simpa [endpointDistanceFactor,derivativeLinkCol,derivativeLinkRow] using
      distance_two_product _ _ _ h₁ h₂
  · by_cases hμν : μ=ν
    · subst ν
      simp [endpointDistanceFactor,derivativeLinkCol,derivativeLinkRow,relativeDistance,
        periodicSiteL1Distance_symm (shiftSite x μ) (shiftSite (x+z) μ),relativeDistance_shift_same]
      nlinarith [show 0≤(periodicSiteL1Distance z 0:ℝ) by positivity]
    · simpa [endpointDistanceFactor,derivativeLinkCol,derivativeLinkRow,hμν,relativeDistance,
        periodicSiteL1Distance_symm (shiftSite x μ) (shiftSite (x+z) ν)] using
        distance_opposite_product _ _ h₃
  · by_cases hμν : μ=ν
    · subst ν
      simp [endpointDistanceFactor,derivativeLinkCol,derivativeLinkRow,relativeDistance_rev,
        relativeDistance_shift_same]
      nlinarith [show 0≤(periodicSiteL1Distance z 0:ℝ) by positivity]
    · simpa [endpointDistanceFactor,derivativeLinkCol,derivativeLinkRow,hμν,relativeDistance_rev,
        mul_comm,mul_left_comm,mul_assoc] using distance_opposite_product _ _ h₃
  · simpa [endpointDistanceFactor,derivativeLinkCol,derivativeLinkRow,
      periodicSiteL1Distance_symm (x+z) (shiftSite x μ),
      periodicSiteL1Distance_symm x (shiftSite (x+z) ν),mul_comm] using
      distance_two_product _ _ _ h₂ h₁

omit [∀ μ, NeZero (L μ)] in
private theorem derivativeLinkRow_add (x : Site4D L) (μ : Fin 4) (e : Bool) :
    derivativeLinkRow (x,μ) e = x+(if e then Pi.single μ 1 else 0) := by
  cases e <;> simp [derivativeLinkRow,shiftSite_eq_add_single]

omit [∀ μ, NeZero (L μ)] in
private theorem derivativeLinkCol_add (x : Site4D L) (μ : Fin 4) (e : Bool) :
    derivativeLinkCol (x,μ) e = x+(if e then 0 else Pi.single μ 1) := by
  cases e <;> simp [derivativeLinkCol,shiftSite_eq_add_single]

end Geometry

section ColumnAverage

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def weightedColumn (G : Site4D L → Site4D L → ℝ) (u v : Site4D L) : ℝ :=
  ((periodicSiteL1Distance u v:ℝ)+1)*G u v

private theorem sum_shifted_col (G : Site4D L → Site4D L → ℝ) (x v a : Site4D L) :
    (∑ z : Site4D L, (weightedColumn G (x+z+a) v)^2) =
      ∑ u : Site4D L, (weightedColumn G u v)^2 := by
  exact Equiv.sum_comp ((Equiv.addLeft x).trans (Equiv.addRight a)) (fun u => (weightedColumn G u v)^2)

private theorem sum_shifted_row (G : Site4D L → Site4D L → ℝ) (x u a : Site4D L) :
    (∑ z : Site4D L, (weightedColumn G u (x+z+a))^2) =
      ∑ v : Site4D L, (weightedColumn G u v)^2 := by
  exact Equiv.sum_comp ((Equiv.addLeft x).trans (Equiv.addRight a)) (fun v => (weightedColumn G u v)^2)

private theorem product_columns_double_sum (G : Site4D L → Site4D L → ℝ)
    (I : ℝ) (hI : 0≤I)
    (hMom : ∀ v, ∑ u : Site4D L, (weightedColumn G u v)^2 ≤ I)
    (a b c d : Site4D L) :
    (∑ x : Site4D L, ∑ z : Site4D L,
      weightedColumn G (x+z+a) (x+b) * weightedColumn G (x+c) (x+z+d)) ≤
        (Fintype.card (Site4D L):ℝ)*I := by
  have hfirst : (∑ x : Site4D L, ∑ z : Site4D L, (weightedColumn G (x+z+a) (x+b))^2) ≤
      (Fintype.card (Site4D L):ℝ)*I := by
    calc
      _ = ∑ x : Site4D L, ∑ u : Site4D L, (weightedColumn G u (x+b))^2 := by
        apply Finset.sum_congr rfl; intro x _; exact sum_shifted_col G x (x+b) a
      _ ≤ ∑ x : Site4D L, I := Finset.sum_le_sum fun x _ => hMom (x+b)
      _ = _ := by simp
  have hsecond : (∑ x : Site4D L, ∑ z : Site4D L, (weightedColumn G (x+c) (x+z+d))^2) ≤
      (Fintype.card (Site4D L):ℝ)*I := by
    calc
      _ = ∑ x : Site4D L, ∑ v : Site4D L, (weightedColumn G (x+c) v)^2 := by
        apply Finset.sum_congr rfl; intro x _; exact sum_shifted_row G x (x+c) d
      _ = ∑ v : Site4D L, ∑ x : Site4D L, (weightedColumn G (x+c) v)^2 := Finset.sum_comm
      _ = ∑ v : Site4D L, ∑ u : Site4D L, (weightedColumn G u v)^2 := by
        apply Finset.sum_congr rfl; intro v _
        exact Equiv.sum_comp (Equiv.addRight c) (fun u => (weightedColumn G u v)^2)
      _ ≤ ∑ v : Site4D L, I := Finset.sum_le_sum fun v _ => hMom v
      _ = _ := by simp
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Site4D L×Site4D L))
    (fun p => weightedColumn G (p.1+p.2+a) (p.1+b))
    (fun p => weightedColumn G (p.1+c) (p.1+p.2+d))
  simp only [Fintype.sum_prod_type] at hcs
  refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hsecond)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← pow_two,Real.sq_sqrt (by positivity)]

private theorem endpoint_product_double_sum (G : Site4D L → Site4D L → ℝ)
    (I : ℝ) (hI : 0≤I)
    (hMom : ∀ v, ∑ u : Site4D L, (weightedColumn G u v)^2 ≤ I)
    (μ ν : Fin 4) (e f : Bool) :
    (∑ x : Site4D L, ∑ z : Site4D L,
      weightedColumn G (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
      weightedColumn G (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f)) ≤
        (Fintype.card (Site4D L):ℝ)*I := by
  simpa only [derivativeLinkRow_add,derivativeLinkCol_add] using
    product_columns_double_sum G I hI hMom
      (if f then 0 else Pi.single ν 1) (if e then Pi.single μ 1 else 0)
      (if e then 0 else Pi.single μ 1) (if f then Pi.single ν 1 else 0)

/-- Translation-averaged two-link Hessian kernel at a relative displacement. -/
def averagedLinkKernel (H : Link4D L → Link4D L → ℝ)
    (μ ν : Fin 4) (z : Site4D L) : ℝ :=
  (∑ x : Site4D L, H (x,μ) (x+z,ν)) / (Fintype.card (Site4D L):ℝ)

private theorem averagedLinkKernel_moment (hL : ∀ μ,4≤L μ)
    (H : Link4D L → Link4D L → ℝ) (G : Site4D L → Site4D L → ℝ)
    (hG : ∀ u v,0≤G u v) (I C : ℝ) (hI : 0≤I) (hC : 0≤C)
    (hMom : ∀ v, ∑ u : Site4D L, (weightedColumn G u v)^2 ≤ I)
    (hH : ∀ p q : Link4D L, p≠q → |H p q| ≤ C*∑ e : Bool, ∑ f : Bool,
      G (derivativeLinkCol q f) (derivativeLinkRow p e) *
        G (derivativeLinkCol p e) (derivativeLinkRow q f))
    (μ ν : Fin 4) :
    (∑ z : Site4D L, (periodicSiteL1Distance z 0:ℝ)^2*|averagedLinkKernel H μ ν z|) ≤
      C*(if μ=ν then 4 else 14/3)*I := by
  let V : ℝ := Fintype.card (Site4D L)
  have hV : 0<V := by unfold V; exact_mod_cast Fintype.card_pos
  have hpoint (x z : Site4D L) :
      (periodicSiteL1Distance z 0:ℝ)^2*|H (x,μ) (x+z,ν)| ≤
        C*∑ e : Bool, ∑ f : Bool, endpointDistanceFactor μ ν e f *
          (weightedColumn G (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
           weightedColumn G (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f)) := by
    by_cases hz : z=0
    · subst z
      simp only [periodicSiteL1Distance_self,Nat.cast_zero,zero_pow (by decide : 2≠0),zero_mul]
      exact mul_nonneg hC (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ =>
        mul_nonneg (endpointDistanceFactor_nonneg μ ν e f) (mul_nonneg
          (mul_nonneg (by positivity) (hG _ _)) (mul_nonneg (by positivity) (hG _ _))))
    · have hpq : (x,μ) ≠ (x+z,ν) := by
        intro h
        have he := congrArg Prod.fst h
        exact hz (add_left_cancel (show x+z=x+0 by simpa using he.symm))
      refine (mul_le_mul_of_nonneg_left (hH _ _ hpq) (sq_nonneg _)).trans ?_
      rw [← mul_assoc, mul_comm ((periodicSiteL1Distance z 0:ℝ)^2) C,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum; intro e _
      apply Finset.sum_le_sum; intro f _
      unfold weightedColumn
      calc
        _ ≤ (endpointDistanceFactor μ ν e f *
             ((periodicSiteL1Distance (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e):ℝ)+1) *
             ((periodicSiteL1Distance (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f):ℝ)+1)) *
             (G (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
              G (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f)) :=
          mul_le_mul_of_nonneg_right (endpointDistance_ratio hL x z μ ν e f) (mul_nonneg (hG _ _) (hG _ _))
        _ = _ := by ring
  have hsum :
      (∑ z : Site4D L, ∑ x : Site4D L, (periodicSiteL1Distance z 0:ℝ)^2*|H (x,μ) (x+z,ν)|) ≤
        C*(if μ=ν then 4 else 14/3)*(V*I) := by
    calc
      _ ≤ ∑ z : Site4D L, ∑ x : Site4D L, C*∑ e : Bool, ∑ f : Bool,
          endpointDistanceFactor μ ν e f *
          (weightedColumn G (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
           weightedColumn G (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f)) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ => hpoint x z
      _ = C*∑ e : Bool, ∑ f : Bool, endpointDistanceFactor μ ν e f *
          ∑ x : Site4D L, ∑ z : Site4D L,
          weightedColumn G (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
          weightedColumn G (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f) := by
        simp only [Finset.mul_sum]
        let T (z x : Site4D L) (e f : Bool) : ℝ := C*(endpointDistanceFactor μ ν e f*
          (weightedColumn G (derivativeLinkCol (x+z,ν) f) (derivativeLinkRow (x,μ) e) *
           weightedColumn G (derivativeLinkCol (x,μ) e) (derivativeLinkRow (x+z,ν) f)))
        change (∑ z, ∑ x, ∑ e, ∑ f, T z x e f) = ∑ e, ∑ f, ∑ x, ∑ z, T z x e f
        calc
          _ = ∑ z, ∑ e, ∑ x, ∑ f, T z x e f := by
            apply Finset.sum_congr rfl; intro z _; exact Finset.sum_comm
          _ = ∑ e, ∑ z, ∑ x, ∑ f, T z x e f := Finset.sum_comm
          _ = ∑ e, ∑ z, ∑ f, ∑ x, T z x e f := by
            apply Finset.sum_congr rfl; intro e _
            apply Finset.sum_congr rfl; intro z _; exact Finset.sum_comm
          _ = ∑ e, ∑ f, ∑ z, ∑ x, T z x e f := by
            apply Finset.sum_congr rfl; intro e _; exact Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl; intro e _
            apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
      _ ≤ C*∑ e : Bool, ∑ f : Bool, endpointDistanceFactor μ ν e f *(V*I) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_left (endpoint_product_double_sum G I hI hMom μ ν e f)
            (endpointDistanceFactor_nonneg μ ν e f)) hC
      _ = _ := by
        simp_rw [← Finset.sum_mul]
        rw [endpointDistanceFactor_sum]
        ring
  unfold averagedLinkKernel
  calc
    _ ≤ ∑ z : Site4D L, (periodicSiteL1Distance z 0:ℝ)^2 *
        ((∑ x : Site4D L, |H (x,μ) (x+z,ν)|)/V) := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [abs_div,abs_of_pos hV]
      have hn := norm_sum_le Finset.univ (fun x : Site4D L => H (x,μ) (x+z,ν))
      exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hn) hV.le
    _ = (∑ z : Site4D L, ∑ x : Site4D L,
      (periodicSiteL1Distance z 0:ℝ)^2*|H (x,μ) (x+z,ν)|)/V := by
      simp only [Finset.sum_div,Finset.mul_sum,mul_div_assoc]
    _ ≤ _ := (div_le_iff₀ hV).2 (hsum.trans_eq (by ring))

end ColumnAverage

section Cosine

private theorem unit_power_chord (u : ℂ) (hu : ‖u‖=1) (k : ℕ) :
    ‖u^k-1‖≤(k:ℝ)*‖u-1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc
      _ = ‖u^k*(u-1)+(u^k-1)‖ := by congr 1; ring
      _ ≤ ‖u^k*(u-1)‖+‖u^k-1‖ := norm_add_le _ _
      _ ≤ ‖u-1‖+(k:ℝ)*‖u-1‖ := by
        rw [norm_mul,norm_pow,hu,one_pow,one_mul]
        exact add_le_add_right ih _
      _ = _ := by push_cast; ring

private theorem root_power_chord (u : ℂ) (hu : ‖u‖=1) (N k : ℕ)
    (hk : k≤N) (hroot : u^N=1) :
    ‖u^k-1‖≤((min k (N-k):ℕ):ℝ)*‖u-1‖ := by
  have hpow : u^k*u^(N-k)=1 := by rw [← pow_add,Nat.add_sub_of_le hk,hroot]
  have hrev : ‖u^k-1‖=‖u^(N-k)-1‖ := by
    calc
      _ = ‖u^k*(1-u^(N-k))‖ := by congr 1; rw [mul_sub,mul_one,hpow]
      _ = ‖u^(N-k)-1‖ := by rw [norm_mul,norm_pow,hu,one_pow,one_mul,norm_sub_rev]
  rw [Nat.cast_min,min_mul_of_nonneg _ _ (norm_nonneg _)]
  exact le_min (unit_power_chord u hu k) (by rw [hrev]; exact unit_power_chord u hu (N-k))

private theorem unit_product_chord {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι→ℂ)
    (hu : ∀ i, ‖u i‖=1) :
    ‖(∏ i∈s,u i)-1‖≤∑ i∈s,‖u i-1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    calc
      _ = ‖u i*((∏ j∈s,u j)-1)+(u i-1)‖ := by congr 1; ring
      _ ≤ ‖u i*((∏ j∈s,u j)-1)‖+‖u i-1‖ := norm_add_le _ _
      _ ≤ ‖u i-1‖+∑ j∈s,‖u j-1‖ := by
        rw [norm_mul,hu i,one_mul,add_comm]
        exact add_le_add_right ih _

private theorem cos_chord (a : ℝ) :
    |Real.cos a-1| = ‖Complex.exp ((a:ℂ)*Complex.I)-1‖^2/2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one a))]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im,sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq a]

private theorem sin_chord_le (a : ℝ) :
    |Real.sin a| ≤ ‖Complex.exp ((a:ℂ)*Complex.I)-1‖ := by
  simpa only [Complex.sub_im,Complex.exp_ofReal_mul_I_im,Complex.one_im,sub_zero] using
    Complex.abs_im_le_norm (Complex.exp ((a:ℂ)*Complex.I)-1)

private theorem half_sin_chord (a : ℝ) :
    2*|Real.sin (a/2)|=‖Complex.exp ((a:ℂ)*Complex.I)-1‖ := by
  rw [mul_comm (a:ℂ) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The genuine torus Fourier angle using coordinate representatives. -/
def latticeHessianPhase (ω : Fin 4 → ℝ) (z : Site4D L) : ℝ :=
  ∑ μ : Fin 4, ω μ*(z μ).val

private theorem axis_chord_le (ω : Fin 4→ℝ)
    (hroot : ∀ μ, Complex.exp ((ω μ:ℂ)*Complex.I)^L μ=1)
    (z : Site4D L) (μ : Fin 4) :
    ‖Complex.exp (((ω μ * (z μ).val:ℝ):ℂ)*Complex.I)-1‖ ≤
      (periodicAxisDistance z 0 μ:ℝ)*‖Complex.exp ((ω μ:ℂ)*Complex.I)-1‖ := by
  have he : Complex.exp (((ω μ*(z μ).val:ℝ):ℂ)*Complex.I) =
      Complex.exp ((ω μ:ℂ)*Complex.I)^(z μ).val := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  simpa [periodicAxisDistance] using root_power_chord (Complex.exp ((ω μ:ℂ)*Complex.I))
    (Complex.norm_exp_ofReal_mul_I _) (L μ) (z μ).val (ZMod.val_lt _).le (hroot μ)

private theorem chord_le_sqrt_momentum (ω : Fin 4→ℝ) (μ : Fin 4) :
    ‖Complex.exp ((ω μ:ℂ)*Complex.I)-1‖ ≤
      Real.sqrt (∑ ν : Fin 4, ‖Complex.exp ((ω ν:ℂ)*Complex.I)-1‖^2) := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
  exact Finset.single_le_sum (f := fun ν : Fin 4 => ‖Complex.exp ((ω ν:ℂ)*Complex.I)-1‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)

private theorem lattice_chord_le (ω : Fin 4→ℝ)
    (hroot : ∀ μ, Complex.exp ((ω μ:ℂ)*Complex.I)^L μ=1) (z : Site4D L) :
    ‖Complex.exp ((latticeHessianPhase ω z:ℂ)*Complex.I)-1‖ ≤
      (periodicSiteL1Distance z 0:ℝ)*
        Real.sqrt (∑ μ : Fin 4, ‖Complex.exp ((ω μ:ℂ)*Complex.I)-1‖^2) := by
  have he : Complex.exp ((latticeHessianPhase ω z:ℂ)*Complex.I) =
      ∏ μ : Fin 4, Complex.exp (((ω μ * (z μ).val:ℝ):ℂ)*Complex.I) := by
    unfold latticeHessianPhase
    push_cast
    rw [Finset.sum_mul,Complex.exp_sum]
  rw [he]
  refine (unit_product_chord Finset.univ _ (fun _ => Complex.norm_exp_ofReal_mul_I _)).trans ?_
  refine (Finset.sum_le_sum fun μ _ => axis_chord_le ω hroot z μ).trans ?_
  calc
    _ ≤ ∑ μ : Fin 4, (periodicAxisDistance z 0 μ:ℝ) *
      Real.sqrt (∑ ν : Fin 4, ‖Complex.exp ((ω ν:ℂ)*Complex.I)-1‖^2) :=
        Finset.sum_le_sum fun μ _ =>
          mul_le_mul_of_nonneg_left (chord_le_sqrt_momentum ω μ) (by positivity)
    _ = _ := by rw [← Finset.sum_mul,periodicSiteL1Distance,Nat.cast_sum]

private theorem half_link_sin_le (ω : Fin 4→ℝ) (μ ν : Fin 4) :
    |Real.sin ((ω μ-ω ν)/2)| ≤
      Real.sqrt (∑ ρ : Fin 4, ‖Complex.exp ((ω ρ:ℂ)*Complex.I)-1‖^2) := by
  rw [show (ω μ-ω ν)/2=ω μ/2-ω ν/2 by ring,Real.sin_sub]
  calc
    _ ≤ |Real.sin (ω μ/2)*Real.cos (ω ν/2)| + |Real.cos (ω μ/2)*Real.sin (ω ν/2)| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (Real.sin (ω μ/2)*Real.cos (ω ν/2)) (0:ℝ) (Real.cos (ω μ/2)*Real.sin (ω ν/2))
    _ ≤ |Real.sin (ω μ/2)|+|Real.sin (ω ν/2)| := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
    _ ≤ _ := by
      have h₁ := chord_le_sqrt_momentum ω μ
      have h₂ := chord_le_sqrt_momentum ω ν
      rw [← half_sin_chord] at h₁ h₂
      linarith

/-- Exact cosine remainder estimate, with the reviewed diagonal factor
1/2 and off-diagonal factor 3/2. No small-angle approximation. -/
theorem latticeCosine_remainder_bound (ω : Fin 4→ℝ)
    (hroot : ∀ μ, Complex.exp ((ω μ:ℂ)*Complex.I)^L μ=1)
    (μ ν : Fin 4) (z : Site4D L) :
    |Real.cos (latticeHessianPhase ω z+(ω μ-ω ν)/2)-Real.cos ((ω μ-ω ν)/2)| ≤
      (if μ=ν then (1/2:ℝ) else 3/2) *
        (periodicSiteL1Distance z 0:ℝ)^2 *
        ∑ ρ : Fin 4, ‖Complex.exp ((ω ρ:ℂ)*Complex.I)-1‖^2 := by
  let d : ℝ := periodicSiteL1Distance z 0
  let M : ℝ := ∑ ρ : Fin 4, ‖Complex.exp ((ω ρ:ℂ)*Complex.I)-1‖^2
  have hd : 0≤d := by positivity
  have hM : 0≤M := by positivity
  have hch : ‖Complex.exp ((latticeHessianPhase ω z:ℂ)*Complex.I)-1‖ ≤ d*Real.sqrt M :=
    lattice_chord_le ω hroot z
  have hc : |Real.cos (latticeHessianPhase ω z)-1|≤d^2*M/2 := by
    rw [cos_chord]
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (Real.sqrt_nonneg _))).2 hch
    rw [mul_pow,Real.sq_sqrt hM] at hh
    linarith
  by_cases he : μ=ν
  · subst ν
    simpa [d,M,mul_comm,mul_assoc,mul_left_comm,div_eq_mul_inv] using hc
  · by_cases hz : z=0
    · subst z
      simp [latticeHessianPhase,he]
    · have hd1 : 1≤d := by
        unfold d
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hz ((periodicSiteL1Distance_eq_zero_iff z 0).mp h))
      have hs := (sin_chord_le (latticeHessianPhase ω z)).trans hch
      have hb := half_link_sin_le ω μ ν
      have hp : |Real.sin (latticeHessianPhase ω z)| * |Real.sin ((ω μ-ω ν)/2)|≤d^2*M := by
        calc
          _ ≤ (d*Real.sqrt M)*Real.sqrt M :=
            mul_le_mul hs hb (abs_nonneg _) (mul_nonneg hd (Real.sqrt_nonneg _))
          _ = d*M := by rw [mul_assoc,← pow_two,Real.sq_sqrt hM]
          _ ≤ d^2*M := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]) hM
      rw [ite_eq_right he,Real.cos_add]
      have ha : Real.cos (latticeHessianPhase ω z)*Real.cos ((ω μ-ω ν)/2) -
          Real.sin (latticeHessianPhase ω z)*Real.sin ((ω μ-ω ν)/2) - Real.cos ((ω μ-ω ν)/2) =
        (Real.cos (latticeHessianPhase ω z)-1)*Real.cos ((ω μ-ω ν)/2) -
          Real.sin (latticeHessianPhase ω z)*Real.sin ((ω μ-ω ν)/2) := by ring
      rw [ha]
      calc
        _ ≤ |(Real.cos (latticeHessianPhase ω z)-1)*Real.cos ((ω μ-ω ν)/2)| +
            |Real.sin (latticeHessianPhase ω z)*Real.sin ((ω μ-ω ν)/2)| := by
          simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le ((Real.cos (latticeHessianPhase ω z)-1)*Real.cos ((ω μ-ω ν)/2)) (0:ℝ) (Real.sin (latticeHessianPhase ω z)*Real.sin ((ω μ-ω ν)/2))
        _ ≤ |Real.cos (latticeHessianPhase ω z)-1|+d^2*M := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hp
        _ ≤ d^2*M/2+d^2*M := add_le_add_left hc _
        _ = _ := by unfold d M; ring

/-- The root condition follows directly from the native finite character. -/
theorem lattice_root_of_character (q : Site4D L) (ω : Fin 4→ℝ)
    (hChar : ∀ μ, Complex.exp ((ω μ:ℂ)*Complex.I)=ZMod.stdAddChar (q μ)) :
    ∀ μ, Complex.exp ((ω μ:ℂ)*Complex.I)^L μ=1 := by
  intro μ
  rw [hChar,← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

end Cosine

section Schur

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Actual discrete cosine remainder; the z=0 term vanishes identically. -/
def latticeCosineRemainder (K : Fin 4→Fin 4→Site4D L→ℝ) (ω : Fin 4→ℝ)
    (μ ν : Fin 4) : ℝ :=
  ∑ z : Site4D L, K μ ν z *
    (Real.cos (latticeHessianPhase ω z+(ω μ-ω ν)/2)-Real.cos ((ω μ-ω ν)/2))

/-- The exact 23/4 row constant (four endpoint pairs have been counted
in the factor 4*C). This form can also be applied to an expected kernel
once the same moment bound is integrated. -/
theorem latticeCosineRemainder_row_le (K : Fin 4→Fin 4→Site4D L→ℝ)
    (I C : ℝ)
    (hMom : ∀ μ ν, ∑ z : Site4D L, (periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z| ≤
      C*(if μ=ν then 4 else 14/3)*I)
    (ω : Fin 4→ℝ) (hroot : ∀ μ, Complex.exp ((ω μ:ℂ)*Complex.I)^L μ=1)
    (μ : Fin 4) :
    (∑ ν : Fin 4, |latticeCosineRemainder K ω μ ν|) ≤
      (23/4:ℝ)*(4*C)*I*∑ ρ : Fin 4, ‖Complex.exp ((ω ρ:ℂ)*Complex.I)-1‖^2 := by
  let M : ℝ := ∑ ρ : Fin 4, ‖Complex.exp ((ω ρ:ℂ)*Complex.I)-1‖^2
  have hM : 0≤M := by positivity
  have hterm (ν : Fin 4) :
      |latticeCosineRemainder K ω μ ν| ≤
        C*I*M*(if μ=ν then 2 else 7) := by
    let a : ℝ := if μ=ν then 1/2 else 3/2
    have ha : 0≤a := by unfold a; split <;> norm_num
    unfold latticeCosineRemainder
    calc
      _ ≤ ∑ z : Site4D L, |K μ ν z *
          (Real.cos (latticeHessianPhase ω z+(ω μ-ω ν)/2)-Real.cos ((ω μ-ω ν)/2))| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun z : Site4D L =>
          K μ ν z*(Real.cos (latticeHessianPhase ω z+(ω μ-ω ν)/2)-Real.cos ((ω μ-ω ν)/2)))
      _ ≤ ∑ z : Site4D L, |K μ ν z| * (a*(periodicSiteL1Distance z 0:ℝ)^2*M) := by
        apply Finset.sum_le_sum; intro z _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (latticeCosine_remainder_bound ω hroot μ ν z) (abs_nonneg _)
      _ = (a*M)*∑ z : Site4D L, (periodicSiteL1Distance z 0:ℝ)^2*|K μ ν z| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z _; ring
      _ ≤ (a*M)*(C*(if μ=ν then 4 else 14/3)*I) :=
        mul_le_mul_of_nonneg_left (hMom μ ν) (mul_nonneg ha hM)
      _ = _ := by unfold a; split <;> simp_all <;> ring
  calc
    _ ≤ ∑ ν : Fin 4, C*I*M*(if μ=ν then 2 else 7) := Finset.sum_le_sum fun ν _ => hterm ν
    _ = _ := by
      rw [← Finset.mul_sum]
      have hsum : (∑ ν : Fin 4, if μ=ν then (2:ℝ) else 7)=23 := by
        fin_cases μ <;> norm_num [Fin.sum_univ_four]
      rw [hsum]
      change C*I*M*23=(23/4:ℝ)*(4*C)*I*M
      ring

theorem wilsonAveragedHessian_moment_le (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ)
    (κ κmax : ℝ) (hκ : |κ|≤κmax) (hκmax : κmax<1/8)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L) (μ ν : Fin 4) :
    (∑ z : Site4D L, (periodicSiteL1Distance z 0:ℝ)^2 *
      |averagedLinkKernel (wilsonLinkHessian κ Nf θ) μ ν z|) ≤
        (2*(Nf:ℝ))*(2*κmax)^2*(if μ=ν then 4 else 14/3)*
          (16*(1+8*κmax)^2/(1-8*κmax)^4) := by
  let S := (wilsonDiracMatrix L κ 1 θ)⁻¹
  let G := wilsonSiteBlockFrobenius S
  let I : ℝ := 16*(1+8*κmax)^2/(1-8*κmax)^4
  let C : ℝ := (2*(Nf:ℝ))*(2*κmax)^2
  have hG (u v : Site4D L) : 0≤G u v := Real.sqrt_nonneg _
  have hκ0 : 0≤κmax := (abs_nonneg _).trans hκ
  have hI : 0≤I := by positivity
  have hC : 0≤C := by positivity
  have hMom (v : Site4D L) : (∑ u : Site4D L, (weightedColumn G u v)^2) ≤ I := by
    simp only [weightedColumn,mul_pow,G,wilsonSiteBlockFrobenius_sq,add_comm]
    exact wilsonColumnWeightedMoment_le hL hEven κ κmax hκ hκmax θ v
  have hH (p q : Link4D L) (hpq : p≠q) : |wilsonLinkHessian κ Nf θ p q| ≤
      C*∑ e : Bool, ∑ f : Bool, G (derivativeLinkCol q f) (derivativeLinkRow p e) *
        G (derivativeLinkCol p e) (derivativeLinkRow q f) := by
    refine (wilsonLinkHessian_distinct_bound κ (hκ.trans_lt hκmax) Nf θ p q hpq).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ =>
      mul_nonneg (hG _ _) (hG _ _))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 (by linarith)
  exact averagedLinkKernel_moment hL _ G hG I C hI hC hMom hH μ ν

theorem staggeredAveragedHessian_moment_le (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ)
    (m mmin : ℝ) (hmmin : 0<mmin) (hm : mmin≤m)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L) (μ ν : Fin 4) :
    (∑ z : Site4D L, (periodicSiteL1Distance z 0:ℝ)^2 *
      |averagedLinkKernel (staggeredLinkHessian m Nf θ) μ ν z|) ≤
       (Nf:ℝ)/4*(if μ=ν then 4 else 14/3)*(4*(mmin+8)^2/mmin^4) := by
  let S := (staggeredDiracMatrix L m 1 θ)⁻¹
  let G := fun u v => ‖S u v‖
  let I : ℝ := 4*(mmin+8)^2/mmin^4
  let C : ℝ := (Nf:ℝ)/4
  have hG (u v : Site4D L) : 0≤G u v := norm_nonneg _
  have hMom (v : Site4D L) : (∑ u : Site4D L, (weightedColumn G u v)^2) ≤ I := by
    simp only [weightedColumn,mul_pow,G,add_comm]
    exact staggeredColumnWeightedMoment_le hL hEven m mmin hmmin hm θ v
  exact averagedLinkKernel_moment hL _ G hG I C (by positivity) (by positivity) hMom
    (fun p q hpq => staggeredLinkHessian_distinct_bound hEven m (hmmin.trans_le hm) Nf θ p q hpq) μ ν

/-- Pointwise uniform massive Wilson Schur remainder estimate in the exact
normalization of the frozen vacuum-polarization constant. -/
theorem wilsonAveragedHessianSchur_le (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ)
    (κ κmax : ℝ) (hκ : |κ|≤κmax) (hκmax : κmax<1/8)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L)
    (ω : Fin 4→ℝ) (hroot : ∀ μ, Complex.exp ((ω μ:ℂ)*Complex.I)^L μ=1)
    (μ : Fin 4) :
    (∑ ν : Fin 4, |latticeCosineRemainder (averagedLinkKernel (wilsonLinkHessian κ Nf θ)) ω μ ν|) ≤
      wilsonInfraredVacuumPolarizationConst Nf κmax *
        ∑ ρ : Fin 4, ‖Complex.exp ((ω ρ:ℂ)*Complex.I)-1‖^2 := by
  have h := latticeCosineRemainder_row_le (averagedLinkKernel (wilsonLinkHessian κ Nf θ))
    (16*(1+8*κmax)^2/(1-8*κmax)^4) ((2*(Nf:ℝ))*(2*κmax)^2)
    (wilsonAveragedHessian_moment_le hL hEven κ κmax hκ hκmax Nf θ)
    ω hroot μ
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold wilsonInfraredVacuumPolarizationConst
  have he : (23/4:ℝ)*(4*((2*(Nf:ℝ))*(2*κmax)^2))*(16*(1+8*κmax)^2/(1-8*κmax)^4) =
      46*((8*κmax)^2*(1+8*κmax)^2/(1-8*κmax)^4*(Nf:ℝ)) := by ring
  rw [he]
  calc
    _ ≤ 96*((8*κmax)^2*(1+8*κmax)^2/(1-8*κmax)^4*(Nf:ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

theorem staggeredAveragedHessianSchur_le (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ)
    (m mmin : ℝ) (hmmin : 0<mmin) (hm : mmin≤m)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L)
    (ω : Fin 4→ℝ) (hroot : ∀ μ, Complex.exp ((ω μ:ℂ)*Complex.I)^L μ=1)
    (μ : Fin 4) :
    (∑ ν : Fin 4, |latticeCosineRemainder (averagedLinkKernel (staggeredLinkHessian m Nf θ)) ω μ ν|) ≤
      staggeredInfraredVacuumPolarizationConst Nf mmin *
        ∑ ρ : Fin 4, ‖Complex.exp ((ω ρ:ℂ)*Complex.I)-1‖^2 := by
  have h := latticeCosineRemainder_row_le (averagedLinkKernel (staggeredLinkHessian m Nf θ))
    (4*(mmin+8)^2/mmin^4) ((Nf:ℝ)/4)
    (staggeredAveragedHessian_moment_le hL hEven m mmin hmmin hm Nf θ)
    ω hroot μ
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold staggeredInfraredVacuumPolarizationConst
  have he : (23/4:ℝ)*(4*((Nf:ℝ)/4))*(4*(mmin+8)^2/mmin^4) =
      23*((mmin+8)^2/mmin^4*(Nf:ℝ)) := by ring
  rw [he]
  calc
    _ ≤ 24*((mmin+8)^2/mmin^4*(Nf:ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end Schur

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
