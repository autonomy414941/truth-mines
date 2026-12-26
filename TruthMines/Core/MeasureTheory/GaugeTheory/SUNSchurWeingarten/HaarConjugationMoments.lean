/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContractionBound
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.AsymptoticGram
public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryHaar

/-! # Exact Haar conjugation moment contractions

The ordinary unitary Weingarten formula turns a genuine alternating
matrix trace network into the product of two independent permutation
trace contractions. The balanced formula is evaluated on actual Haar
SU(N) and transfers to Haar U(N) since conjugation removes scalar phase.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology
open Matrix Finset Equiv MeasureTheory Filter
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
open TraceContraction

variable {N k : ℕ}

/-- An alternating conjugation trace with arbitrary outer trace wiring. -/
def mixedPermTrace (A B : Fin k→Matrix (Fin N) (Fin N) ℂ) (U : Matrix (Fin N) (Fin N) ℂ)
    (γ : Equiv.Perm (Fin k)) : ℂ :=
  permTrace (fun t => A t*U*B t*Uᴴ) γ

private abbrev Coordinates (N k : ℕ) := MultiIndex N k × MultiIndex N k × MultiIndex N k × MultiIndex N k

private def leftWeight (A : Fin k→Matrix (Fin N) (Fin N) ℂ) (x a : MultiIndex N k) : ℂ :=
  ∏ t, A t (x t) (a t)

private def rightWeight (B : Fin k→Matrix (Fin N) (Fin N) ℂ) (b c : MultiIndex N k) : ℂ :=
  ∏ t, B t (b t) (c t)

private def balancedMono (U : Matrix (Fin N) (Fin N) ℂ) (γ : Equiv.Perm (Fin k))
    (x b c a : MultiIndex N k) : ℂ :=
  (∏ t, U (a t) (b t))*star (∏ t, U (x (γ t)) (c t))

private theorem entry_product_expand (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) (γ : Equiv.Perm (Fin k)) (x : MultiIndex N k) :
    (∏ t, (A t*U*B t*Uᴴ) (x t) (x (γ t))) =
      ∑ b : MultiIndex N k, ∑ c : MultiIndex N k, ∑ a : MultiIndex N k,
        (leftWeight A x a*rightWeight B b c)*balancedMono U γ x b c a := by
  have he (t : Fin k) : (A t*U*B t*Uᴴ) (x t) (x (γ t)) =
      ∑ c : Fin N, ∑ b : Fin N, ∑ a : Fin N,
        A t (x t) a*U a b*B t b c*star (U (x (γ t)) c) := by
    simp_rw [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  simp_rw [he,Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [leftWeight,rightWeight,balancedMono,Finset.prod_mul_distrib,star_prod]
  ring

private theorem mixedPermTrace_expand (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) (γ : Equiv.Perm (Fin k)) :
    mixedPermTrace A B U γ =
      ∑ v : Coordinates N k,
        (leftWeight A v.1 v.2.2.2*rightWeight B v.2.1 v.2.2.1)*
        balancedMono U γ v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  unfold mixedPermTrace permTrace
  simp_rw [entry_product_expand,Fintype.sum_prod_type]

private theorem continuous_balancedMono_sun (γ : Equiv.Perm (Fin k))
    (x b c a : MultiIndex N k) :
    Continuous (fun g : SUN N => balancedMono g.val γ x b c a) := by
  have h (i j : Fin N) : Continuous (fun g : SUN N => g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  unfold balancedMono
  exact (continuous_finsetProd _ (fun t _ => h (a t) (b t))).mul
    (continuous_star.comp (continuous_finsetProd _ (fun t _ => h (x (γ t)) (c t))))

private theorem blend_sum (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (γ σ τ : Equiv.Perm (Fin k)) :
    (∑ v : Coordinates N k,
      (leftWeight A v.1 v.2.2.2*rightWeight B v.2.1 v.2.2.1)*
      ((if v.2.2.2=placePerm σ (v.1∘γ) then (1:ℂ) else 0)*
        weingarten N k (σ⁻¹*τ)*
        (if v.2.1=placePerm τ v.2.2.1 then (1:ℂ) else 0))) =
      weingarten N k (σ⁻¹*τ)*permTrace A (γ*σ⁻¹)*permTrace B τ := by
  have he (b c : MultiIndex N k) : b=placePerm τ c ↔ c=placePerm τ⁻¹ b := by
    constructor
    · intro h
      rw [h]
      change c=placePermHom τ⁻¹ (placePermHom τ c)
      rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one]
      rfl
    · intro h
      rw [h]
      change b=placePermHom τ (placePermHom τ⁻¹ b)
      rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
  simp_rw [Fintype.sum_prod_type]
  have hterm (x b c a : MultiIndex N k) :
      (leftWeight A x a*rightWeight B b c)*
        ((if a=placePerm σ (x∘γ) then (1:ℂ) else 0)*weingarten N k (σ⁻¹*τ)*
          (if b=placePerm τ c then (1:ℂ) else 0)) =
      if c=placePerm τ⁻¹ b then
        (if a=placePerm σ (x∘γ) then
          (leftWeight A x a*rightWeight B b c)*weingarten N k (σ⁻¹*τ) else 0) else 0 := by
    by_cases hb : b=placePerm τ c
    · have hc := (he b c).mp hb
      rw [if_pos hb,if_pos hc]
      split_ifs <;> simp
    · have hc : c≠placePerm τ⁻¹ b := fun h => hb ((he b c).mpr h)
      rw [if_neg hb,if_neg hc]
      simp
  simp_rw [hterm,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero]
  simp_rw [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hA (x : MultiIndex N k) :
      leftWeight A x (placePerm σ (x∘γ))=∏ t, A t (x t) (x ((γ*σ⁻¹) t)) := by
    unfold leftWeight
    apply Finset.prod_congr rfl
    intro t _
    rw [placePerm_apply,Equiv.Perm.mul_apply]
    rfl
  have hB (b : MultiIndex N k) :
      rightWeight B b (placePerm τ⁻¹ b)=∏ t, B t (b t) (b (τ t)) := by
    unfold rightWeight
    simp_rw [placePerm_apply,inv_inv]
  let LA (x : MultiIndex N k) := leftWeight A x (placePerm σ (x∘γ))
  let RB (b : MultiIndex N k) := rightWeight B b (placePerm τ⁻¹ b)
  change (∑ x,∑ b, (LA x*RB b)*weingarten N k (σ⁻¹*τ))=_
  have hsumA : (∑ x,LA x)=permTrace A (γ*σ⁻¹) := by
    unfold LA permTrace
    apply Finset.sum_congr rfl
    intro x _
    exact hA x
  have hsumB : (∑ b,RB b)=permTrace B τ := by
    unfold RB permTrace
    apply Finset.sum_congr rfl
    intro b _
    exact hB b
  have hins (x : MultiIndex N k) : (∑ b,(LA x*RB b)*weingarten N k (σ⁻¹*τ)) =
      LA x*((∑ b,RB b)*weingarten N k (σ⁻¹*τ)) := by
    rw [← Finset.sum_mul,← Finset.mul_sum,mul_assoc]
  simp_rw [hins]
  rw [← Finset.sum_mul,hsumA,hsumB]
  ring

/-- Exact permutation-trace moment formula for actual independent
conjugation by a Haar special-unitary. -/
theorem mixedPermTrace_integral_sun (hN : 0<N) (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (γ : Equiv.Perm (Fin k)) :
    (∫ g : SUN N, mixedPermTrace A B g.val γ ∂sunHaar N)=
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        weingarten N k (σ⁻¹*τ)*permTrace A (γ*σ⁻¹)*permTrace B τ := by
  simp_rw [mixedPermTrace_expand]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have h (v : Coordinates N k) :
        (∫ g : SUN N, balancedMono g.val γ v.1 v.2.1 v.2.2.1 v.2.2.2 ∂sunHaar N)=
          ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
            (if v.2.2.2=placePerm σ (v.1∘γ) then (1:ℂ) else 0)*
              weingarten N k (σ⁻¹*τ)*
                (if v.2.1=placePerm τ v.2.2.1 then (1:ℂ) else 0) :=
      balanced_haar_weingarten_function hN _ _ _ _
    simp_rw [h,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    exact blend_sum A B γ σ τ
  · intro v _
    exact ((continuous_balancedMono_sun γ v.1 v.2.1 v.2.2.1 v.2.2.2).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
