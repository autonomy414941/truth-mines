module

public import TruthMines.Results.StabilizerBarrier.Functional

/-!
# Compression to the three copies in spectral coordinates
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {ρ ν : Type} [Fintype ρ] [Fintype ν] {l m k g : ℕ}

def row (a : Fin 3) : Vec (Sector ρ ν) →ₗ[ℂ] Vec ρ where
  toFun x := WithLp.toLp 2 fun i => x (.inl (a,i))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def col (a : Fin 3) : Vec ρ →ₗ[ℂ] Vec (Sector ρ ν) where
  toFun x := copy a x
  map_add' x y := by
    ext p
    cases p with
    | inl p => by_cases hp : p.1 = a <;> simp [copy,hp]
    | inr p => simp [copy]
  map_smul' c x := by
    ext p
    cases p with
    | inl p => by_cases hp : p.1 = a <;> simp [copy,hp]
    | inr p => simp [copy]

def exterior : Vec (Sector ρ ν) →ₗ[ℂ] (ν → ℂ) where
  toFun x := fun i => x (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inside (x : Vec (Sector ρ ν)) : Vec (Sector ρ ν) :=
  ∑ a : Fin 3, copy a (row a x)

@[simp] theorem row_apply (a : Fin 3) (x : Vec (Sector ρ ν)) (i : ρ) :
    row a x i = x (.inl (a,i)) := rfl

@[simp] theorem copy_left (a : Fin 3) (x : Vec ρ) (p : Fin 3 × ρ) :
    copy (ν := ν) a x (.inl p) = if p.1 = a then x p.2 else 0 := rfl

@[simp] theorem copy_right (a : Fin 3) (x : Vec ρ) (p : ν) :
    copy a x (.inr p) = 0 := rfl

@[simp] theorem inside_left (x : Vec (Sector ρ ν)) (p : Fin 3 × ρ) :
    inside x (.inl p) = x (.inl p) := by
  simp [inside,vec_sum_apply]

@[simp] theorem inside_right (x : Vec (Sector ρ ν)) (i : ν) :
    inside x (.inr i) = 0 := by
  simp [inside,vec_sum_apply]

theorem inside_of_exterior {x : Vec (Sector ρ ν)} (hx : exterior x = 0) : inside x = x := by
  ext p
  cases p with
  | inl p => exact inside_left _ _
  | inr p => exact (inside_right x p).trans (congrFun hx p).symm

theorem inside_norm (x : Vec (Sector ρ ν)) :
    ‖inside x‖^2 = ∑ a : Fin 3, ‖row a x‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_prod_type,
    inside_left,inside_right,row_apply,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
    sum_const_zero,add_zero]

theorem ortho_copy (a : Fin 3) (x : Vec ρ) (w : Vec (Sector ρ ν)) :
    ⟪copy a x,w⟫_ℂ = ⟪x,row a w⟫_ℂ := by
  simp only [PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
    copy_left,copy_right,row_apply,inner_zero_left,sum_const_zero,add_zero]
  rw [sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem inner_copy (a c : Fin 3) (x y : Vec ρ) :
    ⟪copy (ν := ν) a x,copy c y⟫_ℂ =
      if a = c then ⟪copy (ν := ν) 0 x,copy 0 y⟫_ℂ else 0 := by
  rw [ortho_copy,ortho_copy 0 x]
  simp only [PiLp.inner_apply,row_apply,copy_left]
  by_cases h : a = c <;> simp [h]

def compress (G : Op (Sector ρ ν)) : Op ρ := (row 0).comp (G.comp (col 0))

def identical (G : Op (Sector ρ ν)) : Prop :=
  ∀ (a c : Fin 3) (x y : Vec ρ),
    ⟪copy a x,G (copy c y)⟫_ℂ =
      if a = c then ⟪copy 0 x,G (copy 0 y)⟫_ℂ else 0

theorem compress_symmetric {G : Op (Sector ρ ν)} (hs : G.IsSymmetric) :
    (compress G).IsSymmetric := by
  intro x y
  change ⟪row 0 (G (copy 0 x)),y⟫_ℂ = ⟪x,row 0 (G (copy 0 y))⟫_ℂ
  rw [← ortho_copy,← hs]
  simpa only [inner_conj_symm] using
    congrArg (starRingEnd ℂ) (ortho_copy 0 y (G (copy 0 x))).symm

theorem compress_energy {G : Op (Sector ρ ν)} (hi : identical G) (x : Vec (Sector ρ ν)) :
    energy G (inside x) = ∑ a : Fin 3, energy (compress G) (row a x) := by
  rw [energy,inside,map_sum,inner_sum,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_inner,sum_eq_single a]
  · rw [hi a a, ite_eq_left rfl,ortho_copy]
    rfl
  · intro b _ hb
    rw [hi b a,ite_eq_right hb]
  · simp

end TruthMines.Results.StabilizerBarrier
