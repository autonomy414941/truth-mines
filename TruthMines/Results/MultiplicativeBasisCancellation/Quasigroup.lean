/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.MultiplicativeBasisCancellation.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! The actual augmentation algebra of a four-element quasigroup,
expressed in explicit complex character coordinates. -/

@[expose] public section
namespace TruthMines.Results.MultiplicativeBasisCancellation

open Module Finset
open scoped Classical

noncomputable section

abbrev V3 := Fin 3→ ℂ

def vec (a b c : ℂ) : V3 := ![a,b,c]

def aa : ℂ := (1+Complex.I)/4
def bb : ℂ := (1-Complex.I)/4

def mix (x : V3) : V3 :=
  vec (aa*x 0+bb*x 1-Complex.I*x 2) (aa*x 0+bb*x 1+Complex.I*x 2)
    (bb*x 0+aa*x 1)

def unmix (x : V3) : V3 :=
  let t := (x 0+x 1)/2
  vec (t+x 2-Complex.I*(t-x 2)) (t+x 2+Complex.I*(t-x 2))
    (Complex.I*(x 0-x 1)/2)

@[simp] theorem unmix_mix (x : V3) : unmix (mix x)=x := by
  funext j
  fin_cases j <;>
    simp [unmix,mix,vec,aa,bb] <;> ring_nf <;>
      simp [pow_two,Complex.I_mul_I] <;> ring

theorem mix_injective : Function.Injective mix := Function.LeftInverse.injective unmix_mix

@[simp] theorem mix_zero : mix 0=0 := by
  funext j
  fin_cases j <;> simp [mix,vec]

theorem mix_add (x y : V3) : mix (x+y)=mix x+mix y := by
  funext j
  fin_cases j <;> simp [mix,vec] <;> ring

theorem mix_smul (a : ℂ) (x : V3) : mix (a • x)=a • mix x := by
  funext j
  fin_cases j <;> simp [mix,vec,smul_eq_mul] <;> ring

def op3 : BilinearProduct ℂ V3 :=
  LinearMap.mk₂ ℂ (fun x y => mix (vec (x 0*y 1) (x 1*y 0) (x 2*y 2)))
    (by
      intro x y z; rw [← mix_add]; congr 1
      funext j; fin_cases j <;> simp [vec] <;> ring)
    (by
      intro a x y; rw [← mix_smul]; congr 1
      funext j; fin_cases j <;> simp [vec,smul_eq_mul] <;> ring)
    (by
      intro x y z; rw [← mix_add]; congr 1
      funext j; fin_cases j <;> simp [vec] <;> ring)
    (by
      intro a x y; rw [← mix_smul]; congr 1
      funext j; fin_cases j <;> simp [vec,smul_eq_mul] <;> ring)

@[simp] theorem op3_apply (x y : V3) :
    op3 x y=mix (vec (x 0*y 1) (x 1*y 0) (x 2*y 2)) := rfl

def planeVal (x : V3) : ℂ := x 0+x 1-2*x 2

theorem planeVal_smul (c : ℂ) (x : V3) : planeVal (c • x)=c*planeVal x := by
  simp [planeVal,smul_eq_mul]; ring

theorem planeVal_prod (x y : V3) :
    planeVal (op3 x y)=Complex.I*(x 0*y 1-x 1*y 0) := by
  simp [planeVal,op3_apply,mix,vec,aa,bb]; ring

theorem square_plane (x : V3) : planeVal (op3 x x)=0 := by
  rw [planeVal_prod]; ring

theorem square_zero (x : V3) : op3 x x=0 ↔ x 0*x 1=0 ∧ x 2=0 := by
  constructor
  · intro h
    have he : vec (x 0*x 1) (x 1*x 0) (x 2*x 2)=0 :=
      mix_injective (h.trans mix_zero.symm)
    have h0 := congrFun he 0
    have h2 := congrFun he 2
    simp [vec] at h0 h2
    exact ⟨mul_eq_zero.mpr h0,h2⟩
  · rintro ⟨h0,h2⟩
    have he : vec (x 0*x 1) (x 1*x 0) (x 2*x 2)=0 := by
      funext j; fin_cases j <;> simp [vec,h0,h2,mul_comm (x 1)]
    rw [op3_apply,he,mix_zero]

def signX : Fin 4→ℂ := ![1,1,-1,-1]
def signY : Fin 4→ℂ := ![1,-1,-1,1]
def signZ : Fin 4→ℂ := ![1,-1,1,-1]

def forward (x : Fin 4→ℂ) : V3 × ℂ :=
  let a := ∑ j,x j*signX j
  let b := ∑ j,x j*signY j
  let c := ∑ j,x j*signZ j
  (vec (a-Complex.I*b) (a+Complex.I*b) c,∑ j,x j)

def backward (v : V3 × ℂ) : Fin 4→ℂ :=
  let a := (v.1 0+v.1 1)/2
  let b := Complex.I*(v.1 0-v.1 1)/2
  fun j => (v.2 + signX j*a+signY j*b+signZ j*v.1 2)/4

def coordinateEquiv : (Fin 4→ℂ) ≃ₗ[ℂ] V3 × ℂ where
  toFun := forward
  invFun := backward
  left_inv := by
    intro x; funext j; fin_cases j <;>
      simp [forward,backward,vec,signX,signY,signZ,Fin.sum_univ_four] <;>
      ring_nf <;> simp [pow_two,Complex.I_mul_I] <;> ring
  right_inv := by
    intro v; apply Prod.ext
    · funext j; fin_cases j <;>
        simp [forward,backward,vec,signX,signY,signZ,Fin.sum_univ_four] <;>
        ring_nf <;> simp [pow_two,Complex.I_mul_I] <;> ring
    · simp [forward,backward,signX,signY,signZ,Fin.sum_univ_four]; ring
  map_add' := by
    intro x y; apply Prod.ext
    · funext j; fin_cases j <;>
        simp [forward,vec,signX,signY,signZ,Fin.sum_univ_four] <;> ring
    · simp [forward,Fin.sum_univ_four]; ring
  map_smul' := by
    intro c x; apply Prod.ext
    · funext j; fin_cases j <;>
        simp [forward,vec,signX,signY,signZ,Fin.sum_univ_four,smul_eq_mul] <;> ring
    · simp [forward,Fin.sum_univ_four,smul_eq_mul]; ring

def pointBasis : Basis (Fin 4) ℂ (V3 × ℂ) :=
  (Pi.basisFun ℂ (Fin 4)).map coordinateEquiv

theorem pointBasis_apply (j : Fin 4) :
    pointBasis j=(vec (signX j-Complex.I*signY j) (signX j+Complex.I*signY j) (signZ j),1) := by
  fin_cases j <;> apply Prod.ext
  all_goals
    first
    | (funext i; fin_cases i <;>
        simp [pointBasis,coordinateEquiv,forward,vec,signX,signY,signZ,Fin.sum_univ_four])
    | simp [pointBasis,coordinateEquiv,forward,vec,signX,signY,signZ,Fin.sum_univ_four]

def qTable : Fin 4→ Fin 4→ Fin 4 :=
  ![![0,1,3,2],![2,0,1,3],![3,2,0,1],![1,3,2,0]]

/-- The four point vectors have precisely the given quasigroup table. -/
theorem point_product (i j : Fin 4) :
    directProduct op3 (scalarProduct ℂ) (pointBasis i) (pointBasis j)=
      pointBasis (qTable i j) := by
  rw [directProduct_apply,pointBasis_apply,pointBasis_apply,pointBasis_apply,scalarProduct_apply]
  apply Prod.ext
  · funext k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [qTable,op3_apply,vec,mix,aa,bb,signX,signY,signZ] <;>
      ring_nf <;> simp [pow_two,Complex.I_mul_I] <;> ring
  · simp

theorem op3_direct_has : HasMultiplicativeBasis (directProduct op3 (scalarProduct ℂ)) :=
  ⟨Fin 4,inferInstance,pointBasis,fun i j => ⟨qTable i j,1,by simpa using point_product i j⟩⟩

end
end TruthMines.Results.MultiplicativeBasisCancellation
