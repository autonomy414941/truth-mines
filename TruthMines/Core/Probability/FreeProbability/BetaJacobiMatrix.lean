/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.BetaLaguerreMatrix

/-! # The full canonical-moment chart of Jacobi matrices

The ordinary and complementary Cholesky factors identify the complete
positive Jacobi domain 0 < J < I with the open unit cube of canonical
moments. The reflected Jacobi matrix is related to I - J by its actual
alternating sign diagonal conjugation, so both positive-definiteness
and the determinant are preserved.
-/

@[expose] public section
set_option autoImplicit false
open Matrix Finset
open scoped Ring
open TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.GaussianSpectral.Laguerre
namespace TruthMines.Core.Probability.GaussianSpectral.Jacobi
noncomputable section

def alternatingSign {n : ℕ} (i : Fin n) : ℝ := (-1:ℝ)^i.val
def alternatingDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal alternatingSign

@[simp] theorem alternatingSign_zero (n : ℕ) : alternatingSign (0:Fin (n+1))=1 := by simp [alternatingSign]
@[simp] theorem alternatingSign_succ {n : ℕ} (i : Fin n) :
    alternatingSign i.succ= -alternatingSign i := by simp [alternatingSign,pow_succ]

theorem alternatingSign_sq {n : ℕ} (i : Fin n) : alternatingSign i*alternatingSign i=1 := by
  rw [← pow_two,alternatingSign,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem alternatingDiag_sq (n : ℕ) : alternatingDiag n*alternatingDiag n=1 := by
  rw [alternatingDiag,Matrix.diagonal_mul_diagonal]
  simp [alternatingSign_sq,Matrix.diagonal_one]

theorem alternatingDiag_star (n : ℕ) : star (alternatingDiag n)=alternatingDiag n := by
  rw [Matrix.star_eq_conjTranspose]
  exact (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i=>by simp)).eq

theorem alternatingDiag_unit (n : ℕ) : IsUnit (alternatingDiag n) :=
  ⟨⟨alternatingDiag n,alternatingDiag n,alternatingDiag_sq n,alternatingDiag_sq n⟩,rfl⟩

def reflectedDiagonal {n : ℕ} (d : Fin n→ℝ) : Fin n→ℝ := fun i=>1-d i

theorem complement_entry {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ) (i j : Fin (n+1)) :
    (1-betaHermiteMatrix n d r) i j=
      alternatingSign i * betaHermiteMatrix n (reflectedDiagonal d) r i j * alternatingSign j := by
  induction n with
  | zero =>
    have hi : i=0:=Fin.eq_zero i
    have hj : j=0:=Fin.eq_zero j
    subst i;subst j
    simp [betaHermiteMatrix,hermiteSingleton,reflectedDiagonal]
  | succ n ih =>
    refine Fin.cases ?_ (fun k=>?_) i
    · refine Fin.cases ?_ (fun l=>?_) j
      · simp [betaHermiteMatrix,jacobiBorder,reflectedDiagonal]
      · by_cases hl : l=0
        · subst l
          simp [betaHermiteMatrix,jacobiBorder,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]
          rw [show (1:Fin (n+2))=Fin.succ (0:Fin (n+1)) by rfl]
          simp only [Fin.cases_succ,if_pos rfl,alternatingSign_succ,alternatingSign_zero]
          ring
        · have hv : l.val≠0:=fun h=>hl (Fin.ext h)
          simp [betaHermiteMatrix,jacobiBorder,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _),hv,hl]
    · refine Fin.cases ?_ (fun l=>?_) j
      · by_cases hk : k=0
        · subst k
          simp [betaHermiteMatrix,jacobiBorder,Matrix.one_apply,Fin.succ_ne_zero]
          rw [show (1:Fin (n+2))=Fin.succ (0:Fin (n+1)) by rfl]
          simp only [Fin.cases_succ,if_pos rfl,alternatingSign_succ,alternatingSign_zero]
          ring
        · have hv : k.val≠0:=fun h=>hk (Fin.ext h)
          simp [betaHermiteMatrix,jacobiBorder,Matrix.one_apply,Fin.succ_ne_zero,hv,hk]
      · have he := ih (d∘Fin.succ) (r∘Fin.succ) k l
        simp only [Matrix.sub_apply,Matrix.one_apply] at he
        simp only [betaHermiteMatrix,jacobiBorder,Fin.cases_succ,Matrix.sub_apply,Matrix.one_apply,
          Fin.succ_inj,alternatingSign_succ]
        change _=(-alternatingSign k)*
          betaHermiteMatrix n (reflectedDiagonal (d∘Fin.succ)) (r∘Fin.succ) k l*(-alternatingSign l)
        rw [he]
        ring

theorem complement_conjugate {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ) :
    1-betaHermiteMatrix n d r=
      alternatingDiag (n+1)*betaHermiteMatrix n (reflectedDiagonal d) r*alternatingDiag (n+1) := by
  ext i j : 1
  rw [alternatingDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,complement_entry]

theorem complement_posDef {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ) :
    (1-betaHermiteMatrix n d r).PosDef ↔ (betaHermiteMatrix n (reflectedDiagonal d) r).PosDef := by
  rw [complement_conjugate]
  have he : alternatingDiag (n+1)*betaHermiteMatrix n (reflectedDiagonal d) r*alternatingDiag (n+1)=
      alternatingDiag (n+1)*betaHermiteMatrix n (reflectedDiagonal d) r*star (alternatingDiag (n+1)) := by rw [alternatingDiag_star]
  rw [he]
  exact Matrix.IsUnit.posDef_star_right_conjugate_iff (x:=betaHermiteMatrix n (reflectedDiagonal d) r) (alternatingDiag_unit (n+1))

theorem complement_det {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ) :
    (1-betaHermiteMatrix n d r).det=(betaHermiteMatrix n (reflectedDiagonal d) r).det := by
  rw [complement_conjugate,Matrix.det_mul,Matrix.det_mul]
  have h:=congrArg Matrix.det (alternatingDiag_sq (n+1))
  rw [Matrix.det_mul,Matrix.det_one] at h
  rw [mul_comm ((alternatingDiag (n+1)).det),mul_assoc,h,mul_one]

def previousEven {n : ℕ} (e : Fin n→ℝ) : Fin (n+1)→ℝ := Fin.cases 0 e
def canonicalT {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) : Fin (n+1)→ℝ :=
  fun i=>(1-previousEven e i)*o i
def canonicalS {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) : Fin n→ℝ :=
  fun i=>(1-o i.castSucc)*e i
def canonicalU {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) : Fin (n+1)→ℝ :=
  canonicalT (reflectedDiagonal o) e
def canonicalV {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) : Fin n→ℝ :=
  canonicalS (reflectedDiagonal o) e

theorem canonicalV_formula {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) (i : Fin n) :
    canonicalV o e i=o i.castSucc*e i := by unfold canonicalV canonicalS reflectedDiagonal;ring

theorem canonical_reflectedDiag {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) :
    lagDiag (canonicalU o e) (canonicalV o e)=reflectedDiagonal (lagDiag (canonicalT o e) (canonicalS o e)) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [lagDiag,canonicalU,canonicalT,previousEven,reflectedDiagonal]
  · simp [lagDiag,canonicalU,canonicalT,canonicalS,canonicalV_formula,previousEven,reflectedDiagonal]
    ring

theorem canonical_reflectedOff {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) :
    lagOff (canonicalU o e) (canonicalV o e)=lagOff (canonicalT o e) (canonicalS o e) := by
  funext i
  simp [lagOff,canonicalU,canonicalT,canonicalS,canonicalV_formula,reflectedDiagonal]
  ring

theorem canonicalT_pos {n : ℕ} {o : Fin (n+1)→ℝ} {e : Fin n→ℝ}
    (ho : ∀ i,o i∈Set.Ioo 0 1) (he : ∀ i,e i∈Set.Ioo 0 1) (i : Fin (n+1)) :
    0<canonicalT o e i := by
  apply mul_pos _ (ho i).1
  refine Fin.cases ?_ (fun j=>?_) i
  · norm_num [previousEven]
  · exact sub_pos.mpr (he j).2

theorem canonicalS_pos {n : ℕ} {o : Fin (n+1)→ℝ} {e : Fin n→ℝ}
    (ho : ∀ i,o i∈Set.Ioo 0 1) (he : ∀ i,e i∈Set.Ioo 0 1) (i : Fin n) :
    0<canonicalS o e i := mul_pos (sub_pos.mpr (ho i.castSucc).2) (he i).1

theorem reflected_mem {x : ℝ} (hx : x∈Set.Ioo 0 1) : 1-x∈Set.Ioo 0 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem canonical_interval_pos {n : ℕ} {o : Fin (n+1)→ℝ} {e : Fin n→ℝ}
    (ho : ∀ i,o i∈Set.Ioo 0 1) (he : ∀ i,e i∈Set.Ioo 0 1) :
    let J:=betaHermiteMatrix n (lagDiag (canonicalT o e) (canonicalS o e)) (lagOff (canonicalT o e) (canonicalS o e))
    J.PosDef ∧ (1-J).PosDef := by
  have h1:=lag_positive_definite (canonicalT_pos ho he) (canonicalS_pos ho he)
  have h2:=lag_positive_definite (canonicalT_pos (fun i=>reflected_mem (ho i)) he)
    (canonicalS_pos (fun i=>reflected_mem (ho i)) he)
  change (betaHermiteMatrix n (lagDiag (canonicalU o e) (canonicalV o e)) (lagOff (canonicalU o e) (canonicalV o e))).PosDef at h2
  rw [canonical_reflectedDiag,canonical_reflectedOff,← complement_posDef] at h2
  exact ⟨h1,h2⟩


theorem canonical_interval_image {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ)
    (hr : ∀ i,0<r i) (hp : (betaHermiteMatrix n d r).PosDef)
    (hq : (1-betaHermiteMatrix n d r).PosDef) :
    ∃ (o : Fin (n+1)→ℝ) (e : Fin n→ℝ),
      (∀ i,o i∈Set.Ioo 0 1) ∧ (∀ i,e i∈Set.Ioo 0 1) ∧
        lagDiag (canonicalT o e) (canonicalS o e)=d ∧
        lagOff (canonicalT o e) (canonicalS o e)=r := by
  obtain ⟨t,s,ht,hs,hdt,hrt⟩:=lag_image d r hr hp
  obtain ⟨u,v,hu,hv,hdu,hru⟩:=lag_image (reflectedDiagonal d) r hr ((complement_posDef d r).mp hq)
  let e : Fin n→ℝ:=fun i=>s i+v i
  let o : Fin (n+1)→ℝ:=fun i=>t i/(t i+u i)
  have hsum (i : Fin (n+1)) : t i+u i=1-previousEven e i := by
    have h1:=congrFun hdt i
    have h2:=congrFun hdu i
    revert h1 h2
    refine Fin.cases ?_ (fun j=>?_) i
    · intro h1 h2
      simp [lagDiag,reflectedDiagonal,previousEven] at h1 h2 ⊢
      linarith
    · intro h1 h2
      simp [lagDiag,reflectedDiagonal,previousEven,e] at h1 h2 ⊢
      linarith
  have he (i : Fin n) : e i∈Set.Ioo 0 1 := by
    constructor
    · exact add_pos (hs i) (hv i)
    · have hh:=hsum i.succ
      change t i.succ+u i.succ=1-e i at hh
      linarith [ht i.succ,hu i.succ]
  have ho (i : Fin (n+1)) : o i∈Set.Ioo 0 1 :=
    ⟨div_pos (ht i) (add_pos (ht i) (hu i)),(div_lt_one (add_pos (ht i) (hu i))).2
      (lt_add_of_pos_right _ (hu i))⟩
  have hT : canonicalT o e=t := by
    funext i
    unfold canonicalT
    rw [← hsum]
    change (t i+u i)*(t i/(t i+u i))=t i
    field_simp [(add_pos (ht i) (hu i)).ne']
  have hS : canonicalS o e=s := by
    funext i
    have h1:=congrFun hrt i
    have h2:=congrFun hru i
    change t i.castSucc*s i=r i at h1
    change u i.castSucc*v i=r i at h2
    change (1-t i.castSucc/(t i.castSucc+u i.castSucc))*(s i+v i)=s i
    field_simp [(add_pos (ht i.castSucc) (hu i.castSucc)).ne']
    <;> nlinarith
  exact ⟨o,e,ho,he,by rw [hT,hS,hdt],by rw [hT,hS,hrt]⟩

theorem canonical_sumS {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) (i : Fin n) :
    canonicalS o e i+canonicalV o e i=e i := by
  simp [canonicalS,canonicalV_formula]
  ring

theorem canonical_ratioT {n : ℕ} {o : Fin (n+1)→ℝ} {e : Fin n→ℝ}
    (he : ∀ i,e i∈Set.Ioo 0 1) (i : Fin (n+1)) :
    canonicalT o e i/(canonicalT o e i+canonicalU o e i)=o i := by
  have h : 0<1-previousEven e i := by
    refine Fin.cases ?_ (fun j=>?_) i
    · norm_num [previousEven]
    · exact sub_pos.mpr (he j).2
  simp only [canonicalT,canonicalU,reflectedDiagonal]
  field_simp [h.ne']
  <;> ring

theorem canonical_interval_inj {n : ℕ} {o O : Fin (n+1)→ℝ} {e E : Fin n→ℝ}
    (ho : ∀ i,o i∈Set.Ioo 0 1) (hO : ∀ i,O i∈Set.Ioo 0 1)
    (he : ∀ i,e i∈Set.Ioo 0 1) (hE : ∀ i,E i∈Set.Ioo 0 1)
    (hd : lagDiag (canonicalT o e) (canonicalS o e)=lagDiag (canonicalT O E) (canonicalS O E))
    (hr : lagOff (canonicalT o e) (canonicalS o e)=lagOff (canonicalT O E) (canonicalS O E)) :
    o=O ∧ e=E := by
  obtain ⟨ht,hs⟩:=lag_injective (canonicalT_pos ho he) (canonicalT_pos hO hE) hd hr
  have hd' : lagDiag (canonicalU o e) (canonicalV o e)=lagDiag (canonicalU O E) (canonicalV O E) := by
    rw [canonical_reflectedDiag,canonical_reflectedDiag,hd]
  have hr' : lagOff (canonicalU o e) (canonicalV o e)=lagOff (canonicalU O E) (canonicalV O E) := by
    rw [canonical_reflectedOff,canonical_reflectedOff,hr]
  obtain ⟨hu,hv⟩:=lag_injective (canonicalT_pos (fun i=>reflected_mem (ho i)) he)
    (canonicalT_pos (fun i=>reflected_mem (hO i)) hE) hd' hr'
  change canonicalU o e=canonicalU O E at hu
  constructor
  · funext i
    rw [← canonical_ratioT (o:=o) he i,← canonical_ratioT (o:=O) hE i,ht,hu]
  · funext i
    rw [← canonical_sumS o e i,← canonical_sumS O E i,hs,hv]



end
end TruthMines.Core.Probability.GaussianSpectral.Jacobi
