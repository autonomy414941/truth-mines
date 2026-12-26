/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.BetaHermiteMatrix
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! # Positive Jacobi matrices and native beta-Laguerre factors

The positive bidiagonal factor is the genuine Cholesky matrix. Its Gram
matrix is a Jacobi matrix, and every positive-definite Jacobi matrix
with positive off-diagonal has exactly one positive bidiagonal factor.
-/

@[expose] public section
set_option autoImplicit false
open Matrix Finset
open TruthMines.Core.Probability.GaussianSpectral
namespace TruthMines.Core.Probability.GaussianSpectral.Laguerre
noncomputable section

private def quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n→ℝ) : ℝ :=
  v ⬝ᵥ (A *ᵥ v)

private theorem quad_border {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (c b z : ℝ)
    (v : Fin (n+1)→ℝ) :
    quad (jacobiBorder A c b) (Fin.cons z v)=c*z^2+2*b*z*v 0+quad A v := by
  have h0 : (jacobiBorder A c b *ᵥ Fin.cons z v) 0=c*z+b*v 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [jacobiBorder,Fin.cases_zero,Fin.cases_succ,Fin.cons_zero,Fin.cons_succ]
    simp [ite_mul,Finset.sum_ite_eq']
  have ht (i : Fin (n+1)) : (jacobiBorder A c b *ᵥ Fin.cons z v) i.succ=
      (if i=0 then b*z else 0)+(A*ᵥv) i := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    simp [jacobiBorder,Fin.val_eq_zero,Matrix.mulVec,dotProduct,ite_mul]
  unfold quad
  rw [dotProduct,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,h0,ht,mul_add]
  rw [Finset.sum_add_distrib]
  change _=c*z^2+2*b*z*v 0+∑ i,v i*(A*ᵥv) i
  simp_rw [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ (0:Fin (n+1)))]
  ring

def shift {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (q : ℝ) :=
  A-Matrix.diagonal (Pi.single 0 q)

private theorem quad_shift {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (q : ℝ) (v : Fin (n+1)→ℝ) :
    quad (shift A q) v=quad A v-q*(v 0)^2 := by
  classical
  unfold quad shift
  rw [Matrix.sub_mulVec,dotProduct_sub]
  congr 1
  rw [dotProduct]
  simp [Matrix.mulVec_diagonal,Pi.single_apply,mul_ite,ite_mul,Finset.sum_ite_eq']
  ring

theorem posDef_border_iff {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hA : A.IsHermitian) (c b : ℝ) :
    (jacobiBorder A c b).PosDef ↔ 0<c ∧ (shift A (b^2/c)).PosDef := by
  have hh : (shift A (b^2/c)).IsHermitian := by
    unfold shift
    exact hA.sub (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i=>by simp))
  constructor
  · intro h
    have hc : 0<c := by
      have hp : 0<jacobiBorder A c b 0 0 := h.diag_pos
      exact hp
    refine ⟨hc,Matrix.PosDef.of_dotProduct_mulVec_pos hh ?_⟩
    intro v hv
    have hn : (Fin.cons (-b/c*v 0) v : Fin (n+2)→ℝ)≠0 := by
      intro hz
      apply hv
      funext i
      have he := congrFun hz i.succ
      simpa using he
    have hp := h.dotProduct_mulVec_pos hn
    change 0<quad (jacobiBorder A c b) (Fin.cons (-b/c*v 0) v) at hp
    change 0<quad (shift A (b^2/c)) v
    rw [quad_border] at hp
    rw [quad_shift]
    have he : c*(-b/c*v 0)^2+2*b*(-b/c*v 0)*v 0= -(b^2/c)*(v 0)^2 := by
      field_simp [hc.ne']
      <;> ring
    rw [he] at hp
    linarith
  · rintro ⟨hc,h⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (jacobiBorder_isHermitian hA c b) ?_
    intro v hv
    let z := v 0
    let w := fun i : Fin (n+1)=>v i.succ
    have he : v=Fin.cons z w := by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i <;> rfl
    change 0<quad (jacobiBorder A c b) v
    rw [he,quad_border]
    have hh' : c*z^2+2*b*z*w 0+quad A w=c*(z+b/c*w 0)^2+quad (shift A (b^2/c)) w := by
      rw [quad_shift]
      field_simp [hc.ne']
      <;> ring
    rw [hh']
    by_cases hw : w=0
    · have hz : z≠0 := by
        intro hz
        apply hv
        rw [he]
        funext i
        refine Fin.cases ?_ (fun j=>?_) i <;> simp [hz,hw]
      rw [hw]
      simp [quad]
      positivity
    · have hq := h.dotProduct_mulVec_pos hw
      change 0<quad (shift A (b^2/c)) w at hq
      exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (sq_nonneg _)) hq

def lagDiag {n : ℕ} (t : Fin (n+1)→ℝ) (s : Fin n→ℝ) : Fin (n+1)→ℝ :=
  fun i=>t i + Fin.cases 0 s i

def lagOff {n : ℕ} (t : Fin (n+1)→ℝ) (s : Fin n→ℝ) : Fin n→ℝ :=
  fun i=>t i.castSucc*s i

def bump {n : ℕ} (d : Fin (n+1)→ℝ) (a : ℝ) : Fin (n+1)→ℝ :=
  Fin.cons (d 0+a) (d∘Fin.succ)

theorem bump_bump {n : ℕ} (d : Fin (n+1)→ℝ) (a b : ℝ) :
    bump (bump d a) b=bump d (a+b) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [bump,add_assoc]

theorem bump_zero {n : ℕ} (d : Fin (n+1)→ℝ) : bump d 0=d := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [bump]

theorem lagDiag_tail {n : ℕ} (t : Fin (n+2)→ℝ) (s : Fin (n+1)→ℝ) :
    lagDiag t s∘Fin.succ=bump (lagDiag (t∘Fin.succ) (s∘Fin.succ)) (s 0) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [lagDiag,bump];rfl
  · simp [lagDiag,bump]

theorem lagOff_tail {n : ℕ} (t : Fin (n+2)→ℝ) (s : Fin (n+1)→ℝ) :
    lagOff t s∘Fin.succ=lagOff (t∘Fin.succ) (s∘Fin.succ) := by
  funext i
  rfl

theorem jacobi_bump {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ) (q : ℝ) :
    betaHermiteMatrix n (bump d q) r=betaHermiteMatrix n d r+Matrix.diagonal (Pi.single 0 q) := by
  classical
  cases n with
  | zero =>
    ext i j : 1
    have hi : i=0 := Fin.eq_zero _
    have hj : j=0 := Fin.eq_zero _
    subst i;subst j
    simp [betaHermiteMatrix,hermiteSingleton,bump]
  | succ n =>
    ext i j : 1
    refine Fin.cases ?_ (fun k=>?_) i
    · refine Fin.cases ?_ (fun l=>?_) j
      · simp [betaHermiteMatrix,jacobiBorder,bump]
      · simp [betaHermiteMatrix,jacobiBorder,bump,Matrix.diagonal_apply,Pi.single_apply,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _)]
    · refine Fin.cases ?_ (fun l=>?_) j
      · simp [betaHermiteMatrix,jacobiBorder,bump,Matrix.diagonal_apply,Pi.single_apply,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _)]
      · have ht : bump d q∘Fin.succ=d∘Fin.succ := by
          funext i;rfl
        simp [betaHermiteMatrix,jacobiBorder,ht,Matrix.diagonal_apply,Pi.single_apply,Fin.succ_ne_zero,eq_comm]

theorem shift_jacobi {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ) (q : ℝ) :
    shift (betaHermiteMatrix n d r) q=betaHermiteMatrix n (bump d (-q)) r := by
  rw [jacobi_bump]
  unfold shift
  rw [sub_eq_add_neg]
  congr 1
  ext i j : 1
  by_cases h : i=j
  · subst j
    by_cases hi : i=0 <;> simp [Pi.single_apply,hi]
  · simp [Matrix.diagonal_apply,h]

theorem singleton_posDef_iff (c : ℝ) : (hermiteSingleton c).PosDef ↔ 0<c := by
  constructor
  · intro h
    exact h.diag_pos (i:=0)
  · intro hc
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (betaHermiteMatrix_isHermitian 0 (fun _=>c) (fun i=>Fin.elim0 i)) ?_
    intro v hv
    have hn : v 0≠0 := by
      intro h;apply hv;funext i
      have hi : i=0:=Fin.eq_zero _
      simpa [hi] using h
    simp [hermiteSingleton,dotProduct,Matrix.mulVec,Fin.sum_univ_one]
    have hh:=mul_pos hc (sq_pos_of_ne_zero hn)
    convert hh using 1 <;> ring

theorem lag_positive_definite {n : ℕ} {t : Fin (n+1)→ℝ} {s : Fin n→ℝ}
    (ht : ∀ i,0<t i) (hs : ∀ i,0<s i) :
    (betaHermiteMatrix n (lagDiag t s) (lagOff t s)).PosDef := by
  induction n with
  | zero =>
    simpa [betaHermiteMatrix,lagDiag,singleton_posDef_iff] using ht 0
  | succ n ih =>
    have hsq : (Real.sqrt (lagOff t s 0))^2/(lagDiag t s 0)=s 0 := by
      simp [lagOff,lagDiag,Real.sq_sqrt (mul_nonneg (ht _).le (hs _).le),Fin.castSucc_zero]
      field_simp [(ht 0).ne']
    rw [betaHermiteMatrix,posDef_border_iff (betaHermiteMatrix_isHermitian _ _ _),
      hsq,shift_jacobi,lagDiag_tail,lagOff_tail,bump_bump,add_neg_cancel,bump_zero]
    exact ⟨by simpa [lagDiag] using ht 0,ih (fun i=>ht i.succ) (fun i=>hs i.succ)⟩

theorem lag_image {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ)
    (hr : ∀ i,0<r i) (hp : (betaHermiteMatrix n d r).PosDef) :
    ∃ (t : Fin (n+1)→ℝ) (s : Fin n→ℝ), (∀ i,0<t i) ∧ (∀ i,0<s i) ∧
      lagDiag t s=d ∧ lagOff t s=r := by
  induction n with
  | zero =>
    have hd : 0<d 0 := (singleton_posDef_iff (d 0)).mp hp
    refine ⟨d,fun i=>Fin.elim0 i,?_,fun i=>Fin.elim0 i,?_,funext fun i=>Fin.elim0 i⟩
    · intro i;have hi : i=0:=Fin.eq_zero _;simpa [hi] using hd
    · funext i;have hi : i=0:=Fin.eq_zero _;simp [lagDiag,hi]
  | succ n ih =>
    rw [betaHermiteMatrix,posDef_border_iff (betaHermiteMatrix_isHermitian _ _ _),
      Real.sq_sqrt (hr 0).le,shift_jacobi] at hp
    obtain ⟨hc,hp⟩:=hp
    let q:=r 0/d 0
    obtain ⟨u,v,hu,hv,hd,hr'⟩:=ih (bump (d∘Fin.succ) (-q)) (r∘Fin.succ)
      (fun i=>hr i.succ) hp
    let t : Fin (n+2)→ℝ := Fin.cons (d 0) u
    let s : Fin (n+1)→ℝ := Fin.cons q v
    refine ⟨t,s,?_,?_,?_,?_⟩
    · intro i;refine Fin.cases ?_ (fun j=>?_) i
      · simpa [t] using hc
      · simpa [t] using hu j
    · intro i;refine Fin.cases ?_ (fun j=>?_) i
      · simpa [s,q] using div_pos (hr 0) hc
      · simpa [s] using hv j
    · funext i;refine Fin.cases ?_ (fun j=>?_) i
      · simp [lagDiag,t]
      · have h:=congrFun (lagDiag_tail t s) j
        change lagDiag t s j.succ=_ at h
        rw [h]
        have hh : t∘Fin.succ=u := by funext i;rfl
        have hs : s∘Fin.succ=v := by funext i;rfl
        rw [hh,hs,hd,show s 0=q by rfl,bump_bump,neg_add_cancel,bump_zero]
        rfl
    · funext i;refine Fin.cases ?_ (fun j=>?_) i
      · simp [lagOff,t,s,q,Fin.castSucc_zero]
        field_simp [hc.ne']
      · have h:=congrFun (lagOff_tail t s) j
        change lagOff t s j.succ=_ at h
        rw [h,show t∘Fin.succ=u by rfl,show s∘Fin.succ=v by rfl,hr']
        rfl

theorem lag_injective {n : ℕ} {t u : Fin (n+1)→ℝ} {s v : Fin n→ℝ}
    (ht : ∀ i,0<t i) (hu : ∀ i,0<u i)
    (hd : lagDiag t s=lagDiag u v) (hr : lagOff t s=lagOff u v) :
    t=u ∧ s=v := by
  induction n with
  | zero =>
    refine ⟨?_,funext fun i=>Fin.elim0 i⟩
    funext i;have hi : i=0:=Fin.eq_zero _
    simpa [lagDiag,hi] using congrFun hd (0:Fin 1)
  | succ n ih =>
    have ht0 : t 0=u 0 := by simpa [lagDiag] using congrFun hd (0:Fin (n+2))
    have hs0 : s 0=v 0 := by
      have he:=congrFun hr (0:Fin (n+1))
      simp only [lagOff,Fin.castSucc_zero,← ht0] at he
      exact mul_left_cancel₀ (ht 0).ne' he
    have hd' : lagDiag (t∘Fin.succ) (s∘Fin.succ)=lagDiag (u∘Fin.succ) (v∘Fin.succ) := by
      have he := congrArg (fun d=>d∘Fin.succ) hd
      rw [lagDiag_tail,lagDiag_tail,hs0] at he
      have he' := congrArg (fun d=>bump d (-v 0)) he
      simpa only [bump_bump,add_neg_cancel,bump_zero] using he'
    have hr' : lagOff (t∘Fin.succ) (s∘Fin.succ)=lagOff (u∘Fin.succ) (v∘Fin.succ) := by
      have he := congrArg (fun d=>d∘Fin.succ) hr
      simpa only [lagOff_tail] using he
    obtain ⟨he,hf⟩:=ih (fun i=>ht i.succ) (fun i=>hu i.succ) hd' hr'
    refine ⟨?_,?_⟩
    · funext i;refine Fin.cases ht0 (fun j=>congrFun he j) i
    · funext i;refine Fin.cases hs0 (fun j=>congrFun hf j) i


/-- Real lower bidiagonal Cholesky factor with the positive square
roots of the independent Gamma coordinates. -/
def betaLaguerreB : (n : ℕ)→(Fin (n+1)→ℝ)→(Fin n→ℝ)→Matrix (Fin (n+1)) (Fin (n+1)) ℝ
  | 0,t,_ => hermiteSingleton (Real.sqrt (t 0))
  | n+1,t,s => fun i j=>Fin.cases (Fin.cases (Real.sqrt (t 0)) (fun _=>0) j)
      (fun k=>Fin.cases (if k=0 then Real.sqrt (s 0) else 0)
        (betaLaguerreB n (t∘Fin.succ) (s∘Fin.succ) k) j) i

theorem continuous_betaLaguerreB (n : ℕ) :
    Continuous (fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>betaLaguerreB n p.1 p.2) := by
  induction n with
  | zero => simp only [betaLaguerreB];fun_prop
  | succ n ih =>
    apply continuous_matrix
    intro i j
    refine Fin.cases ?_ (fun k=>?_) i
    · refine Fin.cases ?_ (fun l=>?_) j
      · simp only [betaLaguerreB,Fin.cases_zero];fun_prop
      · simp only [betaLaguerreB,Fin.cases_zero,Fin.cases_succ];fun_prop
    · refine Fin.cases ?_ (fun l=>?_) j
      · simp only [betaLaguerreB,Fin.cases_succ,Fin.cases_zero]
        split <;> fun_prop
      · simp only [betaLaguerreB,Fin.cases_succ]
        have h := (continuous_apply l).comp ((continuous_apply k).comp ih)
        have ht : Continuous (fun p : (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)=>
            (p.1∘Fin.succ,p.2∘Fin.succ)) := by
          apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> fun_prop
        exact h.comp ht

theorem betaLaguerreB_diag {n : ℕ} (t : Fin (n+1)→ℝ) (s : Fin n→ℝ) (i : Fin (n+1)) :
    betaLaguerreB n t s i i=Real.sqrt (t i) := by
  induction n with
  | zero => have hi : i=0:=Fin.eq_zero _;simp [betaLaguerreB,hermiteSingleton,hi]
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact ih _ _ j

theorem betaLaguerreB_lower {n : ℕ} (t : Fin (n+1)→ℝ) (s : Fin n→ℝ) :
    (betaLaguerreB n t s).IsLowerTriangular := by
  induction n with
  | zero => intro i j h;have hi : i=j:=(Fin.eq_zero i).trans (Fin.eq_zero j).symm;subst j;exact (lt_irrefl _ h).elim
  | succ n ih =>
    intro i j h
    revert h
    refine Fin.cases ?_ (fun k=>?_) i
    · refine Fin.cases ?_ (fun l=>?_) j
      · intro h;exact (lt_irrefl _ h).elim
      · intro _;rfl
    · refine Fin.cases ?_ (fun l=>?_) j
      · intro h;exact (not_lt_of_ge (Fin.zero_le _)) h |>.elim
      · intro h
        exact ih _ _ (Fin.succ_lt_succ_iff.mp h)

theorem betaLaguerreB_gram {n : ℕ} {t : Fin (n+1)→ℝ} {s : Fin n→ℝ}
    (ht : ∀ i,0≤t i) (hs : ∀ i,0≤s i) :
    betaLaguerreB n t s*(betaLaguerreB n t s)ᵀ=betaHermiteMatrix n (lagDiag t s) (lagOff t s) := by
  induction n with
  | zero =>
    ext i j : 1
    have hi : i=0:=Fin.eq_zero _
    have hj : j=0:=Fin.eq_zero _
    subst i;subst j
    simp [betaLaguerreB,betaHermiteMatrix,hermiteSingleton,Matrix.mul_apply,Fin.sum_univ_one,
      lagDiag,← pow_two,Real.sq_sqrt (ht 0)]
  | succ n ih =>
    ext i j : 1
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,betaHermiteMatrix]
    have he := ih (fun i=>ht i.succ) (fun i=>hs i.succ)
    have htail : betaHermiteMatrix n (lagDiag t s∘Fin.succ) (lagOff t s∘Fin.succ)=
        betaLaguerreB n (t∘Fin.succ) (s∘Fin.succ)*
          (betaLaguerreB n (t∘Fin.succ) (s∘Fin.succ))ᵀ+Matrix.diagonal (Pi.single 0 (s 0)) := by
      rw [lagDiag_tail,lagOff_tail,jacobi_bump]
      exact congrArg (fun A=>A+Matrix.diagonal (Pi.single 0 (s 0))) he.symm
    have ho : Real.sqrt (lagOff t s 0)=Real.sqrt (t 0)*Real.sqrt (s 0) := by
      simp [lagOff,Fin.castSucc_zero,Real.sqrt_mul (ht 0)]
    refine Fin.cases ?_ (fun k=>?_) i
    · refine Fin.cases ?_ (fun l=>?_) j
      · simp [betaLaguerreB,jacobiBorder,lagDiag,← pow_two,Real.sq_sqrt (ht 0)]
        rfl
      · simp [betaLaguerreB,jacobiBorder,Fin.val_eq_zero,ho,mul_ite]
        exact Or.inl rfl
    · refine Fin.cases ?_ (fun l=>?_) j
      · simp [betaLaguerreB,jacobiBorder,Fin.val_eq_zero,ho,ite_mul,mul_comm]
        exact Or.inr rfl
      · simp only [betaLaguerreB,Fin.cases_succ,Fin.cases_zero,jacobiBorder,htail,
          Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply]
        have hz : (if k=0 then Real.sqrt (s 0) else 0)*(if l=0 then Real.sqrt (s 0) else 0)=
            Matrix.diagonal (Pi.single 0 (s 0)) k l := by
          by_cases hk : k=0 <;> by_cases hl : l=0 <;>
            simp_all [Matrix.diagonal_apply,Pi.single_apply,← pow_two,Real.sq_sqrt (hs 0),eq_comm]
        rw [hz,add_comm,Fin.sum_univ_succ (fun j=>betaLaguerreB n (t∘Fin.succ) (s∘Fin.succ) k j*
          betaLaguerreB n (t∘Fin.succ) (s∘Fin.succ) l j)]

theorem betaLaguerreB_gram_det {n : ℕ} {t : Fin (n+1)→ℝ} {s : Fin n→ℝ}
    (ht : ∀ i,0≤t i) :
    (betaLaguerreB n t s*(betaLaguerreB n t s)ᵀ).det=∏ i,t i := by
  rw [Matrix.det_mul,Matrix.det_transpose,← pow_two,
    Matrix.det_of_isLowerTriangular _ (betaLaguerreB_lower t s),← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [betaLaguerreB_diag,Real.sq_sqrt (ht i)]

theorem hermiteMatrix_trace {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ) :
    (betaHermiteMatrix n d r).trace=∑ i,d i := by
  induction n with
  | zero => simp [betaHermiteMatrix,hermiteSingleton,Matrix.trace,Fin.sum_univ_one]
  | succ n ih =>
    change (∑ i,jacobiBorder (betaHermiteMatrix n (d∘Fin.succ) (r∘Fin.succ)) (d 0) (Real.sqrt (r 0)) i i)=_
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ d]
    simp only [jacobiBorder,Fin.cases_zero,Fin.cases_succ]
    exact congrArg (fun x=>d 0+x) (ih (d∘Fin.succ) (r∘Fin.succ))

theorem jacobiBorder_trace_sq {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (c b : ℝ) :
    ((jacobiBorder A c b)^2).trace=c^2+2*b^2+(A^2).trace := by
  have h0 : ((jacobiBorder A c b)^2) 0 0=c^2+b^2 := by
    rw [pow_two,Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [jacobiBorder,Fin.cases_zero,Fin.cases_succ,Fin.val_eq_zero]
    simp_rw [← pow_two,ite_pow,zero_pow (by norm_num : (2:ℕ)≠0),show ∀ i : Fin (n+1), i.val=0 ↔ i=0 by intro i;exact ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ (0:Fin (n+1)))]
  have ht (i : Fin (n+1)) : ((jacobiBorder A c b)^2) i.succ i.succ=
      (if i=0 then b^2 else 0)+(A^2) i i := by
    rw [pow_two,Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [jacobiBorder,Fin.cases_succ,Fin.cases_zero,Fin.val_eq_zero,← pow_two,
      ite_pow,zero_pow (by norm_num : (2:ℕ)≠0),pow_two,Matrix.mul_apply]
    by_cases hi : i=0
    · subst i;simp
    · have hval : i.val≠0:=fun h=>hi (Fin.ext h)
      simp [hi,hval]
  change (∑ i,((jacobiBorder A c b)^2) i i)=c^2+2*b^2+∑ i,(A^2) i i
  rw [Fin.sum_univ_succ,h0]
  simp_rw [ht]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ (0:Fin (n+1)))]
  ring

theorem hermiteMatrix_trace_sq {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ)
    (hr : ∀ i,0≤r i) :
    ((betaHermiteMatrix n d r)^2).trace=∑ i,(d i)^2+2*∑ i,r i := by
  induction n with
  | zero => simp [betaHermiteMatrix,hermiteSingleton,Matrix.trace,pow_two,Matrix.mul_apply,Fin.sum_univ_one]
  | succ n ih =>
    rw [betaHermiteMatrix,jacobiBorder_trace_sq,Real.sq_sqrt (hr 0),
      ih (d∘Fin.succ) (r∘Fin.succ) (fun i=>hr i.succ),Fin.sum_univ_succ (fun i=>(d i)^2),
      Fin.sum_univ_succ r]
    simp only [Function.comp_apply]
    ring

theorem lagDiag_sum {n : ℕ} (t : Fin (n+1)→ℝ) (s : Fin n→ℝ) :
    ∑ i,lagDiag t s i=(∑ i,t i)+∑ i,s i := by
  unfold lagDiag
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_succ]
  simp


end
end TruthMines.Core.Probability.GaussianSpectral.Laguerre
