-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanIdentification4
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # A finite collection of true cyclic-vector charts, uniformly away from degeneracy after discriminant scaling -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Set Filter
open scoped Classical Matrix BigOperators Polynomial

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "C4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "V4" => Fin 4→ℝ

def cyclicGridVector4 (j : Fin 13) : V4 := fun i=>(j.val:ℝ)^i.val

def normalizedRows4 : Set C4 := {B | ∀ i : Fin 4,∑ j : Fin 4,‖B i j‖=1}

theorem normalizedRows4_entry_le (B : C4) (hB : B∈normalizedRows4) (i j : Fin 4) : ‖B i j‖≤1 := by
  rw [←hB i]
  exact Finset.single_le_sum (fun k _=>norm_nonneg (B i k)) (Finset.mem_univ j)

theorem normalizedRows4_compact : IsCompact normalizedRows4 := by
  let S : Set C4 := Set.pi univ (fun _ : Fin 4=>Set.pi univ (fun _ : Fin 4=>Metric.closedBall (0:ℂ) 1))
  have hS : IsCompact S := isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>isCompact_closedBall _ _
  have hc : ∀ i : Fin 4,Continuous (fun B : C4=>∑ j : Fin 4,‖B i j‖) := by
    intro i; fun_prop
  have he : normalizedRows4=⋂ i : Fin 4,(fun B : C4=>∑ j : Fin 4,‖B i j‖) ⁻¹' {1} := by
    ext B; simp [normalizedRows4]
  apply hS.of_isClosed_subset
  · rw [he]
    exact isClosed_iInter fun i=>isClosed_singleton.preimage (hc i)
  · intro B hB
    apply Set.mem_pi.mpr
    intro i hi
    apply Set.mem_pi.mpr
    intro j hj
    simpa using normalizedRows4_entry_le B hB i j

def rowGridPolynomial4 (B : C4) (i : Fin 4) : ℂ[X] :=
  ∑ j : Fin 4,C (B i j)*X^j.val

theorem rowGridPolynomial4_coeff (B : C4) (i j : Fin 4) :
    (rowGridPolynomial4 B i).coeff j.val=B i j := by
  simp only [rowGridPolynomial4,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hkj
    have h : j.val≠k.val := fun hh=>hkj (Fin.ext hh.symm)
    simp [h]
  · simp

theorem rowGridPolynomial4_ne_zero (B : C4) (hB : B∈normalizedRows4) (i : Fin 4) : rowGridPolynomial4 B i≠0 := by
  intro hz
  have h (j : Fin 4) : B i j=0 := by rw [←rowGridPolynomial4_coeff B i j,hz,Polynomial.coeff_zero]
  have he := hB i
  simp [h] at he

theorem rowGridPolynomial4_degree (B : C4) (i : Fin 4) : (rowGridPolynomial4 B i).natDegree≤3 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega))

def gridRowProduct4 (B : C4) (k : Fin 13) : ℂ :=
  ∏ i : Fin 4,(B*ᵥ (fun j=>(cyclicGridVector4 k j:ℂ))) i

theorem exists_gridRowProduct_nonzero4 (B : C4) (hB : B∈normalizedRows4) :
    ∃ k : Fin 13,gridRowProduct4 B k≠0 := by
  let P := ∏ i : Fin 4,rowGridPolynomial4 B i
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>rowGridPolynomial4_ne_zero B hB i
  have hdeg : P.natDegree≤12 := (Polynomial.natDegree_prod_le _ _).trans (by
    calc _ ≤ ∑ _ : Fin 4,(3:ℕ) := Finset.sum_le_sum fun i _=>rowGridPolynomial4_degree B i
      _ = 12 := by decide)
  by_contra! hz
  have hf : Function.Injective (fun k : Fin 13=>(k.val:ℂ)) := by
    intro i j h
    change (i.val:ℂ)=(j.val:ℂ) at h
    exact Fin.ext (by exact_mod_cast h)
  have he (k : Fin 13) : P.eval (k.val:ℂ)=0 := by
    rw [Polynomial.eval_prod]
    convert hz k using 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [rowGridPolynomial4,Polynomial.eval_finset_sum,cyclicGridVector4,Matrix.mulVec,dotProduct]
  exact hP (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf he (by rw [Fintype.card_fin]; omega))

def gridRowMass4 (B : C4) : ℝ := ∑ k : Fin 13,‖gridRowProduct4 B k‖

theorem gridRowMass4_pos (B : C4) (hB : B∈normalizedRows4) : 0<gridRowMass4 B := by
  obtain ⟨k,hk⟩ := exists_gridRowProduct_nonzero4 B hB
  exact (norm_pos_iff.mpr hk).trans_le (Finset.single_le_sum (fun j _=>norm_nonneg (gridRowProduct4 B j)) (Finset.mem_univ k))

theorem exists_gridRowProduct_uniform4 : ∃ δ : ℝ,0<δ ∧ ∀ B∈normalizedRows4,∃ k : Fin 13,δ≤‖gridRowProduct4 B k‖ := by
  have hcont : Continuous gridRowMass4 := by unfold gridRowMass4 gridRowProduct4 Matrix.mulVec dotProduct; fun_prop
  obtain ⟨δ,hδ,hb⟩ := normalizedRows4_compact.exists_forall_le' hcont.continuousOn gridRowMass4_pos
  refine ⟨δ/13,by positivity,fun B hB=>?_⟩
  by_contra! h
  have he : gridRowMass4 B<∑ _ : Fin 13,δ/13 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _=>h k)
  simp at he
  linarith [hb B hB]

theorem normalizedRows4_det_bound (B : C4) (hB : B∈normalizedRows4) : ‖B.det‖≤24 := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin 4),(1:ℝ) := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [norm_mul,norm_prod]
      have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖=1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [hs,one_mul]
      rw [Fin.prod_univ_four]
      calc
        ‖B (σ 0) 0‖ * ‖B (σ 1) 1‖ * ‖B (σ 2) 2‖ * ‖B (σ 3) 3‖ ≤ 1*1*1*1 := by
          apply mul_le_mul _ (normalizedRows4_entry_le B hB (σ 3) 3) (norm_nonneg _) (by norm_num)
          apply mul_le_mul _ (normalizedRows4_entry_le B hB (σ 2) 2) (norm_nonneg _) (by norm_num)
          exact mul_le_mul (normalizedRows4_entry_le B hB (σ 0) 0) (normalizedRows4_entry_le B hB (σ 1) 1) (norm_nonneg _) zero_le_one
        _ = 1 := by norm_num
    _ = 24 := by norm_num [Fintype.card_perm]

/-- The actual Krylov frame of four consecutive powers. -/
def cyclicFrameAt4 {R : Type*} [Semiring R] (A : Matrix (Fin 4) (Fin 4) R) (v : Fin 4→R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j=>(A^j.val*ᵥv) i

theorem cyclicFrameAt4_map (A : M4) (v : V4) :
    (cyclicFrameAt4 A v).map Complex.ofRealHom=cyclicFrameAt4 (A.map Complex.ofRealHom) (fun i=>(v i:ℂ)) := by
  ext i j
  change ((A^j.val*ᵥv) i:ℂ)=((A.map Complex.ofRealHom)^j.val*ᵥ(fun i=>(v i:ℂ))) i
  rw [←Matrix.map_pow]
  simp [Matrix.mulVec,dotProduct]

theorem diagonalIntertwiner_cyclicFrame4 (A B : C4) (z : Fin 4→ℂ) (v : Fin 4→ℂ)
    (h : B*A=Matrix.diagonal z*B) :
    B*cyclicFrameAt4 A v=Matrix.diagonal (B*ᵥv)*Matrix.vandermonde z := by
  have hpow (n : ℕ) : B*A^n=(Matrix.diagonal z)^n*B := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ,←mul_assoc,hn,mul_assoc,h,pow_succ,←mul_assoc]
  ext i j
  change (∑ k : Fin 4,B i k*(A^j.val*ᵥv) k)=_
  change (B*ᵥ(A^j.val*ᵥv)) i=_
  rw [Matrix.mulVec_mulVec,hpow,←Matrix.mulVec_mulVec,Matrix.diagonal_pow,Matrix.mulVec_diagonal,
    Matrix.diagonal_mul,Matrix.vandermonde_apply]
  exact mul_comm _ _

/-- One of the thirteen fixed genuine real vectors has cyclic frame
determinant at least a fixed multiple of the square root of the quartic
discriminant. It holds for arbitrary eigenvector condition numbers. -/
theorem exists_uniformCyclicFrame4 : ∃ δ : ℝ,0<δ ∧ ∀ (A : M4) (B : C4) (z : Fin 4→ℂ),
    B∈normalizedRows4 → B*(A.map Complex.ofRealHom)=Matrix.diagonal z*B →
    ∃ k : Fin 13,δ*‖(Matrix.vandermonde z).det‖≤|(cyclicFrameAt4 A (cyclicGridVector4 k)).det| := by
  obtain ⟨δ,hδ,hgrid⟩ := exists_gridRowProduct_uniform4
  refine ⟨δ/24,by positivity,fun A B z hB h=>?_⟩
  obtain ⟨k,hk⟩ := hgrid B hB
  have he := congrArg (fun Q : C4=>‖Q.det‖) (diagonalIntertwiner_cyclicFrame4 (A.map Complex.ofRealHom)
    B z (fun i=>(cyclicGridVector4 k i:ℂ)) h)
  have hmap : ((cyclicFrameAt4 A (cyclicGridVector4 k)).map Complex.ofRealHom).det=
      ((cyclicFrameAt4 A (cyclicGridVector4 k)).det:ℂ) := (RingHom.map_det Complex.ofRealHom _).symm
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,←cyclicFrameAt4_map,hmap,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,norm_prod] at he
  have hg : (∏ i : Fin 4,‖(B*ᵥ(fun j=>(cyclicGridVector4 k j:ℂ))) i‖)=‖gridRowProduct4 B k‖ := by
    rw [gridRowProduct4,norm_prod]
  rw [hg] at he
  refine ⟨k,?_⟩
  -- Keep the true determinant factor rather than an implicit inverse matrix bound.
  have hh : δ*‖(Matrix.vandermonde z).det‖≤24*|(cyclicFrameAt4 A (cyclicGridVector4 k)).det| := by
    calc
      _ ≤ ‖gridRowProduct4 B k‖*‖(Matrix.vandermonde z).det‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      _ = _ := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (normalizedRows4_det_bound B hB) (abs_nonneg _)
  calc δ/24*‖(Matrix.vandermonde z).det‖ = (δ*‖(Matrix.vandermonde z).det‖)/24 := by ring
    _ ≤ |(cyclicFrameAt4 A (cyclicGridVector4 k)).det| := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<24)).mpr
      simpa [mul_comm] using hh


end TruthMines.Results.GL4BeyondEndoscopy
