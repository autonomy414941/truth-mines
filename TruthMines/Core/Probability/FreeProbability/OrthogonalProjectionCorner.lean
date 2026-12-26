/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HaarProjectionCompression
public import Mathlib.Logic.Equiv.Fintype

/-! # Haar random projection products in arbitrary orthogonal corners -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal ComplexOrder MatrixOrder
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

/-- Every rank-P Hermitian idempotent belongs to the canonical unitary
orbit. The proof sorts its actual zero-one eigenvalues by a finite
permutation, including the rank-zero and full-rank limits. -/
theorem orthogonalProjection_unitary_orbit (P Q : ℕ) (A : Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ)
    (hA : A.IsHermitian) (hid : A*A=A) (hrank : A.rank=P) :
    ∃ v : UN (P+Q), A=v.val*coordinateProjection P Q*v.valᴴ := by
  classical
  let u : UN (P+Q):=hA.eigenvectorUnitary
  let d : Fin (P+Q)→ℝ:=hA.eigenvalues
  let D:=realDiagonal d
  have hu : u.valᴴ*u.val=1 := Matrix.UnitaryGroup.star_mul_self u
  have hv : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.prop
  have hspec : A=u.val*D*u.valᴴ := by
    rw [hA.spectral_theorem,Unitary.conjStarAlgAut_apply]
    rfl
  have hconj : u.valᴴ*A*u.val=D := by
    rw [hspec]
    calc
      _ = (u.valᴴ*u.val)*D*(u.valᴴ*u.val) := by noncomm_ring
      _ = _ := by rw [hu,one_mul,mul_one]
  have hDD : D*D=D := by
    rw [← hconj]
    calc
      _ = u.valᴴ*A*(u.val*u.valᴴ)*A*u.val := by noncomm_ring
      _ = _ := by rw [hv,mul_one,Matrix.mul_assoc u.valᴴ A A,hid]
  have hd (i : Fin (P+Q)) : d i=0 ∨ d i=1 := by
    have hh := congrArg (fun B : Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ=>B i i) hDD
    change (realDiagonal d*realDiagonal d) i i=realDiagonal d i i at hh
    rw [realDiagonal,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq] at hh
    have hh' : d i*d i=d i := by exact_mod_cast hh
    rcases mul_eq_zero.mp (show d i*(d i-1)=0 by linarith) with h0|h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hcard : Fintype.card {i : Fin (P+Q)//d i≠0}=P := by
    have hdu : IsUnit u.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
    have hdv : IsUnit u.valᴴ.det := by rw [Matrix.det_conjTranspose]; exact hdu.star
    rw [hspec,Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdv,Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdu,
      ] at hrank
    change (realDiagonal d).rank=P at hrank
    rw [realDiagonal,Matrix.rank_diagonal] at hrank
    have he : {i : Fin (P+Q)//(d i:ℂ)≠0} ≃ {i : Fin (P+Q)//d i≠0} :=
      Equiv.subtypeEquivRight (fun i=>by simp)
    exact (Fintype.card_congr he).symm.trans hrank
  let e : Fin P ≃ {i : Fin (P+Q)//d i≠0} := Fintype.equivOfCardEq (by simp [hcard])
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castAdd Q : Fin P→Fin (P+Q)) (fun i=> (e i).val) (Fin.castAdd_injective P Q)
    (Subtype.val_injective.comp e.injective)
  have hds (j : Fin (P+Q)) : d (σ j)=if j.val<P then 1 else 0 := by
    by_cases hj:j.val<P
    · rw [if_pos hj]
      let i : Fin P:=⟨j.val,hj⟩
      have he : Fin.castAdd Q i=j := by ext; rfl
      have h' := hσ i
      rw [he] at h'
      exact (hd _).resolve_left (h' ▸ (e i).prop)
    · rw [if_neg hj]
      by_contra hn
      let j' : {i : Fin (P+Q)//d i≠0}:=⟨σ j,hn⟩
      let i:=e.symm j'
      have hi : (e i).val=σ j := by simp [i,j']
      have he := hσ i
      rw [hi] at he
      have hEq:=σ.injective he
      exact hj (by rw [← hEq]; exact i.isLt)
  let V : Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ := fun i j=>u.val i (σ j)
  have hV : V*Vᴴ=1 := by
    ext i j
    change (∑ k,u.val i (σ k)*star (u.val j (σ k)))=(1:Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ) i j
    calc
      _ = ∑ k,u.val i k*star (u.val j k) := Fintype.sum_equiv σ _ _ (fun k=>rfl)
      _ = _ := congrArg (fun B : Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ=>B i j) hv
  refine ⟨⟨V,Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hV)⟩,?_⟩
  rw [hspec]
  change u.val*D*u.valᴴ=V*coordinateProjection P Q*Vᴴ
  ext i j
  change (∑ k,(u.val*D) i k*star (u.val j k))=∑ k,(V*coordinateProjection P Q) i k*star (V j k)
  unfold D realDiagonal coordinateProjection
  simp_rw [Matrix.mul_diagonal]
  symm
  calc
    _ = ∑ k,u.val i (σ k)*(d (σ k):ℂ)*star (u.val j (σ k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hds]
      by_cases hk:k.val<P <;> simp [V,hk]
    _ = _ := Fintype.sum_equiv σ _ _ (fun k=>rfl)

/-- Haar conjugation of any rank-P orthogonal projection gives the
same uniform orbit as the canonical diagonal representative. -/
theorem haarProjectionOrbit_reference (P Q : ℕ) [NeZero (P+Q)]
    (A : Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ) (hA : A.IsHermitian)
    (hid : A*A=A) (hrank : A.rank=P) :
    Measure.map (fun u : UN (P+Q)=>u.val*A*u.valᴴ) (unHaar (P+Q))=haarProjectionOrbit P Q := by
  obtain ⟨v,hv⟩ := orthogonalProjection_unitary_orbit P Q A hA hid hrank
  rw [hv]
  have he : (fun u : UN (P+Q)=>u.val*(v.val*coordinateProjection P Q*v.valᴴ)*u.valᴴ) =
      (fun u : UN (P+Q)=>u.val*coordinateProjection P Q*u.valᴴ) ∘ (·*v) := by
    funext u
    simp [Function.comp_apply,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hm : Measurable (fun u : UN (P+Q)=>u.val*coordinateProjection P Q*u.valᴴ) :=
    ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul continuous_subtype_val.matrix_conjTranspose).measurable
  rw [he,← Measure.map_map hm (by fun_prop),map_mul_right_eq_self]
  rfl


theorem coordinateFrame_projection (N Q : ℕ) (h : N≤N+Q) :
    let E:=firstRows h (1:Matrix (Fin (N+Q)) (Fin (N+Q)) ℂ)
    Eᴴ*E=coordinateProjection N Q := by
  classical
  dsimp
  ext i j
  change (∑ k : Fin N,
      star ((1:Matrix (Fin (N+Q)) (Fin (N+Q)) ℂ) (Fin.castLE h k) i)*
      (1:Matrix (Fin (N+Q)) (Fin (N+Q)) ℂ) (Fin.castLE h k) j)=_
  unfold coordinateProjection
  by_cases hij:i=j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi:i.val<N
    · let k : Fin N:=⟨i.val,hi⟩
      have hk : Fin.castLE h k=i := by ext; rfl
      rw [Finset.sum_eq_single k]
      · simp [Matrix.one_apply,hk,hi]
      · intro l _ hl
        have hl' : Fin.castLE h l≠i := fun hli=>hl (Fin.castLE_injective h (hli.trans hk.symm))
        simp [Matrix.one_apply,hl']
      · simp
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro k _
      have hk : Fin.castLE h k≠i := by
        intro he
        exact hi (by rw [← he]; exact k.isLt)
      simp [Matrix.one_apply,hk]
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk:Fin.castLE h k=i
    · have h' : Fin.castLE h k≠j := by simpa [hk] using hij
      simp [Matrix.one_apply,h']
    · simp [Matrix.one_apply,hk]

/-- Every orthogonal rank-N projection has a native orthonormal row
frame identifying the matrix corner with N×N matrices. -/
theorem orthogonalProjection_exists_frame {N M : ℕ} (h : N≤M) (A : Matrix (Fin M) (Fin M) ℂ)
    (hA : A.IsHermitian) (hid : A*A=A) (hrank : A.rank=N) :
    ∃ E : Matrix (Fin N) (Fin M) ℂ, E*Eᴴ=1 ∧ Eᴴ*E=A := by
  obtain ⟨Q,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨v,hv⟩ := orthogonalProjection_unitary_orbit N Q A hA hid hrank
  let E:=firstRows h ((star v).val)
  refine ⟨E,firstRows_unitary h (star v),?_⟩
  let E0:=firstRows h (1:Matrix (Fin (N+Q)) (Fin (N+Q)) ℂ)
  have hE : E=E0*v.valᴴ := by
    change firstRows h v.valᴴ=_
    rw [← firstRows_mul h,one_mul]
  rw [hE,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _ = v.val*(E0ᴴ*E0)*v.valᴴ := by simp [Matrix.mul_assoc]
    _ = _ := by rw [coordinateFrame_projection N Q h,← hv]


/-- The native corner identification, on all matrices in the smaller
matrix algebra, has the stated inverse. -/
theorem orthonormalFrame_compress_expand {N M : ℕ}
    (E : Matrix (Fin N) (Fin M) ℂ) (hE : E*Eᴴ=1)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    E*(Eᴴ*X*E)*Eᴴ=X := by
  calc
    _=(E*Eᴴ)*X*(E*Eᴴ) := by simp [Matrix.mul_assoc]
    _=_ := by rw [hE,Matrix.one_mul,Matrix.mul_one]

theorem orthonormalFrame_expand_compress {N M : ℕ}
    (E : Matrix (Fin N) (Fin M) ℂ) (A : Matrix (Fin M) (Fin M) ℂ)
    (hA : Eᴴ*E=A) (H : Matrix (Fin M) (Fin M) ℂ) :
    Eᴴ*(E*H*Eᴴ)*E=A*H*A := by
  calc
    _=(Eᴴ*E)*H*(Eᴴ*E) := by simp [Matrix.mul_assoc]
    _=_ := by rw [hA]

/-- Collins, Theorem 2.2, for arbitrary fixed orthogonal projections,
with a genuine corner identification and the uniform Haar orbit of
the second projection. No full-rank assumption on the individual
Wishart inputs is needed. -/
theorem orthogonalProjection_corner_wishart_ratio {N P Q : ℕ} [NeZero N] [NeZero (P+Q)]
    (h : N≤P+Q)
    (A B : Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ)
    (hA : A.IsHermitian) (hAA : A*A=A) (hAN : A.rank=N)
    (hB : B.IsHermitian) (hBB : B*B=B) (hBP : B.rank=P) :
    ∃ E : Matrix (Fin N) (Fin (P+Q)) ℂ,
      E*Eᴴ=1 ∧ Eᴴ*E=A ∧
      Measure.map (fun u : UN (P+Q)=>E*(A*(u.val*B*u.valᴴ)*A)*Eᴴ) (unHaar (P+Q)) =
        Measure.map (fun p=>(betaCollect p).2)
          ((standardWishartLaw N P).prod (standardWishartLaw N Q)) := by
  obtain ⟨E,hE,hEA⟩ := orthogonalProjection_exists_frame h A hA hAA hAN
  refine ⟨E,hE,hEA,?_⟩
  have he : (fun u : UN (P+Q)=>E*(A*(u.val*B*u.valᴴ)*A)*Eᴴ) =
      (fun H=>E*H*Eᴴ)∘(fun u : UN (P+Q)=>u.val*B*u.valᴴ) := by
    funext u
    rw [Function.comp_apply,← hEA]
    calc
      _=(E*Eᴴ)*E*(u.val*B*u.valᴴ)*Eᴴ*(E*Eᴴ) := by simp [Matrix.mul_assoc]
      _=_ := by rw [hE,Matrix.one_mul,Matrix.mul_one]
  have h1 : Measurable (fun H : Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ=>E*H*Eᴴ) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have h2 : Measurable (fun u : UN (P+Q)=>u.val*B*u.valᴴ) :=
    ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul continuous_subtype_val.matrix_conjTranspose).measurable
  rw [he,← Measure.map_map h1 h2,haarProjectionOrbit_reference P Q B hB hBB hBP,
    haarProjectionOrbit_compression E,haarProjectionCompression_wishart_ratio h E hE]

end TruthMines.Core.Probability.GaussianSpectral
