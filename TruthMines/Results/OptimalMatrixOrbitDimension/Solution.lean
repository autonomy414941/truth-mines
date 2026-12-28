module

public import TruthMines.Results.OptimalMatrixOrbitDimension.Statement
public import TruthMines.Results.OptimalMatrixOrbitDimension.LowerBounds
public import TruthMines.Results.OptimalMatrixOrbitDimension.GramSqrtCoLipschitz
public import TruthMines.Results.OptimalMatrixOrbitDimension.HermitianCoordinates

/-! # Sharp real target dimension and an explicit distortion gap for arbitrary embeddings -/

@[expose] public section

open scoped Matrix.Norms.Frobenius
namespace TruthMines.Results.OptimalMatrixOrbitDimension

private theorem admits_from_gram {𝕜 : Type*} [RCLike 𝕜] {r n m : ℕ} {J : Type*} [Fintype J]
    (b : OrthonormalBasis J ℝ 𝕜) (hm : Fintype.card (HermitianIndex n J)≤m) :
    AdmitsDistortion 𝕜 r n m (Real.sqrt 2) := by
  classical
  obtain ⟨e⟩ : Nonempty (HermitianIndex n J ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let I := LinearIsometry.piLpExtendByZero 2 ℝ ℝ e
  let F (A : Rect 𝕜 r n) := (Real.sqrt 2)⁻¹ • I (hermitianCoordinates b (gramRoot A))
  have hs : 0 < Real.sqrt 2 := by positivity
  have hd (A B : Rect 𝕜 r n) : dist (F A) (F B)=‖gramRoot A-gramRoot B‖/Real.sqrt 2 := by
    simp only [F,dist_eq_norm,← smul_sub,norm_smul,← map_sub,I.norm_map,hermitianCoordinates_sub]
    rw [hermitianCoordinates_norm b _ ((gramRoot_psd A).1.sub (gramRoot_psd B).1),
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le),div_eq_inv_mul]
  refine ⟨F,fun U A => ?_,fun A B => ⟨?_,?_⟩⟩
  · simp only [F,gramRoot_left_unitary]
  · rw [hd]
    change _ ≤ ⨅ U : Matrix.unitaryGroup (Fin r) 𝕜, ‖A-(U:Matrix (Fin r) (Fin r) 𝕜)*B‖
    apply le_ciInf
    intro U
    apply (div_le_iff₀ hs).2
    have hh := gramRoot_upper A ((U:Matrix (Fin r) (Fin r) 𝕜)*B)
    rw [gramRoot_left_unitary U B,mul_comm (Real.sqrt 2)] at hh
    exact hh
  · have hmul (a : ℝ) : Real.sqrt 2*(a/Real.sqrt 2)=a := by field_simp
    rw [hd,hmul]
    exact gramRoot_lower A B

theorem optimalOrbitDimension : Claim.optimalOrbitDimension := by
  intro r n m hr hn
  refine ⟨⟨fun h => ?_,real_dimension_obstruction hr hn⟩,⟨fun h => ?_,complex_dimension_obstruction hr hn⟩⟩
  · apply admits_from_gram (stdOrthonormalBasis ℝ ℝ)
    simp only [HermitianIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Module.finrank_self,mul_one]
    have hc := card_upper_twice n
    have he : n*(n+1)=2*(n+Fintype.card (Upper n)) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      simp only [Nat.succ_sub_one] at hc
      calc
        _ = (k+1)*k+2*(k+1) := by simp only [Nat.succ_eq_add_one]; ring
        _ = _ := by rw [←hc]; simp only [Nat.succ_eq_add_one]; ring
    omega
  · apply admits_from_gram (stdOrthonormalBasis ℝ ℂ)
    simp only [HermitianIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Complex.finrank_real_complex]
    have hc := card_upper_twice n
    have he : n*n=n+Fintype.card (Upper n)*2 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      simp only [Nat.succ_sub_one] at hc
      rw [mul_comm (Fintype.card _) 2,hc]; simp only [Nat.succ_eq_add_one]; ring
    omega

end TruthMines.Results.OptimalMatrixOrbitDimension
