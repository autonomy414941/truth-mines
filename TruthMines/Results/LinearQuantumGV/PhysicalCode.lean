module
public import TruthMines.Results.LinearQuantumGV.PhysicalGates

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix TruthMines.Core TruthMines.Results.UnboundedAncillaMagicHamiltonians

private def ZeroChecks {n : ℕ} (k : ℕ) (x : QubitBasis n) : Prop :=
  ∀ i : Fin n, k ≤ i.val → x i = false

private def zeroChecksEquiv {n k : ℕ} (hk : k ≤ n) :
    {x : QubitBasis n // ZeroChecks k x} ≃ QubitBasis k where
  toFun x i := x.1 (Fin.castLE hk i)
  invFun x := ⟨fun i => if h : i.val<k then x ⟨i.val,h⟩ else false,by
    intro i hi; simp [not_lt.mpr hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i.val<k
    · simp [h]
    · simp [h,x.2 i (Nat.le_of_not_gt h)]
  right_inv x := by
    funext i
    simp [i.isLt]

theorem inputProjector_conjTranspose (n k : ℕ) :
    (inputProjector n k)ᴴ = inputProjector n k := by
  classical
  unfold inputProjector
  ext x y
  by_cases h : x=y
  · subst y
    simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  · simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm h]

theorem inputProjector_idempotent (n k : ℕ) :
    inputProjector n k * inputProjector n k = inputProjector n k := by
  classical
  unfold inputProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : ZeroChecks k x <;> simp [ZeroChecks] at h ⊢ <;> simp [h]

theorem inputProjector_trace {n k : ℕ} (hk : k ≤ n) :
    (inputProjector n k).trace = (2 : ℂ)^k := by
  classical
  have hc := Fintype.card_congr (zeroChecksEquiv hk)
  simp only [Fintype.card_subtype,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hc
  unfold inputProjector Matrix.trace
  simp only [Matrix.diag_apply,Matrix.diagonal_apply_eq]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  norm_cast
  unfold ZeroChecks at hc
  rw [← Finset.filter_congr_decidable univ
    (fun x : QubitBasis n => ∀ i : Fin n, k ≤ i.val → x i=false)
    (fun x => Classical.propDecidable (∀ i : Fin n, k ≤ i.val → x i=false))]
  exact hc

theorem inputProjector_nonNormalizer {n k : ℕ} {p : PauliLabel n}
    (hp : ¬InputNormalizer k p) :
    inputProjector n k * pauliMatrixOfLabel p * inputProjector n k = 0 := by
  classical
  unfold InputNormalizer at hp
  push Not at hp
  obtain ⟨i,hi,hpi⟩ := hp
  ext x y
  unfold inputProjector
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Matrix.of_apply,Matrix.zero_apply]
  by_cases hx : ZeroChecks k x
  · by_cases hy : ZeroChecks k y
    · have hzero : pauliMatrixOfLabel p x y=0 := by
        unfold pauliMatrixOfLabel
        rw [pauliString_entry_zmod2]
        have hne : qubitEquivZMod2 n x ≠ qubitEquivZMod2 n y +
            pauliXVec (fun j => pauliIndex (p.1 j) (p.2 j)) := by
          intro h
          have h' := congrFun h i
          rw [pauliIndex_x] at h'
          simp [qubitEquivZMod2,bitEquivZMod2,hx i hi,hy i hi] at h'
          exact hpi h'.symm
        simp [hne]
      simp [ZeroChecks] at hx hy
      simp [hx,hy,hzero]
    · simp [ZeroChecks] at hy
      simp [hy]
  · simp [ZeroChecks] at hx
    simp [hx]

theorem physicalPure_of_pure {n s k : ℕ} (A : Architecture n s)
    (seed : Word s) (hk : k ≤ n) (δ : ℝ) (h : PureDistance A seed k δ) :
    PhysicalPureDistance A seed k δ := by
  classical
  rcases architecture_physically_realized A seed with ⟨hU,hconj⟩
  let U := runMatrix A seed
  let P0 := inputProjector n k
  have hu : U*Uᴴ=1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  have huh : Uᴴ*U=1 := by
    have hUm : U ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := hU
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUm)
  change (U*P0*Uᴴ)ᴴ=U*P0*Uᴴ ∧
    (U*P0*Uᴴ)*(U*P0*Uᴴ)=U*P0*Uᴴ ∧
    (U*P0*Uᴴ).trace=(2:ℂ)^k ∧
    ∀ q : PauliLabel n, q≠0 → (pauliWeight q : ℝ)≤δ*(n:ℝ) →
      (U*P0*Uᴴ)*pauliMatrixOfLabel q*(U*P0*Uᴴ)=0
  refine ⟨?_,?_,?_,?_⟩
  · simp [P0,Matrix.conjTranspose_mul,inputProjector_conjTranspose,Matrix.mul_assoc]
  · calc
      _ = U*P0*(Uᴴ*U)*P0*Uᴴ := by noncomm_ring
      _ = _ := by
        rw [huh,Matrix.mul_one]
        rw [show U*P0*P0*Uᴴ=U*(P0*P0)*Uᴴ by noncomm_ring]
        rw [show P0*P0=P0 from inputProjector_idempotent n k]
  · rw [Matrix.trace_mul_comm (U*P0) Uᴴ,← Matrix.mul_assoc,huh,Matrix.one_mul]
    exact inputProjector_trace hk
  · intro q hq hwt
    let e := runGateListEquiv (enactedGates A seed)
    let p := e.symm q
    have hrun : runLabel A seed p = q := e.apply_symm_apply q
    have hp : p ≠ 0 := by
      intro hp
      apply hq
      rw [← hrun,hp]
      exact runGateList_zero _
    have hnon : ¬InputNormalizer k p := fun hn => not_lt_of_ge hwt (by simpa [hrun] using h p hp hn)
    have hz : P0*pauliMatrixOfLabel p*P0=0 := inputProjector_nonNormalizer hnon
    obtain ⟨b,hb⟩ := hconj p
    change U*pauliMatrixOfLabel p*Uᴴ=(if b then (-1:ℂ) else 1) • pauliMatrixOfLabel (runLabel A seed p) at hb
    rw [hrun] at hb
    have hs : pauliMatrixOfLabel q=(if b then (-1:ℂ) else 1) • (U*pauliMatrixOfLabel p*Uᴴ) := by
      rw [hb,smul_smul]
      cases b <;> simp
    rw [hs,Matrix.mul_smul,Matrix.smul_mul]
    have he : (U*P0*Uᴴ)*(U*pauliMatrixOfLabel p*Uᴴ)*(U*P0*Uᴴ) =
        U*P0*(Uᴴ*U)*pauliMatrixOfLabel p*(Uᴴ*U)*P0*Uᴴ := by noncomm_ring
    rw [he,huh,Matrix.mul_one,Matrix.mul_one]
    rw [show U*P0*pauliMatrixOfLabel p*P0*Uᴴ=U*(P0*pauliMatrixOfLabel p*P0)*Uᴴ by noncomm_ring,hz]
    simp

end TruthMines.Results.LinearQuantumGV
