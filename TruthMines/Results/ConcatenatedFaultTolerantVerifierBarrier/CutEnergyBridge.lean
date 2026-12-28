module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CutOrthogonality
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RectangleProbability

/-! Exact local kernel comparisons for the genuine ABN parent and arbitrary
kernel-preserving positive-contraction rescalings. The remaining probability
is the actual memory-wire sign-disagreement event, not a check-weight proxy. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

private theorem diagonal_zeroOnPair_actsOutside {n : ℕ} (u v : Fin n) (f : ABNOut n → ℂ) :
    ActsOutsidePair u v (Matrix.diagonal (fun x => f (zeroOnPair u v x))) := by
  intro x z
  by_cases hxz : x = z
  · subst z
    simp
  · have h : x u = z u ∧ x v = z v →
        zeroOnPair u v x ≠ zeroOnPair u v z := by
      intro hab hh
      apply hxz
      funext w
      by_cases hu : w = u
      · subst w; exact hab.1
      · by_cases hv : w = v
        · subst w; exact hab.2
        · simpa [zeroOnPair, hu, hv] using congrFun hh w
    by_cases hp : x u = z u ∧ x v = z v
    · simp [hxz, hp, h hp]
    · simp [hxz, hp]

/-- Actual NO Bell prefix through the memory identity gate, so that the
memory Pauli is included before the coset cut. -/
def ftConcatPreCutState {D L : ℕ} (hMem : 6*L+1 < D)
    (P : Fin D × Fin (2^D) → ABNBellLabel) : ABNOut (2^D) → ℂ :=
  abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ))
    P (6*L+2) (by omega) (abnBasisKet 0)

/-- Replacing the memory sign by its value with the given pair set to zero
makes it act exclusively outside that pair. -/
def ftConcatSignedKernelLayers {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (s:ABNOut (2^D)→ℂ)
    (hMem : 6*L+1 < D) (g : ABNTwoQubitGate (2^D)) :
    Fin D → Matrix (ABNOut (2^D)) (ABNOut (2^D)) ℂ :=
  Function.update (ftConcatSignedLayers hqD s) ⟨6*L+1,hMem⟩
    (Matrix.diagonal fun x => s (zeroOnPair g.j₁ g.j₂ x))

theorem ftConcatSignedKernelLayers_unitary {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (s:ABNOut (2^D)→ℂ)
    (hs:∀ x,‖s x‖=1)
    (hMem : 6*L+1 < D) (g : ABNTwoQubitGate (2^D)) (i : Fin D) :
    ftConcatSignedKernelLayers hqD s hMem g i ∈ Matrix.unitaryGroup (ABNOut (2^D)) ℂ := by
  unfold ftConcatSignedKernelLayers
  by_cases hi : i = ⟨6*L+1,hMem⟩
  · subst i; rw [Function.update_self]
    apply Matrix.diagonal_mem_unitary.mpr
    apply Pi.mem_unitary_iff.mpr
    intro x
    rw [Unitary.mem_iff_self_mul_star, TruthMines.Core.complex_mul_star_eq_norm_sq,
      hs]
    norm_num
  · rw [Function.update_of_ne hi]
    exact ftConcatSignedLayers_unitary hqD s hs i

/-- The exact event on a Bell trajectory where the memory cut and its
pair-excluded kernel comparator disagree anywhere on the actual state support. -/
def ftConcatSignedBadMemorySign {D L : ℕ} (_hqD : ftConcatBlockExp L ≤ D) (s:ABNOut (2^D)→ℂ)
    (hMem : 6*L+1 < D) (g : ABNTwoQubitGate (2^D))
    (P : Fin D × Fin (2^D) → ABNBellLabel) : Prop :=
  ∃ x : ABNOut (2^D), ftConcatPreCutState hMem P x ≠ 0 ∧
    s x ≠ s (zeroOnPair g.j₁ g.j₂ x)

private theorem signed_kernel_prefix_mem {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (s:ABNOut (2^D)→ℂ)
    (hMem : 6*L+1 < D) (g : ABNTwoQubitGate (2^D)) (P : Fin D × Fin (2^D) → ABNBellLabel) :
    abnCustomPrefix (ftConcatSignedKernelLayers hqD s hMem g) P (6*L+2) (by omega) (abnBasisKet 0) =
      Matrix.diagonal (fun x => s (zeroOnPair g.j₁ g.j₂ x)) *ᵥ
        ftConcatPreCutState hMem P := by
  change abnCustomPrefix (ftConcatSignedKernelLayers hqD s hMem g) P ((6*L+1)+1) (by omega)
    (abnBasisKet 0) = _
  unfold abnCustomPrefix
  dsimp only
  have hpre :
      abnCustomPrefix (ftConcatSignedKernelLayers hqD s hMem g) P (6*L+1) (by omega) (abnBasisKet 0) =
      abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ))
        P (6*L+1) (by omega) (abnBasisKet 0) := by
    apply abnCustomPrefix_congr
    intro ℓ hℓ
    have hn : ℓ ≠ ⟨6*L+1,hMem⟩ := by
      intro he
      have hv := congrArg Fin.val he
      change ℓ.1 = 6*L+1 at hv
      omega
    unfold ftConcatSignedKernelLayers ftConcatSignedLayers
    rw [Function.update_of_ne hn]
    simp [show ℓ.1 ≠ 6*L+1 by omega]
  rw [hpre]
  unfold ftConcatSignedKernelLayers
  rw [Function.update_self]
  unfold ftConcatPreCutState
  change _ = Matrix.diagonal _ *ᵥ
    abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ))
      P ((6*L+1)+1) (by omega) (abnBasisKet 0)
  conv_rhs => rw [abnCustomPrefix]
  rw [memLayer_unitary_eq_one hqD hMem, Matrix.one_mulVec]

private theorem signed_cut_kernel_prefix_eq_of_not_bad {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (s:ABNOut (2^D)→ℂ)
    (hMem : 6*L+1 < D) (g : ABNTwoQubitGate (2^D)) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (h : ¬ftConcatSignedBadMemorySign hqD s hMem g P) :
    abnCustomPrefix (ftConcatSignedLayers hqD s) P D (le_refl _) (abnBasisKet 0) =
      abnCustomPrefix (ftConcatSignedKernelLayers hqD s hMem g) P D (le_refl _) (abnBasisKet 0) := by
  have hmem :
      abnCustomPrefix (ftConcatSignedLayers hqD s) P (6*L+2) (by omega) (abnBasisKet 0) =
      abnCustomPrefix (ftConcatSignedKernelLayers hqD s hMem g) P (6*L+2) (by omega) (abnBasisKet 0) := by
    rw [signed_prefix_mem hqD hMem s, signed_kernel_prefix_mem hqD s hMem]
    funext x
    simp only [Matrix.mulVec_diagonal]
    change s x * ftConcatPreCutState hMem P x =
      s (zeroOnPair g.j₁ g.j₂ x) * ftConcatPreCutState hMem P x
    by_cases hx : ftConcatPreCutState hMem P x = 0
    · simp [hx]
    · have he : s x = s (zeroOnPair g.j₁ g.j₂ x) :=
        by
          by_contra hn
          exact h ⟨x,hx,hn⟩
      rw [he]
  have hfinal : ∀ t (ht : t≤D), 6*L+2≤t →
      abnCustomPrefix (ftConcatSignedLayers hqD s) P t ht (abnBasisKet 0) =
      abnCustomPrefix (ftConcatSignedKernelLayers hqD s hMem g) P t ht (abnBasisKet 0) := by
    intro t
    induction t with
    | zero => intro _ hh; omega
    | succ t ih =>
      intro ht hh
      by_cases he : t+1=6*L+2
      · have hte : t=6*L+1 := by omega
        subst t; exact hmem
      · rw [abnCustomPrefix, abnCustomPrefix, ih (Nat.le_of_succ_le ht) (by omega)]
        have hn : (⟨t,ht⟩ : Fin D) ≠ ⟨6*L+1,hMem⟩ := by
          intro hEq
          have hv := congrArg Fin.val hEq
          change t = 6*L+1 at hv
          omega
        unfold ftConcatSignedKernelLayers
        rw [Function.update_of_ne hn]
  exact hfinal D (le_refl _) (by omega)

/-- The all-block comparator is the corresponding signed comparator. -/
def ftConcatKernelLayers {D L : ℕ} (hqD:ftConcatBlockExp L≤D)
    (hMem:6*L+1<D) (g:ABNTwoQubitGate (2^D)) :
    Fin D→Matrix (ABNOut (2^D)) (ABNOut (2^D)) ℂ :=
  ftConcatSignedKernelLayers hqD (ftConcatCutSign hqD) hMem g

theorem ftConcatKernelLayers_unitary {D L : ℕ} (hqD:ftConcatBlockExp L≤D)
    (hMem:6*L+1<D) (g:ABNTwoQubitGate (2^D)) (i:Fin D) :
    ftConcatKernelLayers hqD hMem g i∈Matrix.unitaryGroup (ABNOut (2^D)) ℂ :=
  ftConcatSignedKernelLayers_unitary hqD _ (norm_ftConcatCutSign hqD) hMem g i

def ftConcatBadMemorySign {D L : ℕ} (hqD:ftConcatBlockExp L≤D)
    (hMem:6*L+1<D) (g:ABNTwoQubitGate (2^D)) (P:Fin D×Fin (2^D)→ABNBellLabel):Prop :=
  ftConcatSignedBadMemorySign hqD (ftConcatCutSign hqD) hMem g P

private theorem norm_sq_sub_le_four {ι : Type} [Fintype ι] {u v : ι → ℂ}
    (hu : IsUnitVec u) (hv : IsUnitVec v) : (∑ i, ‖u i-v i‖^2) ≤ 4 := by
  calc
    _ ≤ ∑ i, (2*‖u i‖^2 + 2*‖v i‖^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := norm_sub_le (u i) (v i)
      have ht := mul_nonneg (sub_nonneg.mpr h) (show 0≤‖u i-v i‖+‖u i‖+‖v i‖ by positivity)
      nlinarith [sq_nonneg (‖u i‖-‖v i‖)]
    _ = _ := by
      unfold IsUnitVec at hu hv
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu,hv]
      norm_num

/-- The exact kernel comparison bounds every admissible rescaled
memory term by four times its sign-disagreement probability. -/
theorem expVal_ftConcatSigned_memory_rescaled_le {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (s:ABNOut (2^D)→ℂ)
    (hs:∀ x,‖s x‖=1) (hMem : 6*L+1 < D) {δ : ℝ} (hδ : 0<δ)
    (g : ABNTwoQubitGate (2^D))
    (hg : g ∈ ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩)
    (H : ABNMat (2^D) D)
    (hH : IsKernelNormOneRescaled (abnGatePropTerm ⟨6*L+1,hMem⟩ g δ) H) :
    expVal H (ftConcatSignedPsi hqD s δ) ≤
      4 * bellEventWeight δ (ftConcatSignedBadMemorySign hqD s hMem g) := by
  classical
  let V := ftConcatSignedKernelLayers hqD s hMem g
  let W := ftConcatSignedLayers hqD s
  let Ψ₀ := abnCustomPEPSVec V δ (abnBasisKet 0)
  have hU := (isWirePartitionLayer_ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩).1 g hg
  have hgU := ftConcatVerifierLayersL_idle_mem hqD hMem g hg
  have hker : abnGatePropTerm ⟨6*L+1,hMem⟩ g δ *ᵥ Ψ₀ = 0 := by
    apply abnGatePropTerm_mulVec_abnCustomPEPSVec_eq_zero (show 0<D by omega) V hδ _ _ g hU
      (diagonal_zeroOnPair_actsOutside g.j₁ g.j₂ (s))
    rw [abnGateUnitary_eq_one_of_U_eq_one hgU, Matrix.mul_one]
    exact Function.update_self _ _ _
  refine (expVal_le_norm_sub_sq_of_isKernelNormOneRescaled hH (ftConcatSignedPsi hqD s δ) hker).trans ?_
  change (∑ x : ABNSystem (2^D) D, ‖(abnCustomPEPSVec W δ (abnBasisKet 0) -
      abnCustomPEPSVec V δ (abnBasisKet 0)) x‖^2) ≤ _
  rw [abnCustomPEPSVec, abnCustomPEPSVec, norm_sq_sub_abnBellFamilyVec, bellEventWeight_eq_sum]
  have hpoint (P : Fin D × Fin (2^D) → ABNBellLabel) :
      (blockBellWeight δ P)^2 * (∑ y : ABNOut (2^D),
        ‖abnCustomPrefix W P D (le_refl D) (abnBasisKet 0) y -
          abnCustomPrefix V P D (le_refl D) (abnBasisKet 0) y‖^2) ≤
        4 * (if ftConcatSignedBadMemorySign hqD s hMem g P then (blockBellWeight δ P)^2 else 0) := by
    classical
    by_cases hP : ftConcatSignedBadMemorySign hqD s hMem g P
    · rw [ite_eq_left hP, mul_comm 4]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact norm_sq_sub_le_four
        (isUnitVec_abnCustomPrefix (ftConcatSignedLayers_unitary hqD s hs) P D (le_refl _)
          (isUnitVec_abnBasisKet 0))
        (isUnitVec_abnCustomPrefix (ftConcatSignedKernelLayers_unitary hqD s hs hMem g) P D (le_refl _)
          (isUnitVec_abnBasisKet 0))
    · rw [ite_eq_right hP]
      have he : abnCustomPrefix W P D (le_refl _) (abnBasisKet 0) =
          abnCustomPrefix V P D (le_refl _) (abnBasisKet 0) :=
        signed_cut_kernel_prefix_eq_of_not_bad hqD s hMem g P hP
      rw [he]; simp
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun P _ => hpoint P

/-- No propagation energy away from the actual memory slice, even under
kernel-exact rescaling. -/
theorem expVal_ftConcatSigned_nonmemory_rescaled_zero {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (s:ABNOut (2^D)→ℂ)
    (hD : 0<D) {δ : ℝ} (hδ : 0<δ)
    (i : Fin D) (hi : i.1 ≠ 6*L+1) (g : ABNTwoQubitGate (2^D))
    (hg : g ∈ ftConcatVerifierLayersL false D L i) (H : ABNMat (2^D) D)
    (hH : IsKernelNormOneRescaled (abnGatePropTerm i g δ) H) :
    expVal H (ftConcatSignedPsi hqD s δ) = 0 := by
  have hpart := isWirePartitionLayer_ftConcatVerifierLayersL false D L i
  obtain ⟨R,hR,hfac⟩ := isWirePartitionLayer_prod_factor hpart hg
  have he : ftConcatSignedLayers hqD s i = R * abnGateUnitary g := by
    unfold ftConcatSignedLayers
    simp only [hi, ↓reduceIte]
    ext x z
    rw [abnLayerUnitary, hfac x z, (actsOutsidePair_mul_abnGateUnitary_entry g hR x z).2, mul_comm]
  have hk := abnGatePropTerm_mulVec_abnCustomPEPSVec_eq_zero hD (ftConcatSignedLayers hqD s)
    hδ (abnBasisKet 0) i g (hpart.1 g hg) hR he
  have hzero : H *ᵥ ftConcatSignedPsi hqD s δ = 0 := (hH.2.2 _).1 hk
  unfold expVal; rw [hzero, dotProduct_zero, Complex.zero_re]

/-- The actual input checks also have zero energy for all the admissible
rescalings. -/
theorem expVal_ftConcatSigned_init_rescaled_zero {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (s:ABNOut (2^D)→ℂ)
    (hD : 0<D) {δ : ℝ} (hδ : 0<δ) (j : Fin (2^D)) (hj : j.1 < ftConcatAncCount D L)
    (H : ABNMat (2^D) D) (hH : IsKernelNormOneRescaled (abnSingleInTerm hD j δ) H) :
    expVal H (ftConcatSignedPsi hqD s δ) = 0 := by
  have hinit : ABNInitValid (ftConcatAncCount D L) (abnBasisKet (0 : ABNOut (2^D))) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := hx
    have hne : x ≠ 0 := by intro he; apply hi; rw [he]; rfl
    simp [abnBasisKet, hne]
  have hk := abnSingleInTerm_mulVec_abnCustomPEPSVec_eq_zero hD (ftConcatSignedLayers hqD s) hδ hinit hj
  have hzero : H *ᵥ ftConcatSignedPsi hqD s δ = 0 := (hH.2.2 _).1 hk
  unfold expVal; rw [hzero, dotProduct_zero, Complex.zero_re]

/-- All-block memory estimate as the specialization used by the original cut. -/
theorem expVal_ftConcatCut_memory_rescaled_le {D L : ℕ} (hqD:ftConcatBlockExp L≤D)
    (hMem:6*L+1<D) {δ:ℝ} (hδ:0<δ) (g:ABNTwoQubitGate (2^D))
    (hg:g∈ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩) (H:ABNMat (2^D) D)
    (hH:IsKernelNormOneRescaled (abnGatePropTerm ⟨6*L+1,hMem⟩ g δ) H):
    expVal H (ftConcatPsiNo hqD δ) ≤ 4*bellEventWeight δ (ftConcatBadMemorySign hqD hMem g) :=
  expVal_ftConcatSigned_memory_rescaled_le hqD _ (norm_ftConcatCutSign hqD) hMem hδ g hg H hH

theorem expVal_ftConcatCut_nonmemory_rescaled_zero {D L : ℕ} (hqD:ftConcatBlockExp L≤D)
    (hD:0<D) {δ:ℝ} (hδ:0<δ) (i:Fin D) (hi:i.1≠6*L+1) (g:ABNTwoQubitGate (2^D))
    (hg:g∈ftConcatVerifierLayersL false D L i) (H:ABNMat (2^D) D)
    (hH:IsKernelNormOneRescaled (abnGatePropTerm i g δ) H):
    expVal H (ftConcatPsiNo hqD δ)=0 :=
  expVal_ftConcatSigned_nonmemory_rescaled_zero hqD _ hD hδ i hi g hg H hH

theorem expVal_ftConcatCut_init_rescaled_zero {D L : ℕ} (hqD:ftConcatBlockExp L≤D)
    (hD:0<D) {δ:ℝ} (hδ:0<δ) (j:Fin (2^D)) (hj:j.1<ftConcatAncCount D L)
    (H:ABNMat (2^D) D) (hH:IsKernelNormOneRescaled (abnSingleInTerm hD j δ) H):
    expVal H (ftConcatPsiNo hqD δ)=0 :=
  expVal_ftConcatSigned_init_rescaled_zero hqD _ hD hδ j hj H hH


end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
