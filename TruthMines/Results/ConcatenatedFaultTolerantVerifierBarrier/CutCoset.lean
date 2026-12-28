module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CutStates
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CliffordEvolution

/-! Exact coset-affinity of the diagonal cut on a displaced Shor
codeword superposition: the logical phase changes with a single overall
unit-modulus scalar for *every* prefix Bell assignment. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

private def signBit (b : Fin 2) : ℂ := if b = 0 then 1 else -1

private theorem signBit_add (a b : Fin 2) : signBit (a+b) = signBit a * signBit b := by
  fin_cases a <;> fin_cases b <;> simp [signBit]

/-- In a translated coset, the branch sign is exactly the logical phase
operator times a constant sign of the displacement, even for arbitrary error weight. -/
private theorem concatShorSign_displaced_phase (L : ℕ) (c e : Qubits (Fin (9 ^ L))) :
    signBit (concatShorSign L (c + e)) * cssLogicalPhase (concatShorCode L) 0 c =
      signBit (concatShorSign L e) * cssLogicalPhase (concatShorCode L) 1 c := by
  by_cases hc : IsConcatShorCZ L c
  · rw [concatShorSign_add_of_isConcatShorCZ L e hc, signBit_add]
    have h := concatShorSign_mul_cssLogicalPhase_zero L c
    change signBit (concatShorSign L c) * cssLogicalPhase (concatShorCode L) 0 c =
      cssLogicalPhase (concatShorCode L) 1 c at h
    rw [← h]
    ring
  · have h0 : c ∉ (concatShorCode L).CXperp :=
      fun h => hc ((mem_concatShorCode_cxperp_iff L c).1.1 h).1
    have h1 : c + (concatShorCode L).xBar ∉ (concatShorCode L).CXperp :=
      fun h => hc ((mem_concatShorCode_cxperp_iff L c).2.1 h).1
    simp [cssLogicalPhase, cssLogicalZero, cssLogicalOne, h0, h1]

/-- The exact noiseless encoded state with an independently selected phase
in each true block and zero witnesses. -/
def ftConcatEncodedPhaseBy {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (z : Fin (ftConcatR D L)→Fin 2) : ABNOut (2^D)→ℂ :=
  embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
    (fun b => cssLogicalPhase (macroShorCode L) (z b))
    (fun _ => abnBasisKet 0)

/-- Common phase specialization used by the all-block cut. -/
def ftConcatEncodedPhase {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) (z : Fin 2) :
    ABNOut (2^D)→ℂ :=
  ftConcatEncodedPhaseBy hqD (fun _=>z)

theorem ftConcatCutSign_displaced_phase {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (x e : ABNOut (2 ^ D)) :
    ftConcatCutSign hqD (x+e) * ftConcatEncodedPhase hqD 0 x =
      ftConcatCutSign hqD e * ftConcatEncodedPhase hqD 1 x := by
  unfold ftConcatEncodedPhase ftConcatEncodedPhaseBy embedBlockDataWitnessState
  split_ifs
  · let W : ℂ := ∏ b : Fin (ftConcatR D L),
        abnBasisKet 0 (fun i : Fin (ftConcatCodeLen L) => x (ftConcatWitWire hqD b i))
    change ftConcatCutSign hqD (x+e) *
        ((∏ b : Fin (ftConcatR D L), cssLogicalPhase (macroShorCode L) 0
          (fun i : Fin (3^L*9^L) => x (ftConcatDataWire hqD b i))) * W) =
      ftConcatCutSign hqD e *
        ((∏ b : Fin (ftConcatR D L), cssLogicalPhase (macroShorCode L) 1
          (fun i : Fin (3^L*9^L) => x (ftConcatDataWire hqD b i))) * W)
    have hphase (z : Fin 2) (b : Fin (ftConcatR D L)) :
        cssLogicalPhase (macroShorCode L) z (fun i : Fin (3^L*9^L) =>
          x (ftConcatDataWire hqD b i)) =
          ∏ br : Fin (3 ^ L), cssLogicalPhase (concatShorCode L) z
            (fun i => x (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))) := by
      exact cssLogicalPhase_macroShorCode L z _
    simp_rw [hphase]
    unfold ftConcatCutSign
    -- Keep the common witness factor; combine signs and code amplitudes pointwise.
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    refine Finset.prod_congr rfl fun br _ => ?_
    exact concatShorSign_displaced_phase L
      (fun i => x (ftConcatDataWire hqD b (finProdFinEquiv (br,i))))
      (fun i => e (ftConcatDataWire hqD b (finProdFinEquiv (br,i))))
  · simp

/-- A cut on just one block changes precisely that block's encoded phase
on every displaced coset. All other encoded blocks and witnesses are untouched. -/
theorem ftConcatCutSignOne_displaced_phase {D L : ℕ}
    (hqD : ftConcatBlockExp L ≤ D) (b₀:Fin (ftConcatR D L)) (x e:ABNOut (2^D)) :
    ftConcatCutSignOne hqD b₀ (x+e) * ftConcatEncodedPhase hqD 0 x =
      ftConcatCutSignOne hqD b₀ e * ftConcatEncodedPhaseBy hqD
        (fun b=>if b=b₀ then 1 else 0) x := by
  classical
  unfold ftConcatEncodedPhase ftConcatEncodedPhaseBy embedBlockDataWitnessState
  split_ifs
  · let W : ℂ := ∏ b : Fin (ftConcatR D L),
        abnBasisKet 0 (fun i : Fin (ftConcatCodeLen L) => x (ftConcatWitWire hqD b i))
    change ftConcatCutSignOne hqD b₀ (x+e) *
        ((∏ b:Fin (ftConcatR D L),cssLogicalPhase (macroShorCode L) 0
          (fun i:Fin (3^L*9^L)=>x (ftConcatDataWire hqD b i))) * W) =
      ftConcatCutSignOne hqD b₀ e *
        ((∏ b:Fin (ftConcatR D L),cssLogicalPhase (macroShorCode L) (if b=b₀ then 1 else 0)
          (fun i:Fin (3^L*9^L)=>x (ftConcatDataWire hqD b i))) * W)
    have hphase (z:Fin 2) (b:Fin (ftConcatR D L)):
        cssLogicalPhase (macroShorCode L) z (fun i:Fin (3^L*9^L)=>
          x (ftConcatDataWire hqD b i)) =
        ∏ br:Fin (3^L),cssLogicalPhase (concatShorCode L) z
          (fun i=>x (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))) :=
      cssLogicalPhase_macroShorCode L z _
    have hprod (y:ABNOut (2^D)) : ftConcatCutSignOne hqD b₀ y =
        ∏ b:Fin (ftConcatR D L),if b=b₀ then ftConcatCutSignOne hqD b y else 1 := by
      rw [Finset.prod_eq_single b₀]
      · simp
      · intro b _ h; simp [h]
      · simp
    simp_rw [hphase]
    rw [hprod (x+e),hprod e,←mul_assoc,←mul_assoc]
    congr 1
    simp_rw [←Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _=>?_
    by_cases hb:b=b₀
    · subst b
      simp only [↓reduceIte]
      change (∏ br:Fin (3^L),if concatShorSign L (fun i=>
          (x+e) (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i))))=0 then (1:ℂ) else -1) *
        (∏ br:Fin (3^L),cssLogicalPhase (concatShorCode L) 0
          (fun i=>x (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i))))) =
        (∏ br:Fin (3^L),if concatShorSign L (fun i=>
          e (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i))))=0 then (1:ℂ) else -1) *
        (∏ br:Fin (3^L),cssLogicalPhase (concatShorCode L) 1
          (fun i=>x (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i)))))
      rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun br _=>?_
      exact concatShorSign_displaced_phase L
        (fun i=>x (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i))))
        (fun i=>e (ftConcatDataWire hqD b₀ (finProdFinEquiv (br,i))))
    · simp [hb]
  · simp

/-- Native Bell Pauli action on every vector, not only basis states. -/
theorem bellPauliStringOp_mulVec_apply {n : ℕ} (Q : Fin n → ABNBellLabel)
    (ξ : ABNOut n → ℂ) (x : ABNOut n) :
    (bellPauliStringOp Q *ᵥ ξ) x =
      (∏ i, (Q i).zSign ((x + fun j => (Q j).xBit) i)) *
        ξ (x + fun i => (Q i).xBit) := by
  classical
  let y : ABNOut n := x + fun i => (Q i).xBit
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single y]
  · congr 1
    change (∏ i, (Q i).pauliMat (x i) (y i)) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ABNBellLabel.pauliMat_apply_eq]
    have hh : x i = y i + (Q i).xBit := by
      dsimp [y]; rcases fin2_eq_zero_or_one ((Q i).xBit) with h|h <;> simp [h, add_assoc]
    simp only [ite_eq_left hh]
    rfl
  · intro z _ hz
    have h : ∃ i, x i ≠ z i + (Q i).xBit := by
      by_contra hn
      push Not at hn
      apply hz
      funext i
      have hh := hn i
      dsimp [y]
      rcases fin2_eq_zero_or_one ((Q i).xBit) with h|h
      · simpa [h] using hh.symm
      · rw [h] at hh ⊢
        rw [hh, add_assoc]
        rw [show (1 : Fin 2) + 1 = 0 by decide, add_zero]
    obtain ⟨i,hi⟩ := h
    have hzero : bellPauliStringOp Q x z = 0 := by
      unfold bellPauliStringOp
      rw [Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ABNBellLabel.pauliMat_apply_eq]
      simp [hi]
    simp [hzero]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- Any sign obeying the displaced-phase identity commutes through the Bell Pauli frame. -/
theorem signedMat_bellEncodedPhase {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (s : ABNOut (2^D)→ℂ) (z:Fin (ftConcatR D L)→Fin 2)
    (hs:∀ x e,s (x+e)*ftConcatEncodedPhase hqD 0 x =
      s e*ftConcatEncodedPhaseBy hqD z x)
    (Q : Fin (2 ^ D) → ABNBellLabel) :
    Matrix.diagonal s *ᵥ (bellPauliStringOp Q *ᵥ ftConcatEncodedPhase hqD 0) =
      s (fun i => (Q i).xBit) •
        (bellPauliStringOp Q *ᵥ ftConcatEncodedPhaseBy hqD z) := by
  funext x
  let e : ABNOut (2 ^ D) := fun i => (Q i).xBit
  have he : (x + e) + e = x := by
    funext i
    rcases fin2_eq_zero_or_one (e i) with h|h <;> simp [h, add_assoc]
  have h := hs (x+e) e
  rw [he] at h
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [bellPauliStringOp_mulVec_apply, bellPauliStringOp_mulVec_apply]
  change s x *
      ((∏ i, (Q i).zSign ((x+e) i)) * ftConcatEncodedPhase hqD 0 (x+e)) =
    s e *
      ((∏ i, (Q i).zSign ((x+e) i)) * ftConcatEncodedPhaseBy hqD z (x+e))
  calc
    _ = (∏ i, (Q i).zSign ((x+e) i)) *
      (s x * ftConcatEncodedPhase hqD 0 (x+e)) := by ring
    _ = _ := by rw [h]; ring

/-- All-block cut, obtained by the same Bell comparison. -/
theorem ftConcatCutMat_bellEncodedPhase {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (Q : Fin (2 ^ D) → ABNBellLabel) :
    ftConcatCutMat hqD *ᵥ (bellPauliStringOp Q *ᵥ ftConcatEncodedPhase hqD 0) =
      ftConcatCutSign hqD (fun i => (Q i).xBit) •
        (bellPauliStringOp Q *ᵥ ftConcatEncodedPhase hqD 1) :=
  signedMat_bellEncodedPhase hqD _ (fun _=>1) (ftConcatCutSign_displaced_phase hqD) Q

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
