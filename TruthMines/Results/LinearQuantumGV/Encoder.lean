module
public import TruthMines.Results.LinearQuantumGV.EncoderStage

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

noncomputable def nextEncoder {k l : ℕ} (hk : 64≤k) (hl : l=k/16)
    (T : SparseMap k l) (hT : T.depth≤198) (E : Encoder l)
    (R : SparseMap (l+l) k) (hR : R.depth≤33*expansionSamples) : Encoder k where
  scratch := l+l+E.scratch
  compute := stageCompute T E
  readout := R.embedCols (leftCol (l+l) E.scratch)
  levels := E.levels+1
  scratch_bound := by
    have h := E.scratch_bound
    omega
  size_bound := by
    simp only [stageCompute,WireCircuit.size_append,stageCompute₁,SparseMap.onRegisters_size,
      stageCompute₂,WireCircuit.size_map,stageCompute₃]
    have h1 := (T.size_le_rows_mul_depth).trans (Nat.mul_le_mul_left _ hT)
    have h2 := E.size_bound
    have h3 := (E.readout.size_le_rows_mul_depth).trans (Nat.mul_le_mul_left _ E.readout_bound)
    have hkl : 2*l≤k := by omega
    calc
      _ ≤ l*198+encoderConstant*l+l*(33*expansionSamples) := by omega
      _ = encoderConstant*(2*l) := by unfold encoderConstant; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hkl
  depth_bound := by
    simp only [stageCompute,WireCircuit.depth_append,stageCompute₁,SparseMap.onRegisters_depth,
      stageCompute₂,WireCircuit.depth_map,stageCompute₃]
    have h := E.depth_bound
    have hr := E.readout_bound
    rw [Nat.mul_succ]
    unfold encoderConstant at *
    omega
  levels_bound := by
    rw [pow_succ,max_eq_right (by omega : 1≤k)]
    have h := E.levels_bound
    rw [max_eq_right (by omega : 1≤l)] at h
    omega
  readout_bound := by rwa [SparseMap.embedCols_depth]
  targets := stageCompute_targets T E

theorem nextEncoder_output {k l : ℕ} (hk : 64≤k) (hl : l=k/16)
    (T : SparseMap k l) (hT : T.depth≤198) (E : Encoder l)
    (R : SparseMap (l+l) k) (hR : R.depth≤33*expansionSamples)
    (x : Word k) :
    (nextEncoder hk hl T hT E R hR).output x =
      R.matrix.mulVec (Fin.append (T.matrix.mulVec x) (E.output (T.matrix.mulVec x))) := by
  unfold Encoder.output
  change (R.embedCols (leftCol (l+l) E.scratch)).matrix.mulVec
    (fun i => (stageCompute T E).eval (Sum.elim x (0:Word (l+l+E.scratch))) (.inr i)) = _
  rw [SparseMap.embedCols_mulVec]
  congr 1
  exact stageCompute_state T E x

theorem goodEncoder_exists (k : ℕ) : ∃ E : Encoder k,E.Good := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k<64
    · exact ⟨zeroEncoder k,zeroEncoder_good hk⟩
    · let l := k/16
      have hk' : 64≤k := by omega
      have hl : l<k := by dsimp [l]; omega
      obtain ⟨E,hE⟩ := ih l hl
      obtain ⟨T,hT,hTnonzero⟩ := compressionMap_exists k l hk' rfl
      obtain ⟨R,hR,hRgood⟩ := amplifier_exists k l hk' rfl
      refine ⟨nextEncoder hk' rfl T hT E R hR,?_⟩
      intro x hx
      rw [hammingNorm_append]
      push_cast
      by_cases hwt : (hammingNorm x:ℝ)≤encoderRate*k
      · have hnz := hTnonzero x hx hwt
        have hsmall := hE _ hnz
        have hbig := hRgood _ hsmall
        rw [nextEncoder_output]
        have hrate : encoderRate≤1/16 := by norm_num [encoderRate]
        have hk0 : (0:ℝ)≤k := by positivity
        nlinarith [show 0≤(hammingNorm x:ℝ) by positivity]
      · linarith [show 0≤(hammingNorm ((nextEncoder hk' rfl T hT E R hR).output x):ℝ) by positivity]

noncomputable def goodEncoder (k : ℕ) : Encoder k := Classical.choose (goodEncoder_exists k)

theorem goodEncoder_good (k : ℕ) : (goodEncoder k).Good :=
  Classical.choose_spec (goodEncoder_exists k)

end TruthMines.Results.LinearQuantumGV
