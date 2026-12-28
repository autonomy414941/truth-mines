module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.UnitaryMajorityDecoder

/-!
# Concatenated `[[9, 1, 3]]` Shor Sign Algebra, Non-Clifford Reflection, and `MAJ_3` Decoder Bridge

Connects the upgraded macroscopic-distance `Statement.lean` specification directly to the
`7`-step zero-ancilla Barenco `MAJ_3` unitary synthesis in `UnitaryMajorityDecoder.lean`:

1. Defines the single-qubit non-Clifford reflection `magicRefl1Q = (X + Y) / √2` (`T X T†`) and
   transversal Hadamard-test `2`-qubit gate `ctrlMagicReflMat = gateCtrl1 magicRefl1Q`, proving
   unitarity, exact involution `ctrlMagicReflMat * ctrlMagicReflMat = 1`, and kernel-verified
   non-Cliffordness `¬ IsTwoQubitClifford ctrlMagicReflMat`;
2. Defines the recursive `[[9^L, 1, 3^L]]` concatenated Shor `Z`-basis coset-decoding sign
   `concatShorSign L : Qubits (Fin (9 ^ L)) → Fin 2` and `Z`-codeword predicate `IsConcatShorCZ L`,
   proving exact coset linearity `concatShorSign L (c + e) = concatShorSign L c + concatShorSign L e`
   and complement antisymmetry `concatShorSign L (x + 1) = 1 + concatShorSign L x`; and
3. Wires the `15`-layer zero-ancilla `[[9, 1, 3]]` unitary block decoder `shor9DecodeStepLayer`
   directly to `UnitaryMajorityDecoder.maj3StepLayer` (`steps 0..6` inner `MAJ_3`, `step 7`
   Hadamard transition, `steps 8..14` outer `MAJ_3`), proving `IsWirePartitionLayer`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Transversal Non-Clifford Magic Reflection `ctrlMagicReflMat = Controlled-(T X T†)` -/

/-- Single-qubit Hermitian non-Clifford reflection `T X T† = (X + Y) / √2`. -/
def magicRefl1Q : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
  !![0, s * (1 - Complex.I); s * (1 + Complex.I), 0]

/-- Transversal `2`-qubit controlled non-Clifford magic reflection `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (T X T†)`
reusing `UnitaryMajorityDecoder.gateCtrl1`. -/
def ctrlMagicReflMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  gateCtrl1 magicRefl1Q

private theorem inv_sqrt2_mul_self_two :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2 = 1 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = (1 : ℝ) := by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    linarith
  simpa using congrArg (fun r : ℝ => (r : ℂ)) h2

theorem magicRefl1Q_conjTranspose : magicRefl1Qᴴ = magicRefl1Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [magicRefl1Q]
  all_goals ring

theorem magicRefl1Q_mul_self : magicRefl1Q * magicRefl1Q = 1 := by
  have hI : (1 - Complex.I) * (1 + Complex.I) = (2 : ℂ) := by
    calc (1 - Complex.I) * (1 + Complex.I) = 1 - Complex.I ^ 2 := by ring
    _ = 2 := by rw [Complex.I_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicRefl1Q, Matrix.mul_apply, Fin.sum_univ_two]
  · calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (1 - Complex.I) * (((Real.sqrt 2 : ℂ))⁻¹ * (1 + Complex.I))
        = ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * ((1 - Complex.I) * (1 + Complex.I)) := by
            ring
      _ = ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2 := by rw [hI]
      _ = 1 := inv_sqrt2_mul_self_two
  · calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (1 + Complex.I) * (((Real.sqrt 2 : ℂ))⁻¹ * (1 - Complex.I))
        = ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * ((1 - Complex.I) * (1 + Complex.I)) := by
            ring
      _ = ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2 := by rw [hI]
      _ = 1 := inv_sqrt2_mul_self_two

theorem magicRefl1Q_conj_X :
    magicRefl1Q * SinglePauli.X.mat * magicRefl1Q = SinglePauli.Y.mat := by
  have hIm : (1 - Complex.I) * (1 - Complex.I) = -2 * Complex.I := by
    calc (1 - Complex.I) * (1 - Complex.I) = 1 - 2 * Complex.I + Complex.I ^ 2 := by ring
    _ = -2 * Complex.I := by rw [Complex.I_sq]; ring
  have hIp : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by
    calc (1 + Complex.I) * (1 + Complex.I) = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
    _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicRefl1Q, SinglePauli.mat, Matrix.mul_apply, Fin.sum_univ_two]
  · calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (1 - Complex.I) * (((Real.sqrt 2 : ℂ))⁻¹ * (1 - Complex.I))
        = ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * ((1 - Complex.I) * (1 - Complex.I)) := by
            ring
      _ = -(((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2) * Complex.I := by rw [hIm]; ring
      _ = -Complex.I := by rw [inv_sqrt2_mul_self_two]; ring
  · calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (1 + Complex.I) * (((Real.sqrt 2 : ℂ))⁻¹ * (1 + Complex.I))
        = ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * ((1 + Complex.I) * (1 + Complex.I)) := by
            ring
      _ = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2) * Complex.I := by rw [hIp]; ring
      _ = Complex.I := by rw [inv_sqrt2_mul_self_two]; ring

theorem magicRefl1Q_mem_unitaryGroup :
    magicRefl1Q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change magicRefl1Qᴴ * magicRefl1Q = 1
  rw [magicRefl1Q_conjTranspose]
  exact magicRefl1Q_mul_self

theorem ctrlMagicReflMat_mem_unitaryGroup :
    ctrlMagicReflMat ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  gateCtrl1_mem_unitaryGroup magicRefl1Q_mem_unitaryGroup

theorem ctrlMagicReflMat_conjTranspose : ctrlMagicReflMatᴴ = ctrlMagicReflMat := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [ctrlMagicReflMat, gateCtrl1, magicRefl1Q]
  all_goals ring

theorem ctrlMagicReflMat_mul_self : ctrlMagicReflMat * ctrlMagicReflMat = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff'.1 ctrlMagicReflMat_mem_unitaryGroup
  change ctrlMagicReflMatᴴ * ctrlMagicReflMat = 1 at hu
  rwa [ctrlMagicReflMat_conjTranspose] at hu

/-- Kernel-verified proof that `ctrlMagicReflMat` is strictly outside the `2`-qubit Clifford group:
conjugating `I ⊗ X` acts as `X` on control `0` (`(0,0) → (0,1)` amplitude `1`) and `Y` on
control `1` (`(1,0) → (1,1)` amplitude `-i`), impossible for any `c • (q₁ ⊗ q₂)`. -/
theorem not_isTwoQubitClifford_ctrlMagicReflMat :
    ¬ IsTwoQubitClifford ctrlMagicReflMat := by
  intro hClif
  rcases hClif .I .X with ⟨q₁, q₂, c, _, hEq⟩
  rw [ctrlMagicReflMat_conjTranspose] at hEq
  have h00_01 := congrFun (congrFun hEq ((0 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (1 : Fin 2))
  have h10_11 := congrFun (congrFun hEq ((1 : Fin 2), (0 : Fin 2))) ((1 : Fin 2), (1 : Fin 2))
  have hL0 : (ctrlMagicReflMat * twoQubitPauliMat .I .X * ctrlMagicReflMat)
      ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) = 1 := by
    simp [ctrlMagicReflMat, gateCtrl1, twoQubitPauliMat, SinglePauli.mat,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hL1 : (ctrlMagicReflMat * twoQubitPauliMat .I .X * ctrlMagicReflMat)
      ((1 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) = -Complex.I := by
    have hblk : (ctrlMagicReflMat * twoQubitPauliMat .I .X * ctrlMagicReflMat)
        ((1 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) =
        (magicRefl1Q * SinglePauli.X.mat * magicRefl1Q) 0 1 := by
      simp [ctrlMagicReflMat, gateCtrl1, twoQubitPauliMat, SinglePauli.mat,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hblk, magicRefl1Q_conj_X]
    simp [SinglePauli.mat]
  rw [hL0] at h00_01
  rw [hL1] at h10_11
  cases q₁ <;> cases q₂ <;>
    simp [twoQubitPauliMat, SinglePauli.mat] at h00_01 h10_11
  · have him := congrArg Complex.im (h00_01.trans h10_11.symm)
    simp at him
  · rw [h10_11] at h00_01
    have hre := congrArg Complex.re h00_01
    simp at hre
  · rw [← h00_01] at h10_11
    have him := congrArg Complex.im h10_11
    simp at him
  · have hsum : (1 : ℂ) + (-Complex.I) = -(c * Complex.I) + (c * Complex.I) :=
      congrArg₂ (· + ·) h00_01 h10_11
    ring_nf at hsum
    have hre := congrArg Complex.re hsum
    simp at hre

/-! ## 2. Concatenated `[[9^L, 1, 3^L]]` Shor Sign Decoder & Exact Coset Linearity -/

/-- Sub-block slice `(a, b) ∈ Fin 3 × Fin 3` of a `9^(r + 1)`-bit word. -/
def concatSubBlock {r : ℕ} (x : Qubits (Fin (9 ^ (r + 1)))) (a b : Fin 3) :
    Qubits (Fin (9 ^ r)) :=
  fun i => x ⟨(3 * a.1 + b.1) * 9 ^ r + i.1, by
    have ha := a.2; have hb := b.2; have hi := i.2
    have hpos : 0 < 9 ^ r := Nat.pos_of_ne_zero (by positivity)
    rw [Nat.pow_succ]
    nlinarith⟩

/-- Recursive `Z`-basis coset-decoding Boolean function `f_L : Qubits (Fin (9^L)) → Fin 2`
built directly from `UnitaryMajorityDecoder.maj3`. -/
def concatShorSign : ∀ L : ℕ, Qubits (Fin (9 ^ L)) → Fin 2
  | 0, x => x ⟨0, Nat.one_pos⟩
  | r + 1, x =>
      ∑ a : Fin 3,
        maj3 (concatShorSign r (concatSubBlock x a 0))
             (concatShorSign r (concatSubBlock x a 1))
             (concatShorSign r (concatSubBlock x a 2))

/-- Recursive `Z`-codeword space `C_Z(C_B^{⊗ L})` of the concatenated `[[9^L, 1, 3^L]]` Shor code:
at level `r + 1`, each of the `9` sub-blocks lies in `C_Z(C_B^{⊗ r})` and for each `a ∈ Fin 3`
all three repetition siblings `b ∈ {0, 1, 2}` encode the same logical bit. -/
def IsConcatShorCZ : ∀ L : ℕ, Qubits (Fin (9 ^ L)) → Prop
  | 0, _ => True
  | r + 1, c =>
      (∀ a b : Fin 3, IsConcatShorCZ r (concatSubBlock c a b)) ∧
      (∀ a b : Fin 3,
        concatShorSign r (concatSubBlock c a b) = concatShorSign r (concatSubBlock c a 0))

theorem maj3_add_const (u α β γ : Fin 2) :
    maj3 (u + α) (u + β) (u + γ) = u + maj3 α β γ := by
  fin_cases u <;> fin_cases α <;> fin_cases β <;> fin_cases γ <;> decide

@[simp] theorem concatSubBlock_add {r : ℕ} (x y : Qubits (Fin (9 ^ (r + 1)))) (a b : Fin 3) :
    concatSubBlock (x + y) a b = concatSubBlock x a b + concatSubBlock y a b := rfl

/-- **Exact `C_Z` Coset Linearity:** for every `Z`-codeword `c ∈ C_Z(C_B^{⊗ L})` and every
arbitrary error word `e ∈ 𝔽₂^{9^L}`, `f_L(c + e) = f_L(c) + f_L(e)`. -/
theorem concatShorSign_add_of_isConcatShorCZ :
    ∀ (L : ℕ) {c : Qubits (Fin (9 ^ L))} (e : Qubits (Fin (9 ^ L))),
      IsConcatShorCZ L c →
      concatShorSign L (c + e) = concatShorSign L c + concatShorSign L e
  | 0, _, _, _ => rfl
  | r + 1, c, e, ⟨hsub, hrep⟩ => by
      simp only [concatShorSign, concatSubBlock_add]
      have hterm : ∀ a : Fin 3,
          maj3 (concatShorSign r (concatSubBlock c a 0 + concatSubBlock e a 0))
               (concatShorSign r (concatSubBlock c a 1 + concatSubBlock e a 1))
               (concatShorSign r (concatSubBlock c a 2 + concatSubBlock e a 2)) =
            maj3 (concatShorSign r (concatSubBlock c a 0))
                 (concatShorSign r (concatSubBlock c a 1))
                 (concatShorSign r (concatSubBlock c a 2)) +
            maj3 (concatShorSign r (concatSubBlock e a 0))
                 (concatShorSign r (concatSubBlock e a 1))
                 (concatShorSign r (concatSubBlock e a 2)) := by
        intro a
        rw [concatShorSign_add_of_isConcatShorCZ r _ (hsub a 0),
            concatShorSign_add_of_isConcatShorCZ r _ (hsub a 1),
            concatShorSign_add_of_isConcatShorCZ r _ (hsub a 2),
            hrep a 1, hrep a 2, maj3_add_const, maj3_const]
      simp_rw [hterm]
      exact Finset.sum_add_distrib

/-- **Exact `1^{9^L}`-Complement Antisymmetry** (`D_{f_L} X^{⊗ 9^L} = - X^{⊗ 9^L} D_{f_L}`). -/
theorem concatShorSign_compl :
    ∀ (L : ℕ) (x : Qubits (Fin (9 ^ L))),
      concatShorSign L (x + fun _ => 1) = 1 + concatShorSign L x
  | 0, x => by
      change x ⟨0, Nat.one_pos⟩ + 1 = 1 + x ⟨0, Nat.one_pos⟩
      exact add_comm _ _
  | r + 1, x => by
      have h1 : IsConcatShorCZ (r + 1) (fun _ => (1 : Fin 2)) := by
        clear x
        induction r with
        | zero =>
            refine ⟨fun _ _ => trivial, fun _ _ => rfl⟩
        | succ k ih =>
            refine ⟨fun _ _ => ih, fun _ _ => rfl⟩
      have hlin := concatShorSign_add_of_isConcatShorCZ (r + 1) x h1
      have hones : concatShorSign (r + 1) (fun _ => (1 : Fin 2)) = 1 := by
        clear x h1 hlin
        induction r with
        | zero => decide
        | succ k ih =>
            have hk : concatShorSign (k + 1) (fun _ => (1 : Fin 2)) = 1 := ih
            have hsub : ∀ a b : Fin 3,
                concatSubBlock (fun _ : Fin (9 ^ (k + 2)) => (1 : Fin 2)) a b =
                  (fun _ : Fin (9 ^ (k + 1)) => (1 : Fin 2)) := fun _ _ => rfl
            change (∑ a : Fin 3,
              maj3 (concatShorSign (k + 1) (concatSubBlock (fun _ => 1) a 0))
                   (concatShorSign (k + 1) (concatSubBlock (fun _ => 1) a 1))
                   (concatShorSign (k + 1) (concatSubBlock (fun _ => 1) a 2))) = 1
            simp_rw [hsub, hk, maj3_const]
            rw [Fin.sum_univ_three]
            decide
      rw [add_comm x, hlin, hones]

/-! ## 3. `15`-Layer Zero-Ancilla `[[9, 1, 3]]` Unitary Decoder Wired to `maj3StepLayer` -/

/-- Hadamard matrix `H = 2^{-1/2} [[1, 1], [1, -1]]` on `Fin 2`. -/
def hadamard1Q : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
  !![s, s; s, -s]

/-- `2`-qubit gate `H ⊗ I` acting with Hadamard on `j₁` and identity on `j₂`. -/
def gateHadamardLeft : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => hadamard1Q a.1 b.1 * (if a.2 = b.2 then 1 else 0)

theorem hadamard1Q_mem_unitaryGroup :
    hadamard1Q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard1Q, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination inv_sqrt2_mul_self_two
  · linear_combination inv_sqrt2_mul_self_two

theorem gateHadamardLeft_mem_unitaryGroup :
    gateHadamardLeft ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [gateHadamardLeft, hadamard1Q, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · linear_combination inv_sqrt2_mul_self_two
  · linear_combination inv_sqrt2_mul_self_two
  · linear_combination inv_sqrt2_mul_self_two
  · linear_combination inv_sqrt2_mul_self_two

/-- The `15`-step zero-ancilla `[[9, 1, 3]]` unitary decoder layer schedule on an even `m`-wire
block: steps `0..6` run `maj3StepLayer` on the inner triples `T_in`, step `7` applies parallel
`gateHadamardLeft` on the outer phase-triple pairs `H_active`, and steps `8..14` run
`maj3StepLayer` on the outer triples `T_out`. -/
def shor9DecodeStepLayer (m : ℕ)
    (T_in T_out : List (Fin m × Fin m × Fin m))
    (hT_in : DisjointWireTriples T_in) (hT_out : DisjointWireTriples T_out)
    (H_active : List (ABNTwoQubitGate m))
    (step : Fin 15) : List (ABNTwoQubitGate m) :=
  if h7 : step.1 < 7 then
    maj3StepLayer m ⟨step.1, h7⟩ T_in hT_in
  else if step.1 = 7 then
    padDisjointGates m H_active
  else
    maj3StepLayer m ⟨step.1 - 8, by omega⟩ T_out hT_out

theorem isWirePartitionLayer_shor9DecodeStepLayer {m : ℕ} (hm : Even m)
    (T_in T_out : List (Fin m × Fin m × Fin m))
    (hT_in : DisjointWireTriples T_in) (hT_out : DisjointWireTriples T_out)
    (H_active : List (ABNTwoQubitGate m))
    (hH_unit : ∀ g ∈ H_active, g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hH_nodup : (coveredWires H_active).Nodup)
    (step : Fin 15) :
    IsWirePartitionLayer (shor9DecodeStepLayer m T_in T_out hT_in hT_out H_active step) := by
  unfold shor9DecodeStepLayer
  split_ifs with h7 h_eq
  · exact isWirePartitionLayer_maj3StepLayer hm ⟨step.1, h7⟩ T_in hT_in
  · exact isWirePartitionLayer_padDisjointGates hm hH_unit hH_nodup
  · exact isWirePartitionLayer_maj3StepLayer hm ⟨step.1 - 8, by omega⟩ T_out hT_out

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
