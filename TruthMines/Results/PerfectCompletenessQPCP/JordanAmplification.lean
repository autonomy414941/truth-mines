module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TruthMines.Results.PerfectCompletenessQPCP.Statement.Defs

/-!
# Dummy-Path Majorization and Kernel-Preserving Jordan Reflection Amplification

Establishes the two operator-theoretic pillars of the perfect-completeness adaptive-to-non-adaptive
quantum PCP compiler:

1. **Dummy Maximally-Mixed Path Majorization (`pathOutcomeProb_le_two_pow_mul_dummyPathProb`)**:
   Running the adaptive verifier `V` on a dummy maximally mixed state `(I_2 / 2)^{\otimes M}`
   (realizable with `q` local Bell pairs and **zero** queries to the quantum proof `ξ`) samples
   each distinct query path `wires : Fin q ↪ Fin M` with probability `Q(wires)` satisfying
   `V.pathOutcomeProb ξ wires false ≤ 2 ^ q * Q(wires)` for **every** `M`-qubit density matrix `ξ`.
2. **Kernel-Preserving Jordan Two-Projector Amplification (`jordan_reflection_ker_zero` and
   `jordan_reflection_amplified_lower`)**:
   Given `Π_in`, `Π_rej`, and a unitary matrix `U ∈ Matrix.unitaryGroup α ℂ`, the Jordan
   reflection iterate `W = (2 Π_in - 1) * Uᴴ * (1 - 2 Π_rej) * U` fixes every initial-subspace
   zero-rejection vector (`Π_in *ᵥ v = v ∧ (Π_rej * U) *ᵥ v = 0 ⟹ (Π_rej * U * W^K) *ᵥ v = 0` for
   **every** `K : ℕ`, guaranteeing exact `c = 1` completeness regardless of `K`). For `T ≥ 1`, `N ≥ 1`, and
   `0 ≤ λ ≤ B := min 1 (2^(q + 1) * N / T)`, choosing the integer-comparator step count
   `K = integerGroverSteps q T N` yields `sin((2 K + 1) * arcsin √λ)^2 ≥ (2 / (9 * B)) * λ`
   (`sin_sq_integerGroverSteps_ge`): when `2 * T < 9 * 2^(q + 1) * N` it sets `K = 0` directly,
   and when `9 * 2^(q + 1) * N ≤ 2 * T` (so `K ≥ 1` and `B = 2^(q + 1) * N / T ≤ 2 / 9`)
   `sin_sq_grover_analytic_lower` bounds `φ = (2 K + 1) * arcsin √λ` via
   `arcsin √λ ≤ (11 / 10) * √λ` and `(2 K + 1)^2 * B ≤ 2` by `φ^2 ≤ 242 / 100 = 2.42 < (π / 2)^2`
   together with `(2 K + 1)^2 * B > 18 / 25`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## Dummy Maximally-Mixed Path Sampling Distribution -/

/-- Maximally mixed `M`-qubit density matrix `2^{-M} • I_{2^M}`. -/
def maximallyMixedState (M : ℕ) : Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  (((1 : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) • (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)

/-- Proof-independent path sampling probability `Q(wires)` obtained by running `V` on the maximally
mixed state (equivalently on `q` local dummy Bell-pair halves). -/
def dummyPathProb {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (wires : Fin q ↪ Fin M) : ℝ :=
  V.pathProb (maximallyMixedState M) wires

private lemma star_mulVec_dotProduct_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix β α ℂ) (v w : α → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]

private lemma finset_sum_posSemidef {ι α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ S, (f i).PosSemidef) :
    (∑ i ∈ S, f i).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma trace_mul_posSemidef_eq_sum_eigenvalues {α : Type*} [Fintype α] [DecidableEq α]
    (M ρ : Matrix α α ℂ) (hρ : ρ.PosSemidef) :
    (M * ρ).trace =
      ∑ m : α, ((hρ.isHermitian.eigenvalues m : ℝ) : ℂ) *
        (star (hρ.isHermitian.eigenvectorBasis m).ofLp ⬝ᵥ
          (M *ᵥ (hρ.isHermitian.eigenvectorBasis m).ofLp)) := by
  let U : Matrix α α ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let d : α → ℂ := fun m => ((hρ.isHermitian.eigenvalues m : ℝ) : ℂ)
  have hspec : ρ = U * Matrix.diagonal d * Uᴴ := hρ.isHermitian.spectral_theorem
  have hU_col : ∀ i m : α, U i m = (hρ.isHermitian.eigenvectorBasis m).ofLp i :=
    fun _ _ => rfl
  have hcyc : (M * ρ).trace = (Matrix.diagonal d * (Uᴴ * M * U)).trace := by
    rw [hspec]
    calc
      (M * (U * Matrix.diagonal d * Uᴴ)).trace
          = ((M * U) * (Matrix.diagonal d * Uᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ((Matrix.diagonal d * Uᴴ) * (M * U)).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal d * (Uᴴ * M * U)).trace := by simp [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Matrix.mulVec, hU_col, Pi.star_apply]
  have hL : ∀ x : α,
      (∑ y : α, star ((hρ.isHermitian.eigenvectorBasis m).ofLp y) * M y x) *
        (hρ.isHermitian.eigenvectorBasis m).ofLp x =
      ∑ y : α, star ((hρ.isHermitian.eigenvectorBasis m).ofLp y) *
        (M y x * (hρ.isHermitian.eigenvectorBasis m).ofLp x) := fun x => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]


/-- Complement of `Set.range wires` inside `Fin M`. -/
abbrev ComplWires {t M : ℕ} (wires : Fin t ↪ Fin M) : Type :=
  {j : Fin M // ∀ a : Fin t, wires a ≠ j}

/-- Reassemble an `M`-qubit basis string from its `t` active coordinates along `wires` and its
`M - t` complementary coordinates. -/
def mergeWires {t M : ℕ} (wires : Fin t ↪ Fin M)
    (u : QubitBasis t) (v : ComplWires wires → Bool) : QubitBasis M :=
  fun j =>
    if h : ∃ a : Fin t, wires a = j then
      u (Classical.choose h)
    else
      v ⟨j, fun a ha => h ⟨a, ha⟩⟩

@[simp]
lemma mergeWires_wires {t M : ℕ} (wires : Fin t ↪ Fin M)
    (u : QubitBasis t) (v : ComplWires wires → Bool) (a : Fin t) :
    mergeWires wires u v (wires a) = u a := by
  have hex : ∃ b : Fin t, wires b = wires a := ⟨a, rfl⟩
  simp only [mergeWires, hex, ↓reduceDIte]
  exact congrArg u (wires.injective (Classical.choose_spec hex))

@[simp]
lemma mergeWires_compl {t M : ℕ} (wires : Fin t ↪ Fin M)
    (u : QubitBasis t) (v : ComplWires wires → Bool) (j : ComplWires wires) :
    mergeWires wires u v j.1 = v j := by
  have hnot : ¬ ∃ a : Fin t, wires a = j.1 := by
    rintro ⟨a, ha⟩
    exact j.2 a ha
  simp only [mergeWires, hnot, ↓reduceDIte]

/-- Canonical coordinate-splitting equivalence `(QubitBasis t × (ComplWires wires → Bool)) ≃ QubitBasis M`. -/
def splitWiresEquiv {t M : ℕ} (wires : Fin t ↪ Fin M) :
    (QubitBasis t × (ComplWires wires → Bool)) ≃ QubitBasis M where
  toFun uv := mergeWires wires uv.1 uv.2
  invFun x := (fun a => x (wires a), fun j => x j.1)
  left_inv := fun ⟨u, v⟩ => by
    ext a
    · exact mergeWires_wires wires u v a
    · exact mergeWires_compl wires u v a
  right_inv x := by
    ext j
    dsimp
    by_cases h : ∃ a : Fin t, wires a = j
    · simp only [mergeWires, h, ↓reduceDIte, Classical.choose_spec h]
    · simp only [mergeWires, h, ↓reduceDIte]

@[simp]
lemma mergeWires_inj {t M : ℕ} (wires : Fin t ↪ Fin M)
    {u₁ u₂ : QubitBasis t} {v₁ v₂ : ComplWires wires → Bool} :
    mergeWires wires u₁ v₁ = mergeWires wires u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have hxy : (u₁, v₁) = (u₂, v₂) :=
      (splitWiresEquiv wires).injective
        (show splitWiresEquiv wires (u₁, v₁) = splitWiresEquiv wires (u₂, v₂) from h)
    exact ⟨congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma embedLocalOp_apply_merge {W : Type*} {t M : ℕ} (wires : Fin t ↪ Fin M)
    (U : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ)
    (w₁ w₂ : W) (u₁ u₂ : QubitBasis t) (v₁ v₂ : ComplWires wires → Bool) :
    embedLocalOp wires U (w₁, mergeWires wires u₁ v₁) (w₂, mergeWires wires u₂ v₂) =
      if v₁ = v₂ then U (w₁, u₁) (w₂, u₂) else 0 := by
  dsimp [embedLocalOp]
  have hcond :
      (∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) →
        mergeWires wires u₁ v₁ j = mergeWires wires u₂ v₂ j) ↔ v₁ = v₂ := by
    constructor
    · intro h
      ext j
      simpa only [mergeWires_compl] using h j.1 j.2
    · rintro rfl j hj
      have h1 := mergeWires_compl wires u₁ v₁ ⟨j, hj⟩
      have h2 := mergeWires_compl wires u₂ v₁ ⟨j, hj⟩
      exact h1.trans h2.symm
  have hu₁ : (fun a : Fin t => mergeWires wires u₁ v₁ (wires a)) = u₁ := by
    ext a; exact mergeWires_wires wires u₁ v₁ a
  have hu₂ : (fun a : Fin t => mergeWires wires u₂ v₂ (wires a)) = u₂ := by
    ext a; exact mergeWires_wires wires u₂ v₂ a
  rw [hu₁, hu₂]
  by_cases hv : v₁ = v₂
  · rw [ite_eq_left_iff.mpr fun h => False.elim (h (hcond.mpr hv)),
      ite_eq_left_iff.mpr fun h => False.elim (h hv)]
  · rw [ite_eq_right_iff.mpr fun h => False.elim (hv (hcond.mp h)),
      ite_eq_right_iff.mpr fun h => False.elim (hv h)]

/-- `embedLocalOp wires` maps the identity matrix to the identity matrix. -/
theorem embedLocalOp_one {W : Type*} [DecidableEq W] {t M : ℕ} (wires : Fin t ↪ Fin M) :
    embedLocalOp wires (1 : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ) = 1 := by
  ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (splitWiresEquiv wires).surjective x₁
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (splitWiresEquiv wires).surjective x₂
  change embedLocalOp wires 1 (w₁, mergeWires wires u₁ v₁) (w₂, mergeWires wires u₂ v₂) =
    (1 : Matrix (W × QubitBasis M) (W × QubitBasis M) ℂ)
      (w₁, mergeWires wires u₁ v₁) (w₂, mergeWires wires u₂ v₂)
  rw [embedLocalOp_apply_merge]
  simp only [Matrix.one_apply, Prod.mk.injEq, mergeWires_inj]
  by_cases hv : v₁ = v₂ <;> by_cases hw : w₁ = w₂ <;> by_cases hu : u₁ = u₂ <;>
    simp [hv, hw, hu]

/-- `embedLocalOp wires` commutes with conjugate transposition. -/
theorem embedLocalOp_conjTranspose {W : Type*} {t M : ℕ} (wires : Fin t ↪ Fin M)
    (U : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ) :
    (embedLocalOp wires U)ᴴ = embedLocalOp wires Uᴴ := by
  ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (splitWiresEquiv wires).surjective x₁
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (splitWiresEquiv wires).surjective x₂
  change star (embedLocalOp wires U (w₂, mergeWires wires u₂ v₂) (w₁, mergeWires wires u₁ v₁)) =
    embedLocalOp wires Uᴴ (w₁, mergeWires wires u₁ v₁) (w₂, mergeWires wires u₂ v₂)
  rw [embedLocalOp_apply_merge, embedLocalOp_apply_merge]
  by_cases hv : v₁ = v₂
  · subst hv; simp [Matrix.conjTranspose_apply]
  · have hv' : v₂ ≠ v₁ := Ne.symm hv
    simp [hv, hv']

/-- `embedLocalOp wires` is multiplicative. -/
theorem embedLocalOp_mul {W : Type*} [Fintype W] {t M : ℕ} (wires : Fin t ↪ Fin M)
    (A B : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ) :
    embedLocalOp wires (A * B) = embedLocalOp wires A * embedLocalOp wires B := by
  ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (splitWiresEquiv wires).surjective x₁
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (splitWiresEquiv wires).surjective x₂
  change embedLocalOp wires (A * B) (w₁, mergeWires wires u₁ v₁) (w₂, mergeWires wires u₂ v₂) =
    (embedLocalOp wires A * embedLocalOp wires B)
      (w₁, mergeWires wires u₁ v₁) (w₂, mergeWires wires u₂ v₂)
  let e := Equiv.prodCongr (Equiv.refl W) (splitWiresEquiv wires)
  rw [embedLocalOp_apply_merge]
  conv_rhs => rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  change (if v₁ = v₂ then (A * B) (w₁, u₁) (w₂, u₂) else 0) =
    ∑ p : W × (QubitBasis t × (ComplWires wires → Bool)),
      embedLocalOp wires A (w₁, mergeWires wires u₁ v₁) (p.1, mergeWires wires p.2.1 p.2.2) *
        embedLocalOp wires B (p.1, mergeWires wires p.2.1 p.2.2) (w₂, mergeWires wires u₂ v₂)
  simp_rw [embedLocalOp_apply_merge]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hcollapse :
      (∑ v : ComplWires wires → Bool, ∑ u : QubitBasis t, ∑ w_mid : W,
        (if v₁ = v then A (w₁, u₁) (w_mid, u) else 0) *
          (if v = v₂ then B (w_mid, u) (w₂, u₂) else 0)) =
      if v₁ = v₂ then
        ∑ u : QubitBasis t, ∑ w_mid : W, A (w₁, u₁) (w_mid, u) * B (w_mid, u) (w₂, u₂)
      else 0 := by
    by_cases hv : v₁ = v₂
    · subst hv
      simp only [↓reduceIte]
      have hterm : ∀ v : ComplWires wires → Bool,
          (∑ u : QubitBasis t, ∑ w_mid : W,
            (if v₁ = v then A (w₁, u₁) (w_mid, u) else 0) *
              (if v = v₁ then B (w_mid, u) (w₂, u₂) else 0)) =
          if v = v₁ then
            ∑ u : QubitBasis t, ∑ w_mid : W, A (w₁, u₁) (w_mid, u) * B (w_mid, u) (w₂, u₂)
          else 0 := by
        intro v
        by_cases hvv : v = v₁
        · subst hvv; simp
        · have hvv' : v₁ ≠ v := Ne.symm hvv
          simp [hvv, hvv']
      simp_rw [hterm, Finset.sum_ite_eq' Finset.univ v₁]; simp
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ =>
        Finset.sum_eq_zero fun w_mid _ => ?_
      by_cases hv1 : v₁ = v
      · subst hv1; simp [hv]
      · simp [hv1]
  rw [hcollapse]
  by_cases hv : v₁ = v₂
  · simp only [hv, ↓reduceIte, Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  · simp [hv]

/-- `embedLocalOp wires` preserves unitarity. -/
theorem embedLocalOp_mem_unitaryGroup {W : Type*} [Fintype W] [DecidableEq W]
    {t M : ℕ} (wires : Fin t ↪ Fin M)
    {U : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (W × QubitBasis t) ℂ) :
    embedLocalOp wires U ∈ Matrix.unitaryGroup (W × QubitBasis M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    embedLocalOp_conjTranspose, ← embedLocalOp_mul]
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hU', embedLocalOp_one]

/-- Local `q`-qubit contraction of `adaptivePrefixOp` along `fullWires : Fin q ↪ Fin M`. -/
private def localPrefixOp {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (fullWires : Fin q ↪ Fin M) :
    ∀ (t : ℕ) (_ : t ≤ q),
      Matrix (AdaptiveWorkspace L w × QubitBasis q) (QubitBasis q) ℂ
  | 0, _ => workspaceInitEmbed (initAdaptiveWorkspace L w) q
  | t + 1, ht =>
      let idxBits := natToBitVec L (fullWires ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩).val
      ((adaptiveIdxProj L w idxBits) ⊗ₖ (1 : Matrix (QubitBasis q) (QubitBasis q) ℂ)) *
        embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht))
          (V.stage ⟨t, Nat.lt_succ_of_lt ht⟩) *
        localPrefixOp V fullWires t (Nat.le_of_lt ht)

private lemma adaptivePrefixOp_apply_merge {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (fullWires : Fin q ↪ Fin M) :
    ∀ (t : ℕ) (ht : t ≤ q) (w_out : AdaptiveWorkspace L w)
      (u₁ u₂ : QubitBasis q) (v₁ v₂ : ComplWires fullWires → Bool),
      adaptivePrefixOp V t ht (prefixWires ht fullWires)
          (w_out, mergeWires fullWires u₁ v₁) (mergeWires fullWires u₂ v₂) =
        if v₁ = v₂ then localPrefixOp V fullWires t ht (w_out, u₁) u₂ else 0
  | 0, _, w_out, u₁, u₂, v₁, v₂ => by
      dsimp [adaptivePrefixOp, localPrefixOp, workspaceInitEmbed]
      simp only [mergeWires_inj]
      by_cases hv : v₁ = v₂ <;> by_cases hu : u₁ = u₂ <;> simp [hv, hu]
  | t + 1, ht, w_out, u₁, u₂, v₁, v₂ => by
      have hprev :
          prefixWires (Nat.le_succ t) (prefixWires ht fullWires) =
            prefixWires (Nat.le_of_lt ht) fullWires := by
        ext a; rfl
      have hidx :
          (prefixWires ht fullWires ⟨t, Nat.lt_succ_self t⟩).val =
            (fullWires ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩).val := rfl
      dsimp only [adaptivePrefixOp, localPrefixOp]
      rw [hprev, hidx]
      set idxBits := natToBitVec L (fullWires ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩).val
      set U_t := V.stage ⟨t, Nat.lt_succ_of_lt ht⟩
      have hproj_M : ∀ (B : Matrix (AdaptiveWorkspace L w × QubitBasis M) (QubitBasis M) ℂ)
          (ws : AdaptiveWorkspace L w) (x y : QubitBasis M),
          (((adaptiveIdxProj L w idxBits) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) * B)
              (ws, x) y =
            (if ws.1 = idxBits then 1 else 0) * B (ws, x) y := by
        intro B ws x y
        rw [Matrix.mul_apply]
        have hterm : ∀ p : AdaptiveWorkspace L w × QubitBasis M,
            (((adaptiveIdxProj L w idxBits) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))
                (ws, x) p) * B p y =
              if p = (ws, x) then (if ws.1 = idxBits then 1 else 0) * B (ws, x) y else 0 := by
          rintro ⟨ws', x'⟩
          dsimp [Matrix.kroneckerMap, adaptiveIdxProj]
          by_cases hws : ws = ws' <;> by_cases hxx : x = x'
          · subst hws; subst hxx; simp
          · have hxx' : x' ≠ x := Ne.symm hxx
            simp [hws, hxx, hxx']
          · have hws' : ws' ≠ ws := Ne.symm hws
            simp [Matrix.one_apply, hws, hws', hxx]
          · have hws' : ws' ≠ ws := Ne.symm hws
            have hxx' : x' ≠ x := Ne.symm hxx
            simp [hws, hws', hxx, hxx']
        simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (ws, x)]; simp
      have hproj_q : ∀ (B : Matrix (AdaptiveWorkspace L w × QubitBasis q) (QubitBasis q) ℂ)
          (ws : AdaptiveWorkspace L w) (x y : QubitBasis q),
          (((adaptiveIdxProj L w idxBits) ⊗ₖ (1 : Matrix (QubitBasis q) (QubitBasis q) ℂ)) * B)
              (ws, x) y =
            (if ws.1 = idxBits then 1 else 0) * B (ws, x) y := by
        intro B ws x y
        rw [Matrix.mul_apply]
        have hterm : ∀ p : AdaptiveWorkspace L w × QubitBasis q,
            (((adaptiveIdxProj L w idxBits) ⊗ₖ (1 : Matrix (QubitBasis q) (QubitBasis q) ℂ))
                (ws, x) p) * B p y =
              if p = (ws, x) then (if ws.1 = idxBits then 1 else 0) * B (ws, x) y else 0 := by
          rintro ⟨ws', x'⟩
          dsimp [Matrix.kroneckerMap, adaptiveIdxProj]
          by_cases hws : ws = ws' <;> by_cases hxx : x = x'
          · subst hws; subst hxx; simp
          · have hxx' : x' ≠ x := Ne.symm hxx
            simp [hws, hxx, hxx']
          · have hws' : ws' ≠ ws := Ne.symm hws
            simp [Matrix.one_apply, hws, hws', hxx]
          · have hws' : ws' ≠ ws := Ne.symm hws
            have hxx' : x' ≠ x := Ne.symm hxx
            simp [hws, hws', hxx, hxx']
        simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (ws, x)]; simp
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hproj_M, hproj_q]
      have hembed_prefix : ∀ (ws₁ ws₂ : AdaptiveWorkspace L w)
          (ua ub : QubitBasis q) (va vb : ComplWires fullWires → Bool),
          embedLocalOp (prefixWires (Nat.le_of_lt ht) fullWires) U_t
              (ws₁, mergeWires fullWires ua va) (ws₂, mergeWires fullWires ub vb) =
            if va = vb then
              embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) U_t (ws₁, ua) (ws₂, ub)
            else 0 := by
        intro ws₁ ws₂ ua ub va vb
        have hu1 : (fun a : Fin t =>
            mergeWires fullWires ua va (prefixWires (Nat.le_of_lt ht) fullWires a)) =
            fun a : Fin t => ua (Fin.castLEEmb (Nat.le_of_lt ht) a) := by
          ext a
          exact mergeWires_wires fullWires ua va ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_lt ht)⟩
        have hu2 : (fun a : Fin t =>
            mergeWires fullWires ub vb (prefixWires (Nat.le_of_lt ht) fullWires a)) =
            fun a : Fin t => ub (Fin.castLEEmb (Nat.le_of_lt ht) a) := by
          ext a
          exact mergeWires_wires fullWires ub vb ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_lt ht)⟩
        have hcond :
            (∀ j : Fin M, (∀ a : Fin t, prefixWires (Nat.le_of_lt ht) fullWires a ≠ j) →
              mergeWires fullWires ua va j = mergeWires fullWires ub vb j) ↔
            (va = vb ∧ ∀ b : Fin q, (∀ a : Fin t, Fin.castLEEmb (Nat.le_of_lt ht) a ≠ b) →
              ua b = ub b) := by
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · ext j
              have hj : ∀ a : Fin t, prefixWires (Nat.le_of_lt ht) fullWires a ≠ j.1 :=
                fun a => j.2 ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_lt ht)⟩
              simpa only [mergeWires_compl] using h j.1 hj
            · intro b hb
              have hjb : ∀ a : Fin t, prefixWires (Nat.le_of_lt ht) fullWires a ≠ fullWires b := by
                intro a ha
                exact hb a (fullWires.injective ha)
              simpa only [mergeWires_wires] using h (fullWires b) hjb
          · rintro ⟨rfl, hub⟩ j hj
            by_cases hex : ∃ b : Fin q, fullWires b = j
            · rcases hex with ⟨b, rfl⟩
              rw [mergeWires_wires, mergeWires_wires]
              refine hub b fun a ha => hj a (congrArg fullWires ha)
            · have hc : ∀ b : Fin q, fullWires b ≠ j := fun b hb => hex ⟨b, hb⟩
              have h1 := mergeWires_compl fullWires ua va ⟨j, hc⟩
              have h2 := mergeWires_compl fullWires ub va ⟨j, hc⟩
              exact h1.trans h2.symm
        change (if ∀ j : Fin M, (∀ a : Fin t, prefixWires (Nat.le_of_lt ht) fullWires a ≠ j) →
            mergeWires fullWires ua va j = mergeWires fullWires ub vb j then
            U_t (ws₁, fun a => mergeWires fullWires ua va (prefixWires (Nat.le_of_lt ht) fullWires a))
                (ws₂, fun a => mergeWires fullWires ub vb (prefixWires (Nat.le_of_lt ht) fullWires a))
          else 0) =
          if va = vb then
            (if ∀ b : Fin q, (∀ a : Fin t, Fin.castLEEmb (Nat.le_of_lt ht) a ≠ b) → ua b = ub b then
              U_t (ws₁, fun a => ua (Fin.castLEEmb (Nat.le_of_lt ht) a))
                  (ws₂, fun a => ub (Fin.castLEEmb (Nat.le_of_lt ht) a))
            else 0)
          else 0
        rw [hu1, hu2]
        by_cases hva : va = vb
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hva)]
          by_cases hub : ∀ b : Fin q, (∀ a : Fin t, Fin.castLEEmb (Nat.le_of_lt ht) a ≠ b) →
              ua b = ub b
          · rw [ite_eq_left_iff.mpr fun h => False.elim (h (hcond.mpr ⟨hva, hub⟩)),
              ite_eq_left_iff.mpr fun h => False.elim (h hub)]
          · rw [ite_eq_right_iff.mpr fun h => False.elim (hub (hcond.mp h).2),
              ite_eq_right_iff.mpr fun h => False.elim (hub h)]
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hva (hcond.mp h).1),
            ite_eq_right_iff.mpr fun h => False.elim (hva h)]
      rw [Matrix.mul_apply]
      let e := Equiv.prodCongr (Equiv.refl (AdaptiveWorkspace L w)) (splitWiresEquiv fullWires)
      rw [← Equiv.sum_comp e]
      change (if w_out.1 = idxBits then 1 else 0) *
        (∑ p : AdaptiveWorkspace L w × (QubitBasis q × (ComplWires fullWires → Bool)),
          embedLocalOp (prefixWires (Nat.le_of_lt ht) fullWires) U_t
            (w_out, mergeWires fullWires u₁ v₁) (p.1, mergeWires fullWires p.2.1 p.2.2) *
          adaptivePrefixOp V t (Nat.le_of_lt ht) (prefixWires (Nat.le_of_lt ht) fullWires)
            (p.1, mergeWires fullWires p.2.1 p.2.2) (mergeWires fullWires u₂ v₂)) = _
      simp_rw [hembed_prefix,
        adaptivePrefixOp_apply_merge V fullWires t (Nat.le_of_lt ht)]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type,
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      by_cases hv : v₁ = v₂
      · subst hv
        simp only [↓reduceIte]
        congr 1
        have hterm : ∀ v : ComplWires fullWires → Bool,
            (∑ u : QubitBasis q, ∑ ws : AdaptiveWorkspace L w,
              (if v₁ = v then embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) U_t (w_out, u₁) (ws, u) else 0) *
              (if v = v₁ then localPrefixOp V fullWires t (Nat.le_of_lt ht) (ws, u) u₂ else 0)) =
            if v = v₁ then
              ∑ u : QubitBasis q, ∑ ws : AdaptiveWorkspace L w,
                embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) U_t (w_out, u₁) (ws, u) *
                localPrefixOp V fullWires t (Nat.le_of_lt ht) (ws, u) u₂
            else 0 := by
          intro v
          by_cases hvv : v = v₁
          · subst hvv; simp
          · have hvv' : v₁ ≠ v := Ne.symm hvv
            simp [hvv, hvv']
        simp_rw [hterm, Finset.sum_ite_eq' Finset.univ v₁]; simp
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      · simp only [hv, ↓reduceIte]
        convert mul_zero (if w_out.1 = idxBits then (1 : ℂ) else 0)
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun ws _ => ?_
        by_cases hv1 : v₁ = v
        · subst hv1; simp [hv]
        · simp [hv1]

/-- Every `M`-qubit density matrix `ξ` has path-rejection probability along `wires` bounded by
`2 ^ q` times the proof-independent dummy path probability `dummyPathProb V wires`. -/
theorem pathOutcomeProb_le_two_pow_mul_dummyPathProb {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ)
    (wires : Fin q ↪ Fin M) :
    V.pathOutcomeProb ξ wires false ≤ (2 : ℝ) ^ q * dummyPathProb V wires := by
  have hout_le_path : V.pathOutcomeProb ξ wires false ≤ V.pathProb ξ wires := by
    set P := adaptivePrefixOp V q (le_refl q) wires
    set Uq := embedLocalOp wires (V.stage ⟨q, Nat.lt_succ_self q⟩)
    set Pf : Matrix (AdaptiveWorkspace L w × QubitBasis M)
        (AdaptiveWorkspace L w × QubitBasis M) ℂ :=
      (adaptiveOutProj L w false) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)
    set Pt : Matrix (AdaptiveWorkspace L w × QubitBasis M)
        (AdaptiveWorkspace L w × QubitBasis M) ℂ :=
      (adaptiveOutProj L w true) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)
    have hUq_unit : Uqᴴ * Uq = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (embedLocalOp_mem_unitaryGroup wires (V.stage_unitary _))
    have hPf_diag : Pf = Matrix.diagonal (fun p : AdaptiveWorkspace L w × QubitBasis M =>
        if p.1.2.1 = false then (1 : ℂ) else 0) := by
      ext ⟨ws₁, x₁⟩ ⟨ws₂, x₂⟩
      dsimp [Pf, Matrix.kroneckerMap, adaptiveOutProj]
      by_cases hw : ws₁ = ws₂ <;> by_cases hx : x₁ = x₂
      · subst hw; subst hx; simp
      · simp [hw, hx]
      · simp [Matrix.one_apply, hw, hx]
      · simp [hw, hx]
    have hPt_diag : Pt = Matrix.diagonal (fun p : AdaptiveWorkspace L w × QubitBasis M =>
        if p.1.2.1 = true then (1 : ℂ) else 0) := by
      ext ⟨ws₁, x₁⟩ ⟨ws₂, x₂⟩
      dsimp [Pt, Matrix.kroneckerMap, adaptiveOutProj]
      by_cases hw : ws₁ = ws₂ <;> by_cases hx : x₁ = x₂
      · subst hw; subst hx; simp
      · simp [hw, hx]
      · simp [Matrix.one_apply, hw, hx]
      · simp [hw, hx]
    have hP_sum : Pfᴴ * Pf + Ptᴴ * Pt = 1 := by
      rw [hPf_diag, hPt_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext p q
      by_cases hpq : p = q
      · subst hpq
        rcases p with ⟨⟨_, out, _⟩, _⟩
        cases out <;> simp
      · simp [hpq]
    set Af := adaptiveOutcomeOp V wires false
    set At := adaptiveOutcomeOp V wires true
    have hsum_op : Afᴴ * Af + Atᴴ * At = Pᴴ * P := by
      have hAf : Af = Pf * (Uq * P) := by dsimp [Af, adaptiveOutcomeOp, Pf, Uq, P]; rw [Matrix.mul_assoc]
      have hAt : At = Pt * (Uq * P) := by dsimp [At, adaptiveOutcomeOp, Pt, Uq, P]; rw [Matrix.mul_assoc]
      calc
        Afᴴ * Af + Atᴴ * At
            = (Uq * P)ᴴ * (Pfᴴ * Pf + Ptᴴ * Pt) * (Uq * P) := by
              rw [hAf, hAt, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_add,
                Matrix.add_mul]
              simp [Matrix.mul_assoc]
        _ = Pᴴ * (Uqᴴ * Uq) * P := by
              rw [hP_sum, Matrix.mul_one, Matrix.conjTranspose_mul]
              simp [Matrix.mul_assoc]
        _ = Pᴴ * P := by rw [hUq_unit, Matrix.mul_one]
    have hAt_nonneg : 0 ≤ (Atᴴ * At * ξ).trace.re := by
      rw [trace_mul_posSemidef_eq_sum_eigenvalues (Atᴴ * At) ξ hξ.1, Complex.re_sum]
      refine Finset.sum_nonneg fun m _ => ?_
      have hev : 0 ≤ hξ.1.isHermitian.eigenvalues m := hξ.1.eigenvalues_nonneg m
      let v := (hξ.1.isHermitian.eigenvectorBasis m).ofLp
      have hquad : star v ⬝ᵥ ((Atᴴ * At) *ᵥ v) = star (At *ᵥ v) ⬝ᵥ (At *ᵥ v) :=
        (star_mulVec_dotProduct_mulVec At v v).symm
      have hquad_re : 0 ≤ (star v ⬝ᵥ ((Atᴴ * At) *ᵥ v)).re := by
        rw [hquad]
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
        refine Finset.sum_nonneg fun idx _ => ?_
        rw [Complex.conj_mul']
        norm_cast
        exact sq_nonneg _
      have hmul : (((hξ.1.isHermitian.eigenvalues m : ℝ) : ℂ) *
          (star v ⬝ᵥ ((Atᴴ * At) *ᵥ v))).re =
            hξ.1.isHermitian.eigenvalues m * (star v ⬝ᵥ ((Atᴴ * At) *ᵥ v)).re := by
        simp [Complex.mul_re]
      rw [hmul]
      exact mul_nonneg hev hquad_re
    have hdecomp : V.pathOutcomeProb ξ wires false + (Atᴴ * At * ξ).trace.re =
        V.pathProb ξ wires := by
      dsimp [AdaptiveQPCPVerifier.pathOutcomeProb, AdaptiveQPCPVerifier.pathProb]
      change (Afᴴ * Af * ξ).trace.re + (Atᴴ * At * ξ).trace.re = (Pᴴ * P * ξ).trace.re
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hsum_op]
    linarith
  have hpath_le_dummy : V.pathProb ξ wires ≤ (2 : ℝ) ^ q * dummyPathProb V wires := by
    have hpw : prefixWires (le_refl q) wires = wires := by ext a; rfl
    set P := adaptivePrefixOp V q (le_refl q) wires
    set Ploc := localPrefixOp V wires q (le_refl q)
    set E : Matrix (QubitBasis M) (QubitBasis M) ℂ := Pᴴ * P
    set Eloc : Matrix (QubitBasis q) (QubitBasis q) ℂ := Plocᴴ * Ploc
    have hP_merge : ∀ (ws : AdaptiveWorkspace L w) (u₁ u₂ : QubitBasis q)
        (v₁ v₂ : ComplWires wires → Bool),
        P (ws, mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂) =
          if v₁ = v₂ then Ploc (ws, u₁) u₂ else 0 := by
      intro ws u₁ u₂ v₁ v₂
      simpa only [P, hpw] using adaptivePrefixOp_apply_merge V wires q (le_refl q) ws u₁ u₂ v₁ v₂
    have hE_merge : ∀ (u₁ u₂ : QubitBasis q) (v₁ v₂ : ComplWires wires → Bool),
        E (mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂) =
          if v₁ = v₂ then Eloc u₁ u₂ else 0 := by
      intro u₁ u₂ v₁ v₂
      dsimp [E, Eloc]
      rw [Matrix.mul_apply]
      let e := Equiv.prodCongr (Equiv.refl (AdaptiveWorkspace L w)) (splitWiresEquiv wires)
      rw [← Equiv.sum_comp e]
      change (∑ p : AdaptiveWorkspace L w × (QubitBasis q × (ComplWires wires → Bool)),
        star (P (p.1, mergeWires wires p.2.1 p.2.2) (mergeWires wires u₁ v₁)) *
          P (p.1, mergeWires wires p.2.1 p.2.2) (mergeWires wires u₂ v₂)) = _
      simp_rw [hP_merge]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type,
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      by_cases hv : v₁ = v₂
      · subst hv
        simp only [↓reduceIte]
        have hterm : ∀ v : ComplWires wires → Bool,
            (∑ u : QubitBasis q, ∑ ws : AdaptiveWorkspace L w,
              star (if v = v₁ then Ploc (ws, u) u₁ else 0) *
                (if v = v₁ then Ploc (ws, u) u₂ else 0)) =
            if v = v₁ then
              ∑ u : QubitBasis q, ∑ ws : AdaptiveWorkspace L w,
                star (Ploc (ws, u) u₁) * Ploc (ws, u) u₂
            else 0 := by
          intro v
          by_cases hvv : v = v₁
          · subst hvv; simp
          · simp [hvv]
        simp_rw [hterm, Finset.sum_ite_eq' Finset.univ v₁]; simp
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
        rfl
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun ws _ => ?_
        by_cases hv1 : v = v₁
        · subst hv1
          have hv2 : v ≠ v₂ := hv
          simp [hv2]
        · simp [hv1]
    let slice (v : ComplWires wires → Bool) : Matrix (QubitBasis M) (QubitBasis q) ℂ :=
      Matrix.of fun y u => if y = mergeWires wires u v then 1 else 0
    let ptr (ρ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
        Matrix (QubitBasis q) (QubitBasis q) ℂ :=
      ∑ v : ComplWires wires → Bool, (slice v)ᴴ * ρ * (slice v)
    have hptr_apply : ∀ (ρ : Matrix (QubitBasis M) (QubitBasis M) ℂ) (u₁ u₂ : QubitBasis q),
        ptr ρ u₁ u₂ =
          ∑ v : ComplWires wires → Bool, ρ (mergeWires wires u₁ v) (mergeWires wires u₂ v) := by
      intro ρ u₁ u₂
      dsimp [ptr]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.mul_apply]
      have hr : ∀ y : QubitBasis M,
          ((slice v)ᴴ * ρ) u₁ y * slice v y u₂ =
            if y = mergeWires wires u₂ v then ((slice v)ᴴ * ρ) u₁ (mergeWires wires u₂ v) else 0 := by
        intro y
        dsimp [slice]
        by_cases hy : y = mergeWires wires u₂ v <;> simp [hy]
      simp_rw [hr, Finset.sum_ite_eq' Finset.univ (mergeWires wires u₂ v)]; simp only [Finset.mem_univ, ↓reduceIte]
      rw [Matrix.mul_apply]
      have hl : ∀ x : QubitBasis M,
          (slice v)ᴴ u₁ x * ρ x (mergeWires wires u₂ v) =
            if x = mergeWires wires u₁ v then ρ (mergeWires wires u₁ v) (mergeWires wires u₂ v)
            else 0 := by
        intro x
        dsimp [slice]
        by_cases hx : x = mergeWires wires u₁ v <;> simp [hx]
      simp_rw [hl, Finset.sum_ite_eq' Finset.univ (mergeWires wires u₁ v)]; simp only [Finset.mem_univ, ↓reduceIte]
    have htrace_ptr : ∀ ρ : Matrix (QubitBasis M) (QubitBasis M) ℂ,
        (E * ρ).trace = (Eloc * ptr ρ).trace := by
      intro ρ
      rw [Matrix.trace, ← Equiv.sum_comp (splitWiresEquiv wires)]
      change (∑ uv : QubitBasis q × (ComplWires wires → Bool),
        (E * ρ) (mergeWires wires uv.1 uv.2) (mergeWires wires uv.1 uv.2)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [Matrix.mul_apply]
      have hrow : ∀ (u₁ : QubitBasis q) (v₁ : ComplWires wires → Bool),
          (∑ y : QubitBasis M, E (mergeWires wires u₁ v₁) y * ρ y (mergeWires wires u₁ v₁)) =
            ∑ u₂ : QubitBasis q, Eloc u₁ u₂ *
              ρ (mergeWires wires u₂ v₁) (mergeWires wires u₁ v₁) := by
        intro u₁ v₁
        rw [← Equiv.sum_comp (splitWiresEquiv wires)]
        change (∑ uv₂ : QubitBasis q × (ComplWires wires → Bool),
          E (mergeWires wires u₁ v₁) (mergeWires wires uv₂.1 uv₂.2) *
            ρ (mergeWires wires uv₂.1 uv₂.2) (mergeWires wires u₁ v₁)) = _
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [hE_merge]
        have hv_collapse : ∀ v₂ : ComplWires wires → Bool,
            (∑ u₂ : QubitBasis q, (if v₁ = v₂ then Eloc u₁ u₂ else 0) *
              ρ (mergeWires wires u₂ v₂) (mergeWires wires u₁ v₁)) =
            if v₂ = v₁ then
              ∑ u₂ : QubitBasis q, Eloc u₁ u₂ *
                ρ (mergeWires wires u₂ v₁) (mergeWires wires u₁ v₁)
            else 0 := by
          intro v₂
          by_cases hvv : v₂ = v₁
          · subst hvv; simp
          · have hvv' : v₁ ≠ v₂ := Ne.symm hvv
            simp [hvv, hvv']
        simp_rw [hv_collapse, Finset.sum_ite_eq' Finset.univ v₁]; simp only [Finset.mem_univ, ↓reduceIte]
      simp_rw [hrow]
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_comm, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [← Finset.mul_sum, hptr_apply]
    have hdummy_eq : (2 : ℝ) ^ q * dummyPathProb V wires = Eloc.trace.re := by
      have hcard_prod : (2 ^ q : ℕ) * Fintype.card (ComplWires wires → Bool) = 2 ^ M := by
        have hc := Fintype.card_congr (splitWiresEquiv wires)
        simpa [Fintype.card_prod, QubitBasis] using hc
      have hcard_real : (Fintype.card (ComplWires wires → Bool) : ℝ) * (1 / (2 ^ M : ℝ)) =
          1 / (2 ^ q : ℝ) := by
        have hcr : ((2 : ℝ) ^ q) * (Fintype.card (ComplWires wires → Bool) : ℝ) = (2 : ℝ) ^ M := by
          exact_mod_cast hcard_prod
        have h2M_ne : ((2 : ℝ) ^ M) ≠ 0 := by positivity
        have h2q_ne : ((2 : ℝ) ^ q) ≠ 0 := by positivity
        field_simp [h2M_ne, h2q_ne]
        linarith
      have hptr_mm : ptr (maximallyMixedState M) =
          (((1 : ℝ) / (2 ^ q : ℝ) : ℝ) : ℂ) • (1 : Matrix (QubitBasis q) (QubitBasis q) ℂ) := by
        ext u₁ u₂
        rw [hptr_apply]
        dsimp [maximallyMixedState]
        by_cases hu : u₁ = u₂
        · subst hu
          simp only [Matrix.one_apply_eq, mul_one, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          change (Fintype.card (ComplWires wires → Bool) : ℂ) *
              ((((1 : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ)) = (((1 : ℝ) / (2 ^ q : ℝ) : ℝ) : ℂ)
          exact_mod_cast hcard_real
        · have hne : ∀ v : ComplWires wires → Bool,
              mergeWires wires u₁ v ≠ mergeWires wires u₂ v := by
            intro v h
            exact hu ((mergeWires_inj wires).mp h).1
          simp [hu, hne]
      dsimp [dummyPathProb, AdaptiveQPCPVerifier.pathProb]
      change (2 : ℝ) ^ q * (E * maximallyMixedState M).trace.re = Eloc.trace.re
      rw [htrace_ptr, hptr_mm, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
      have hre_smul : ((((1 : ℝ) / (2 ^ q : ℝ) : ℝ) : ℂ) • Eloc.trace).re =
          ((1 : ℝ) / (2 ^ q : ℝ)) * Eloc.trace.re := by
        rw [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre_smul]
      have h2q_ne : ((2 : ℝ) ^ q) ≠ 0 := by positivity
      field_simp [h2q_ne]
    set ξloc := ptr ξ
    have hξloc_psd : ξloc.PosSemidef := by
      dsimp [ξloc, ptr]
      exact finset_sum_posSemidef Finset.univ _ fun v _ =>
        hξ.1.conjTranspose_mul_mul_same (slice v)
    have hξloc_tr : ξloc.trace = 1 := by
      rw [Matrix.trace]
      have hdiag_eq : ∀ u : QubitBasis q, ξloc.diag u =
          ∑ v : ComplWires wires → Bool, ξ.diag (mergeWires wires u v) := fun u =>
        hptr_apply ξ u u
      simp_rw [hdiag_eq]
      have hsum : (∑ u : QubitBasis q, ∑ v : ComplWires wires → Bool,
          ξ.diag (mergeWires wires u v)) = ∑ y : QubitBasis M, ξ.diag y := by
        conv_rhs => rw [← Equiv.sum_comp (splitWiresEquiv wires)]
        rw [Fintype.sum_prod_type]
        rfl
      rw [hsum, ← Matrix.trace]
      exact hξ.2
    have h1_sub_psd : (1 - ξloc).PosSemidef := by
      let U : Matrix (QubitBasis q) (QubitBasis q) ℂ :=
        (hξloc_psd.isHermitian.eigenvectorUnitary : Matrix (QubitBasis q) (QubitBasis q) ℂ)
      have hU_mem : U ∈ Matrix.unitaryGroup (QubitBasis q) ℂ :=
        hξloc_psd.isHermitian.eigenvectorUnitary.2
      have hU_right : U * Uᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_mem
      let ev : QubitBasis q → ℝ := hξloc_psd.isHermitian.eigenvalues
      have hev_nonneg : ∀ u : QubitBasis q, 0 ≤ ev u := hξloc_psd.eigenvalues_nonneg
      have hev_sum : ∑ u : QubitBasis q, ev u = 1 := by
        have htr1 := trace_mul_posSemidef_eq_sum_eigenvalues 1 ξloc hξloc_psd
        rw [Matrix.one_mul, hξloc_tr] at htr1
        have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
        have hon : ∀ u : QubitBasis q,
            star (hξloc_psd.isHermitian.eigenvectorBasis u).ofLp ⬝ᵥ
              ((1 : Matrix (QubitBasis q) (QubitBasis q) ℂ) *ᵥ
                (hξloc_psd.isHermitian.eigenvectorBasis u).ofLp) = 1 := by
          intro u
          rw [Matrix.one_mulVec]
          have hentry := congr_fun (congr_fun hU_left u) u
          simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct]
            using hentry
        simp_rw [hon, mul_one] at htr1
        have hre := congrArg Complex.re htr1
        simpa [ev, Complex.re_sum] using hre.symm
      have hev_le_one : ∀ u : QubitBasis q, ev u ≤ 1 := fun u => by
        rw [← hev_sum]
        exact Finset.single_le_sum (fun u' _ => hev_nonneg u') (Finset.mem_univ u)
      let s : QubitBasis q → ℂ := fun u => ((Real.sqrt (1 - ev u) : ℝ) : ℂ)
      let B : Matrix (QubitBasis q) (QubitBasis q) ℂ := U * Matrix.diagonal s
      have hfactor : 1 - ξloc = B * Bᴴ := by
        have hspec : ξloc = U * Matrix.diagonal (fun u => ((ev u : ℝ) : ℂ)) * Uᴴ :=
          hξloc_psd.isHermitian.spectral_theorem
        have hs_diag : (Matrix.diagonal s)ᴴ = Matrix.diagonal s := by
          rw [Matrix.diagonal_conjTranspose]
          congr 1; ext u; simp [s]
        have hs_sq : Matrix.diagonal s * Matrix.diagonal s =
            Matrix.diagonal (fun u => (1 : ℂ) - ((ev u : ℝ) : ℂ)) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext u
          dsimp [s]
          norm_cast
          rw [← sq, Real.sq_sqrt (sub_nonneg.mpr (hev_le_one u))]
        calc
          1 - ξloc = U * Uᴴ - U * Matrix.diagonal (fun u => ((ev u : ℝ) : ℂ)) * Uᴴ := by
                rw [hU_right, hspec]
          _ = U * (1 - Matrix.diagonal (fun u => ((ev u : ℝ) : ℂ))) * Uᴴ := by
                rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
          _ = U * (Matrix.diagonal s * Matrix.diagonal s) * Uᴴ := by
                have h1d : (1 : Matrix (QubitBasis q) (QubitBasis q) ℂ) -
                    Matrix.diagonal (fun u => ((ev u : ℝ) : ℂ)) =
                    Matrix.diagonal (fun u => (1 : ℂ) - ((ev u : ℝ) : ℂ)) := by
                  rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
                rw [h1d, ← hs_sq]
          _ = B * Bᴴ := by
                dsimp [B]
                rw [Matrix.conjTranspose_mul, hs_diag]
                simp only [Matrix.mul_assoc]
      rw [hfactor]
      exact Matrix.posSemidef_self_mul_conjTranspose B
    have hdiff_nonneg : 0 ≤ (Eloc * (1 - ξloc)).trace.re := by
      rw [trace_mul_posSemidef_eq_sum_eigenvalues Eloc (1 - ξloc) h1_sub_psd, Complex.re_sum]
      refine Finset.sum_nonneg fun u _ => ?_
      have hev : 0 ≤ h1_sub_psd.isHermitian.eigenvalues u := h1_sub_psd.eigenvalues_nonneg u
      let v := (h1_sub_psd.isHermitian.eigenvectorBasis u).ofLp
      have hquad : star v ⬝ᵥ (Eloc *ᵥ v) = star (Ploc *ᵥ v) ⬝ᵥ (Ploc *ᵥ v) :=
        (star_mulVec_dotProduct_mulVec Ploc v v).symm
      have hquad_re : 0 ≤ (star v ⬝ᵥ (Eloc *ᵥ v)).re := by
        rw [hquad]
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
        refine Finset.sum_nonneg fun idx _ => ?_
        rw [Complex.conj_mul']
        norm_cast
        exact sq_nonneg _
      have hmul : (((h1_sub_psd.isHermitian.eigenvalues u : ℝ) : ℂ) *
          (star v ⬝ᵥ (Eloc *ᵥ v))).re =
            h1_sub_psd.isHermitian.eigenvalues u * (star v ⬝ᵥ (Eloc *ᵥ v)).re := by
        simp [Complex.mul_re]
      rw [hmul]
      exact mul_nonneg hev hquad_re
    have hpath_eq : V.pathProb ξ wires = (Eloc * ξloc).trace.re := by
      dsimp [AdaptiveQPCPVerifier.pathProb, ξloc]
      change (E * ξ).trace.re = (Eloc * ptr ξ).trace.re
      rw [htrace_ptr]
    have hlin : (Eloc * (1 - ξloc)).trace.re = Eloc.trace.re - (Eloc * ξloc).trace.re := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
    linarith
  exact hout_le_path.trans hpath_le_dummy

/-! ## Two-Projector Jordan Reflection Operator and Exact Kernel Invariance -/

/-- Single Jordan/Grover reflection step `W = (2 P_in - 1) * Uᴴ * (1 - 2 P_rej) * U` associated
with initial-workspace projector `P_in`, reject-branch projector `P_rej`, and unitary `U`. -/
def jordanStep {α : Type*} [Fintype α] [DecidableEq α]
    (P_in P_rej U : Matrix α α ℂ) : Matrix α α ℂ :=
  ((2 : ℂ) • P_in - 1) * Uᴴ * (1 - (2 : ℂ) • P_rej) * U

/-- Exact kernel preservation of Jordan reflection amplification: any state `v` lying in the image
of `P_in` (`P_in *ᵥ v = v`) that triggers zero rejection (`(P_rej * U) *ᵥ v = 0`) is fixed by
`(jordanStep P_in P_rej U) ^ K` and continues to trigger **identically zero** rejection after `K`
amplification steps for **every** natural number `K : ℕ` (even if `K` comes from an arbitrary or
noisy path-probability estimate). -/
theorem jordan_reflection_ker_zero {α : Type*} [Fintype α] [DecidableEq α]
    (P_in P_rej U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ)
    (v : α → ℂ) (hv_in : P_in *ᵥ v = v) (hv_ker : (P_rej * U) *ᵥ v = 0) :
    ∀ K : ℕ, (P_rej * U * (jordanStep P_in P_rej U) ^ K) *ᵥ v = 0 := by
  have hstep : jordanStep P_in P_rej U *ᵥ v = v := by
    have hU_unit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have h1 : (Uᴴ * (1 - (2 : ℂ) • P_rej) * U) *ᵥ v = v := by
      calc
        (Uᴴ * (1 - (2 : ℂ) • P_rej) * U) *ᵥ v
            = Uᴴ *ᵥ ((1 - (2 : ℂ) • P_rej) *ᵥ (U *ᵥ v)) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ (U *ᵥ v - (2 : ℂ) • (P_rej *ᵥ (U *ᵥ v))) := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        _ = Uᴴ *ᵥ (U *ᵥ v) := by
              have hrej : P_rej *ᵥ (U *ᵥ v) = 0 := by
                simpa [Matrix.mulVec_mulVec] using hv_ker
              simp [hrej]
        _ = v := by
              rw [Matrix.mulVec_mulVec, hU_unit, Matrix.one_mulVec]
    calc
      jordanStep P_in P_rej U *ᵥ v
          = ((2 : ℂ) • P_in - 1) *ᵥ ((Uᴴ * (1 - (2 : ℂ) • P_rej) * U) *ᵥ v) := by
            unfold jordanStep
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((2 : ℂ) • P_in - 1) *ᵥ v := by rw [h1]
      _ = (2 : ℂ) • (P_in *ᵥ v) - v := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (2 : ℂ) • v - v := by rw [hv_in]
      _ = v := by
            ext i
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
  have hpow : ∀ K : ℕ, ((jordanStep P_in P_rej U) ^ K) *ᵥ v = v := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstep]
  intro K
  rw [← Matrix.mulVec_mulVec, hpow K]
  exact hv_ker

/-- Integer-threshold Grover iteration schedule `K(N, T, q)` determined purely by integer
comparisons `(2 r + 3)^2 * 2^(q + 1) * N ≤ 2 * T` on `N ∈ {0, …, T}` hits among `T` dummy trials. -/
def integerGroverSteps (q T N : ℕ) : ℕ :=
  if N = 0 then 0
  else
    ((Finset.range (T + 1)).filter fun r =>
      (2 * r + 3) ^ 2 * 2 ^ (q + 1) * N ≤ 2 * T).card

private lemma downward_closed_finset_eq_range {S : Finset ℕ}
    (hdown : ∀ {a b : ℕ}, a ≤ b → b ∈ S → a ∈ S) :
    S = Finset.range S.card := by
  have hsub_of_not_mem : ∀ {m : ℕ}, m ∉ S → S ⊆ Finset.range m := by
    intro m hm x hx
    rw [Finset.mem_range]
    by_contra hge
    exact hm (hdown (Nat.le_of_not_lt hge) hx)
  have hcard_not_mem : S.card ∉ S := by
    intro hmem
    have hsub : Finset.range (S.card + 1) ⊆ S := by
      intro x hx
      exact hdown (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hmem
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  refine Finset.eq_of_subset_of_card_le (hsub_of_not_mem hcard_not_mem) ?_
  rw [Finset.card_range]

private lemma sin_sq_grover_analytic_lower {B lam c : ℝ}
    (hB0 : 0 < B) (hB29 : B ≤ 2 / 9) (hlam0 : 0 < lam) (hlamB : lam ≤ B)
    (hc_pos : 1 ≤ c) (hc_up : c ^ 2 * B ≤ 2) (hc_low : (18 : ℝ) / 25 < c ^ 2 * B) :
    (2 / (9 * B)) * lam ≤ Real.sin (c * Real.arcsin (Real.sqrt lam)) ^ 2 := by
  set x : ℝ := Real.sqrt lam
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hlam0
  have hx_sq : x ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam0)
  have hx_sq_le : x ^ 2 ≤ 2 / 9 := by linarith
  have hx_le_half : x ≤ 1 / 2 := by
    by_contra hgt
    have hlt : (1 / 2 : ℝ) < x := lt_of_not_ge hgt
    have : (1 / 4 : ℝ) < x ^ 2 := by nlinarith
    linarith
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hx_le1 : x ≤ 1 := by linarith
  set θ : ℝ := Real.arcsin x
  have hx_le_theta : x ≤ θ := by
    rw [Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by linarith, hx_le1⟩]
    exact Real.sin_le (le_of_lt hx_pos)
  have htheta_le : θ ≤ (11 / 10 : ℝ) * x := by
    rw [Real.arcsin_le_iff_le_sin ⟨by linarith, hx_le1⟩ ⟨by linarith, by linarith⟩]
    have hy_pos : 0 < (11 / 10 : ℝ) * x := by positivity
    have hsin_low := Real.sin_gt_sub_cube hy_pos
    have hcube : ((11 / 10 : ℝ) * x) ^ 3 / 6 ≤ (1 / 10 : ℝ) * x := by
      have : ((11 / 10 : ℝ) * x) ^ 3 / 6 = ((1331 / 6000 : ℝ) * x ^ 2) * x := by ring
      rw [this]
      have hcoef : (1331 / 6000 : ℝ) * x ^ 2 ≤ 1 / 10 := by linarith
      exact mul_le_mul_of_nonneg_right hcoef (le_of_lt hx_pos)
    linarith
  set φ : ℝ := c * θ
  have htheta_pos : 0 < θ := lt_of_lt_of_le hx_pos hx_le_theta
  have hφ_pos : 0 < φ := mul_pos (lt_of_lt_of_le zero_lt_one hc_pos) htheta_pos
  have hφ_ge : c * x ≤ φ := mul_le_mul_of_nonneg_left hx_le_theta (by linarith)
  have hφ_le : φ ≤ (11 / 10 : ℝ) * (c * x) := by
    have := mul_le_mul_of_nonneg_left htheta_le (by linarith : 0 ≤ c)
    linarith
  have hcx_sq_le2 : (c * x) ^ 2 ≤ 2 := by
    have h1 : (c * x) ^ 2 = c ^ 2 * lam := by rw [mul_pow, hx_sq]
    have h2 : c ^ 2 * lam ≤ c ^ 2 * B := mul_le_mul_of_nonneg_left hlamB (sq_nonneg c)
    linarith
  have hφ_sq_le : φ ^ 2 ≤ (242 : ℝ) / 100 := by
    have h1 : φ ^ 2 ≤ ((11 / 10 : ℝ) * (c * x)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hφ_pos) hφ_le 2
    have h2 : ((11 / 10 : ℝ) * (c * x)) ^ 2 = (121 / 100 : ℝ) * (c * x) ^ 2 := by ring
    linarith
  have hsin_φ : (179 / 300 : ℝ) * φ ≤ Real.sin φ := by
    have hcube := Real.sin_gt_sub_cube hφ_pos
    have hfactor : φ - φ ^ 3 / 6 = (1 - φ ^ 2 / 6) * φ := by ring
    have hcoef : (179 / 300 : ℝ) ≤ 1 - φ ^ 2 / 6 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt hφ_pos)
    linarith
  have h1 : (179 / 300 : ℝ) * (c * x) ≤ Real.sin φ :=
    le_trans (mul_le_mul_of_nonneg_left hφ_ge (by norm_num)) hsin_φ
  have hcx_pos : 0 ≤ (179 / 300 : ℝ) * (c * x) := by positivity
  have hsin_sq : ((179 / 300 : ℝ) ^ 2) * (c ^ 2 * lam) ≤ Real.sin φ ^ 2 := by
    have hsq := pow_le_pow_left₀ hcx_pos h1 2
    have hrew : ((179 / 300 : ℝ) * (c * x)) ^ 2 = ((179 / 300 : ℝ) ^ 2) * (c ^ 2 * lam) := by
      calc
        ((179 / 300 : ℝ) * (c * x)) ^ 2 = ((179 / 300 : ℝ) ^ 2) * (c ^ 2 * x ^ 2) := by ring
        _ = ((179 / 300 : ℝ) ^ 2) * (c ^ 2 * lam) := by rw [hx_sq]
    linarith
  have hdiv : (18 / 25 : ℝ) / B ≤ c ^ 2 := by
    rw [div_le_iff₀ hB0]
    linarith
  have hmul : ((18 / 25 : ℝ) / B) * lam ≤ c ^ 2 * lam :=
    mul_le_mul_of_nonneg_right hdiv (le_of_lt hlam0)
  have hconst : (2 / (9 * B)) * lam ≤ ((179 / 300 : ℝ) ^ 2) * (((18 / 25 : ℝ) / B) * lam) := by
    have hpos_div : 0 ≤ lam / B := div_nonneg (le_of_lt hlam0) (le_of_lt hB0)
    have hnum : (2 / 9 : ℝ) ≤ ((179 / 300 : ℝ) ^ 2) * (18 / 25) := by norm_num
    have := mul_le_mul_of_nonneg_right hnum hpos_div
    linarith [show (2 / (9 * B)) * lam = (2 / 9 : ℝ) * (lam / B) by ring,
      show ((179 / 300 : ℝ) ^ 2) * (((18 / 25 : ℝ) / B) * lam) =
        (((179 / 300 : ℝ) ^ 2) * (18 / 25)) * (lam / B) by ring]
  have hstep2 : ((179 / 300 : ℝ) ^ 2) * (((18 / 25 : ℝ) / B) * lam) ≤
      ((179 / 300 : ℝ) ^ 2) * (c ^ 2 * lam) :=
    mul_le_mul_of_nonneg_left hmul (by norm_num)
  exact le_trans (le_trans hconst hstep2) hsin_sq

/-- Trigonometric amplification lower bound matching `integerGroverSteps`: for every `N ≥ 1` and
`T ≥ 1`, let `B = min 1 ((2^(q+1) * N : ℝ) / T)` and `K = integerGroverSteps q T N`; then for
every eigenvalue `λ ∈ [0, B]`, `sin((2 K + 1) * arcsin(√λ))^2 ≥ (2 / (9 * B)) * λ`. -/
theorem sin_sq_integerGroverSteps_ge {q T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N)
    {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlamB : lam ≤ min 1 (((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ))) :
    let B := min 1 (((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ))
    let K := integerGroverSteps q T N
    (2 / (9 * B)) * lam ≤
      Real.sin ((2 * (K : ℝ) + 1) * Real.arcsin (Real.sqrt lam)) ^ 2 := by
  intro B K
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have h2q1_pos : (0 : ℝ) < (2 : ℝ) ^ (q + 1) := by positivity
  have hB_pos : 0 < B := by
    dsimp [B]
    exact lt_min zero_lt_one (div_pos (mul_pos h2q1_pos hN_pos) hT_pos)
  have hN_ne : N ≠ 0 := by omega
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · simp
  by_cases hcase : 2 * T < 9 * 2 ^ (q + 1) * N
  · have hlam_le1 : lam ≤ 1 := hlamB.trans (min_le_left _ _)
    have hsqrt_le1 : Real.sqrt lam ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hlam_le1
    have hsqrt_nonneg : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
    have hK0 : K = 0 := by
      dsimp [K, integerGroverSteps]
      simp only [hN_ne, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hle
      have h3 : 3 ≤ 2 * r + 3 := by omega
      have h9 : 9 ≤ (2 * r + 3) ^ 2 := Nat.pow_le_pow_left h3 2
      have hmul : 9 * (2 ^ (q + 1) * N) ≤ (2 * r + 3) ^ 2 * (2 ^ (q + 1) * N) :=
        Nat.mul_le_mul_right _ h9
      have hmul' : 9 * 2 ^ (q + 1) * N ≤ (2 * r + 3) ^ 2 * 2 ^ (q + 1) * N := by
        simpa [Nat.mul_assoc] using hmul
      omega
    rw [hK0]
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, one_mul]
    rw [Real.sin_arcsin (by linarith) hsqrt_le1, Real.sq_sqrt (le_of_lt hlam_pos)]
    have h29_lt : (2 : ℝ) / 9 < B := by
      dsimp [B]
      refine lt_min (by norm_num) ?_
      have hcast : (2 : ℝ) * (T : ℝ) < 9 * (2 : ℝ) ^ (q + 1) * (N : ℝ) := by
        exact_mod_cast hcase
      rw [div_lt_div_iff₀ (by norm_num) hT_pos]
      linarith
    have hcoef_le1 : 2 / (9 * B) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have := mul_le_mul_of_nonneg_right hcoef_le1 (le_of_lt hlam_pos)
    linarith
  · have hcase' : 9 * 2 ^ (q + 1) * N ≤ 2 * T := Nat.le_of_not_lt hcase
    have hratio_le : ((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ) ≤ 2 / 9 := by
      have hcast : 9 * (2 : ℝ) ^ (q + 1) * (N : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hcase'
      rw [div_le_div_iff₀ hT_pos (by norm_num)]
      linarith
    have hB_eq : B = ((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ) :=
      min_eq_right (hratio_le.trans (by norm_num))
    have hB_le29 : B ≤ 2 / 9 := by rw [hB_eq]; exact hratio_le
    let S : Finset ℕ :=
      (Finset.range (T + 1)).filter fun r => (2 * r + 3) ^ 2 * 2 ^ (q + 1) * N ≤ 2 * T
    have hK_eq_S : K = S.card := by
      dsimp [K, integerGroverSteps, S]
      simp [hN_ne]
    have hS_down : ∀ {a b : ℕ}, a ≤ b → b ∈ S → a ∈ S := by
      intro a b hab hb
      rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
      refine ⟨by omega, le_trans ?_ hb.2⟩
      have hsq : (2 * a + 3) ^ 2 ≤ (2 * b + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmul := Nat.mul_le_mul_right (2 ^ (q + 1) * N) hsq
      simpa [Nat.mul_assoc] using hmul
    have hS_range : S = Finset.range K := by
      rw [hK_eq_S]
      exact downward_closed_finset_eq_range hS_down
    have h0_mem : 0 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa using hcase'⟩
    have hK_pos : 1 ≤ K := by
      rw [hS_range, Finset.mem_range] at h0_mem
      omega
    have hKm1_mem : K - 1 ∈ S := by
      rw [hS_range, Finset.mem_range]
      omega
    have hKm1_ineq : (2 * K + 1) ^ 2 * 2 ^ (q + 1) * N ≤ 2 * T := by
      have h := (Finset.mem_filter.mp hKm1_mem).2
      have hk : 2 * (K - 1) + 3 = 2 * K + 1 := by omega
      rwa [hk] at h
    have hK_not_mem : K ∉ S := by
      rw [hS_range, Finset.mem_range]
      omega
    have hK_lt_T1 : K < T + 1 := by
      have h2_le : 2 ≤ 2 ^ (q + 1) * N := by
        have hpow : 2 ≤ 2 ^ (q + 1) := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact le_trans hpow (Nat.le_mul_of_pos_right _ (by omega))
      have hmul : (2 * K + 1) ^ 2 * 2 ≤ (2 * K + 1) ^ 2 * (2 ^ (q + 1) * N) :=
        Nat.mul_le_mul_left _ h2_le
      have hle2T : (2 * K + 1) ^ 2 * 2 ≤ 2 * T := by
        refine le_trans hmul ?_
        simpa [Nat.mul_assoc] using hKm1_ineq
      have hlin : 2 * K + 1 ≤ (2 * K + 1) ^ 2 := by
        rw [sq]
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hK_upper_nat : 2 * T < (2 * K + 3) ^ 2 * 2 ^ (q + 1) * N := by
      by_contra hnot
      have hle : (2 * K + 3) ^ 2 * 2 ^ (q + 1) * N ≤ 2 * T := Nat.le_of_not_lt hnot
      exact hK_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_lt_T1, hle⟩)
    have hKB_le2 : (2 * (K : ℝ) + 1) ^ 2 * B ≤ 2 := by
      rw [hB_eq, mul_div_assoc', div_le_iff₀ hT_pos]
      have : (((2 * K + 1) ^ 2 * 2 ^ (q + 1) * N : ℕ) : ℝ) ≤ ((2 * T : ℕ) : ℝ) := by
        exact_mod_cast hKm1_ineq
      push_cast at this
      linarith
    have hKB_gt2 : 2 < (2 * (K : ℝ) + 3) ^ 2 * B := by
      rw [hB_eq, mul_div_assoc', lt_div_iff₀ hT_pos]
      have : (((2 * T : ℕ) : ℝ)) < (((2 * K + 3) ^ 2 * 2 ^ (q + 1) * N : ℕ) : ℝ) := by
        exact_mod_cast hK_upper_nat
      push_cast at this
      linarith
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    have hKB_lower : (18 : ℝ) / 25 < (2 * (K : ℝ) + 1) ^ 2 * B := by
      have hsq : 9 * (2 * (K : ℝ) + 3) ^ 2 ≤ 25 * (2 * (K : ℝ) + 1) ^ 2 := by
        have hlin : 3 * (2 * (K : ℝ) + 3) ≤ 5 * (2 * (K : ℝ) + 1) := by linarith
        have hpos : 0 ≤ 3 * (2 * (K : ℝ) + 3) := by linarith
        have hpow := pow_le_pow_left₀ hpos hlin 2
        linarith [show (3 * (2 * (K : ℝ) + 3)) ^ 2 = 9 * (2 * (K : ℝ) + 3) ^ 2 by ring,
          show (5 * (2 * (K : ℝ) + 1)) ^ 2 = 25 * (2 * (K : ℝ) + 1) ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt hB_pos)
      linarith
    exact sin_sq_grover_analytic_lower hB_pos hB_le29 hlam_pos hlamB (by linarith) hKB_le2 hKB_lower

/-- Polynomial `(a_k, b_k)` recurrence governing `(jordanStep P_in P_rej U)^k` on `{e_j, P̃ e_j}`. -/
private def jordanABSeq (l : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 =>
      let p := jordanABSeq l k
      ((1 - 4 * l) * p.1 - 2 * l * p.2, 2 * p.1 + p.2)

private lemma jordanABSeq_trig (θ : ℝ) :
    ∀ k : ℕ,
      let p := jordanABSeq (Real.sin θ ^ 2) k
      (p.1 + p.2) * Real.sin θ = Real.sin ((2 * (k : ℝ) + 1) * θ) ∧
      p.1 * Real.cos θ = Real.cos ((2 * (k : ℝ) + 1) * θ)
  | 0 => by simp [jordanABSeq]
  | k + 1 => by
      rcases jordanABSeq_trig θ k with ⟨hsin, hcos⟩
      set p := jordanABSeq (Real.sin θ ^ 2) k
      set s := Real.sin θ
      set c := Real.cos θ
      have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hang : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ := by
        push_cast; ring
      have hsin2 : Real.sin (2 * θ) = 2 * s * c := Real.sin_two_mul θ
      have hcos2 : Real.cos (2 * θ) = 1 - 2 * s ^ 2 := by
        rw [Real.cos_two_mul]
        linarith [hsc]
      constructor
      · rw [hang, Real.sin_add, hsin2, hcos2]
        dsimp [jordanABSeq]
        have h1 : (((1 - 4 * s ^ 2) * p.1 - 2 * s ^ 2 * p.2) + (2 * p.1 + p.2)) * s =
            (1 - 2 * s ^ 2) * ((p.1 + p.2) * s) + 2 * s * (1 - s ^ 2) * p.1 := by ring
        have h2 : 2 * s * (1 - s ^ 2) * p.1 = (2 * s * c) * (p.1 * c) := by
          have : 1 - s ^ 2 = c ^ 2 := by linarith [hsc]
          rw [this]; ring
        rw [h1, h2, hsin, hcos]
        ring
      · rw [hang, Real.cos_add, hsin2, hcos2]
        dsimp [jordanABSeq]
        have h1 : ((1 - 4 * s ^ 2) * p.1 - 2 * s ^ 2 * p.2) * c =
            (1 - 2 * s ^ 2) * (p.1 * c) - (2 * s * c) * ((p.1 + p.2) * s) := by ring
        rw [h1, hsin, hcos]
        ring

private lemma star_dotProduct_self_eq_zero_imp {α : Type*} [Fintype α]
    {u : α → ℂ} (h : star u ⬝ᵥ u = 0) : u = 0 := by
  have hsum : ∑ k : α, ‖u k‖ ^ 2 = 0 := by
    have hc : (((∑ k : α, ‖u k‖ ^ 2 : ℝ)) : ℂ) = star u ⬝ᵥ u := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', Complex.ofReal_pow]
    exact Complex.ofReal_eq_zero.mp (hc.trans h)
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum i
    (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- Operator-level Jordan amplification lower bound: for self-adjoint idempotent projectors
`P_in, P_rej`, unitary `U`, and positive count `1 ≤ N ≤ T`, if every state in `Im(P_in)` has
rejection expectation `≤ B = min 1 (2^(q+1) N / T)`, then `K = integerGroverSteps q T N` steps of
`jordanStep P_in P_rej U` amplify the rejection operator on `Im(P_in)` by at least `2 / (9 * B)`. -/
theorem jordan_reflection_amplified_lower {α : Type*} [Fintype α] [DecidableEq α]
    (P_in P_rej U : Matrix α α ℂ)
    (hP_in_idem : P_in * P_in = P_in) (hP_in_herm : P_in.IsHermitian)
    (hP_rej_idem : P_rej * P_rej = P_rej) (hP_rej_herm : P_rej.IsHermitian)
    (hU : U ∈ Matrix.unitaryGroup α ℂ)
    {q T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N)
    (h_norm : ∀ v : α → ℂ, P_in *ᵥ v = v →
      let R := P_in * Uᴴ * P_rej * U * P_in
      (star v ⬝ᵥ (R *ᵥ v)).re ≤
        min 1 (((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ)) * (star v ⬝ᵥ v).re) :
    ∀ ρ : Matrix α α ℂ, IsDensityMatrix ρ → P_in * ρ * P_in = ρ →
      let B := min 1 (((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ))
      let K := integerGroverSteps q T N
      let W := jordanStep P_in P_rej U
      let A_raw := P_rej * U * P_in
      let A_amp := P_rej * U * (W ^ K) * P_in
      (2 / (9 * B)) * (A_rawᴴ * A_raw * ρ).trace.re ≤
        (A_ampᴴ * A_amp * ρ).trace.re := by
  intro ρ hρ _ B K W A_raw A_amp
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_right : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hR_eq : A_rawᴴ * A_raw = P_in * Uᴴ * P_rej * U * P_in := by
    dsimp [A_raw]
    simp only [Matrix.conjTranspose_mul, hP_in_herm.eq, hP_rej_herm.eq]
    calc
      P_in * (Uᴴ * P_rej) * (P_rej * U * P_in)
          = P_in * Uᴴ * (P_rej * P_rej) * U * P_in := by simp [Matrix.mul_assoc]
      _ = P_in * Uᴴ * P_rej * U * P_in := by rw [hP_rej_idem]
  set R : Matrix α α ℂ := A_rawᴴ * A_raw
  have hR_psd : R.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A_raw
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  let e : α → (α → ℂ) := fun j => (hR_herm.eigenvectorBasis j).ofLp
  let lam : α → ℝ := hR_herm.eigenvalues
  have hlam_nonneg : ∀ j : α, 0 ≤ lam j := fun j => hR_psd.eigenvalues_nonneg j
  have he_eig : ∀ j : α, R *ᵥ e j = ((lam j : ℝ) : ℂ) • e j := fun j =>
    hR_herm.mulVec_eigenvectorBasis j
  have he_orthonorm : ∀ i j : α, star (e i) ⬝ᵥ e j = if i = j then 1 else 0 := by
    intro i j
    have hU_eig := hR_herm.eigenvectorUnitary.2
    have hcol : ∀ k m : α, (hR_herm.eigenvectorUnitary : Matrix α α ℂ) k m = e m k :=
      fun _ _ => rfl
    have hunit : (hR_herm.eigenvectorUnitary : Matrix α α ℂ)ᴴ *
        (hR_herm.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hU_eig
    have hentry := congr_fun (congr_fun hunit i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, hcol]
      using hentry
  have hPin_R : P_in * R = R := by
    rw [hR_eq]
    calc
      P_in * (P_in * Uᴴ * P_rej * U * P_in)
          = (P_in * P_in) * Uᴴ * P_rej * U * P_in := by simp [Matrix.mul_assoc]
      _ = P_in * Uᴴ * P_rej * U * P_in := by rw [hP_in_idem]
  have he_in_of_pos : ∀ j : α, lam j ≠ 0 → P_in *ᵥ e j = e j := by
    intro j hne
    have hneC : ((lam j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
    have h1 : ((lam j : ℝ) : ℂ) • (P_in *ᵥ e j) = ((lam j : ℝ) : ℂ) • e j := by
      calc
        ((lam j : ℝ) : ℂ) • (P_in *ᵥ e j) = P_in *ᵥ (((lam j : ℝ) : ℂ) • e j) := by
          rw [Matrix.mulVec_smul]
        _ = P_in *ᵥ (R *ᵥ e j) := by rw [he_eig j]
        _ = (P_in * R) *ᵥ e j := by rw [Matrix.mulVec_mulVec]
        _ = R *ᵥ e j := by rw [hPin_R]
        _ = ((lam j : ℝ) : ℂ) • e j := he_eig j
    exact smul_right_injective _ hneC h1
  have hlam_le_B : ∀ j : α, lam j ≤ B := by
    intro j
    by_cases h0 : lam j = 0
    · rw [h0]
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
      exact le_min zero_le_one (le_of_lt (div_pos (mul_pos (by positivity) hN_pos) hT_pos))
    · have hin := he_in_of_pos j h0
      have hb := h_norm (e j) hin
      rw [← hR_eq] at hb
      change (star (e j) ⬝ᵥ (R *ᵥ e j)).re ≤ B * (star (e j) ⬝ᵥ e j).re at hb
      rw [he_eig j, dotProduct_smul, he_orthonorm j j] at hb
      simpa using hb
  -- Relate `A_amp *ᵥ e j` to `c_K(lam j) • (A_raw *ᵥ e j)` across all eigenvectors `e j`.
  set P_tilde : Matrix α α ℂ := Uᴴ * P_rej * U
  have hP_tilde_idem : P_tilde * P_tilde = P_tilde := by
    dsimp [P_tilde]
    calc
      (Uᴴ * P_rej * U) * (Uᴴ * P_rej * U)
          = Uᴴ * P_rej * (U * Uᴴ) * P_rej * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (P_rej * P_rej) * U := by rw [hU_right]; simp [Matrix.mul_assoc]
      _ = Uᴴ * P_rej * U := by rw [hP_rej_idem]
  have hW_eq : W = ((2 : ℂ) • P_in - 1) * (1 - (2 : ℂ) • P_tilde) := by
    dsimp [W, jordanStep, P_tilde]
    have hsub : Uᴴ * (1 - (2 : ℂ) • P_rej) * U = 1 - (2 : ℂ) • (Uᴴ * P_rej * U) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU_left]
      simp [Matrix.mul_assoc]
    calc
      ((2 : ℂ) • P_in - 1) * Uᴴ * (1 - (2 : ℂ) • P_rej) * U
          = ((2 : ℂ) • P_in - 1) * (Uᴴ * (1 - (2 : ℂ) • P_rej) * U) := by simp [Matrix.mul_assoc]
      _ = ((2 : ℂ) • P_in - 1) * (1 - (2 : ℂ) • (Uᴴ * P_rej * U)) := by rw [hsub]
  let cCoeff : α → ℝ := fun j =>
    (jordanABSeq (lam j) K).1 + (jordanABSeq (lam j) K).2
  have hA_amp_eig : ∀ j : α, A_amp *ᵥ e j = ((cCoeff j : ℝ) : ℂ) • (A_raw *ᵥ e j) := by
    intro j
    by_cases h0 : lam j = 0
    · -- Zero-eigenvalue case: `A_raw *ᵥ e j = 0` and `jordan_reflection_ker_zero` gives `A_amp *ᵥ e j = 0`.
      have hnorm0 : star (A_raw *ᵥ e j) ⬝ᵥ (A_raw *ᵥ e j) = 0 := by
        calc
          star (A_raw *ᵥ e j) ⬝ᵥ (A_raw *ᵥ e j)
              = star (e j) ⬝ᵥ ((A_rawᴴ * A_raw) *ᵥ e j) :=
                star_mulVec_dotProduct_mulVec A_raw (e j) (e j)
          _ = star (e j) ⬝ᵥ (R *ᵥ e j) := rfl
          _ = ((lam j : ℝ) : ℂ) * (star (e j) ⬝ᵥ e j) := by
                rw [he_eig j, dotProduct_smul, smul_eq_mul]
          _ = 0 := by simp [h0]
      have hAraw_zero : A_raw *ᵥ e j = 0 := star_dotProduct_self_eq_zero_imp hnorm0
      have hv_in : P_in *ᵥ (P_in *ᵥ e j) = P_in *ᵥ e j := by
        rw [Matrix.mulVec_mulVec, hP_in_idem]
      have hv_ker : (P_rej * U) *ᵥ (P_in *ᵥ e j) = 0 := by
        simpa [A_raw, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hAraw_zero
      have hamp0 := jordan_reflection_ker_zero P_in P_rej U hU (P_in *ᵥ e j) hv_in hv_ker K
      have hAamp_zero : A_amp *ᵥ e j = 0 := by
        simpa [A_amp, W, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hamp0
      rw [hAamp_zero, hAraw_zero, smul_zero]
    · -- Positive-eigenvalue case: `P_in *ᵥ e j = e j` and `W^k *ᵥ e j = a_k e j + b_k (P_tilde *ᵥ e j)`.
      have hin := he_in_of_pos j h0
      set wv : α → ℂ := P_tilde *ᵥ e j
      have hPin_wv : P_in *ᵥ wv = ((lam j : ℝ) : ℂ) • e j := by
        calc
          P_in *ᵥ wv = (P_in * Uᴴ * P_rej * U * P_in) *ᵥ e j := by
            dsimp [wv, P_tilde]
            nth_rw 1 [← hin]
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = R *ᵥ e j := by rw [← hR_eq]
          _ = ((lam j : ℝ) : ℂ) • e j := he_eig j
      have hPt_wv : P_tilde *ᵥ wv = wv := by
        dsimp [wv]
        rw [Matrix.mulVec_mulVec, hP_tilde_idem]
      have hW_ej : W *ᵥ e j = (((1 - 4 * lam j : ℝ) : ℂ)) • e j + (2 : ℂ) • wv := by
        rw [hW_eq, ← Matrix.mulVec_mulVec]
        have h1 : (1 - (2 : ℂ) • P_tilde) *ᵥ e j = e j - (2 : ℂ) • wv := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        rw [h1, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
          hin, hPin_wv]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have hW_wv : W *ᵥ wv = (((-2 * lam j : ℝ) : ℂ)) • e j + wv := by
        rw [hW_eq, ← Matrix.mulVec_mulVec]
        have h1 : (1 - (2 : ℂ) • P_tilde) *ᵥ wv = -wv := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPt_wv]
          ext i
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          ring
        rw [h1, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hPin_wv]
        ext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have hind : ∀ k : ℕ,
          (W ^ k) *ᵥ e j =
            (((jordanABSeq (lam j) k).1 : ℝ) : ℂ) • e j +
              (((jordanABSeq (lam j) k).2 : ℝ) : ℂ) • wv := by
        intro k
        induction k with
        | zero => simp [jordanABSeq]
        | succ m ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add,
              Matrix.mulVec_smul, Matrix.mulVec_smul, hW_ej, hW_wv]
            dsimp [jordanABSeq]
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
            push_cast
            ring
      have hUPt : U * P_tilde = P_rej * U := by
        dsimp [P_tilde]
        calc
          U * (Uᴴ * P_rej * U) = (U * Uᴴ) * P_rej * U := by simp [Matrix.mul_assoc]
          _ = P_rej * U := by rw [hU_right, Matrix.one_mul]
      calc
        A_amp *ᵥ e j = (P_rej * U) *ᵥ ((W ^ K) *ᵥ (P_in *ᵥ e j)) := by
              dsimp [A_amp]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ (P_tilde *ᵥ ((W ^ K) *ᵥ e j)) := by
              rw [hin, ← hUPt, ← Matrix.mulVec_mulVec]
        _ = U *ᵥ ((((cCoeff j : ℝ) : ℂ)) • wv) := by
              congr 1
              rw [hind K, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hPt_wv]
              dsimp [cCoeff]
              ext i
              simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
              push_cast
              ring
        _ = ((cCoeff j : ℝ) : ℂ) • (A_raw *ᵥ e j) := by
              rw [Matrix.mulVec_smul]
              congr 1
              calc
                U *ᵥ wv = (U * P_tilde) *ᵥ (P_in *ᵥ e j) := by
                  dsimp [wv]; rw [hin, Matrix.mulVec_mulVec]
                _ = A_raw *ᵥ e j := by
                  rw [hUPt]; dsimp [A_raw]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- Deduce `(A_ampᴴ * A_amp) *ᵥ e j = (cCoeff j ^ 2 * lam j) • e j` and diagonalize quadratic forms.
  have hM_amp_eig : ∀ j : α,
      (A_ampᴴ * A_amp) *ᵥ e j = (((cCoeff j ^ 2 * lam j : ℝ) : ℂ)) • e j := by
    intro j
    have hdot_all : ∀ i : α,
        star (e i) ⬝ᵥ ((A_ampᴴ * A_amp) *ᵥ e j) =
          star (e i) ⬝ᵥ ((((cCoeff j ^ 2 * lam j : ℝ) : ℂ)) • e j) := by
      intro i
      calc
        star (e i) ⬝ᵥ ((A_ampᴴ * A_amp) *ᵥ e j)
            = star (A_amp *ᵥ e i) ⬝ᵥ (A_amp *ᵥ e j) :=
              (star_mulVec_dotProduct_mulVec A_amp (e i) (e j)).symm
        _ = star (((cCoeff i : ℝ) : ℂ) • (A_raw *ᵥ e i)) ⬝ᵥ
              (((cCoeff j : ℝ) : ℂ) • (A_raw *ᵥ e j)) := by
              rw [hA_amp_eig i, hA_amp_eig j]
        _ = (((cCoeff i : ℝ) : ℂ) * ((cCoeff j : ℝ) : ℂ)) *
              (star (e i) ⬝ᵥ (R *ᵥ e j)) := by
              rw [star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def,
                Complex.conj_ofReal, star_mulVec_dotProduct_mulVec A_raw (e i) (e j)]
              change ((cCoeff i : ℝ) : ℂ) * (((cCoeff j : ℝ) : ℂ) * (star (e i) ⬝ᵥ (R *ᵥ e j))) = _
              ring
        _ = (((cCoeff i : ℝ) : ℂ) * ((cCoeff j : ℝ) : ℂ) * ((lam j : ℝ) : ℂ)) *
              (if i = j then 1 else 0) := by
              rw [he_eig j, dotProduct_smul, he_orthonorm i j, smul_eq_mul]
              ring
        _ = (((cCoeff j ^ 2 * lam j : ℝ) : ℂ)) * (if i = j then 1 else 0) := by
              by_cases hij : i = j
              · subst hij; push_cast; ring
              · simp [hij]
        _ = star (e i) ⬝ᵥ ((((cCoeff j ^ 2 * lam j : ℝ) : ℂ)) • e j) := by
              rw [dotProduct_smul, he_orthonorm i j, smul_eq_mul]
    let Ueig := (hR_herm.eigenvectorUnitary : Matrix α α ℂ)
    have hUeig_unit : Ueig * Ueigᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hR_herm.eigenvectorUnitary.2
    have hUh_eq : Ueigᴴ *ᵥ ((A_ampᴴ * A_amp) *ᵥ e j) =
        Ueigᴴ *ᵥ ((((cCoeff j ^ 2 * lam j : ℝ) : ℂ)) • e j) := by
      ext i
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Ueig] using hdot_all i
    calc
      (A_ampᴴ * A_amp) *ᵥ e j = (Ueig * Ueigᴴ) *ᵥ ((A_ampᴴ * A_amp) *ᵥ e j) := by
        rw [hUeig_unit, Matrix.one_mulVec]
      _ = Ueig *ᵥ (Ueigᴴ *ᵥ ((A_ampᴴ * A_amp) *ᵥ e j)) := by rw [← Matrix.mulVec_mulVec]
      _ = Ueig *ᵥ (Ueigᴴ *ᵥ ((((cCoeff j ^ 2 * lam j : ℝ) : ℂ)) • e j)) := by rw [hUh_eq]
      _ = (Ueig * Ueigᴴ) *ᵥ ((((cCoeff j ^ 2 * lam j : ℝ) : ℂ)) • e j) := by
        rw [Matrix.mulVec_mulVec]
      _ = (((cCoeff j ^ 2 * lam j : ℝ) : ℂ)) • e j := by rw [hUeig_unit, Matrix.one_mulVec]
  -- Pointwise eigenvalue comparison `cCoeff j ^ 2 * lam j ≥ (2 / (9 * B)) * lam j`.
  have heig_cmp : ∀ j : α, (2 / (9 * B)) * lam j ≤ cCoeff j ^ 2 * lam j := by
    intro j
    have hlam0 := hlam_nonneg j
    have hlam1 : lam j ≤ 1 := (hlam_le_B j).trans (min_le_left _ _)
    have hsqrt_le1 : Real.sqrt (lam j) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam1
    set θ := Real.arcsin (Real.sqrt (lam j))
    have hsin_θ : Real.sin θ = Real.sqrt (lam j) :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (lam j)]) hsqrt_le1
    have hsin_sq_θ : Real.sin θ ^ 2 = lam j := by
      rw [hsin_θ, Real.sq_sqrt hlam0]
    have htrig := (jordanABSeq_trig θ K).1
    rw [hsin_sq_θ] at htrig
    have hval : cCoeff j ^ 2 * lam j = Real.sin ((2 * (K : ℝ) + 1) * θ) ^ 2 := by
      calc
        cCoeff j ^ 2 * lam j = (cCoeff j * Real.sin θ) ^ 2 := by
          rw [mul_pow, hsin_sq_θ]
        _ = Real.sin ((2 * (K : ℝ) + 1) * θ) ^ 2 := by
          dsimp [cCoeff]; rw [htrig]
    rw [hval]
    exact sin_sq_integerGroverSteps_ge hT hN hlam0 (hlam_le_B j)
  -- Quadratic form comparison for every vector `x : α → ℂ`.
  have hvec_cmp : ∀ x : α → ℂ,
      (2 / (9 * B)) * (star x ⬝ᵥ (R *ᵥ x)).re ≤
        (star x ⬝ᵥ ((A_ampᴴ * A_amp) *ᵥ x)).re := by
    intro x
    let Ueig := (hR_herm.eigenvectorUnitary : Matrix α α ℂ)
    have hUeig_unit : Ueig * Ueigᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hR_herm.eigenvectorUnitary.2
    let γ : α → ℂ := Ueigᴴ *ᵥ x
    have hx_decomp : x = ∑ j : α, γ j • e j := by
      have hx1 : x = Ueig *ᵥ γ := by
        dsimp [γ]; rw [Matrix.mulVec_mulVec, hUeig_unit, Matrix.one_mulVec]
      ext i
      conv_lhs => rw [hx1]
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Ueig, e]
    have hquad : ∀ (M : Matrix α α ℂ) (μ : α → ℝ),
        (∀ j : α, M *ᵥ e j = ((μ j : ℝ) : ℂ) • e j) →
          (star x ⬝ᵥ (M *ᵥ x)).re = ∑ j : α, ‖γ j‖ ^ 2 * μ j := by
      intro M μ hMeig
      have hMx : M *ᵥ x = ∑ j : α, (γ j * ((μ j : ℝ) : ℂ)) • e j := by
        rw [hx_decomp, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, hMeig j, smul_smul]
      have hdot : star x ⬝ᵥ (M *ᵥ x) =
          ∑ j : α, ((‖γ j‖ ^ 2 : ℝ) : ℂ) * ((μ j : ℝ) : ℂ) := by
        rw [hMx]
        conv_lhs => rw [hx_decomp]
        rw [star_sum, sum_dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dotProduct_sum]
        rw [Finset.sum_eq_single i]
        · rw [star_smul, smul_dotProduct, dotProduct_smul, he_orthonorm i i]
          simp only [↓reduceIte, smul_eq_mul, mul_one, RCLike.star_def]
          rw [← mul_assoc, Complex.conj_mul', Complex.ofReal_pow]
        · intro j _ hji
          rw [star_smul, smul_dotProduct, dotProduct_smul, he_orthonorm i j]
          simp [Ne.symm hji]
        · simp
      have hre := congrArg Complex.re hdot
      have hcast : (∑ j : α, ((‖γ j‖ ^ 2 : ℝ) : ℂ) * ((μ j : ℝ) : ℂ)).re =
          ∑ j : α, ‖γ j‖ ^ 2 * μ j := by
        have : (∑ j : α, ((‖γ j‖ ^ 2 : ℝ) : ℂ) * ((μ j : ℝ) : ℂ)) =
            (((∑ j : α, ‖γ j‖ ^ 2 * μ j : ℝ)) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      exact hre.trans hcast
    rw [hquad R lam he_eig, hquad (A_ampᴴ * A_amp) (fun j => cCoeff j ^ 2 * lam j) hM_amp_eig,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hmul := mul_le_mul_of_nonneg_left (heig_cmp j) (sq_nonneg ‖γ j‖)
    linarith [show (2 / (9 * B)) * (‖γ j‖ ^ 2 * lam j) = ‖γ j‖ ^ 2 * (2 / (9 * B) * lam j) by ring]
  -- Conclude on mixed state `ρ` by spectral decomposition of `ρ.PosSemidef`.
  have htr_raw := trace_mul_posSemidef_eq_sum_eigenvalues R ρ hρ.1
  have htr_amp := trace_mul_posSemidef_eq_sum_eigenvalues (A_ampᴴ * A_amp) ρ hρ.1
  change (2 / (9 * B)) * (R * ρ).trace.re ≤ (A_ampᴴ * A_amp * ρ).trace.re
  rw [htr_raw, htr_amp]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hμ_nonneg : 0 ≤ hρ.1.isHermitian.eigenvalues m := hρ.1.eigenvalues_nonneg m
  have hm := hvec_cmp (hρ.1.isHermitian.eigenvectorBasis m).ofLp
  have hmul := mul_le_mul_of_nonneg_left hm hμ_nonneg
  linarith [show (2 / (9 * B)) *
      (hρ.1.isHermitian.eigenvalues m *
        (star (hρ.1.isHermitian.eigenvectorBasis m).ofLp ⬝ᵥ
          (R *ᵥ (hρ.1.isHermitian.eigenvectorBasis m).ofLp)).re) =
      hρ.1.isHermitian.eigenvalues m *
        ((2 / (9 * B)) *
          (star (hρ.1.isHermitian.eigenvectorBasis m).ofLp ⬝ᵥ
            (R *ᵥ (hρ.1.isHermitian.eigenvectorBasis m).ofLp)).re) by ring]

/-- Elementary Chebyshev concentration for `T` independent Bernoulli(`Q`) dummy trials: whenever
`0 < τ ≤ Q ≤ 1` and `8 ≤ τ * T`, the binomial hit count `N ~ Binomial(T, Q)` falls in the two-sided
multiplicative window `[T * Q / 2, 3 * T * Q / 2]` with probability at least `1 / 2`. -/
theorem chebyshev_binomial_window {T : ℕ} {Q τ : ℝ}
    (hτ : 0 < τ) (hQ : τ ≤ Q) (hQ1 : Q ≤ 1) (hT : 8 ≤ τ * (T : ℝ)) :
    (1 : ℝ) / 2 ≤
      ∑ b : Fin T → Bool,
        (∏ i : Fin T, if b i then Q else (1 - Q)) *
          (if (T : ℝ) * Q / 2 ≤ ((Finset.univ.filter fun i => b i).card : ℝ) ∧
              ((Finset.univ.filter fun i => b i).card : ℝ) ≤ 3 * (T : ℝ) * Q / 2
            then 1 else 0) := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le hτ hQ
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hTQ_ge8 : 8 ≤ (T : ℝ) * Q := by
    have := mul_le_mul_of_nonneg_right hQ hT_nonneg
    linarith
  set w : (Fin T → Bool) → ℝ := fun b => ∏ i : Fin T, if b i then Q else (1 - Q)
  set X : Fin T → (Fin T → Bool) → ℝ := fun i b => (if b i then (1 : ℝ) else 0) - Q
  have hw_nonneg : ∀ b, 0 ≤ w b := fun b =>
    Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  have hsum_w : (∑ b : Fin T → Bool, w b) = 1 := by
    have hps := Fintype.prod_sum (fun (_ : Fin T) (x : Bool) => if x then Q else (1 - Q))
    rw [← hps]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  -- Coordinate split `Bool × ({k : Fin T // k ≠ i} → Bool) ≃ (Fin T → Bool)` for moment evaluation.
  have hpair : ∀ i j : Fin T,
      (∑ b : Fin T → Bool, w b * (X i b * X j b)) = if i = j then Q * (1 - Q) else 0 := by
    intro i j
    let Rest := {k : Fin T // k ≠ i} → Bool
    let e : (Bool × Rest) ≃ (Fin T → Bool) :=
      { toFun := fun ⟨v, r⟩ k => if hk : k = i then v else r ⟨k, hk⟩
        invFun := fun b => (b i, fun k => b k.1)
        left_inv := fun ⟨v, r⟩ => by
          ext
          · simp
          · rename_i k
            simp [k.2]
        right_inv := fun b => by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk] }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hw_split : ∀ (v : Bool) (r : Rest),
        w (e (v, r)) =
          (if v then Q else (1 - Q)) *
            ∏ k : {k : Fin T // k ≠ i}, if r k then Q else (1 - Q) := by
      intro v r
      dsimp [w]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun k hk => ⟨k, Finset.ne_of_mem_erase hk⟩)
          (fun _ _ => Finset.mem_univ _) (fun a₁ _ a₂ _ h => Subtype.mk.inj h)
          (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩) ?_
        intro k hk
        have hne : k ≠ i := Finset.ne_of_mem_erase hk
        simp [e, hne]
    have hsum_rest :
        (∑ r : Rest, ∏ k : {k : Fin T // k ≠ i}, if r k then Q else (1 - Q)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : {k : Fin T // k ≠ i}) (x : Bool) => if x then Q else (1 - Q))]
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hterm : ∀ (v : Bool) (r : Rest),
          w (e (v, r)) * (X i (e (v, r)) * X i (e (v, r))) =
            ((if v then Q else (1 - Q)) * ((if v then (1 : ℝ) else 0) - Q) ^ 2) *
              (∏ k : {k : Fin T // k ≠ i}, if r k then Q else (1 - Q)) := by
        intro v r
        rw [hw_split v r]
        dsimp [X, e]
        simp only [↓reduceDIte]
        ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_rest, mul_one]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    · simp only [hij, ↓reduceIte]
      have hjne : j ≠ i := Ne.symm hij
      have hterm : ∀ (v : Bool) (r : Rest),
          w (e (v, r)) * (X i (e (v, r)) * X j (e (v, r))) =
            ((if v then Q else (1 - Q)) * ((if v then (1 : ℝ) else 0) - Q)) *
              ((∏ k : {k : Fin T // k ≠ i}, if r k then Q else (1 - Q)) *
                ((if r ⟨j, hjne⟩ then (1 : ℝ) else 0) - Q)) := by
        intro v r
        rw [hw_split v r]
        dsimp [X, e]
        simp only [↓reduceDIte, hjne]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
  have hvar : (∑ b : Fin T → Bool, w b * (∑ i : Fin T, X i b) ^ 2) = (T : ℝ) * (Q * (1 - Q)) := by
    have hexp : ∀ b : Fin T → Bool,
        w b * (∑ i : Fin T, X i b) ^ 2 =
          ∑ i : Fin T, ∑ j : Fin T, w b * (X i b * X j b) := by
      intro b
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc
      (∑ i : Fin T, ∑ b : Fin T → Bool, ∑ j : Fin T, w b * (X i b * X j b))
          = ∑ i : Fin T, ∑ j : Fin T, ∑ b : Fin T → Bool, w b * (X i b * X j b) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin T, ∑ j : Fin T, if i = j then Q * (1 - Q) else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j
      _ = (T : ℝ) * (Q * (1 - Q)) := by simp
  have hcard_sub : ∀ b : Fin T → Bool,
      ((Finset.univ.filter fun i : Fin T => b i).card : ℝ) - (T : ℝ) * Q =
        ∑ i : Fin T, X i b := by
    intro b
    have hcard : ((Finset.univ.filter fun i : Fin T => b i).card : ℝ) =
        ∑ i : Fin T, if b i then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => by cases b i <;> simp
    rw [hcard]
    dsimp [X]
    rw [Finset.sum_sub_distrib]
    simp
  -- Chebyshev tail comparison against `((T : ℝ) * Q / 2)^2`.
  set good : (Fin T → Bool) → ℝ := fun b =>
    if (T : ℝ) * Q / 2 ≤ ((Finset.univ.filter fun i => b i).card : ℝ) ∧
        ((Finset.univ.filter fun i => b i).card : ℝ) ≤ 3 * (T : ℝ) * Q / 2
      then 1 else 0
  have hpt : ∀ b : Fin T → Bool,
      ((T : ℝ) * Q / 2) ^ 2 * (w b * (1 - good b)) ≤ w b * (∑ i : Fin T, X i b) ^ 2 := by
    intro b
    by_cases hg :
        (T : ℝ) * Q / 2 ≤ ((Finset.univ.filter fun i => b i).card : ℝ) ∧
          ((Finset.univ.filter fun i => b i).card : ℝ) ≤ 3 * (T : ℝ) * Q / 2
    · have hg_eq : good b = 1 := by simp [good, hg]
      rw [hg_eq, sub_self, mul_zero, mul_zero]
      exact mul_nonneg (hw_nonneg b) (sq_nonneg _)
    · have hg_eq : good b = 0 := by simp [good, hg]
      rw [hg_eq, sub_zero, mul_one, ← hcard_sub b]
      have hsq_bad : ((T : ℝ) * Q / 2) ^ 2 ≤
          (((Finset.univ.filter fun i => b i).card : ℝ) - (T : ℝ) * Q) ^ 2 := by
        by_cases hleft : (T : ℝ) * Q / 2 ≤ ((Finset.univ.filter fun i => b i).card : ℝ)
        · have hright : 3 * (T : ℝ) * Q / 2 < ((Finset.univ.filter fun i => b i).card : ℝ) :=
            lt_of_not_ge fun hr => hg ⟨hleft, hr⟩
          nlinarith
        · have hleft' : ((Finset.univ.filter fun i => b i).card : ℝ) < (T : ℝ) * Q / 2 :=
            lt_of_not_ge hleft
          nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq_bad (hw_nonneg b)
      linarith [show w b * ((T : ℝ) * Q / 2) ^ 2 = ((T : ℝ) * Q / 2) ^ 2 * w b by ring]
  have hsum_bad :
      ((T : ℝ) * Q / 2) ^ 2 * (1 - ∑ b : Fin T → Bool, w b * good b) ≤ (T : ℝ) * Q := by
    have h1 :
        ((T : ℝ) * Q / 2) ^ 2 * (∑ b : Fin T → Bool, w b * (1 - good b)) ≤
          ∑ b : Fin T → Bool, w b * (∑ i : Fin T, X i b) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => hpt b
    have h2 : (∑ b : Fin T → Bool, w b * (1 - good b)) =
        1 - ∑ b : Fin T → Bool, w b * good b := by
      have : (∑ b : Fin T → Bool, w b * (1 - good b)) =
          (∑ b : Fin T → Bool, w b) - ∑ b : Fin T → Bool, w b * good b := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [this, hsum_w]
    rw [h2, hvar] at h1
    have h3 : (T : ℝ) * (Q * (1 - Q)) ≤ (T : ℝ) * Q := by nlinarith [hQ_pos, hQ1, hT_nonneg]
    exact le_trans h1 h3
  have hhalf : 1 - ∑ b : Fin T → Bool, w b * good b ≤ 1 / 2 := by
    have hpos_sq : 0 < ((T : ℝ) * Q / 2) ^ 2 := by nlinarith [hTQ_ge8]
    nlinarith [hsum_bad, hTQ_ge8]
  linarith

end TruthMines.Results.PerfectCompletenessQPCP
end
