/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TruthMines.Results.QuantumPCP.Bridges

/-!
# Quantum Locality- and Alphabet-Reduction Structural Obstructions

Machine-checked finite-dimensional obstructions against iterative quantum gap-amplification and
alphabet/locality-reduction pipelines targeting
`TruthMines.Results.QuantumPCP.Claim.QuantumPCPConjecture`:

1. **CSS Parity-Hub No-Cloning Rank-Nullity Obstruction**
   (`css_parity_hub_kernel_sum_ge`, `css_parity_hub_exists_nonzero_invisible`,
   `css_parity_hub_zmod2_exists_nonzero_invisible`):
   In any CSS parity-hub extension on `R ≥ 1` logical qubits with `Z`-parity check matrix `A` and
   `X`-parity check matrix `B`, stabilizer commutativity `A * Bᵀ = 0` forces
   `R ≤ finrank (ker A) + finrank (ker B)`, guaranteeing at least one non-zero logical Pauli
   violation `(α, β) ≠ (0, 0)` with identically zero hub syndrome.
2. **Active-Support Perturbation Pigeonhole, Local-Unitary Ceiling, and Disjoint-Block
   Locality-Reduction Barrier**
   (`active_support_perturbation_sum_le`, `active_support_perturbation_exists_le`,
   `local_unitary_family_min_energy_le`, `disjoint_block_locality_reduction_exists_le`):
   For any `R ≥ 1` pairwise disjoint physical qudit blocks `W_0, ..., W_{R-1}` (coupled to an
   arbitrary shared auxiliary/clock register `β`) and any weighted sum `H = ∑ i ∈ I, w_i • h_i` of
   `k₀`-`W`-local contractions (`0 ≼ h_i ≼ 1`, acting arbitrarily on `β`), both single-block
   local unitary perturbations on arbitrary entangled states and arbitrary single-block state
   replacements on product-across-blocks states incur minimum energy increase at most
   `(k₀ / R) * (∑ i ∈ I, w_i) * ‖Ψ₀‖²`, capping unencoded `R`-block OR locality reduction at
   `O(k₀ / R)` against `Θ(√(R / log R))` tensor-walk gap amplification.
3. **Bipartite Knill–Laflamme EPR Alphabet-Reduction Blindness**
   (`bipartite_knillLaflamme_epr_energy_le`, `bipartite_knillLaflamme_epr_energy_eq_zero`):
   For any nonempty finite logical alphabet `L` (`D = |L|`), any physical block encodings
   `V_u : Matrix α_u L ℂ` and `V_v : Matrix α_v L ℂ` of Knill–Laflamme distances `d_u, d_v` with
   `d_u + d_v > k₀`, and any edge-ancilla state `χ : β → ℂ`, every `k₀`-local PSD sum `H` satisfies
   `energy H (encode Ψ) ≤ |L| * energy H (encode (eprVec L)) * ‖Ψ‖²` across **all** logical
   bipartite states `Ψ : L × L → ℂ`, and vanishes identically whenever the encoded EPR consistency
   state has zero energy.
4. **Single-Sided Marginal Invariance and Non-Expanding General-Unitary Bipartite EPR Ceiling**
   (`epr_leftMul_overlap`, `epr_leftMul_eq_rightTranspose`,
   `nonexpanding_unitary_bipartite_epr_exists_le`):
   For any local dimension `d ≥ 2`, block width `R ≥ 1`, **arbitrary non-stabilizer unitaries**
   `V_u, V_v ∈ U(d^R)`, unit-norm ancilla state `χ : β → ℂ`, and weighted `k₀`-local contraction
   sum `H = ∑ i ∈ I, w_i • h_i` (`0 ≼ h_i ≼ 1`) across the `2 R` physical qudits of `W_u × W_v`
   coupled arbitrarily to `β`, there always exists a unit-norm logical state `Ψ` strictly
   orthogonal to `eprVec (QuditBasis d R)` (`overlap (eprVec _) Ψ = 0`) whose physical energy
   exceeds that of the encoded `R`-qudit EPR state by at most `(k₀ / (2 R)) * (∑ i ∈ I, w_i)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.QuantumPCP

open scoped BigOperators Matrix Kronecker ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody

/-! ### Part 2: CSS Parity-Hub No-Cloning Rank-Nullity Bound -/

theorem css_parity_hub_kernel_sum_ge {𝔽 : Type*} [Field 𝔽] {m₁ m₂ R : ℕ}
    (A : Matrix (Fin m₁) (Fin R) 𝔽) (B : Matrix (Fin m₂) (Fin R) 𝔽)
    (hComm : A * Bᵀ = 0) :
    R ≤ Module.finrank 𝔽 (LinearMap.ker A.mulVecLin) +
      Module.finrank 𝔽 (LinearMap.ker B.mulVecLin) := by
  have hSub : LinearMap.range Bᵀ.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hComm, Matrix.zero_mulVec]
  have hLe : Module.finrank 𝔽 (LinearMap.range Bᵀ.mulVecLin) ≤
      Module.finrank 𝔽 (LinearMap.ker A.mulVecLin) :=
    Submodule.finrank_mono hSub
  have hRankEq : Module.finrank 𝔽 (LinearMap.range Bᵀ.mulVecLin) =
      Module.finrank 𝔽 (LinearMap.range B.mulVecLin) := by
    change Bᵀ.rank = B.rank
    exact Matrix.rank_transpose B
  have hRN := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hFinR : Module.finrank 𝔽 (Fin R → 𝔽) = R := by simp
  omega

theorem css_parity_hub_exists_nonzero_invisible {𝔽 : Type*} [Field 𝔽] {m₁ m₂ R : ℕ}
    (hR : 1 ≤ R)
    (A : Matrix (Fin m₁) (Fin R) 𝔽) (B : Matrix (Fin m₂) (Fin R) 𝔽)
    (hComm : A * Bᵀ = 0) :
    ∃ pq : (Fin R → 𝔽) × (Fin R → 𝔽), pq ≠ 0 ∧ A *ᵥ pq.1 = 0 ∧ B *ᵥ pq.2 = 0 := by
  have hDim := css_parity_hub_kernel_sum_ge A B hComm
  have hPos : 0 < Module.finrank 𝔽 (LinearMap.ker A.mulVecLin) ∨
      0 < Module.finrank 𝔽 (LinearMap.ker B.mulVecLin) := by omega
  rcases hPos with hA | hB
  · have hNeBot : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro hBot; rw [hBot, finrank_bot] at hA; omega
    obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeBot
    refine ⟨(v, 0), fun h => hvNe (congrArg Prod.fst h), hvMem, Matrix.mulVec_zero B⟩
  · have hNeBot : LinearMap.ker B.mulVecLin ≠ ⊥ := by
      intro hBot; rw [hBot, finrank_bot] at hB; omega
    obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeBot
    refine ⟨(0, v), fun h => hvNe (congrArg Prod.snd h), Matrix.mulVec_zero A, hvMem⟩

/-- Concrete `𝔽₂ = ZMod 2` specialization of `css_parity_hub_exists_nonzero_invisible`:
for any CSS parity-hub extension on `R ≥ 1` logical qubits with `Z`-parity incidence matrix `A`
and `X`-parity incidence matrix `B` satisfying stabilizer commutativity `A * Bᵀ = 0` over `ZMod 2`,
there exists a non-zero logical Pauli error `(α, β) ≠ (0, 0)` with identically zero hub syndrome
(`A *ᵥ α = 0` and `B *ᵥ β = 0`). -/
theorem css_parity_hub_zmod2_exists_nonzero_invisible {m₁ m₂ R : ℕ} (hR : 1 ≤ R)
    (A : Matrix (Fin m₁) (Fin R) (ZMod 2)) (B : Matrix (Fin m₂) (Fin R) (ZMod 2))
    (hComm : A * Bᵀ = 0) :
    ∃ pq : (Fin R → ZMod 2) × (Fin R → ZMod 2), pq ≠ 0 ∧ A *ᵥ pq.1 = 0 ∧ B *ᵥ pq.2 = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact css_parity_hub_exists_nonzero_invisible hR A B hComm

/-! ### Part 3: Active-Support Perturbation Pigeonhole, Disjoint-Block & Local-Unitary Bounds -/

private lemma energy_nonneg_of_posSemidef {Ω : Type*} [Fintype Ω]
    {h : Matrix Ω Ω ℂ} (h0 : h.PosSemidef) (v : Ω → ℂ) :
    0 ≤ Kitaev.energy h v :=
  (Complex.nonneg_iff.mp (h0.dotProduct_mulVec_nonneg v)).1

private lemma energy_le_normSq_of_contraction {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {h : Matrix Ω Ω ℂ} (h1 : (1 - h).PosSemidef) (v : Ω → ℂ) :
    Kitaev.energy h v ≤ Kitaev.vectorNormSq v := by
  have h0 : 0 ≤ Kitaev.energy (1 - h) v := energy_nonneg_of_posSemidef h1 v
  have hdiff : Kitaev.energy (1 - h) v = Kitaev.vectorNormSq v - Kitaev.energy h v := by
    unfold Kitaev.energy Kitaev.overlap
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Kitaev.overlap,
      overlap_self_eq_vectorNormSq]
    simp
  linarith

private lemma energy_weighted_sum {Ω ι : Type*} [Fintype Ω]
    (I : Finset ι) (w : ι → ℝ) (h : ι → Matrix Ω Ω ℂ) (v : Ω → ℂ) :
    Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) v =
      ∑ i ∈ I, w i * Kitaev.energy (h i) v := by
  unfold Kitaev.energy Kitaev.overlap
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem active_support_perturbation_sum_le {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    {R m₀ : ℕ} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (h : ι → Matrix Ω Ω ℂ)
    (h0 : ∀ i ∈ I, (h i).PosSemidef) (h1 : ∀ i ∈ I, (1 - h i).PosSemidef)
    (Φ₀ : Ω → ℂ) (Ψ : Fin R → (Ω → ℂ))
    (hNorm : ∀ r : Fin R, Kitaev.vectorNormSq (Ψ r) ≤ Kitaev.vectorNormSq Φ₀)
    (active : ι → Finset (Fin R)) (hCard : ∀ i ∈ I, (active i).card ≤ m₀)
    (hInv : ∀ i ∈ I, ∀ r : Fin R, r ∉ active i →
      Kitaev.energy (h i) (Ψ r) = Kitaev.energy (h i) Φ₀) :
    ∑ r : Fin R,
        (Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) (Ψ r) -
          Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) Φ₀) ≤
      (m₀ : ℝ) * (∑ i ∈ I, w i) * Kitaev.vectorNormSq Φ₀ := by
  have hNormNonneg : 0 ≤ Kitaev.vectorNormSq Φ₀ := by
    unfold Kitaev.vectorNormSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRewrite :
      (∑ r : Fin R,
        (Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) (Ψ r) -
          Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) Φ₀)) =
      ∑ i ∈ I, w i * ∑ r : Fin R, (Kitaev.energy (h i) (Ψ r) - Kitaev.energy (h i) Φ₀) := by
    simp_rw [energy_weighted_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hRewrite]
  have hPerTerm : ∀ i ∈ I,
      w i * (∑ r : Fin R, (Kitaev.energy (h i) (Ψ r) - Kitaev.energy (h i) Φ₀)) ≤
        w i * ((m₀ : ℝ) * Kitaev.vectorNormSq Φ₀) := by
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    have hSub : (∑ r : Fin R, (Kitaev.energy (h i) (Ψ r) - Kitaev.energy (h i) Φ₀)) =
        ∑ r ∈ active i, (Kitaev.energy (h i) (Ψ r) - Kitaev.energy (h i) Φ₀) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hrNot => ?_
      rw [hInv i hi r hrNot, sub_self]
    rw [hSub]
    calc
      ∑ r ∈ active i, (Kitaev.energy (h i) (Ψ r) - Kitaev.energy (h i) Φ₀)
        ≤ ∑ _r ∈ active i, Kitaev.vectorNormSq Φ₀ := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hUpper := le_trans (energy_le_normSq_of_contraction (h1 i hi) (Ψ r)) (hNorm r)
            have hLower := energy_nonneg_of_posSemidef (h0 i hi) Φ₀
            linarith
      _ = ((active i).card : ℝ) * Kitaev.vectorNormSq Φ₀ := by simp
      _ ≤ (m₀ : ℝ) * Kitaev.vectorNormSq Φ₀ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hCard i hi)) hNormNonneg
  calc
    ∑ i ∈ I, w i * ∑ r : Fin R, (Kitaev.energy (h i) (Ψ r) - Kitaev.energy (h i) Φ₀)
      ≤ ∑ i ∈ I, w i * ((m₀ : ℝ) * Kitaev.vectorNormSq Φ₀) := Finset.sum_le_sum hPerTerm
    _ = (∑ i ∈ I, w i) * ((m₀ : ℝ) * Kitaev.vectorNormSq Φ₀) := by rw [← Finset.sum_mul]
    _ = (m₀ : ℝ) * (∑ i ∈ I, w i) * Kitaev.vectorNormSq Φ₀ := by ring

theorem active_support_perturbation_exists_le {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    {R m₀ : ℕ} (hR : 1 ≤ R) (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (h : ι → Matrix Ω Ω ℂ)
    (h0 : ∀ i ∈ I, (h i).PosSemidef) (h1 : ∀ i ∈ I, (1 - h i).PosSemidef)
    (Φ₀ : Ω → ℂ) (Ψ : Fin R → (Ω → ℂ))
    (hNorm : ∀ r : Fin R, Kitaev.vectorNormSq (Ψ r) ≤ Kitaev.vectorNormSq Φ₀)
    (active : ι → Finset (Fin R)) (hCard : ∀ i ∈ I, (active i).card ≤ m₀)
    (hInv : ∀ i ∈ I, ∀ r : Fin R, r ∉ active i →
      Kitaev.energy (h i) (Ψ r) = Kitaev.energy (h i) Φ₀) :
    ∃ r : Fin R,
      Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) (Ψ r) ≤
        Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) Φ₀ +
          ((m₀ : ℝ) / (R : ℝ)) * (∑ i ∈ I, w i) * Kitaev.vectorNormSq Φ₀ := by
  have hSum := active_support_perturbation_sum_le I w hw h h0 h1 Φ₀ Ψ hNorm active hCard hInv
  let H := ∑ i ∈ I, (w i : ℂ) • h i
  let B := ((m₀ : ℝ) / (R : ℝ)) * (∑ i ∈ I, w i) * Kitaev.vectorNormSq Φ₀
  by_contra hAll
  push Not at hAll
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
  have hStrict :
      (R : ℝ) * B < ∑ r : Fin R, (Kitaev.energy H (Ψ r) - Kitaev.energy H Φ₀) := by
    have hGt : ∀ r ∈ (Finset.univ : Finset (Fin R)),
        B < Kitaev.energy H (Ψ r) - Kitaev.energy H Φ₀ := by
      intro r _; linarith [hAll r]
    have hNe : (Finset.univ : Finset (Fin R)).Nonempty := by
      exact ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hR⟩, Finset.mem_univ _⟩
    calc
      (R : ℝ) * B = ∑ _r : Fin R, B := by simp
      _ < ∑ r : Fin R, (Kitaev.energy H (Ψ r) - Kitaev.energy H Φ₀) :=
            Finset.sum_lt_sum_of_nonempty hNe hGt
  have hRB : (R : ℝ) * B = (m₀ : ℝ) * (∑ i ∈ I, w i) * Kitaev.vectorNormSq Φ₀ := by
    dsimp only [B]
    field_simp [hRpos.ne']
  linarith

/-- An operator `h` on `QuditBasis d M × β` acts non-trivially only on `S ⊆ Fin M` (and `β`) if it
is diagonal outside `S` and its matrix entries are independent of coordinates outside `S`. -/
def ActsOnlyOnW {d M : ℕ} {β : Type*} (S : Finset (Fin M))
    (h : Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ) : Prop :=
  (∀ (w₁ w₂ : QuditBasis d M) (b₁ b₂ : β),
    (∃ j : Fin M, j ∉ S ∧ w₁ j ≠ w₂ j) → h (w₁, b₁) (w₂, b₂) = 0) ∧
  (∀ (w₁ w₂ w₁' w₂' : QuditBasis d M) (b₁ b₂ : β),
    (∀ j ∈ S, w₁ j = w₁' j ∧ w₂ j = w₂' j) →
      (∀ j ∉ S, w₁ j = w₂ j) → (∀ j ∉ S, w₁' j = w₂' j) →
      h (w₁, b₁) (w₂, b₂) = h (w₁', b₁) (w₂', b₂))

/-- Lift a local operator `u` on `OnQudits d T` to `QuditBasis d M × β` by tensoring with the
identity on `(Fin M \ T) × β`. -/
def liftOnQuditsW {d M : ℕ} (β : Type*) [DecidableEq β] (T : Finset (Fin M))
    (u : Matrix (OnQudits d T) (OnQudits d T) ℂ) :
    Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ :=
  fun p₁ p₂ =>
    if p₁.2 = p₂.2 ∧ ∀ j : Fin M, j ∉ T → p₁.1 j = p₂.1 j then
      u (fun j : T => p₁.1 j.1) (fun j : T => p₂.1 j.1)
    else 0

private def mergeQudits {d M : ℕ} (T : Finset (Fin M))
    (a : OnQudits d T) (c : OnQudits d (Finset.univ \ T)) : QuditBasis d M :=
  fun j => if hj : j ∈ T then a ⟨j, hj⟩ else c ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩

private def equivSplitW {d M : ℕ} (T : Finset (Fin M)) :
    QuditBasis d M ≃ OnQudits d T × OnQudits d (Finset.univ \ T) where
  toFun w := (fun j => w j.1, fun j => w j.1)
  invFun p := mergeQudits T p.1 p.2
  left_inv w := by
    funext j; simp only [mergeQudits]
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨a, c⟩
    ext ⟨j, hj⟩
    · simp [mergeQudits, hj]
    · have hjNot : j ∉ T := (Finset.mem_sdiff.mp hj).2
      simp [mergeQudits, hjNot]

private lemma star_dot_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (x : α → ℂ) (A : Matrix α β ℂ) (y : β → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma energy_mulVec_conj {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α β ℂ) (H : Matrix α α ℂ) (Φ : β → ℂ) :
    Kitaev.energy H (W *ᵥ Φ) = Kitaev.energy (Wᴴ * H * W) Φ := by
  unfold Kitaev.energy Kitaev.overlap
  congr 1
  calc
    star (W *ᵥ Φ) ⬝ᵥ (H *ᵥ (W *ᵥ Φ))
      = star ((Wᴴ)ᴴ *ᵥ Φ) ⬝ᵥ (H *ᵥ (W *ᵥ Φ)) := by rw [Matrix.conjTranspose_conjTranspose]
    _ = star Φ ⬝ᵥ (Wᴴ *ᵥ (H *ᵥ (W *ᵥ Φ))) := (star_dot_mulVec _ _ _).symm
    _ = star Φ ⬝ᵥ ((Wᴴ * H * W) *ᵥ Φ) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma actsOnlyOnW_energy_liftOnQuditsW {d M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    {S T : Finset (Fin M)} (hDisj : Disjoint S T)
    {h : Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ} (hAct : ActsOnlyOnW S h)
    {u : Matrix (OnQudits d T) (OnQudits d T) ℂ} (hu : uᴴ * u = 1)
    (Φ : QuditBasis d M × β → ℂ) :
    Kitaev.energy h (liftOnQuditsW β T u *ᵥ Φ) = Kitaev.energy h Φ := by
  suffices hConj : (liftOnQuditsW β T u)ᴴ * h * (liftOnQuditsW β T u) = h by
    rw [energy_mulVec_conj, hConj]
  -- Prove `(liftOnQuditsW β T u)ᴴ * h * (liftOnQuditsW β T u) = h` entrywise via `equivSplitW T`:
  have hComm : h * liftOnQuditsW β T u = liftOnQuditsW β T u * h := by
    ext ⟨w₁, b₁⟩ ⟨w₂, b₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftOnQuditsW]
    -- Left sum: only `b = b₂` and `w` agreeing with `w₂` outside `T` survive
    -- Right sum: only `b = b₁` and `w` agreeing with `w₁` outside `T` survive
    have hL : (∑ x : QuditBasis d M, ∑ b : β,
        h (w₁, b₁) (x, b) *
          (if b = b₂ ∧ ∀ j, j ∉ T → x j = w₂ j then
            u (fun j => x j.1) (fun j => w₂ j.1) else 0)) =
        if ∀ j, j ∉ S ∪ T → w₁ j = w₂ j then
          u (fun j => w₁ j.1) (fun j => w₂ j.1) *
            h (mergeQudits T (fun j => w₁ j.1) (fun j => w₁ j.1), b₁)
              (mergeQudits T (fun j => w₁ j.1) (fun j => w₂ j.1), b₂)
        else 0 := by
      split_ifs with hOut
      · let x₀ : QuditBasis d M := mergeQudits T (fun j => w₁ j.1) (fun j => w₂ j.1)
        rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single b₂]
          · have hx₀Out : ∀ j, j ∉ T → x₀ j = w₂ j := by
              intro j hj; simp [x₀, mergeQudits, hj]
            have hx₀In : (fun j : T => x₀ j.1) = (fun j : T => w₁ j.1) := by
              funext ⟨j, hj⟩; simp [x₀, mergeQudits, hj]
            have hw₁Eq : mergeQudits T (fun j => w₁ j.1) (fun j => w₁ j.1) = w₁ :=
              (equivSplitW T).left_inv w₁
            have hCondTrue : b₂ = b₂ ∧ ∀ j, j ∉ T → x₀ j = w₂ j := ⟨rfl, hx₀Out⟩
            rw [ite_eq_left_iff.mpr (fun hNot => False.elim (hNot hCondTrue)), hx₀In, hw₁Eq]
            ring
          · intro b _ hb; simp [hb]
          · intro hm; exact False.elim (hm (Finset.mem_univ b₂))
        · intro x _ hxNe
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hCond : b = b₂ ∧ ∀ j, j ∉ T → x j = w₂ j
          · have hDiff : ∃ j, j ∉ S ∧ w₁ j ≠ x j := by
              by_contra hAll; push Not at hAll
              apply hxNe; funext j
              by_cases hjT : j ∈ T
              · have hjNotS : j ∉ S := Finset.disjoint_right.mp hDisj hjT
                simpa [x₀, mergeQudits, hjT] using (hAll j hjNotS).symm
              · simpa [x₀, mergeQudits, hjT] using hCond.2 j hjT
            rw [hAct.1 w₁ x b₁ b hDiff, zero_mul]
          · simp [hCond]
        · intro hm; exact False.elim (hm (Finset.mem_univ x₀))
      · push Not at hOut
        rcases hOut with ⟨j₀, hj₀, hne₀⟩
        have hj₀S : j₀ ∉ S := fun hs => hj₀ (Finset.mem_union_left T hs)
        have hj₀T : j₀ ∉ T := fun ht => hj₀ (Finset.mem_union_right S ht)
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hCond : b = b₂ ∧ ∀ j, j ∉ T → x j = w₂ j
        · have hne : w₁ j₀ ≠ x j₀ := by rw [hCond.2 j₀ hj₀T]; exact hne₀
          rw [hAct.1 w₁ x b₁ b ⟨j₀, hj₀S, hne⟩, zero_mul]
        · simp [hCond]
    have hR : (∑ x : QuditBasis d M, ∑ b : β,
        (if b₁ = b ∧ ∀ j, j ∉ T → w₁ j = x j then
          u (fun j => w₁ j.1) (fun j => x j.1) else 0) *
          h (x, b) (w₂, b₂)) =
        if ∀ j, j ∉ S ∪ T → w₁ j = w₂ j then
          u (fun j => w₁ j.1) (fun j => w₂ j.1) *
            h (mergeQudits T (fun j => w₂ j.1) (fun j => w₁ j.1), b₁)
              (mergeQudits T (fun j => w₂ j.1) (fun j => w₂ j.1), b₂)
        else 0 := by
      split_ifs with hOut
      · let y₀ : QuditBasis d M := mergeQudits T (fun j => w₂ j.1) (fun j => w₁ j.1)
        rw [Finset.sum_eq_single y₀]
        · rw [Finset.sum_eq_single b₁]
          · have hy₀Out : ∀ j, j ∉ T → w₁ j = y₀ j := by
              intro j hj; simp [y₀, mergeQudits, hj]
            have hy₀In : (fun j : T => y₀ j.1) = (fun j : T => w₂ j.1) := by
              funext ⟨j, hj⟩; simp [y₀, mergeQudits, hj]
            have hw₂Eq : mergeQudits T (fun j => w₂ j.1) (fun j => w₂ j.1) = w₂ :=
              (equivSplitW T).left_inv w₂
            have hCondTrue : b₁ = b₁ ∧ ∀ j, j ∉ T → w₁ j = y₀ j := ⟨rfl, hy₀Out⟩
            rw [ite_eq_left_iff.mpr (fun hNot => False.elim (hNot hCondTrue)), hy₀In, hw₂Eq]
          · intro b _ hb; have hb' : b₁ ≠ b := hb.symm; simp [hb']
          · intro hm; exact False.elim (hm (Finset.mem_univ b₁))
        · intro x _ hxNe
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hCond : b₁ = b ∧ ∀ j, j ∉ T → w₁ j = x j
          · have hDiff : ∃ j, j ∉ S ∧ x j ≠ w₂ j := by
              by_contra hAll; push Not at hAll
              apply hxNe; funext j
              by_cases hjT : j ∈ T
              · have hjNotS : j ∉ S := Finset.disjoint_right.mp hDisj hjT
                simpa [y₀, mergeQudits, hjT] using hAll j hjNotS
              · simpa [y₀, mergeQudits, hjT] using (hCond.2 j hjT).symm
            rw [hAct.1 x w₂ b b₂ hDiff, mul_zero]
          · simp [hCond]
        · intro hm; exact False.elim (hm (Finset.mem_univ y₀))
      · push Not at hOut
        rcases hOut with ⟨j₀, hj₀, hne₀⟩
        have hj₀S : j₀ ∉ S := fun hs => hj₀ (Finset.mem_union_left T hs)
        have hj₀T : j₀ ∉ T := fun ht => hj₀ (Finset.mem_union_right S ht)
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hCond : b₁ = b ∧ ∀ j, j ∉ T → w₁ j = x j
        · have hne : x j₀ ≠ w₂ j₀ := by rw [← hCond.2 j₀ hj₀T]; exact hne₀
          rw [hAct.1 x w₂ b b₂ ⟨j₀, hj₀S, hne⟩, mul_zero]
        · simp [hCond]
    rw [hL, hR]
    split_ifs with hOut
    · congr 1
      refine hAct.2 _ _ _ _ b₁ b₂ (fun j hjS => ?_) (fun j hjS => ?_) (fun j hjS => ?_)
      · have hjNotT : j ∉ T := Finset.disjoint_left.mp hDisj hjS
        simp [mergeQudits, hjNotT]
      · by_cases hjT : j ∈ T
        · simp [mergeQudits, hjT]
        · have hjNotST : j ∉ S ∪ T := by simp [hjS, hjT]
          simpa [mergeQudits, hjT] using hOut j hjNotST
      · by_cases hjT : j ∈ T
        · simp [mergeQudits, hjT]
        · have hjNotST : j ∉ S ∪ T := by simp [hjS, hjT]
          simpa [mergeQudits, hjT] using hOut j hjNotST
    · rfl
  have hUnitaryLift : (liftOnQuditsW β T u)ᴴ * (liftOnQuditsW β T u) = 1 := by
    ext ⟨w₁, b₁⟩ ⟨w₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      liftOnQuditsW, Matrix.one_apply, Prod.mk.injEq]
    by_cases hEqOut : b₁ = b₂ ∧ ∀ j, j ∉ T → w₁ j = w₂ j
    · rcases hEqOut with ⟨rfl, hOut⟩
      have hSumSplit :
          (∑ x : QuditBasis d M, ∑ b : β,
            star (if b = b₁ ∧ ∀ j, j ∉ T → x j = w₁ j then
              u (fun j => x j.1) (fun j => w₁ j.1) else 0) *
            (if b = b₁ ∧ ∀ j, j ∉ T → x j = w₂ j then
              u (fun j => x j.1) (fun j => w₂ j.1) else 0)) =
          ∑ a : OnQudits d T,
            star (u a (fun j => w₁ j.1)) * u a (fun j => w₂ j.1) := by
        rw [← Equiv.sum_comp (equivSplitW T).symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (fun j : (Finset.univ \ T : Finset (Fin M)) => w₁ j.1)]
        · rw [Finset.sum_eq_single b₁]
          · let x_a := mergeQudits T a (fun k : (Finset.univ \ T : Finset (Fin M)) => w₁ k.1)
            have h1 : b₁ = b₁ ∧ ∀ j, j ∉ T → x_a j = w₁ j :=
              ⟨rfl, fun j hj => by simp [x_a, mergeQudits, hj]⟩
            have h2 : b₁ = b₁ ∧ ∀ j, j ∉ T → x_a j = w₂ j :=
              ⟨rfl, fun j hj => by rw [h1.2 j hj]; exact hOut j hj⟩
            have hIn : (fun j : T => x_a j.1) = a := by
              funext ⟨j, hj⟩; simp [x_a, mergeQudits, hj]
            change star (if b₁ = b₁ ∧ ∀ j, j ∉ T → x_a j = w₁ j then
                u (fun j => x_a j.1) (fun j => w₁ j.1) else 0) *
              (if b₁ = b₁ ∧ ∀ j, j ∉ T → x_a j = w₂ j then
                u (fun j => x_a j.1) (fun j => w₂ j.1) else 0) = _
            rw [ite_eq_left_iff.mpr (fun hNot => False.elim (hNot h1)),
              ite_eq_left_iff.mpr (fun hNot => False.elim (hNot h2)), hIn]
          · intro b _ hb; simp [hb]
          · intro hm; exact False.elim (hm (Finset.mem_univ b₁))
        · intro c _ hcNe
          refine Finset.sum_eq_zero fun b _ => ?_
          have hNot1 : ¬ (∀ j, j ∉ T → mergeQudits T a c j = w₁ j) := by
            intro hAll; apply hcNe; funext ⟨j, hj⟩
            have hjNotT : j ∉ T := (Finset.mem_sdiff.mp hj).2
            simpa [mergeQudits, hjNotT] using hAll j hjNotT
          simp [equivSplitW, hNot1]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hSumSplit]
      have huEntry := congrFun (congrFun hu (fun j => w₁ j.1)) (fun j => w₂ j.1)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at huEntry
      rw [huEntry]
      by_cases hw : w₁ = w₂
      · subst hw; simp
      · have hInNe : (fun j : T => w₁ j.1) ≠ (fun j : T => w₂ j.1) := by
          intro hIn; apply hw; funext j
          by_cases hjT : j ∈ T
          · exact congrFun hIn ⟨j, hjT⟩
          · exact hOut j hjT
        simp [hw, hInNe]
    · have hZero : (∑ x : QuditBasis d M, ∑ b : β,
          star (if b = b₁ ∧ ∀ j, j ∉ T → x j = w₁ j then
            u (fun j => x j.1) (fun j => w₁ j.1) else 0) *
          (if b = b₂ ∧ ∀ j, j ∉ T → x j = w₂ j then
            u (fun j => x j.1) (fun j => w₂ j.1) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases h1 : b = b₁ ∧ ∀ j, j ∉ T → x j = w₁ j
        · have hNot2 : ¬ (b = b₂ ∧ ∀ j, j ∉ T → x j = w₂ j) := by
            rintro ⟨hb2, hx2⟩
            apply hEqOut
            refine ⟨h1.1.symm.trans hb2, fun j hj => (h1.2 j hj).symm.trans (hx2 j hj)⟩
          simp [hNot2]
        · simp [h1]
      rw [hZero]
      have hNePair : ¬ (w₁ = w₂ ∧ b₁ = b₂) := by
        rintro ⟨rfl, rfl⟩; exact hEqOut ⟨rfl, fun _ _ => rfl⟩
      simp [hNePair]
  calc
    (liftOnQuditsW β T u)ᴴ * h * liftOnQuditsW β T u
      = (liftOnQuditsW β T u)ᴴ * (h * liftOnQuditsW β T u) := Matrix.mul_assoc _ _ _
    _ = (liftOnQuditsW β T u)ᴴ * (liftOnQuditsW β T u * h) := by rw [hComm]
    _ = ((liftOnQuditsW β T u)ᴴ * liftOnQuditsW β T u) * h := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * h := by rw [hUnitaryLift]
    _ = h := Matrix.one_mul h

private lemma vectorNormSq_liftOnQuditsW {d M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (T : Finset (Fin M)) {u : Matrix (OnQudits d T) (OnQudits d T) ℂ} (hu : uᴴ * u = 1)
    (Φ : QuditBasis d M × β → ℂ) :
    Kitaev.vectorNormSq (liftOnQuditsW β T u *ᵥ Φ) = Kitaev.vectorNormSq Φ := by
  have h1 : ActsOnlyOnW (∅ : Finset (Fin M))
      (1 : Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ) := by
    refine ⟨fun w₁ w₂ b₁ b₂ ⟨j, _, hjNe⟩ => ?_, fun w₁ w₂ w₁' w₂' b₁ b₂ _ h12 h12' => ?_⟩
    · have hwNe : w₁ ≠ w₂ := fun h => hjNe (congrFun h j)
      simp [hwNe]
    · have hw12 : w₁ = w₂ := funext fun j => h12 j (by simp)
      have hw12' : w₁' = w₂' := funext fun j => h12' j (by simp)
      subst hw12 hw12'
      simp [Matrix.one_apply]
  have hEn : ∀ Ψ : QuditBasis d M × β → ℂ,
      Kitaev.energy (1 : Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ) Ψ =
        Kitaev.vectorNormSq Ψ := by
    intro Ψ
    unfold Kitaev.energy
    rw [Matrix.one_mulVec, overlap_self_eq_vectorNormSq, Complex.ofReal_re]
  rw [← hEn, ← hEn Φ]
  exact actsOnlyOnW_energy_liftOnQuditsW (by simp) h1 hu Φ

private lemma card_intersecting_disjoint_blocks_le {M R : ℕ}
    (T : Fin R → Finset (Fin M))
    (hDisj : ∀ r₁ r₂ : Fin R, r₁ ≠ r₂ → Disjoint (T r₁) (T r₂))
    (S : Finset (Fin M)) :
    (Finset.univ.filter fun r : Fin R => ¬ Disjoint S (T r)).card ≤ S.card := by
  classical
  let bad := Finset.univ.filter fun r : Fin R => ¬ Disjoint S (T r)
  have hPairDisj : (bad : Set (Fin R)).PairwiseDisjoint fun r => S ∩ T r := by
    intro r₁ _ r₂ _ hne
    exact Disjoint.mono inf_le_right inf_le_right (hDisj r₁ r₂ hne)
  calc
    bad.card = ∑ _r ∈ bad, 1 := by simp
    _ ≤ ∑ r ∈ bad, (S ∩ T r).card := by
          refine Finset.sum_le_sum fun r hr => ?_
          rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hr).2 with ⟨x, hxS, hxT⟩
          exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxS, hxT⟩⟩
    _ = (bad.biUnion fun r => S ∩ T r).card := (Finset.card_biUnion hPairDisj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)

theorem local_unitary_family_min_energy_le
    {d M R k₀ : ℕ} {β ι : Type*} [Fintype β] [DecidableEq β]
    (hR : 1 ≤ R) (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (S : ι → Finset (Fin M)) (hScard : ∀ i ∈ I, (S i).card ≤ k₀)
    (h : ι → Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ)
    (h0 : ∀ i ∈ I, (h i).PosSemidef) (h1 : ∀ i ∈ I, (1 - h i).PosSemidef)
    (hAct : ∀ i ∈ I, ActsOnlyOnW (S i) (h i))
    (T : Fin R → Finset (Fin M))
    (hTdisj : ∀ r₁ r₂ : Fin R, r₁ ≠ r₂ → Disjoint (T r₁) (T r₂))
    (u : (r : Fin R) → Matrix (OnQudits d (T r)) (OnQudits d (T r)) ℂ)
    (hu : ∀ r : Fin R, (u r)ᴴ * (u r) = 1)
    (Φ₀ : QuditBasis d M × β → ℂ) :
    ∃ r : Fin R,
      Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) (liftOnQuditsW β (T r) (u r) *ᵥ Φ₀) ≤
        Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) Φ₀ +
          ((k₀ : ℝ) / (R : ℝ)) * (∑ i ∈ I, w i) * Kitaev.vectorNormSq Φ₀ := by
  classical
  let active : ι → Finset (Fin R) :=
    fun i => Finset.univ.filter fun r : Fin R => ¬ Disjoint (S i) (T r)
  refine active_support_perturbation_exists_le hR I w hw h h0 h1 Φ₀
    (fun r => liftOnQuditsW β (T r) (u r) *ᵥ Φ₀)
    (fun r => le_of_eq (vectorNormSq_liftOnQuditsW (T r) (hu r) Φ₀))
    active
    (fun i hi => le_trans (card_intersecting_disjoint_blocks_le T hTdisj (S i)) (hScard i hi))
    (fun i hi r hrNot => ?_)
  have hDisj : Disjoint (S i) (T r) := by
    by_contra hNot
    exact hrNot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hNot⟩)
  exact actsOnlyOnW_energy_liftOnQuditsW hDisj (hAct i hi) (hu r) Φ₀

/-- Product-across-blocks state on `QuditBasis d M × β` with factor `ψ r` on each disjoint block
`W r` (`r : Fin R`) and arbitrary entangled state `χ` on the remaining qudits and `β`. -/
def blockProdState {d M R : ℕ} {β : Type*}
    (W : Fin R → Finset (Fin M))
    (ψ : (r : Fin R) → OnQudits d (W r) → ℂ)
    (χ : OnQudits d (Finset.univ \ Finset.univ.biUnion W) × β → ℂ) :
    QuditBasis d M × β → ℂ :=
  fun p => (∏ r : Fin R, ψ r (fun j : W r => p.1 j.1)) *
    χ (fun j => p.1 j.1, p.2)

private lemma actsOnlyOnW_energy_blockProdState_update
    {d M R : ℕ} (hd : 1 ≤ d) {β : Type*} [Fintype β] [DecidableEq β]
    {W : Fin R → Finset (Fin M)}
    (hWdisj : ∀ r₁ r₂ : Fin R, r₁ ≠ r₂ → Disjoint (W r₁) (W r₂))
    {S : Finset (Fin M)} {r₀ : Fin R} (hDisj : Disjoint S (W r₀))
    {h : Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ} (hAct : ActsOnlyOnW S h)
    (ψ : (r : Fin R) → OnQudits d (W r) → ℂ)
    (ψ' : OnQudits d (W r₀) → ℂ)
    (hNormEq : Kitaev.vectorNormSq ψ' = Kitaev.vectorNormSq (ψ r₀))
    (χ : OnQudits d (Finset.univ \ Finset.univ.biUnion W) × β → ℂ) :
    Kitaev.energy h (blockProdState W (Function.update ψ r₀ ψ') χ) =
      Kitaev.energy h (blockProdState W ψ χ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let a₀ : OnQudits d (W r₀) := fun _ => Classical.arbitrary (Fin d)
  let restFn : OnQudits d (Finset.univ \ W r₀) × β → ℂ := fun cb =>
    (∏ r ∈ Finset.univ.erase r₀, ψ r (fun j : W r => (mergeQudits (W r₀) a₀ cb.1) j.1)) *
      χ (fun j => (mergeQudits (W r₀) a₀ cb.1) j.1, cb.2)
  have hSplitState : ∀ (φ : (r : Fin R) → OnQudits d (W r) → ℂ),
      (∀ r ≠ r₀, φ r = ψ r) →
      ∀ (a : OnQudits d (W r₀)) (c : OnQudits d (Finset.univ \ W r₀)) (b : β),
        blockProdState W φ χ (mergeQudits (W r₀) a c, b) = φ r₀ a * restFn (c, b) := by
    intro φ hOther a c b
    unfold blockProdState
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), mul_assoc]
    have hHead : (fun j : W r₀ => mergeQudits (W r₀) a c j.1) = a := by
      funext ⟨j, hj⟩; simp [mergeQudits, hj]
    rw [hHead]
    congr 1
    dsimp only [restFn]
    congr 1
    · refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
      rw [hOther r hne]
      congr 1; funext ⟨j, hj⟩
      have hjNot : j ∉ W r₀ := Finset.disjoint_left.mp (hWdisj r r₀ hne) hj
      simp [mergeQudits, hjNot]
    · congr 1; congr 1; funext ⟨j, hj⟩
      have hjNot : j ∉ W r₀ := fun hIn =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_univ r₀, hIn⟩)
      simp [mergeQudits, hjNot]
  have hEval : ∀ (φ : (r : Fin R) → OnQudits d (W r) → ℂ),
      (∀ r ≠ r₀, φ r = ψ r) →
      Kitaev.overlap (blockProdState W φ χ) (h *ᵥ blockProdState W φ χ) =
        ((Kitaev.vectorNormSq (φ r₀) : ℝ) : ℂ) *
          ∑ c₁ : OnQudits d (Finset.univ \ W r₀), ∑ b₁ : β,
            ∑ c₂ : OnQudits d (Finset.univ \ W r₀), ∑ b₂ : β,
              star (restFn (c₁, b₁)) *
                h (mergeQudits (W r₀) a₀ c₁, b₁) (mergeQudits (W r₀) a₀ c₂, b₂) *
                restFn (c₂, b₂) := by
    intro φ hOther
    unfold Kitaev.overlap dotProduct Matrix.mulVec
    simp only [Fintype.sum_prod_type, Pi.star_apply]
    rw [← Equiv.sum_comp (equivSplitW (W r₀)).symm, Fintype.sum_prod_type]
    have hInnerSplit : ∀ (a₁ : OnQudits d (W r₀)) (c₁ : OnQudits d (Finset.univ \ W r₀)) (b₁ : β),
        (∑ w₂ : QuditBasis d M, ∑ b₂ : β,
          h ((equivSplitW (W r₀)).symm (a₁, c₁), b₁) (w₂, b₂) *
            blockProdState W φ χ (w₂, b₂)) =
        φ r₀ a₁ * ∑ c₂ : OnQudits d (Finset.univ \ W r₀), ∑ b₂ : β,
          h (mergeQudits (W r₀) a₀ c₁, b₁) (mergeQudits (W r₀) a₀ c₂, b₂) * restFn (c₂, b₂) := by
      intro a₁ c₁ b₁
      rw [← Equiv.sum_comp (equivSplitW (W r₀)).symm, Fintype.sum_prod_type,
        Finset.sum_eq_single a₁]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        change h (mergeQudits (W r₀) a₁ c₁, b₁) (mergeQudits (W r₀) a₁ c₂, b₂) *
          blockProdState W φ χ (mergeQudits (W r₀) a₁ c₂, b₂) = _
        rw [hSplitState φ hOther a₁ c₂ b₂]
        by_cases hOutS : ∀ j, j ∉ S →
            mergeQudits (W r₀) a₁ c₁ j = mergeQudits (W r₀) a₁ c₂ j
        · have hOutS₀ : ∀ j, j ∉ S →
              mergeQudits (W r₀) a₀ c₁ j = mergeQudits (W r₀) a₀ c₂ j := by
            intro j hjS
            by_cases hjW : j ∈ W r₀
            · simp [mergeQudits, hjW]
            · have h1 := hOutS j hjS
              simpa [mergeQudits, hjW] using h1
          have hIndep := hAct.2 _ _ _ _ b₁ b₂ (fun j hjS => by
            have hjNot : j ∉ W r₀ := Finset.disjoint_left.mp hDisj hjS
            simp [mergeQudits, hjNot]) hOutS hOutS₀
          rw [hIndep]; ring
        · push Not at hOutS
          rcases hOutS with ⟨j, hjS, hjNe⟩
          have hjNotW : j ∉ W r₀ := by
            intro hjW; apply hjNe; simp [mergeQudits, hjW]
          have hjNe₀ : mergeQudits (W r₀) a₀ c₁ j ≠ mergeQudits (W r₀) a₀ c₂ j := by
            simpa [mergeQudits, hjNotW] using hjNe
          rw [hAct.1 _ _ _ _ ⟨j, hjS, hjNe⟩, hAct.1 _ _ _ _ ⟨j, hjS, hjNe₀⟩]; ring
      · intro a₂ _ haNe
        refine Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun b₂ _ => ?_
        have hDiff : ∃ j, j ∉ S ∧
            mergeQudits (W r₀) a₁ c₁ j ≠ mergeQudits (W r₀) a₂ c₂ j := by
          by_contra hAll; push Not at hAll
          apply haNe; funext ⟨j, hjW⟩
          have hjNotS : j ∉ S := Finset.disjoint_right.mp hDisj hjW
          simpa [mergeQudits, hjW] using (hAll j hjNotS).symm
        change h (mergeQudits (W r₀) a₁ c₁, b₁) (mergeQudits (W r₀) a₂ c₂, b₂) * _ = 0
        rw [hAct.1 _ _ _ _ hDiff, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ a₁))
    have hNormC : ((Kitaev.vectorNormSq (φ r₀) : ℝ) : ℂ) =
        ∑ a₁ : OnQudits d (W r₀), star (φ r₀ a₁) * φ r₀ a₁ := by
      unfold Kitaev.vectorNormSq
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [mul_comm]
      simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (φ r₀ a₁)).symm
    rw [hNormC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    simp only [dotProduct, Fintype.sum_prod_type]
    rw [hInnerSplit a₁ c₁ b₁]
    have hLeft : (equivSplitW (W r₀)).symm (a₁, c₁) = mergeQudits (W r₀) a₁ c₁ := rfl
    rw [hLeft, hSplitState φ hOther a₁ c₁ b₁]
    calc
      star (φ r₀ a₁ * restFn (c₁, b₁)) *
          (φ r₀ a₁ * ∑ c₂, ∑ b₂,
            h (mergeQudits (W r₀) a₀ c₁, b₁) (mergeQudits (W r₀) a₀ c₂, b₂) * restFn (c₂, b₂))
        = (star (φ r₀ a₁) * φ r₀ a₁ * star (restFn (c₁, b₁))) *
            ∑ c₂, ∑ b₂,
              h (mergeQudits (W r₀) a₀ c₁, b₁) (mergeQudits (W r₀) a₀ c₂, b₂) * restFn (c₂, b₂) := by
            rw [star_mul']; ring
      _ = (star (φ r₀ a₁) * φ r₀ a₁) *
            ∑ c₂, ∑ b₂,
              star (restFn (c₁, b₁)) *
                h (mergeQudits (W r₀) a₀ c₁, b₁) (mergeQudits (W r₀) a₀ c₂, b₂) * restFn (c₂, b₂) := by
            rw [mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun c₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₂ _ => by ring
  unfold Kitaev.energy
  rw [hEval (Function.update ψ r₀ ψ') (fun r hr => Function.update_of_ne hr ψ' ψ),
    hEval ψ (fun _ _ => rfl), Function.update_self, hNormEq]

/-- **Obstruction 6 (Disjoint-Block Quantum Locality-Reduction Pigeonhole Barrier)**:
For any `R ≥ 1` pairwise disjoint physical qudit blocks `W : Fin R → Finset (Fin M)` (`d ≥ 1`),
any shared auxiliary register `β`, any weighted sum `H = ∑ i ∈ I, (w i : ℂ) • h i` of `k₀`-`W`-local
contractions (`0 ≼ h i ≼ 1`, `|(S i)| ≤ k₀`, acting arbitrarily/globally on `β` and unassigned
qudits), any product-across-blocks state `Ψ₀ = blockProdState W ψ χ`, and any single-block
replacements `ψ' : (r : Fin R) → OnQudits d (W r) → ℂ` with `vectorNormSq (ψ' r) = vectorNormSq (ψ r)`,
there always exists a single-block violation `r* : Fin R` whose energy exceeds `energy H Ψ₀` by at
most `(k₀ / R) * (∑ i ∈ I, w i) * vectorNormSq Ψ₀`. -/
theorem disjoint_block_locality_reduction_exists_le
    {d M R k₀ : ℕ} (hd : 1 ≤ d) {β ι : Type*} [Fintype β] [DecidableEq β]
    (hR : 1 ≤ R) (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (S : ι → Finset (Fin M)) (hScard : ∀ i ∈ I, (S i).card ≤ k₀)
    (h : ι → Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ)
    (h0 : ∀ i ∈ I, (h i).PosSemidef) (h1 : ∀ i ∈ I, (1 - h i).PosSemidef)
    (hAct : ∀ i ∈ I, ActsOnlyOnW (S i) (h i))
    (W : Fin R → Finset (Fin M))
    (hWdisj : ∀ r₁ r₂ : Fin R, r₁ ≠ r₂ → Disjoint (W r₁) (W r₂))
    (ψ ψ' : (r : Fin R) → OnQudits d (W r) → ℂ)
    (hNormEq : ∀ r : Fin R, Kitaev.vectorNormSq (ψ' r) = Kitaev.vectorNormSq (ψ r))
    (χ : OnQudits d (Finset.univ \ Finset.univ.biUnion W) × β → ℂ) :
    ∃ r : Fin R,
      Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i)
          (blockProdState W (Function.update ψ r (ψ' r)) χ) ≤
        Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) (blockProdState W ψ χ) +
          ((k₀ : ℝ) / (R : ℝ)) * (∑ i ∈ I, w i) *
            Kitaev.vectorNormSq (blockProdState W ψ χ) := by
  classical
  let active : ι → Finset (Fin R) :=
    fun i => Finset.univ.filter fun r : Fin R => ¬ Disjoint (S i) (W r)
  have hIdAct : ActsOnlyOnW (∅ : Finset (Fin M))
      (1 : Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ) := by
    refine ⟨fun w₁ w₂ b₁ b₂ ⟨j, _, hjNe⟩ => ?_, fun w₁ w₂ w₁' w₂' b₁ b₂ _ h12 h12' => ?_⟩
    · have hwNe : w₁ ≠ w₂ := fun h => hjNe (congrFun h j)
      simp [hwNe]
    · have hw12 : w₁ = w₂ := funext fun j => h12 j (by simp)
      have hw12' : w₁' = w₂' := funext fun j => h12' j (by simp)
      subst hw12 hw12'; simp [Matrix.one_apply]
  have hEn1 : ∀ Φ : QuditBasis d M × β → ℂ,
      Kitaev.energy (1 : Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ) Φ =
        Kitaev.vectorNormSq Φ := by
    intro Φ; unfold Kitaev.energy
    rw [Matrix.one_mulVec, overlap_self_eq_vectorNormSq, Complex.ofReal_re]
  refine active_support_perturbation_exists_le hR I w hw h h0 h1 (blockProdState W ψ χ)
    (fun r => blockProdState W (Function.update ψ r (ψ' r)) χ)
    (fun r => le_of_eq ?_)
    active
    (fun i hi => le_trans (card_intersecting_disjoint_blocks_le W hWdisj (S i)) (hScard i hi))
    (fun i hi r hrNot => ?_)
  · rw [← hEn1, ← hEn1 (blockProdState W ψ χ)]
    exact actsOnlyOnW_energy_blockProdState_update hd hWdisj (by simp) hIdAct ψ (ψ' r) (hNormEq r) χ
  · have hDisj : Disjoint (S i) (W r) := by
      by_contra hNot
      exact hrNot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hNot⟩)
    exact actsOnlyOnW_energy_blockProdState_update hd hWdisj hDisj (hAct i hi) ψ (ψ' r) (hNormEq r) χ

/-! ### Part 4: Bipartite Knill-Laflamme EPR Alphabet-Reduction Blindness -/

noncomputable def eprVec (L : Type*) [Fintype L] [DecidableEq L] : L × L → ℂ :=
  fun p => if p.1 = p.2 then ((1 / Real.sqrt (Fintype.card L) : ℝ) : ℂ) else 0

lemma vectorNormSq_eprVec (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L] :
    Kitaev.vectorNormSq (eprVec L) = 1 := by
  unfold Kitaev.vectorNormSq eprVec
  rw [Fintype.sum_prod_type]
  have hInner : ∀ x : L,
      (∑ y : L, ‖(if x = y then ((1 / Real.sqrt (Fintype.card L) : ℝ) : ℂ) else 0)‖ ^ 2) =
        1 / (Fintype.card L : ℝ) := by
    intro x
    rw [Finset.sum_eq_single x]
    · have hPos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      simp only [↓reduceIte]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
        Real.sq_sqrt (le_of_lt hPos)]
    · intro y _ hy; simp [hy.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ x))
  simp_rw [hInner]
  have hPos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp [hPos.ne']

private lemma psd_norm_entry_le_sqrt_diag {L : Type*} [Fintype L] [DecidableEq L]
    {M : Matrix L L ℂ} (hM : M.PosSemidef) (a b : L) :
    ‖M a b‖ ≤ Real.sqrt (M a a).re * Real.sqrt (M b b).re := by
  have ha0 : 0 ≤ (M a a).re := by
    let ea : L → ℂ := fun i => if i = a then 1 else 0
    have h0 := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg ea)).1
    have hEq : (star ea ⬝ᵥ (M *ᵥ ea)).re = (M a a).re := by
      simp [ea, dotProduct, Matrix.mulVec]
    linarith
  have hb0 : 0 ≤ (M b b).re := by
    let eb : L → ℂ := fun i => if i = b then 1 else 0
    have h0 := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg eb)).1
    have hEq : (star eb ⬝ᵥ (M *ᵥ eb)).re = (M b b).re := by
      simp [eb, dotProduct, Matrix.mulVec]
    linarith
  by_cases hab : a = b
  · subst hab
    have hIm : (M a a).im = 0 := by
      have hH := congrFun (congrFun hM.isHermitian.eq a) a
      simp only [Matrix.conjTranspose_apply, Complex.ext_iff, Complex.star_def,
        Complex.conj_im] at hH
      linarith [hH.2]
    have hNorm : ‖M a a‖ = (M a a).re := by
      have hEqC : M a a = ((M a a).re : ℂ) := by
        rw [← Complex.re_add_im (M a a), hIm]
        simp
      conv_lhs => rw [hEqC]
      rw [Complex.norm_real, Real.norm_of_nonneg ha0]
    rw [hNorm, Real.mul_self_sqrt ha0]
  · by_cases hMab : M a b = 0
    · rw [hMab, norm_zero]; positivity
    · have hNormPos : 0 < ‖M a b‖ := norm_pos_iff.mpr hMab
      let u : ℂ := star (M a b) / (‖M a b‖ : ℂ)
      have huNorm : star u * u = 1 := by
        dsimp only [u]
        rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hNe : ((‖M a b‖ : ℂ) * (‖M a b‖ : ℂ)) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hNormPos.ne')
            (Complex.ofReal_ne_zero.mpr hNormPos.ne')
        simpa [sq] using div_self hNe
      have hQuad : ∀ t : ℝ, 0 ≤ (M a a).re * t ^ 2 - 2 * ‖M a b‖ * t + (M b b).re := by
        intro t
        let w : L → ℂ := fun i => if i = a then (t : ℂ) else if i = b then -u else 0
        have h0 := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg w)).1
        have hMba : M b a = star (M a b) := by
          have hH := congrFun (congrFun hM.isHermitian.eq b) a
          simpa [Matrix.conjTranspose_apply] using hH.symm
        have hExpand : star w ⬝ᵥ (M *ᵥ w) =
            (t : ℂ) * ((t : ℂ) * M a a - u * M a b) +
            (-star u) * ((t : ℂ) * M b a - u * M b b) := by
          have hPair : ∀ f : L → ℂ, (∀ i, i ≠ a → i ≠ b → f i = 0) →
              ∑ i : L, f i = f a + f b := by
            intro f hf
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
            have hRest : ∑ i ∈ (Finset.univ.erase a).erase b, f i = 0 :=
              Finset.sum_eq_zero fun i hi =>
                hf i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
                  (Finset.ne_of_mem_erase hi)
            rw [hRest, add_zero]
          rw [dotProduct, hPair _ (fun i hia hib => by simp [w, hia, hib])]
          have hMa : (M *ᵥ w) a = (t : ℂ) * M a a - u * M a b := by
            rw [Matrix.mulVec, dotProduct, hPair _ (fun i hia hib => by simp [w, hia, hib])]
            simp [w, Ne.symm hab]; ring
          have hMb : (M *ᵥ w) b = (t : ℂ) * M b a - u * M b b := by
            rw [Matrix.mulVec, dotProduct, hPair _ (fun i hia hib => by simp [w, hia, hib])]
            simp [w, Ne.symm hab]; ring
          rw [hMa, hMb]
          simp [w, Ne.symm hab]
        have huMab : u * M a b = (‖M a b‖ : ℂ) := by
          dsimp only [u]
          rw [div_mul_eq_mul_div, mul_comm (star (M a b)), Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          push_cast
          rw [sq]
          exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hNormPos.ne')
        have huMba : star u * M b a = (‖M a b‖ : ℂ) := by
          rw [hMba, ← star_mul', huMab, Complex.star_def, Complex.conj_ofReal]
        have hSimp : star w ⬝ᵥ (M *ᵥ w) =
            ((t : ℂ) ^ 2) * M a a - 2 * (t : ℂ) * (‖M a b‖ : ℂ) + M b b := by
          rw [hExpand]
          calc
            (t : ℂ) * ((t : ℂ) * M a a - u * M a b) + (-star u) * ((t : ℂ) * M b a - u * M b b)
              = ((t : ℂ) ^ 2) * M a a - (t : ℂ) * (u * M a b) - (t : ℂ) * (star u * M b a) +
                  (star u * u) * M b b := by ring
            _ = ((t : ℂ) ^ 2) * M a a - 2 * (t : ℂ) * (‖M a b‖ : ℂ) + M b b := by
                  rw [huMab, huMba, huNorm]; ring
        rw [hSimp] at h0
        have hRe : (((t : ℂ) ^ 2) * M a a - 2 * (t : ℂ) * (‖M a b‖ : ℂ) + M b b).re =
            (M a a).re * t ^ 2 - 2 * ‖M a b‖ * t + (M b b).re := by
          have ht2 : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
          have h2t : 2 * (t : ℂ) * (‖M a b‖ : ℂ) = (((2 * ‖M a b‖ * t : ℝ)) : ℂ) := by
            push_cast; ring
          rw [ht2, h2t]
          simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring
        linarith
      by_cases haZero : (M a a).re = 0
      · have hAt2 := hQuad (((M b b).re + 1) / (2 * ‖M a b‖))
        rw [haZero, zero_mul, zero_sub] at hAt2
        have hCancel : 2 * ‖M a b‖ * (((M b b).re + 1) / (2 * ‖M a b‖)) = (M b b).re + 1 :=
          mul_div_cancel₀ _ (by positivity)
        rw [hCancel] at hAt2
        linarith
      · have haPos : 0 < (M a a).re := lt_of_le_of_ne ha0 (Ne.symm haZero)
        have hAt := hQuad (‖M a b‖ / (M a a).re)
        have hDisc : ‖M a b‖ ^ 2 ≤ (M a a).re * (M b b).re := by
          have hMul := mul_le_mul_of_nonneg_left hAt ha0
          have hCalc : (M a a).re * ((M a a).re * (‖M a b‖ / (M a a).re) ^ 2 -
              2 * ‖M a b‖ * (‖M a b‖ / (M a a).re) + (M b b).re) =
              (M a a).re * (M b b).re - ‖M a b‖ ^ 2 := by
            field_simp [haPos.ne']; ring
          linarith
        rw [← Real.sqrt_mul ha0]
        exact Real.le_sqrt_of_sq_le hDisc

lemma psd_energy_le_diag_sum_mul_normSq {L : Type*} [Fintype L] [DecidableEq L]
    {M : Matrix L L ℂ} (hM : M.PosSemidef) (v : L → ℂ) :
    Kitaev.energy M v ≤ (∑ a : L, (M a a).re) * Kitaev.vectorNormSq v := by
  have hDiagNonneg : ∀ a : L, 0 ≤ (M a a).re := by
    intro a
    let ea : L → ℂ := fun i => if i = a then 1 else 0
    have h0 := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg ea)).1
    have hEq : (star ea ⬝ᵥ (M *ᵥ ea)).re = (M a a).re := by simp [ea, dotProduct, Matrix.mulVec]
    linarith
  have hReLeNorm : Kitaev.energy M v ≤ ‖star v ⬝ᵥ (M *ᵥ v)‖ := Complex.re_le_norm _
  have hSumNorm : ‖star v ⬝ᵥ (M *ᵥ v)‖ ≤
      ∑ a : L, ∑ b : L, ‖v a‖ * (Real.sqrt (M a a).re * Real.sqrt (M b b).re) * ‖v b‖ := by
    unfold dotProduct Matrix.mulVec
    calc
      ‖∑ a : L, star (v a) * ∑ b : L, M a b * v b‖
        ≤ ∑ a : L, ‖star (v a) * ∑ b : L, M a b * v b‖ := norm_sum_le _ _
      _ ≤ ∑ a : L, ∑ b : L, ‖v a‖ * ‖M a b‖ * ‖v b‖ := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul, norm_star]
            refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun b _ => ?_
            rw [norm_mul]; linarith
      _ ≤ ∑ a : L, ∑ b : L, ‖v a‖ * (Real.sqrt (M a a).re * Real.sqrt (M b b).re) * ‖v b‖ := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have h1 := psd_norm_entry_le_sqrt_diag hM a b
            have hv : 0 ≤ ‖v a‖ * ‖v b‖ := by positivity
            nlinarith
  have hFactor :
      (∑ a : L, ∑ b : L, ‖v a‖ * (Real.sqrt (M a a).re * Real.sqrt (M b b).re) * ‖v b‖) =
        (∑ a : L, Real.sqrt (M a a).re * ‖v a‖) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : L => Real.sqrt (M a a).re) (fun a : L => ‖v a‖)
  have hSqSqrt : (∑ a : L, Real.sqrt (M a a).re ^ 2) = ∑ a : L, (M a a).re :=
    Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hDiagNonneg a)
  rw [hSqSqrt] at hCS
  unfold Kitaev.vectorNormSq
  linarith

lemma psd_kronecker_one_left_epr_le {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (M : Matrix L L ℂ) (hK : ((1 : Matrix L L ℂ) ⊗ₖ M).PosSemidef) (Ψ : L × L → ℂ) :
    Kitaev.energy ((1 : Matrix L L ℂ) ⊗ₖ M) Ψ ≤
      (Fintype.card L : ℝ) *
        Kitaev.energy ((1 : Matrix L L ℂ) ⊗ₖ M) (eprVec L) *
        Kitaev.vectorNormSq Ψ := by
  have hM : M.PosSemidef := by
    let x₀ : L := Classical.arbitrary L
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · ext a b
      have hH := congrFun (congrFun hK.isHermitian.eq (x₀, a)) (x₀, b)
      simpa [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply] using hH
    · let w : L × L → ℂ := fun p => if p.1 = x₀ then v p.2 else 0
      have h0 := hK.dotProduct_mulVec_nonneg w
      have hEq : star w ⬝ᵥ (((1 : Matrix L L ℂ) ⊗ₖ M) *ᵥ w) = star v ⬝ᵥ (M *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type, w, Pi.star_apply]
        rw [Finset.sum_eq_single x₀]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          rw [Finset.sum_eq_single x₀]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro hm; exact False.elim (hm (Finset.mem_univ x₀))
        · intro x _ hx; simp [hx]
        · intro hm; exact False.elim (hm (Finset.mem_univ x₀))
      rwa [← hEq]
  have hSplit : ∀ Φ : L × L → ℂ,
      Kitaev.energy ((1 : Matrix L L ℂ) ⊗ₖ M) Φ =
        ∑ x : L, Kitaev.energy M (fun y => Φ (x, y)) := by
    intro Φ
    unfold Kitaev.energy Kitaev.overlap
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.re_sum, ← Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [hx'.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ x))
  have hEPR : Kitaev.energy ((1 : Matrix L L ℂ) ⊗ₖ M) (eprVec L) =
      (1 / (Fintype.card L : ℝ)) * ∑ a : L, (M a a).re := by
    rw [hSplit (eprVec L), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold Kitaev.energy Kitaev.overlap eprVec
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        have hPos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hMul : (((1 / Real.sqrt (Fintype.card L) : ℝ) : ℂ) *
            (M a a * ((1 / Real.sqrt (Fintype.card L) : ℝ) : ℂ))) =
            (((1 / (Fintype.card L : ℝ)) : ℝ) : ℂ) * M a a := by
          have hSq : (1 / Real.sqrt (Fintype.card L)) * (1 / Real.sqrt (Fintype.card L)) =
              1 / (Fintype.card L : ℝ) := by
            rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hPos)]
          calc
            (((1 / Real.sqrt (Fintype.card L) : ℝ) : ℂ) *
                (M a a * ((1 / Real.sqrt (Fintype.card L) : ℝ) : ℂ)))
              = ((((1 / Real.sqrt (Fintype.card L)) *
                  (1 / Real.sqrt (Fintype.card L)) : ℝ)) : ℂ) * M a a := by push_cast; ring
            _ = (((1 / (Fintype.card L : ℝ)) : ℝ) : ℂ) * M a a := by rw [hSq]
        rw [hMul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ a))
    · intro y _ hy; simp [hy.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ a))
  have hCardPos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hCardEPR : (Fintype.card L : ℝ) * Kitaev.energy ((1 : Matrix L L ℂ) ⊗ₖ M) (eprVec L) =
      ∑ a : L, (M a a).re := by
    rw [hEPR]; field_simp [hCardPos.ne']
  rw [hCardEPR, hSplit Ψ]
  have hNormSplit : Kitaev.vectorNormSq Ψ = ∑ x : L, Kitaev.vectorNormSq (fun y => Ψ (x, y)) := by
    unfold Kitaev.vectorNormSq; rw [Fintype.sum_prod_type]
  rw [hNormSplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => psd_energy_le_diag_sum_mul_normSq hM (fun y => Ψ (x, y))

lemma psd_kronecker_one_right_epr_le {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (M : Matrix L L ℂ) (hK : (M ⊗ₖ (1 : Matrix L L ℂ)).PosSemidef) (Ψ : L × L → ℂ) :
    Kitaev.energy (M ⊗ₖ (1 : Matrix L L ℂ)) Ψ ≤
      (Fintype.card L : ℝ) *
        Kitaev.energy (M ⊗ₖ (1 : Matrix L L ℂ)) (eprVec L) *
        Kitaev.vectorNormSq Ψ := by
  let swapVec : (L × L → ℂ) → (L × L → ℂ) := fun Φ p => Φ (p.2, p.1)
  have hSwapEnergy : ∀ Φ : L × L → ℂ,
      Kitaev.energy (M ⊗ₖ (1 : Matrix L L ℂ)) Φ =
        Kitaev.energy ((1 : Matrix L L ℂ) ⊗ₖ M) (swapVec Φ) := by
    intro Φ
    unfold Kitaev.energy Kitaev.overlap
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, swapVec, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have hSwapPSD : ((1 : Matrix L L ℂ) ⊗ₖ M).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      have hH := congrFun (congrFun hK.isHermitian.eq (y₁, x₁)) (y₂, x₂)
      simpa [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        mul_comm] using hH
    · have h0 := hK.dotProduct_mulVec_nonneg (swapVec v)
      have hEq : star (swapVec v) ⬝ᵥ ((M ⊗ₖ (1 : Matrix L L ℂ)) *ᵥ swapVec v) =
          star v ⬝ᵥ (((1 : Matrix L L ℂ) ⊗ₖ M) *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type, swapVec, Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rwa [← hEq]
  have hSwapEPR : swapVec (eprVec L) = eprVec L := by
    funext ⟨x, y⟩; simp [swapVec, eprVec, eq_comm]
  have hSwapNorm : Kitaev.vectorNormSq (swapVec Ψ) = Kitaev.vectorNormSq Ψ := by
    unfold Kitaev.vectorNormSq
    simp only [Fintype.sum_prod_type, swapVec]
    rw [Finset.sum_comm]
  rw [hSwapEnergy Ψ, hSwapEnergy (eprVec L), hSwapEPR, ← hSwapNorm]
  exact psd_kronecker_one_left_epr_le M hSwapPSD (swapVec Ψ)

/-- Embed `α_u × α_v` into `(α_u × α_v) × β` along fixed ancilla state `χ : β → ℂ` and logical
bipartite encoding `V_u ⊗ₖ V_v`. -/
def bipartiteAncillaEmbed {L α_u α_v β : Type*} [DecidableEq α_u] [DecidableEq α_v]
    (V_u : Matrix α_u L ℂ) (V_v : Matrix α_v L ℂ) (χ : β → ℂ) :
    Matrix ((α_u × α_v) × β) (L × L) ℂ :=
  fun p q => (V_u ⊗ₖ V_v) p.1 q * χ p.2

lemma bipartiteAncillaEmbed_mulVec {L α_u α_v β : Type*}
    [Fintype L] [DecidableEq α_u] [DecidableEq α_v]
    (V_u : Matrix α_u L ℂ) (V_v : Matrix α_v L ℂ) (χ : β → ℂ) (Ψ : L × L → ℂ) :
    bipartiteAncillaEmbed V_u V_v χ *ᵥ Ψ = kronVec ((V_u ⊗ₖ V_v) *ᵥ Ψ) χ := by
  funext ⟨ab, c⟩
  simp only [bipartiteAncillaEmbed, Matrix.mulVec, dotProduct, kronVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- **Obstruction 7a (Bipartite Knill–Laflamme EPR Alphabet-Reduction Blindness)**:
For any nonempty finite logical alphabet `L` (`D = |L|`), any physical encodings
`V_u : Matrix α_u L ℂ`, `V_v : Matrix α_v L ℂ`, any edge-ancilla state `χ : β → ℂ`, and any sum
`H = ∑ i ∈ I, h i` of positive-semidefinite terms `(h i).PosSemidef` on `(α_u × α_v) × β` whose
logical compressions `Wᴴ * h i * W` (`W = bipartiteAncillaEmbed V_u V_v χ`) factor on at least one
leg (`1 ⊗ₖ M_i` or `M_i ⊗ₖ 1`, which holds automatically whenever `d_u + d_v > k₀` so every
`k₀`-local term touches `< d_u` qudits of `W_u` or `< d_v` qudits of `W_v`), **every** logical
bipartite state `Ψ : L × L → ℂ` satisfies
`energy H (encode Ψ) ≤ |L| * energy H (encode (eprVec L)) * vectorNormSq Ψ`. -/
theorem bipartite_knillLaflamme_epr_energy_le
    {L α_u α_v β ι : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    [Fintype α_u] [DecidableEq α_u] [Fintype α_v] [DecidableEq α_v]
    [Fintype β] [DecidableEq β]
    (I : Finset ι)
    (V_u : Matrix α_u L ℂ) (V_v : Matrix α_v L ℂ) (χ : β → ℂ)
    (h : ι → Matrix ((α_u × α_v) × β) ((α_u × α_v) × β) ℂ)
    (hPSD : ∀ i ∈ I, (h i).PosSemidef)
    (hKL : ∀ i ∈ I, ∃ M : Matrix L L ℂ,
      (bipartiteAncillaEmbed V_u V_v χ)ᴴ * h i * (bipartiteAncillaEmbed V_u V_v χ) =
        ((1 : Matrix L L ℂ) ⊗ₖ M) ∨
      (bipartiteAncillaEmbed V_u V_v χ)ᴴ * h i * (bipartiteAncillaEmbed V_u V_v χ) =
        (M ⊗ₖ (1 : Matrix L L ℂ)))
    (Ψ : L × L → ℂ) :
    Kitaev.energy (∑ i ∈ I, h i) (kronVec ((V_u ⊗ₖ V_v) *ᵥ Ψ) χ) ≤
      (Fintype.card L : ℝ) *
        Kitaev.energy (∑ i ∈ I, h i) (kronVec ((V_u ⊗ₖ V_v) *ᵥ eprVec L) χ) *
        Kitaev.vectorNormSq Ψ := by
  let W := bipartiteAncillaEmbed V_u V_v χ
  have hSumEq : ∀ Φ : L × L → ℂ,
      Kitaev.energy (∑ i ∈ I, h i) (kronVec ((V_u ⊗ₖ V_v) *ᵥ Φ) χ) =
        ∑ i ∈ I, Kitaev.energy (Wᴴ * h i * W) Φ := by
    intro Φ
    rw [← bipartiteAncillaEmbed_mulVec]
    have h1 : Kitaev.energy (∑ i ∈ I, h i) (W *ᵥ Φ) =
        ∑ i ∈ I, Kitaev.energy (h i) (W *ᵥ Φ) := by
      unfold Kitaev.energy Kitaev.overlap
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => energy_mulVec_conj W (h i) Φ
  rw [hSumEq Ψ, hSumEq (eprVec L), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hCompPSD : (Wᴴ * h i * W).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · show (Wᴴ * h i * W)ᴴ = Wᴴ * h i * W
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (hPSD i hi).isHermitian.eq, Matrix.mul_assoc]
    · have h0 := (hPSD i hi).dotProduct_mulVec_nonneg (W *ᵥ v)
      have hEq : star (W *ᵥ v) ⬝ᵥ (h i *ᵥ (W *ᵥ v)) = star v ⬝ᵥ ((Wᴴ * h i * W) *ᵥ v) := by
        calc
          star (W *ᵥ v) ⬝ᵥ (h i *ᵥ (W *ᵥ v))
            = star ((Wᴴ)ᴴ *ᵥ v) ⬝ᵥ (h i *ᵥ (W *ᵥ v)) := by rw [Matrix.conjTranspose_conjTranspose]
          _ = star v ⬝ᵥ (Wᴴ *ᵥ (h i *ᵥ (W *ᵥ v))) := (star_dot_mulVec _ _ _).symm
          _ = star v ⬝ᵥ ((Wᴴ * h i * W) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rwa [← hEq]
  obtain ⟨M, hLeft | hRight⟩ := hKL i hi
  · change Kitaev.energy (Wᴴ * h i * W) Ψ ≤ _
    rw [hLeft] at hCompPSD ⊢
    simpa [mul_assoc] using psd_kronecker_one_left_epr_le M hCompPSD Ψ
  · change Kitaev.energy (Wᴴ * h i * W) Ψ ≤ _
    rw [hRight] at hCompPSD ⊢
    simpa [mul_assoc] using psd_kronecker_one_right_epr_le M hCompPSD Ψ

/-- Exact-completeness corollary of `bipartite_knillLaflamme_epr_energy_le`:
if the encoded maximally entangled consistency state `kronVec ((V_u ⊗ₖ V_v) *ᵥ eprVec L) χ` has
zero energy under a positive-semidefinite sum `H = ∑ i ∈ I, h i` whose terms factor on at least
one leg under logical compression (as holds whenever `d_u + d_v > k₀`), then **every** logical
bipartite state `Ψ : L × L → ℂ` (including all `|L|² - 1` orthogonal EPR-violating states) has
identically zero energy. -/
theorem bipartite_knillLaflamme_epr_energy_eq_zero
    {L α_u α_v β ι : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    [Fintype α_u] [DecidableEq α_u] [Fintype α_v] [DecidableEq α_v]
    [Fintype β] [DecidableEq β]
    (I : Finset ι)
    (V_u : Matrix α_u L ℂ) (V_v : Matrix α_v L ℂ) (χ : β → ℂ)
    (h : ι → Matrix ((α_u × α_v) × β) ((α_u × α_v) × β) ℂ)
    (hPSD : ∀ i ∈ I, (h i).PosSemidef)
    (hKL : ∀ i ∈ I, ∃ M : Matrix L L ℂ,
      (bipartiteAncillaEmbed V_u V_v χ)ᴴ * h i * (bipartiteAncillaEmbed V_u V_v χ) =
        ((1 : Matrix L L ℂ) ⊗ₖ M) ∨
      (bipartiteAncillaEmbed V_u V_v χ)ᴴ * h i * (bipartiteAncillaEmbed V_u V_v χ) =
        (M ⊗ₖ (1 : Matrix L L ℂ)))
    (hZero : Kitaev.energy (∑ i ∈ I, h i) (kronVec ((V_u ⊗ₖ V_v) *ᵥ eprVec L) χ) = 0)
    (Ψ : L × L → ℂ) :
    Kitaev.energy (∑ i ∈ I, h i) (kronVec ((V_u ⊗ₖ V_v) *ᵥ Ψ) χ) = 0 := by
  have hUpper := bipartite_knillLaflamme_epr_energy_le I V_u V_v χ h hPSD hKL Ψ
  rw [hZero, mul_zero, zero_mul] at hUpper
  have hLower : 0 ≤ Kitaev.energy (∑ i ∈ I, h i) (kronVec ((V_u ⊗ₖ V_v) *ᵥ Ψ) χ) := by
    unfold Kitaev.energy Kitaev.overlap
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun i hi => energy_nonneg_of_posSemidef (hPSD i hi) _
  linarith

/-! ### Part 5: Non-Expanding General-Unitary Bipartite EPR Ceiling (`≤ ε_YES + k₀ / (2 R)`) -/

/-- Overlap between `eprVec L` and `((K ⊗ₖ 1) *ᵥ eprVec L)` equals `|L|⁻¹ * trace K`. -/
lemma epr_leftMul_overlap {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (K : Matrix L L ℂ) :
    Kitaev.overlap (eprVec L) (((K ⊗ₖ (1 : Matrix L L ℂ)) *ᵥ eprVec L)) =
      (((1 / (Fintype.card L : ℝ)) : ℝ) : ℂ) * Matrix.trace K := by
  unfold Kitaev.overlap eprVec Matrix.trace
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Pi.star_apply, Matrix.diag_apply]
  have hPos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℂ := ((1 / Real.sqrt (Fintype.card L) : ℝ) : ℂ)
  have hcStar : star c = c := by
    dsimp only [c]; exact Complex.conj_ofReal _
  have hcSq : c * c = (((1 / (Fintype.card L : ℝ)) : ℝ) : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hPos)]
  have hOuter : ∀ x : L,
      (∑ y : L, star (if x = y then c else 0) *
        ∑ a : L, ∑ b : L, K x a * (if y = b then (1 : ℂ) else 0) * (if a = b then c else 0)) =
        (c * c) * K x x := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, hcStar]
      have hInner : (∑ a : L, ∑ b : L, K x a * (if x = b then (1 : ℂ) else 0) *
          (if a = b then c else 0)) = K x x * c := by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hm; exact False.elim (hm (Finset.mem_univ x))
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hxb : x = b
          · subst hxb; simp [ha]
          · simp [hxb]
        · intro hm; exact False.elim (hm (Finset.mem_univ x))
      rw [hInner]; ring
    · intro y _ hy; simp [hy.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ x))
  change (∑ x : L, ∑ y : L, star (if x = y then c else 0) *
      ∑ a : L, ∑ b : L, K x a * (if y = b then (1 : ℂ) else 0) * (if a = b then c else 0)) = _
  simp_rw [hOuter, ← Finset.mul_sum, hcSq]

/-- **EPR Transpose Trick**: `((K ⊗ₖ 1) *ᵥ eprVec L) = ((1 ⊗ₖ Kᵀ) *ᵥ eprVec L)`. -/
lemma epr_leftMul_eq_rightTranspose {L : Type*} [Fintype L] [DecidableEq L]
    (K : Matrix L L ℂ) :
    ((K ⊗ₖ (1 : Matrix L L ℂ)) *ᵥ eprVec L) = (((1 : Matrix L L ℂ) ⊗ₖ Kᵀ) *ᵥ eprVec L) := by
  funext ⟨x, y⟩
  unfold eprVec
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type]
  let c : ℂ := ((1 / Real.sqrt (Fintype.card L) : ℝ) : ℂ)
  have hL : (∑ a : L, ∑ b : L, K x a * (if y = b then (1 : ℂ) else 0) *
      (if a = b then c else 0)) = K x y * c := by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ y))
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hyb : y = b
      · subst hyb; simp [ha]
      · simp [hyb]
    · intro hm; exact False.elim (hm (Finset.mem_univ y))
  have hR : (∑ a : L, ∑ b : L, (if x = a then (1 : ℂ) else 0) * K b y *
      (if a = b then c else 0)) = K x y * c := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ x))
    · intro a _ ha; simp [ha.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ x))
  exact hL.trans hR.symm

/-- Overlap between `eprVec L` and `((1 ⊗ₖ K) *ᵥ eprVec L)` equals `|L|⁻¹ * trace K`. -/
lemma epr_rightMul_overlap {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (K : Matrix L L ℂ) :
    Kitaev.overlap (eprVec L) (((1 : Matrix L L ℂ) ⊗ₖ K) *ᵥ eprVec L) =
      (((1 / (Fintype.card L : ℝ)) : ℝ) : ℂ) * Matrix.trace K := by
  have hTr : ((1 : Matrix L L ℂ) ⊗ₖ K) *ᵥ eprVec L =
      ((Kᵀ ⊗ₖ (1 : Matrix L L ℂ)) *ᵥ eprVec L) := by
    simpa using (epr_leftMul_eq_rightTranspose (Kᵀ)).symm
  rw [hTr, epr_leftMul_overlap, Matrix.trace_transpose]

/-- Any isometric matrix `W` (`Wᴴ * W = 1`) preserves `Kitaev.vectorNormSq`. -/
private lemma vectorNormSq_mulVec_of_isometry {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    {W : Matrix α γ ℂ} (hW : Wᴴ * W = 1) (v : γ → ℂ) :
    Kitaev.vectorNormSq (W *ᵥ v) = Kitaev.vectorNormSq v := by
  have hDot : star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = star v ⬝ᵥ v := by
    calc
      star (W *ᵥ v) ⬝ᵥ (W *ᵥ v)
        = star ((Wᴴ)ᴴ *ᵥ v) ⬝ᵥ (W *ᵥ v) := by rw [Matrix.conjTranspose_conjTranspose]
      _ = star v ⬝ᵥ (Wᴴ *ᵥ (W *ᵥ v)) := (star_dot_mulVec _ _ _).symm
      _ = star v ⬝ᵥ ((Wᴴ * W) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ v := by rw [hW, Matrix.one_mulVec]
  have hRe := congrArg Complex.re hDot
  change (Kitaev.overlap (W *ᵥ v) (W *ᵥ v)).re = (Kitaev.overlap v v).re at hRe
  simpa [overlap_self_eq_vectorNormSq] using hRe

/-- Canonical equivalence splitting `2 * R` (`R + R`) qudits into left `R` qudits (`W_u`) and right
`R` qudits (`W_v`). -/
def bipartiteQuditEquiv (d R : ℕ) :
    QuditBasis d R × QuditBasis d R ≃ QuditBasis d (R + R) where
  toFun p j :=
    if h : j.val < R then p.1 ⟨j.val, h⟩
    else p.2 ⟨j.val - R, by omega⟩
  invFun w :=
    (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨R + i.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨u, v⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · dsimp only
      split_ifs with h
      · rfl
      · exact False.elim (h i.isLt)
    · dsimp only
      split_ifs with h
      · omega
      · exact congrArg v (Fin.ext (Nat.add_sub_cancel_left R i.val))
  right_inv w := by
    funext j
    dsimp only
    split_ifs with h
    · rfl
    · exact congrArg w (Fin.ext (by change R + (j.val - R) = j.val; omega))

private lemma kronecker_isometry {L : Type*} [Fintype L] [DecidableEq L]
    {A B : Matrix L L ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, star_mul', Matrix.one_apply, Prod.mk.injEq]
  have hFactor :
      (∑ a : L, ∑ b : L, (star (A a x₁) * star (B b y₁)) * (A a x₂ * B b y₂)) =
        (∑ a : L, star (A a x₁) * A a x₂) * (∑ b : L, star (B b y₁) * B b y₂) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hFactor]
  have hAe := congrFun (congrFun hA x₁) x₂
  have hBe := congrFun (congrFun hB y₁) y₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hAe hBe
  rw [hAe, hBe]
  by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂ <;> simp [hx, hy]

private lemma kronecker_mulVec_mul {L : Type*} [Fintype L]
    (A₁ B₁ A₂ B₂ : Matrix L L ℂ) (v : L × L → ℂ) :
    (A₁ ⊗ₖ B₁) *ᵥ ((A₂ ⊗ₖ B₂) *ᵥ v) = ((A₁ * A₂) ⊗ₖ (B₁ * B₂)) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_kronecker_mul]

/-- Physical state on `QuditBasis d (R + R) × β` obtained by encoding logical bipartite state `Ψ`
under `(V_u ⊗ₖ V_v)` and tensoring with ancilla state `χ : β → ℂ`. -/
def bipartitePhysicalState {d R : ℕ} {β : Type*}
    (V_u V_v : Matrix (QuditBasis d R) (QuditBasis d R) ℂ) (χ : β → ℂ)
    (Ψ : QuditBasis d R × QuditBasis d R → ℂ) :
    QuditBasis d (R + R) × β → ℂ :=
  fun wb => ((V_u ⊗ₖ V_v) *ᵥ Ψ) ((bipartiteQuditEquiv d R).symm wb.1) * χ wb.2

lemma vectorNormSq_bipartitePhysicalState {d R : ℕ} {β : Type*} [Fintype β]
    {V_u V_v : Matrix (QuditBasis d R) (QuditBasis d R) ℂ}
    (hVu : V_uᴴ * V_u = 1) (hVv : V_vᴴ * V_v = 1)
    {χ : β → ℂ} (hχ : Kitaev.vectorNormSq χ = 1)
    (Ψ : QuditBasis d R × QuditBasis d R → ℂ) :
    Kitaev.vectorNormSq (bipartitePhysicalState V_u V_v χ Ψ) = Kitaev.vectorNormSq Ψ := by
  have hKronIso : (V_u ⊗ₖ V_v)ᴴ * (V_u ⊗ₖ V_v) = 1 := kronecker_isometry hVu hVv
  have hLHS :
      Kitaev.vectorNormSq (bipartitePhysicalState V_u V_v χ Ψ) =
        Kitaev.vectorNormSq ((V_u ⊗ₖ V_v) *ᵥ Ψ) := by
    unfold Kitaev.vectorNormSq bipartitePhysicalState
    rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
    have hChiSum : (∑ b : β, ‖χ b‖ ^ 2) = 1 := hχ
    simp_rw [hChiSum, mul_one]
    exact Equiv.sum_comp (bipartiteQuditEquiv d R).symm
      (fun p => ‖((V_u ⊗ₖ V_v) *ᵥ Ψ) p‖ ^ 2)
  rw [hLHS]
  exact vectorNormSq_mulVec_of_isometry hKronIso Ψ

private lemma add_one_mod_inj {d x y : ℕ} (hx : x < d) (hy : y < d)
    (h : (x + 1) % d = (y + 1) % d) : x = y := by
  by_cases hxd : x + 1 < d
  · by_cases hyd : y + 1 < d
    · rw [Nat.mod_eq_of_lt hxd, Nat.mod_eq_of_lt hyd] at h
      omega
    · have hyEq : y + 1 = d := by omega
      rw [Nat.mod_eq_of_lt hxd, hyEq, Nat.mod_self] at h
      omega
  · have hxEq : x + 1 = d := by omega
    by_cases hyd : y + 1 < d
    · rw [hxEq, Nat.mod_self, Nat.mod_eq_of_lt hyd] at h
      omega
    · omega

private lemma ne_add_one_mod {d x : ℕ} (hd : 2 ≤ d) (hx : x < d) :
    x ≠ (x + 1) % d := by
  by_cases hxd : x + 1 < d
  · rw [Nat.mod_eq_of_lt hxd]; omega
  · have hxEq : x + 1 = d := by omega
    rw [hxEq, Nat.mod_self]; omega

private def singleSiteShiftLocal (d : ℕ) {M : ℕ} (s : Fin M) :
    Matrix (OnQudits d ({s} : Finset (Fin M))) (OnQudits d ({s} : Finset (Fin M))) ℂ :=
  fun a₁ a₂ =>
    if (a₁ ⟨s, Finset.mem_singleton_self s⟩).val =
        ((a₂ ⟨s, Finset.mem_singleton_self s⟩).val + 1) % d then 1 else 0

private lemma singleSiteShiftLocal_unitary {d M : ℕ} (hd : 1 ≤ d) (s : Fin M) :
    (singleSiteShiftLocal d s)ᴴ * (singleSiteShiftLocal d s) = 1 := by
  have hdPos : 0 < d := by omega
  let sMem : ({s} : Finset (Fin M)) := ⟨s, Finset.mem_singleton_self s⟩
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, singleSiteShiftLocal, Matrix.one_apply]
  let aTarget : OnQudits d ({s} : Finset (Fin M)) :=
    fun _ => ⟨((a₁ sMem).val + 1) % d, Nat.mod_lt _ hdPos⟩
  rw [Finset.sum_eq_single aTarget]
  · have h1 : (aTarget ⟨s, Finset.mem_singleton_self s⟩).val =
        ((a₁ ⟨s, Finset.mem_singleton_self s⟩).val + 1) % d := rfl
    rw [ite_eq_left_iff.mpr (fun hNot => False.elim (hNot h1)), star_one, one_mul]
    by_cases hEq : a₁ = a₂
    · subst hEq
      rw [ite_eq_left_iff.mpr (fun hNot => False.elim (hNot h1)),
        ite_eq_left_iff.mpr (fun hNot => False.elim (hNot rfl))]
    · have hNot2 : (aTarget ⟨s, Finset.mem_singleton_self s⟩).val ≠
          ((a₂ ⟨s, Finset.mem_singleton_self s⟩).val + 1) % d := by
        intro hM
        apply hEq; funext ⟨j, hj⟩
        have hjs : j = s := Finset.mem_singleton.mp hj
        subst hjs
        exact Fin.ext (add_one_mod_inj (a₁ sMem).isLt (a₂ sMem).isLt hM)
      rw [ite_eq_right_iff.mpr (fun hY => False.elim (hNot2 hY)),
        ite_eq_right_iff.mpr (fun hY => False.elim (hEq hY))]
  · intro a _ haNe
    have hNot : (a ⟨s, Finset.mem_singleton_self s⟩).val ≠
        ((a₁ ⟨s, Finset.mem_singleton_self s⟩).val + 1) % d := by
      intro hV; apply haNe; funext ⟨j, hj⟩
      have hjs : j = s := Finset.mem_singleton.mp hj
      subst hjs; exact Fin.ext hV
    rw [ite_eq_right_iff.mpr (fun hY => False.elim (hNot hY)), star_zero, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ aTarget))

private def blockSiteShift (d R : ℕ) (p : Fin R) :
    Matrix (QuditBasis d R) (QuditBasis d R) ℂ :=
  fun u₁ u₂ =>
    if (∀ i : Fin R, i ≠ p → u₁ i = u₂ i) ∧ (u₁ p).val = ((u₂ p).val + 1) % d then 1 else 0

private lemma blockSiteShift_unitary {d R : ℕ} (hd : 1 ≤ d) (p : Fin R) :
    (blockSiteShift d R p)ᴴ * (blockSiteShift d R p) = 1 := by
  have hdPos : 0 < d := by omega
  ext u₁ u₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockSiteShift, Matrix.one_apply]
  let uTarget : QuditBasis d R :=
    fun i => if i = p then ⟨((u₁ p).val + 1) % d, Nat.mod_lt _ hdPos⟩ else u₁ i
  rw [Finset.sum_eq_single uTarget]
  · have h1 : (∀ i : Fin R, i ≠ p → uTarget i = u₁ i) ∧ (uTarget p).val = ((u₁ p).val + 1) % d :=
      ⟨fun i hi => by simp [uTarget, hi], by simp [uTarget]⟩
    rw [ite_eq_left_iff.mpr (fun hNot => False.elim (hNot h1)), star_one, one_mul]
    by_cases hEq : u₁ = u₂
    · subst hEq
      rw [ite_eq_left_iff.mpr (fun hNot => False.elim (hNot h1)),
        ite_eq_left_iff.mpr (fun hNot => False.elim (hNot rfl))]
    · have hNot2 : ¬ ((∀ i : Fin R, i ≠ p → uTarget i = u₂ i) ∧
          (uTarget p).val = ((u₂ p).val + 1) % d) := by
        rintro ⟨hOut, hAtP⟩
        apply hEq; funext i
        by_cases hip : i = p
        · subst hip
          have hMod : ((u₁ i).val + 1) % d = ((u₂ i).val + 1) % d := by
            simpa [uTarget] using hAtP
          exact Fin.ext (add_one_mod_inj (u₁ i).isLt (u₂ i).isLt hMod)
        · have := hOut i hip
          simpa [uTarget, hip] using this
      rw [ite_eq_right_iff.mpr (fun hY => False.elim (hNot2 hY)),
        ite_eq_right_iff.mpr (fun hY => False.elim (hEq hY))]
  · intro u _ huNe
    have hNot : ¬ ((∀ i : Fin R, i ≠ p → u i = u₁ i) ∧ (u p).val = ((u₁ p).val + 1) % d) := by
      rintro ⟨hOut, hAtP⟩
      apply huNe; funext i
      by_cases hip : i = p
      · subst hip; exact Fin.ext (by simpa [uTarget] using hAtP)
      · simpa [uTarget, hip] using hOut i hip
    rw [ite_eq_right_iff.mpr (fun hY => False.elim (hNot hY)), star_zero, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ uTarget))

private lemma blockSiteShift_trace_eq_zero {d R : ℕ} (hd : 2 ≤ d) (p : Fin R) :
    Matrix.trace (blockSiteShift d R p) = 0 := by
  change (∑ u : QuditBasis d R, blockSiteShift d R p u u) = 0
  refine Finset.sum_eq_zero fun u _ => ?_
  dsimp only [blockSiteShift]
  have hNe : (u p).val ≠ ((u p).val + 1) % d := ne_add_one_mod hd (u p).isLt
  exact ite_eq_right_iff.mpr fun hY => False.elim (hNe hY.2)

private lemma trace_conj_of_mul_conjTranspose_one {L : Type*} [Fintype L] [DecidableEq L]
    {V : Matrix L L ℂ} (hV : V * Vᴴ = 1) (A : Matrix L L ℂ) :
    Matrix.trace (Vᴴ * A * V) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- **Obstruction 7b (Non-Expanding General-Unitary Bipartite EPR Ceiling)**:
For any local dimension `d ≥ 2`, block width `R ≥ 1`, **arbitrary non-stabilizer unitaries**
`V_u, V_v : Matrix (QuditBasis d R) (QuditBasis d R) ℂ` (`V_uᴴ * V_u = 1`, `V_u * V_uᴴ = 1`,
`V_vᴴ * V_v = 1`, `V_v * V_vᴴ = 1`), any unit-norm ancilla state `χ : β → ℂ`, and any weighted sum
`H = ∑ i ∈ I, (w i : ℂ) • h i` of `k₀`-`W`-local contractions (`0 ≼ h i ≼ 1`, `|(S i)| ≤ k₀`)
across the `R + R` physical qudits of `W_u × W_v` coupled arbitrarily to `β`, there exists a
unit-norm logical state `Ψ : QuditBasis d R × QuditBasis d R → ℂ` strictly orthogonal to
`eprVec (QuditBasis d R)` (`Kitaev.overlap (eprVec _) Ψ = 0`) whose physical energy exceeds that
of the encoded `R`-qudit EPR state by at most `(k₀ / (2 * R)) * (∑ i ∈ I, w i)`. -/
theorem nonexpanding_unitary_bipartite_epr_exists_le
    {d R k₀ : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    {β ι : Type*} [Fintype β] [DecidableEq β]
    (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (S : ι → Finset (Fin (R + R))) (hScard : ∀ i ∈ I, (S i).card ≤ k₀)
    (h : ι → Matrix (QuditBasis d (R + R) × β) (QuditBasis d (R + R) × β) ℂ)
    (h0 : ∀ i ∈ I, (h i).PosSemidef) (h1 : ∀ i ∈ I, (1 - h i).PosSemidef)
    (hAct : ∀ i ∈ I, ActsOnlyOnW (S i) (h i))
    (V_u V_v : Matrix (QuditBasis d R) (QuditBasis d R) ℂ)
    (hVu₁ : V_uᴴ * V_u = 1) (hVu₂ : V_u * V_uᴴ = 1)
    (hVv₁ : V_vᴴ * V_v = 1) (hVv₂ : V_v * V_vᴴ = 1)
    (χ : β → ℂ) (hχ : Kitaev.vectorNormSq χ = 1) :
    ∃ Ψ : QuditBasis d R × QuditBasis d R → ℂ,
      Kitaev.vectorNormSq Ψ = 1 ∧
      Kitaev.overlap (eprVec (QuditBasis d R)) Ψ = 0 ∧
      Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i) (bipartitePhysicalState V_u V_v χ Ψ) ≤
        Kitaev.energy (∑ i ∈ I, (w i : ℂ) • h i)
            (bipartitePhysicalState V_u V_v χ (eprVec (QuditBasis d R))) +
          ((k₀ : ℝ) / ((2 * R : ℕ) : ℝ)) * (∑ i ∈ I, w i) := by
  have hd₁ : 1 ≤ d := by omega
  have h2R : 1 ≤ R + R := by omega
  let _ : Nonempty (QuditBasis d R) := ⟨fun _ => ⟨0, by omega⟩⟩
  let Φ₀ := bipartitePhysicalState V_u V_v χ (eprVec (QuditBasis d R))
  have hNormΦ₀ : Kitaev.vectorNormSq Φ₀ = 1 := by
    dsimp only [Φ₀]
    rw [vectorNormSq_bipartitePhysicalState hVu₁ hVv₁ hχ, vectorNormSq_eprVec]
  obtain ⟨s, hsEnergy⟩ := local_unitary_family_min_energy_le
    (d := d) (M := R + R) (R := R + R) (k₀ := k₀)
    h2R I w hw S hScard h h0 h1 hAct
    (fun s : Fin (R + R) => ({s} : Finset (Fin (R + R))))
    (fun s₁ s₂ hne => Finset.disjoint_singleton.mpr hne)
    (fun s => singleSiteShiftLocal d s)
    (fun s => singleSiteShiftLocal_unitary hd₁ s)
    Φ₀
  have hdPos : 0 < d := by omega
  have hPrevModOf : ∀ w₁ : QuditBasis d (R + R),
      (((w₁ s).val + (d - 1)) % d + 1) % d = (w₁ s).val := by
    intro w₁
    have hw := (w₁ s).isLt
    calc
      (((w₁ s).val + (d - 1)) % d + 1) % d
        = ((w₁ s).val + (d - 1) + 1) % d := Nat.mod_add_mod _ _ _
      _ = ((w₁ s).val + d) % d := by congr 1; omega
      _ = (w₁ s).val % d := Nat.add_mod_right _ _
      _ = (w₁ s).val := Nat.mod_eq_of_lt hw
  have hLiftEval : ∀ (w₁ : QuditBasis d (R + R)) (b₁ : β),
      (liftOnQuditsW β ({s} : Finset (Fin (R + R))) (singleSiteShiftLocal d s) *ᵥ Φ₀) (w₁, b₁) =
        Φ₀ ((fun j => if j = s then ⟨((w₁ s).val + (d - 1)) % d, Nat.mod_lt _ hdPos⟩ else w₁ j),
          b₁) := by
    intro w₁ b₁
    let prevDigit : Fin d := ⟨((w₁ s).val + (d - 1)) % d, Nat.mod_lt _ hdPos⟩
    let wPrev : QuditBasis d (R + R) := fun j => if j = s then prevDigit else w₁ j
    change (liftOnQuditsW β ({s} : Finset (Fin (R + R))) (singleSiteShiftLocal d s) *ᵥ Φ₀) (w₁, b₁) =
      Φ₀ (wPrev, b₁)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftOnQuditsW,
      singleSiteShiftLocal, Finset.mem_singleton]
    rw [Finset.sum_eq_single wPrev]
    · rw [Finset.sum_eq_single b₁]
      · have hCond1 : b₁ = b₁ ∧ ∀ j, j ≠ s → w₁ j = wPrev j :=
          ⟨rfl, fun j hj => by simp [wPrev, hj]⟩
        have hCond2 : (w₁ s).val = ((wPrev s).val + 1) % d := by
          simpa [wPrev, prevDigit] using (hPrevModOf w₁).symm
        rw [ite_eq_left_iff.mpr (fun hN => False.elim (hN hCond1)),
          ite_eq_left_iff.mpr (fun hN => False.elim (hN hCond2)), one_mul]
      · intro b _ hb
        have hN : ¬ (b₁ = b ∧ ∀ j, j ≠ s → w₁ j = wPrev j) := fun hC => hb hC.1.symm
        rw [ite_eq_right_iff.mpr (fun hC => False.elim (hN hC)), zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ b₁))
    · intro x _ hxNe
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hC : b₁ = b ∧ ∀ j, j ≠ s → w₁ j = x j
      · have hNotS : (w₁ s).val ≠ ((x s).val + 1) % d := by
          intro hMod; apply hxNe; funext j
          by_cases hjs : j = s
          · subst hjs
            have hEqM : ((x j).val + 1) % d = (prevDigit.val + 1) % d :=
              hMod.symm.trans (hPrevModOf w₁).symm
            have hFinEq : x j = prevDigit :=
              Fin.ext (add_one_mod_inj (x j).isLt prevDigit.isLt hEqM)
            simpa [wPrev] using hFinEq
          · simpa [wPrev, hjs] using (hC.2 j hjs).symm
        rw [ite_eq_left_iff.mpr (fun hN => False.elim (hN hC)),
          ite_eq_right_iff.mpr (fun hY => False.elim (hNotS hY)), zero_mul]
      · rw [ite_eq_right_iff.mpr (fun hY => False.elim (hC hY)), zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ wPrev))
  by_cases hsLeft : s.val < R
  · let p : Fin R := ⟨s.val, hsLeft⟩
    let K_u : Matrix (QuditBasis d R) (QuditBasis d R) ℂ := V_uᴴ * blockSiteShift d R p * V_u
    let Ψ_s : QuditBasis d R × QuditBasis d R → ℂ :=
      ((K_u ⊗ₖ (1 : Matrix (QuditBasis d R) (QuditBasis d R) ℂ)) *ᵥ eprVec (QuditBasis d R))
    have hKuIso : K_uᴴ * K_u = 1 := by
      dsimp only [K_u]
      calc
        (V_uᴴ * blockSiteShift d R p * V_u)ᴴ * (V_uᴴ * blockSiteShift d R p * V_u)
          = V_uᴴ * (blockSiteShift d R p)ᴴ * (V_u * V_uᴴ) * blockSiteShift d R p * V_u := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = V_uᴴ * ((blockSiteShift d R p)ᴴ * blockSiteShift d R p) * V_u := by
              rw [hVu₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [blockSiteShift_unitary hd₁ p, Matrix.mul_one, hVu₁]
    have hOneIso : (1 : Matrix (QuditBasis d R) (QuditBasis d R) ℂ)ᴴ * 1 = 1 := by
      rw [Matrix.conjTranspose_one, Matrix.mul_one]
    have hNormΨ : Kitaev.vectorNormSq Ψ_s = 1 := by
      dsimp only [Ψ_s]
      rw [vectorNormSq_mulVec_of_isometry (kronecker_isometry hKuIso hOneIso), vectorNormSq_eprVec]
    have hOrthoΨ : Kitaev.overlap (eprVec (QuditBasis d R)) Ψ_s = 0 := by
      dsimp only [Ψ_s]
      rw [epr_leftMul_overlap, trace_conj_of_mul_conjTranspose_one hVu₂,
        blockSiteShift_trace_eq_zero hd p, mul_zero]
    have hStateEq :
        liftOnQuditsW β ({s} : Finset (Fin (R + R))) (singleSiteShiftLocal d s) *ᵥ Φ₀ =
          bipartitePhysicalState V_u V_v χ Ψ_s := by
      have hVuMul : V_u * K_u = blockSiteShift d R p * V_u := by
        dsimp only [K_u]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVu₂, Matrix.one_mul]
      have hKronMul :
          (V_u ⊗ₖ V_v) *ᵥ Ψ_s =
            ((blockSiteShift d R p ⊗ₖ (1 : Matrix (QuditBasis d R) (QuditBasis d R) ℂ)) *ᵥ
              ((V_u ⊗ₖ V_v) *ᵥ eprVec (QuditBasis d R))) := by
        dsimp only [Ψ_s]
        rw [kronecker_mulVec_mul, kronecker_mulVec_mul, hVuMul, Matrix.mul_one, Matrix.one_mul]
      funext ⟨w₁, b₁⟩
      rw [hLiftEval w₁ b₁]
      let prevDigit : Fin d := ⟨((w₁ s).val + (d - 1)) % d, Nat.mod_lt _ hdPos⟩
      let wPrev : QuditBasis d (R + R) := fun j => if j = s then prevDigit else w₁ j
      change Φ₀ (wPrev, b₁) = bipartitePhysicalState V_u V_v χ Ψ_s (w₁, b₁)
      simp only [Φ₀, bipartitePhysicalState, hKronMul]
      congr 1
      let uv₁ := (bipartiteQuditEquiv d R).symm w₁
      let uvPrev := (bipartiteQuditEquiv d R).symm wPrev
      change ((V_u ⊗ₖ V_v) *ᵥ eprVec (QuditBasis d R)) uvPrev =
        ((blockSiteShift d R p ⊗ₖ (1 : Matrix (QuditBasis d R) (QuditBasis d R) ℂ)) *ᵥ
          ((V_u ⊗ₖ V_v) *ᵥ eprVec (QuditBasis d R))) uv₁
      symm
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, blockSiteShift]
      have hVeq : uv₁.2 = uvPrev.2 := by
        funext i
        have hNe : (⟨R + i.val, by omega⟩ : Fin (R + R)) ≠ s := by
          intro hEqF; have := congrArg Fin.val hEqF; dsimp at this; omega
        simp [uv₁, uvPrev, bipartiteQuditEquiv, wPrev, hNe]
      rw [Finset.sum_eq_single uvPrev.1]
      · rw [Finset.sum_eq_single uvPrev.2]
        · have hUout : ∀ i : Fin R, i ≠ p → uv₁.1 i = uvPrev.1 i := by
            intro i hip
            have hNe : (⟨i.val, by omega⟩ : Fin (R + R)) ≠ s := by
              intro hEqF; exact hip (Fin.ext (congrArg Fin.val hEqF : i.val = s.val))
            simp [uv₁, uvPrev, bipartiteQuditEquiv, wPrev, hNe]
          have hUat : (uv₁.1 p).val = ((uvPrev.1 p).val + 1) % d := by
            have hEqS : (⟨p.val, by omega⟩ : Fin (R + R)) = s := Fin.ext rfl
            simpa [uv₁, uvPrev, bipartiteQuditEquiv, wPrev, prevDigit, hEqS] using (hPrevModOf w₁).symm
          rw [ite_eq_left_iff.mpr (fun hN => False.elim (hN ⟨hUout, hUat⟩)),
            ite_eq_left_iff.mpr (fun hN => False.elim (hN hVeq)), one_mul, one_mul]
        · intro v _ hvNe
          have hNv : uv₁.2 ≠ v := fun hEq => hvNe (hEq.symm.trans hVeq)
          rw [ite_eq_right_iff.mpr (fun hY => False.elim (hNv hY)), mul_zero, zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ uvPrev.2))
      · intro u _ huNe
        refine Finset.sum_eq_zero fun v _ => ?_
        have hNotU : ¬ ((∀ i : Fin R, i ≠ p → uv₁.1 i = u i) ∧
            (uv₁.1 p).val = ((u p).val + 1) % d) := by
          rintro ⟨hOut, hAt⟩
          apply huNe; funext i
          by_cases hip : i = p
          · subst hip
            have hEqS : (⟨p.val, by omega⟩ : Fin (R + R)) = s := Fin.ext rfl
            have h1 : (w₁ s).val = ((u p).val + 1) % d := by
              simpa [uv₁, bipartiteQuditEquiv, hEqS] using hAt
            have hEqM : ((u p).val + 1) % d = (prevDigit.val + 1) % d :=
              h1.symm.trans (hPrevModOf w₁).symm
            have hFinEq : u p = prevDigit :=
              Fin.ext (add_one_mod_inj (u p).isLt prevDigit.isLt hEqM)
            simpa [uvPrev, bipartiteQuditEquiv, wPrev, hEqS] using hFinEq
          · have hNe : (⟨i.val, by omega⟩ : Fin (R + R)) ≠ s := by
              intro hEqF; exact hip (Fin.ext (congrArg Fin.val hEqF : i.val = s.val))
            have hPrevI : uvPrev.1 i = uv₁.1 i := by
              simp [uv₁, uvPrev, bipartiteQuditEquiv, wPrev, hNe]
            exact (hOut i hip).symm.trans hPrevI.symm
        rw [ite_eq_right_iff.mpr (fun hY => False.elim (hNotU hY)), zero_mul, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ uvPrev.1))
    refine ⟨Ψ_s, hNormΨ, hOrthoΨ, ?_⟩
    rw [hStateEq, hNormΦ₀, mul_one] at hsEnergy
    have h2REq : ((R + R : ℕ) : ℝ) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
    simpa only [Φ₀, h2REq] using hsEnergy
  · let q : Fin R := ⟨s.val - R, by omega⟩
    let K_v : Matrix (QuditBasis d R) (QuditBasis d R) ℂ := V_vᴴ * blockSiteShift d R q * V_v
    let Ψ_s : QuditBasis d R × QuditBasis d R → ℂ :=
      (((1 : Matrix (QuditBasis d R) (QuditBasis d R) ℂ) ⊗ₖ K_v) *ᵥ eprVec (QuditBasis d R))
    have hKvIso : K_vᴴ * K_v = 1 := by
      dsimp only [K_v]
      calc
        (V_vᴴ * blockSiteShift d R q * V_v)ᴴ * (V_vᴴ * blockSiteShift d R q * V_v)
          = V_vᴴ * (blockSiteShift d R q)ᴴ * (V_v * V_vᴴ) * blockSiteShift d R q * V_v := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = V_vᴴ * ((blockSiteShift d R q)ᴴ * blockSiteShift d R q) * V_v := by
              rw [hVv₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [blockSiteShift_unitary hd₁ q, Matrix.mul_one, hVv₁]
    have hOneIso : (1 : Matrix (QuditBasis d R) (QuditBasis d R) ℂ)ᴴ * 1 = 1 := by
      rw [Matrix.conjTranspose_one, Matrix.mul_one]
    have hNormΨ : Kitaev.vectorNormSq Ψ_s = 1 := by
      dsimp only [Ψ_s]
      rw [vectorNormSq_mulVec_of_isometry (kronecker_isometry hOneIso hKvIso), vectorNormSq_eprVec]
    have hOrthoΨ : Kitaev.overlap (eprVec (QuditBasis d R)) Ψ_s = 0 := by
      dsimp only [Ψ_s]
      rw [epr_rightMul_overlap, trace_conj_of_mul_conjTranspose_one hVv₂,
        blockSiteShift_trace_eq_zero hd q, mul_zero]
    have hStateEq :
        liftOnQuditsW β ({s} : Finset (Fin (R + R))) (singleSiteShiftLocal d s) *ᵥ Φ₀ =
          bipartitePhysicalState V_u V_v χ Ψ_s := by
      have hVvMul : V_v * K_v = blockSiteShift d R q * V_v := by
        dsimp only [K_v]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVv₂, Matrix.one_mul]
      have hKronMul :
          (V_u ⊗ₖ V_v) *ᵥ Ψ_s =
            (((1 : Matrix (QuditBasis d R) (QuditBasis d R) ℂ) ⊗ₖ blockSiteShift d R q) *ᵥ
              ((V_u ⊗ₖ V_v) *ᵥ eprVec (QuditBasis d R))) := by
        dsimp only [Ψ_s]
        rw [kronecker_mulVec_mul, kronecker_mulVec_mul, hVvMul, Matrix.mul_one, Matrix.one_mul]
      funext ⟨w₁, b₁⟩
      rw [hLiftEval w₁ b₁]
      let prevDigit : Fin d := ⟨((w₁ s).val + (d - 1)) % d, Nat.mod_lt _ hdPos⟩
      let wPrev : QuditBasis d (R + R) := fun j => if j = s then prevDigit else w₁ j
      change Φ₀ (wPrev, b₁) = bipartitePhysicalState V_u V_v χ Ψ_s (w₁, b₁)
      simp only [Φ₀, bipartitePhysicalState, hKronMul]
      congr 1
      let uv₁ := (bipartiteQuditEquiv d R).symm w₁
      let uvPrev := (bipartiteQuditEquiv d R).symm wPrev
      change ((V_u ⊗ₖ V_v) *ᵥ eprVec (QuditBasis d R)) uvPrev =
        (((1 : Matrix (QuditBasis d R) (QuditBasis d R) ℂ) ⊗ₖ blockSiteShift d R q) *ᵥ
          ((V_u ⊗ₖ V_v) *ᵥ eprVec (QuditBasis d R))) uv₁
      symm
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, blockSiteShift]
      have hRqEq : (⟨R + q.val, by omega⟩ : Fin (R + R)) = s := by
        apply Fin.ext; dsimp [q]; omega
      have hUeq : uv₁.1 = uvPrev.1 := by
        funext i
        have hNe : (⟨i.val, by omega⟩ : Fin (R + R)) ≠ s := by
          intro hEqF; have := congrArg Fin.val hEqF; dsimp at this; omega
        simp [uv₁, uvPrev, bipartiteQuditEquiv, wPrev, hNe]
      rw [Finset.sum_eq_single uvPrev.1]
      · rw [Finset.sum_eq_single uvPrev.2]
        · have hVout : ∀ i : Fin R, i ≠ q → uv₁.2 i = uvPrev.2 i := by
            intro i hiq
            have hNe : (⟨R + i.val, by omega⟩ : Fin (R + R)) ≠ s := by
              intro hEqF; apply hiq; apply Fin.ext
              have := congrArg Fin.val hEqF; dsimp [q] at this ⊢; omega
            simp [uv₁, uvPrev, bipartiteQuditEquiv, wPrev, hNe]
          have hVat : (uv₁.2 q).val = ((uvPrev.2 q).val + 1) % d := by
            simpa [uv₁, uvPrev, bipartiteQuditEquiv, wPrev, prevDigit, hRqEq] using
              (hPrevModOf w₁).symm
          rw [ite_eq_left_iff.mpr (fun hN => False.elim (hN hUeq)),
            ite_eq_left_iff.mpr (fun hN => False.elim (hN ⟨hVout, hVat⟩)), one_mul, one_mul]
        · intro v _ hvNe
          have hNotV : ¬ ((∀ i : Fin R, i ≠ q → uv₁.2 i = v i) ∧
              (uv₁.2 q).val = ((v q).val + 1) % d) := by
            rintro ⟨hOut, hAt⟩
            apply hvNe; funext i
            by_cases hiq : i = q
            · subst hiq
              have h1 : (w₁ s).val = ((v q).val + 1) % d := by
                simpa [uv₁, bipartiteQuditEquiv, hRqEq] using hAt
              have hEqM : ((v q).val + 1) % d = (prevDigit.val + 1) % d :=
                h1.symm.trans (hPrevModOf w₁).symm
              have hFinEq : v q = prevDigit :=
                Fin.ext (add_one_mod_inj (v q).isLt prevDigit.isLt hEqM)
              simpa [uvPrev, bipartiteQuditEquiv, wPrev, hRqEq] using hFinEq
            · have hNe : (⟨R + i.val, by omega⟩ : Fin (R + R)) ≠ s := by
                intro hEqF; apply hiq; apply Fin.ext
                have := congrArg Fin.val hEqF; dsimp [q] at this ⊢; omega
              have hPrevI : uvPrev.2 i = uv₁.2 i := by
                simp [uv₁, uvPrev, bipartiteQuditEquiv, wPrev, hNe]
              exact (hOut i hiq).symm.trans hPrevI.symm
          rw [ite_eq_right_iff.mpr (fun hY => False.elim (hNotV hY)), mul_zero, zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ uvPrev.2))
      · intro u _ huNe
        refine Finset.sum_eq_zero fun v _ => ?_
        have hNu : uv₁.1 ≠ u := fun hEq => huNe (hEq.symm.trans hUeq)
        rw [ite_eq_right_iff.mpr (fun hY => False.elim (hNu hY)), zero_mul, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ uvPrev.1))
    refine ⟨Ψ_s, hNormΨ, hOrthoΨ, ?_⟩
    rw [hStateEq, hNormΦ₀, mul_one] at hsEnergy
    have h2REq : ((R + R : ℕ) : ℝ) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
    simpa only [Φ₀, h2REq] using hsEnergy

end TruthMines.Results.QuantumPCP
