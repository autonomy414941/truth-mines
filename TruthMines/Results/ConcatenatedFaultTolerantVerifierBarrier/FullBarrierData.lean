module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.VerifierExtensions

/-! Internal full construction data. Not a public open-problem claim. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 3. Main Theorem Statement -/

/-- **Unified Quantitative Energy-Density and Spectral-Gap Barrier for Encoded `ABN24` CSS
Circuits Across All Concatenation Schedules `L(D)` (Including Matched-Rate `0 < α < 2κ - 1`):**

For every `C₀ > 0`, every `κ > 1 / 2`, and every injectivity schedule `0 < δ(D) ≤ C₀ · D^{-κ}`
(`D ≥ 1`), there exist constants `c_FT > 0`, `c_exp > 0`, and a depth cutoff `D₁ ≥ 36` such that:
- **(Matched-Rate Polylog Schedule Witness):** for every `0 < α < 2κ - 1` (e.g. `δ(D) = D^{-1}` and
  `0 < α < 1`), there exists an admissible schedule `L_α : ℕ → ℕ` and cutoff `D_α ≥ D₁` with
  `D^α ≤ 2^{6 L_α(D)}` and `400 δ(D)^2 D ≤ c_FT / 2^{6 L_α(D) + 4}` for all `D ≥ D_α`; and
- **(Uniform Level-Parameterized Barrier):** for **every** schedule `L : ℕ → ℕ` satisfying
  `1 ≤ L(D)` and `29 · L(D) + 6 < D` (`D ≥ D₁`), there exist ancilla counts `a D < 2 ^ D`, block
  counts `R D` and widths `M D = 2 ^ (6 * L D + 4)` (`R D * M D = 2 ^ D`), CSS code lengths
  `m D = 27 ^ (L D)`, exact two-sided CSS distances `dCode D = r D = 3 ^ (L D)` (with an explicit
  minimum-weight logical representative `xMin`), a shared-skeleton YES/NO `2`-qubit unitary CSS
  circuit family `verifierLayers`, `[[m D, 1, dCode D]]` CSS codes `code D`, disjoint wire
  embeddings `(blockWire D, dataWire D, witWire D, repWire D, accWire D)`, orthogonal YES ground
  states `(Ψgs_yes_acc D, Ψgs_yes_rej D)`, a `2^{R D · m D}`-indexed orthonormal NO ground-state
  family `Ψgs_no D`, and normalized NO excited states `Ψ_no D` satisfying for all `D ≥ D₁`:
1. **Exact Two-Sided Distance `3^{L(D)}`, Exact Term Count, and Populated-Witness Circuit Action:**
   `HasTwoSidedCSSDistance (code D) (3 ^ (L D))` together with a weight-`3^{L(D)}` logical
   representative `xMin`, `abnTermCount = a D + D * 2^(D - 1)`, wire-partitioning intra-block
   `2`-qubit unitaries identical on `true` and `false` outside `ℓMem + 2` (`ℓMem = 6 * L D + 1`),
   transversal non-Clifford (`¬ IsTwoQubitClifford`) witness coupling at `ℓMem + 1`, exact prefix
   `|+_L⟩` preparation (`0 .. ℓMem`), and exact suffix `|±_L(z_b)⟩` coherent decoding onto
   `accWire` and `repWire` across all populated witness basis states (`ℓMem + 3 .. D`).
2. **Orthogonal YES Magic States, `2^{R D · m D}`-Dimensional Orthonormal NO Ground Space, and
   Matched-Rate `(400 δ(D)^2 D)` / `(c_FT / M(D))` Adversarial NO Rejection:**
   - `Ψgs_yes_acc D` and `Ψgs_yes_rej D` are orthogonal zero-energy ground states of
     `abnHParent true`; `Ψgs_yes_acc D` is accepted (`< 1/20` on `accWire`,
     `≤ exp(-c_exp · 3^{L(D)} · log D)` on `repWire`) and `Ψgs_yes_rej D` is rejected (`> 9/10`).
   - On `inst = false`, `Ψgs_no D` provides `2^{R D · m D}` pairwise-orthogonal unit zero-energy
     ground states of `abnHParent false`; every unit vector in `ker(abnHParent false)` is rejected
     (`> 9/10`), **every** `(c_FT / M(D))`-noisy mixed state—and, whenever
     `400 δ(D)^2 D ≤ c_FT / M(D)`, **every** `(400 δ(D)^2 D)`-noisy mixed state matching `ABN24`
     Theorem 4.3—is rejected (`> 9/10` on both `accWire` and `repWire`, `traceDistance > 9/10`),
     and every unit vector in `ABN24PerBlockAdvSubspace` (`≤ (dCode D - 1) / 2` spacetime faults
     per block across arbitrary entangled witnesses) has exact rejection expectation `1`.
3. **Strict Kernel Orthogonality, Bulk Bell Law, and Quantitative Unnormalized & Term-Normalized
   `exp(-c_exp · L(D) · log D)` Collapse Under Both `abnHParent` and Per-Check Norm-`1` Rescalings:**
   `Ψ_no D` is strictly orthogonal to `ker(abnHParent false)` (and to `ker(abnRescaledHParent)`),
   obeys the exact i.i.d. bulk Bell distribution (`abnHLow ≤ (8 / 9)^τ` whenever
   `6 δ(D)^2 |A| ≤ τ`), flips `abnHOutSingleBit < 1/20` and
   `abnHOutBlockMaj ≤ exp(-c_exp · 3^{L(D)} · log D)`, and bounds both the unnormalized expectation
   (`≤ abnTermCount · exp(-c_exp · L(D) · log D)`) and the term-normalized energy density
   (`≤ exp(-c_exp · L(D) · log D)`) of `abnHParent false` and of every `IsKernelNormOneRescaled`
   parent Hamiltonian `abnRescaledHParent`. -/
def FullEncodedBarrierData : Prop :=
  ∀ (C₀ κ : ℝ), 0 < C₀ → (1 / 2 : ℝ) < κ →
    ∀ (δ : ℕ → ℝ),
      (∀ D : ℕ, 1 ≤ D → 0 < δ D ∧ δ D ≤ C₀ * (D : ℝ) ^ (-κ)) →
      ∃ (c_FT c_exp : ℝ) (D₁ : ℕ),
        0 < c_FT ∧ 0 < c_exp ∧ 36 ≤ D₁ ∧
        (∀ α : ℝ, 0 < α → α < 2 * κ - 1 →
          ∃ (L_α : ℕ → ℕ) (D_α : ℕ),
            D₁ ≤ D_α ∧
            (∀ D : ℕ, D₁ ≤ D → 1 ≤ L_α D ∧ 29 * L_α D + 6 < D) ∧
            ∀ D : ℕ, D_α ≤ D →
              (D : ℝ) ^ α ≤ ((2 ^ (6 * L_α D) : ℕ) : ℝ) ∧
              ((2 ^ (6 * L_α D + 4) : ℕ) : ℝ) ≤ 1024 * (D : ℝ) ^ α ∧
              400 * (δ D) ^ 2 * (D : ℝ) ≤ c_FT / ((2 ^ (6 * L_α D + 4) : ℕ) : ℝ)) ∧
        ∀ (L : ℕ → ℕ),
          (∀ D : ℕ, D₁ ≤ D → 1 ≤ L D ∧ 29 * L D + 6 < D) →
          ∃ (a R M m r dCode : ℕ → ℕ)
            (verifierLayers : Bool → ∀ D : ℕ, Fin D → List (ABNTwoQubitGate (2 ^ D)))
            (code : ∀ D : ℕ, CSSOneLogicalCode (m D))
            (blockWire : ∀ D : ℕ, Fin (R D) → Fin (M D) → Fin (2 ^ D))
            (dataWire witWire : ∀ D : ℕ, Fin (R D) → Fin (m D) → Fin (2 ^ D))
            (repWire : ∀ D : ℕ, Fin (R D) → Fin (r D) → Fin (2 ^ D))
            (accWire : ∀ D : ℕ, Fin (R D) → Fin (2 ^ D))
            (Ψgs_yes_acc Ψgs_yes_rej Ψ_no : ∀ D : ℕ, ABNVec (2 ^ D) D)
            (Ψgs_no : ∀ D : ℕ, (Fin (R D) → Qubits (Fin (m D))) → ABNVec (2 ^ D) D),
            ∀ D : ℕ, D₁ ≤ D →
              ∃ (hD : 0 < D) (hℓMem : (6 * L D + 1) + 3 < D) (hΨ_no : IsUnitVec (Ψ_no D)),
                let ℓMem : Fin D :=
                  ⟨6 * L D + 1, Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hℓMem⟩
                M D = 2 ^ (6 * L D + 4) ∧
                R D * M D = 2 ^ D ∧
                0 < R D ∧
                m D = 27 ^ (L D) ∧
                r D = 3 ^ (L D) ∧
                dCode D = 3 ^ (L D) ∧
                a D < 2 ^ D ∧
                2 ^ D - a D = R D * m D ∧
                abnTermCount (a D) (verifierLayers false D) = a D + D * 2 ^ (D - 1) ∧
                HasTwoSidedCSSDistance (code D) (dCode D) ∧
                (∃ xMin : Qubits (Fin (m D)),
                  (∀ v ∈ (code D).CZperp, mod2Dot xMin v = 0) ∧
                  xMin ∉ (code D).CXperp ∧
                  hammingWeight xMin = dCode D) ∧
                Function.Bijective (Function.uncurry (blockWire D)) ∧
                Function.Injective (Function.uncurry (dataWire D)) ∧
                Function.Injective (Function.uncurry (witWire D)) ∧
                Function.Injective (Function.uncurry (repWire D)) ∧
                Function.Injective (accWire D) ∧
                (∀ (b : Fin (R D)) (i : Fin (m D)),
                  (dataWire D b i).1 < a D ∧ ∃ w : Fin (M D), dataWire D b i = blockWire D b w) ∧
                (∀ (b : Fin (R D)) (i : Fin (m D)),
                  a D ≤ (witWire D b i).1 ∧ ∃ w : Fin (M D), witWire D b i = blockWire D b w) ∧
                (∀ (b : Fin (R D)) (i : Fin (r D)),
                  (repWire D b i).1 < a D ∧ ∃ w : Fin (M D), repWire D b i = blockWire D b w) ∧
                (∀ b : Fin (R D),
                  (accWire D b).1 < a D ∧ ∃ w : Fin (M D), accWire D b = blockWire D b w) ∧
                (∀ (b : Fin (R D)) (i : Fin (m D)) (j : Fin (r D)),
                  dataWire D b i ≠ repWire D b j) ∧
                (∀ (inst : Bool) (ℓ : Fin D), IsWirePartitionLayer (verifierLayers inst D ℓ)) ∧
                (∀ (inst : Bool) (ℓ : Fin D),
                  ∀ g ∈ verifierLayers inst D ℓ,
                    ∃ (b : Fin (R D)) (w₁ w₂ : Fin (M D)),
                      g.j₁ = blockWire D b w₁ ∧ g.j₂ = blockWire D b w₂) ∧
                (∀ ℓ : Fin D, ℓ.1 ≠ ℓMem.1 + 2 →
                  verifierLayers true D ℓ = verifierLayers false D ℓ) ∧
                (∀ g ∈ verifierLayers false D ℓMem, g.U = 1) ∧
                (∀ (inst : Bool),
                  ∀ g ∈ verifierLayers inst D ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩, g.U = 1) ∧
                (∀ (b : Fin (R D)) (i : Fin (m D)),
                  ∃ g ∈ verifierLayers false D
                      ⟨ℓMem.1 + 1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hℓMem)⟩,
                    ((g.j₁ = dataWire D b i ∧ g.j₂ = witWire D b i) ∨
                     (g.j₁ = witWire D b i ∧ g.j₂ = dataWire D b i)) ∧
                    ¬ IsTwoQubitClifford g.U) ∧
                (∀ witVec : Fin (R D) → (Qubits (Fin (m D)) → ℂ),
                  abnCircuitRangeApply (verifierLayers false D) 0 ℓMem.1
                      (embedBlockDataWitnessState (dataWire D) (witWire D)
                        (fun _ => abnBasisKet 0) witVec) =
                    embedBlockDataWitnessState (dataWire D) (witWire D)
                      (fun _ => cssLogicalPhase (code D) 0) witVec) ∧
                (∀ (z : Fin (R D) → Fin 2) (witBasis : Fin (R D) → Qubits (Fin (m D))),
                  ∃ y : ABNOut (2 ^ D),
                    abnCircuitRangeApply (verifierLayers false D) (ℓMem.1 + 3) (D - (ℓMem.1 + 3))
                        (embedBlockDataWitnessState (dataWire D) (witWire D)
                          (fun b => cssLogicalPhase (code D) (z b))
                          (fun b w => if w = witBasis b then 1 else 0)) =
                      abnBasisKet y ∧
                    (∀ b : Fin (R D), y (accWire D b) = z b) ∧
                    (∀ (b : Fin (R D)) (i : Fin (r D)), y (repWire D b i) = z b) ∧
                    (∀ (b : Fin (R D)) (i : Fin (m D)), y (witWire D b i) = witBasis b i)) ∧
                (∀ inst : Bool,
                  (abnHParent hD (a D) (verifierLayers inst D) (δ D))ᴴ =
                    abnHParent hD (a D) (verifierLayers inst D) (δ D) ∧
                  ∀ Φ : ABNVec (2 ^ D) D,
                    0 ≤ expVal (abnHParent hD (a D) (verifierLayers inst D) (δ D)) Φ) ∧
                IsUnitVec (Ψgs_yes_acc D) ∧
                IsUnitVec (Ψgs_yes_rej D) ∧
                star (Ψgs_yes_acc D) ⬝ᵥ (Ψgs_yes_rej D) = 0 ∧
                expVal (abnHParent hD (a D) (verifierLayers true D) (δ D))
                  (Ψgs_yes_acc D) = 0 ∧
                expVal (abnHParent hD (a D) (verifierLayers true D) (δ D))
                  (Ψgs_yes_rej D) = 0 ∧
                expVal (abnHOutSingleBit (accWire D)) (Ψgs_yes_acc D) < (1 / 20 : ℝ) ∧
                expVal (abnHOutBlockMaj (repWire D)) (Ψgs_yes_acc D) ≤
                  Real.exp (-c_exp * ((3 ^ (L D) : ℕ) : ℝ) * Real.log (D : ℝ)) ∧
                (9 / 10 : ℝ) < expVal (abnHOutSingleBit (accWire D)) (Ψgs_yes_rej D) ∧
                (9 / 10 : ℝ) < expVal (abnHOutBlockMaj (repWire D)) (Ψgs_yes_rej D) ∧
                (∀ w : Fin (R D) → Qubits (Fin (m D)),
                  IsUnitVec (Ψgs_no D w) ∧
                  expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) (Ψgs_no D w) = 0) ∧
                (∀ w₁ w₂ : Fin (R D) → Qubits (Fin (m D)),
                  w₁ ≠ w₂ → star (Ψgs_no D w₁) ⬝ᵥ (Ψgs_no D w₂) = 0) ∧
                (∀ Φ : ABNVec (2 ^ D) D,
                  IsUnitVec Φ →
                  expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) Φ = 0 →
                  (9 / 10 : ℝ) < expVal (abnHOutSingleBit (accWire D)) Φ ∧
                  (9 / 10 : ℝ) < expVal (abnHOutBlockMaj (repWire D)) Φ) ∧
                (∀ Φ : ABNVec (2 ^ D) D,
                  expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) Φ = 0 →
                  star Φ ⬝ᵥ Ψ_no D = 0) ∧
                (∀ (A : Finset (Fin D × Fin (2 ^ D))) (P : A → ABNBellLabel),
                  expVal (abnRegionBellProj A P) (Ψ_no D) =
                    ((δ D) ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
                      (1 + 3 * (δ D) ^ 2) ^ A.card ∧
                  expVal (abnRegionBellProj A P) (Ψgs_yes_acc D) =
                    ((δ D) ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
                      (1 + 3 * (δ D) ^ 2) ^ A.card) ∧
                (∀ (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ),
                  expVal (abnHLow regions τ) (Ψ_no D) =
                    expVal (abnHLow regions τ) (Ψgs_yes_acc D) ∧
                  ((∀ A ∈ regions, 6 * (δ D) ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) →
                    0 ≤ expVal (abnHLow regions τ) (Ψ_no D) ∧
                    expVal (abnHLow regions τ) (Ψ_no D) ≤ (8 / 9 : ℝ) ^ τ)) ∧
                (∀ ρ : DensityMatrix (ABNOut (2 ^ D)),
                  IsABN24NoisyMixed (verifierLayers false D) (a D)
                    (c_FT / (M D : ℝ)) ρ →
                  (9 / 10 : ℝ) < matExpVal (abnOutSingleBitReject (accWire D)) ρ ∧
                  (9 / 10 : ℝ) < matExpVal (abnOutBlockMajReject (repWire D)) ρ ∧
                  (9 / 10 : ℝ) < traceDistance (abnOutputState hΨ_no) ρ) ∧
                (400 * (δ D) ^ 2 * (D : ℝ) ≤ c_FT / (M D : ℝ) →
                  ∀ ρ : DensityMatrix (ABNOut (2 ^ D)),
                    IsABN24NoisyMixed (verifierLayers false D) (a D)
                      (400 * (δ D) ^ 2 * (D : ℝ)) ρ →
                    (9 / 10 : ℝ) < matExpVal (abnOutSingleBitReject (accWire D)) ρ ∧
                    (9 / 10 : ℝ) < matExpVal (abnOutBlockMajReject (repWire D)) ρ ∧
                    (9 / 10 : ℝ) < traceDistance (abnOutputState hΨ_no) ρ) ∧
                (∀ v : ABNOut (2 ^ D) → ℂ,
                  IsUnitVec v →
                  v ∈ ABN24PerBlockAdvSubspace (verifierLayers false D) (a D) (blockWire D)
                    ((dCode D - 1) / 2) →
                  expVal (abnOutBlockMajReject (repWire D)) v = 1) ∧
                expVal (abnHOutSingleBit (accWire D)) (Ψ_no D) < (1 / 20 : ℝ) ∧
                expVal (abnHOutBlockMaj (repWire D)) (Ψ_no D) ≤
                  Real.exp (-c_exp * ((3 ^ (L D) : ℕ) : ℝ) * Real.log (D : ℝ)) ∧
                expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) (Ψ_no D) ≤
                  (abnTermCount (a D) (verifierLayers false D) : ℝ) *
                    Real.exp (-c_exp * (L D : ℝ) * Real.log (D : ℝ)) ∧
                expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) (Ψ_no D) /
                  (abnTermCount (a D) (verifierLayers false D) : ℝ) ≤
                  Real.exp (-c_exp * (L D : ℝ) * Real.log (D : ℝ)) ∧
                (∀ (hInResc : Fin (2 ^ D) → ABNMat (2 ^ D) D)
                   (hGateResc : Fin D → ABNTwoQubitGate (2 ^ D) → ABNMat (2 ^ D) D),
                  (∀ j : Fin (2 ^ D), j.1 < a D →
                    IsKernelNormOneRescaled (abnSingleInTerm hD j (δ D)) (hInResc j)) →
                  (∀ (ℓ : Fin D) (g : ABNTwoQubitGate (2 ^ D)),
                    g ∈ verifierLayers false D ℓ →
                    IsKernelNormOneRescaled (abnGatePropTerm ℓ g (δ D)) (hGateResc ℓ g)) →
                  (∀ Φ : ABNVec (2 ^ D) D,
                    expVal
                      (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc) Φ = 0 →
                    star Φ ⬝ᵥ Ψ_no D = 0) ∧
                  0 ≤ expVal
                    (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc)
                    (Ψ_no D) ∧
                  expVal
                    (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc)
                    (Ψ_no D) ≤
                    (abnTermCount (a D) (verifierLayers false D) : ℝ) *
                      Real.exp (-c_exp * (L D : ℝ) * Real.log (D : ℝ)) ∧
                  expVal
                    (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc)
                    (Ψ_no D) /
                    (abnTermCount (a D) (verifierLayers false D) : ℝ) ≤
                    Real.exp (-c_exp * (L D : ℝ) * Real.log (D : ℝ)))

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
