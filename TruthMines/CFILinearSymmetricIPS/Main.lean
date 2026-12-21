module

public import TruthMines.CFILinearSymmetricIPS.Defs
import TruthMines.CFILinearSymmetricIPS.Circuit

/-!
# Linear-Size Symmetric Linear IPS Refutations of the CFI Equations

Main theorem resolving the open question of Dawar, Grädel, Kullmann, and Pago
(*Symmetric Proofs in the Ideal Proof System*, MFCS 2025, LIPIcs vol. 345, pp. 40:1–40:18,
Definition 14, Theorem 16, and Sections 1, 6.1, and 7, pp. 40:3–40:4, 40:13–40:16; full version
`arXiv:2504.16820`, pp. XX:3–XX:4, XX:13–XX:16):

For every finite `3`-regular simple graph `G = (V, E)` and every distinguished vertex
`u ∈ V`, the unsatisfiable Cai–Fürer–Immerman equation system `F_CFI(G, u, 1)` over `𝔽₂`
admits a `Γ(G)`-symmetric `y`-linear Ideal Proof System refutation (`Γ(G)-sym-IPS_LIN`)
of linear gate size `|C| ≤ 55 |V|`, improving Theorem 16's `O(2^{|E|})` bound to `O(|V|)`
and ruling out an exponential separation between `sym-IPS` and `sym-IPS_LIN` on the CFI
equations.
-/

@[expose] public section

namespace TruthMines.CFILinearSymmetricIPS

/-- **Main Theorem (Resolving the CFI `sym-IPS_LIN` Open Question of Dawar–Grädel–Kullmann–Pago,
MFCS 2025):**
For every finite `3`-regular simple graph `G` on vertex set `V` and every distinguished
vertex `u ∈ V`, the unsatisfiable Cai–Fürer–Immerman equation system `F_CFI(G, u, 1)` over
`𝔽₂` admits a `Γ(G)`-symmetric `y`-linear Ideal Proof System refutation of size at most
`55 |V|`. -/
theorem cfi_linear_sym_ips_refutation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (u : V) :
    ∃ C : AlgebraicCircuit (CFIVar G ⊕ CFIAxiomIdx G) (ZMod 2),
      IsSymLinearIPSRefutation (cfiAxiom G u 1)
        (cfiActVar (G := G)) (cfiActAxiom (G := G)) C ∧
      C.size ≤ 55 * Fintype.card V :=
  exists_cfi_linear_sym_ips_refutation G hreg u

-- Non-vacuity check on `K₄`: `(⊤ : SimpleGraph (Fin 4))` satisfies the `3`-regularity hypothesis.
example :
    ∃ C : AlgebraicCircuit
        (CFIVar (⊤ : SimpleGraph (Fin 4)) ⊕ CFIAxiomIdx (⊤ : SimpleGraph (Fin 4))) (ZMod 2),
      IsSymLinearIPSRefutation (cfiAxiom (⊤ : SimpleGraph (Fin 4)) 0 1)
        (cfiActVar (G := (⊤ : SimpleGraph (Fin 4))))
        (cfiActAxiom (G := (⊤ : SimpleGraph (Fin 4)))) C ∧
      C.size ≤ 220 := by
  have hreg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := fun v => by simp
  obtain ⟨C, hC, hsize⟩ := cfi_linear_sym_ips_refutation (⊤ : SimpleGraph (Fin 4)) hreg 0
  exact ⟨C, hC, by simpa using hsize⟩

end TruthMines.CFILinearSymmetricIPS
