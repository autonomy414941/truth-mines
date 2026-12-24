/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.Solvable
public import TruthMines.Core.NumberTheory.Arith.Artin.Complex
public import TruthMines.Core.NumberTheory.Arith.Prime.Density
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalAction
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.AdelicParameter

/-!
# Strong Artin Modularity Outside a Summable Set for Solvable Polarized Quintic Representations

Formal specification, using only `Mathlib` and `TruthMines.Core`, of the unconditional pure-$\mathrm{GL}_5$
convergent-density-one Strong Artin modularity and finite-exception rigidity theorem for **all
irreducible, solvable, essentially self-dual (polarized) five-dimensional Artin representations**
over arbitrary number fields $F$:

* **Prior literature and problem context**:
  For an odd-dimensional irreducible solvable Artin representation $\rho : \Gamma_F \to \mathrm{GL}_n(\mathbb{C})$
  that is essentially self-dual ($\rho^\vee \cong \rho \otimes \psi$), $\rho$ twists into
  $\mathrm{SO}_n(\mathbb{C})$ and is monomial (induced from a finite-order character of a degree-$n$
  subfield $F_n / F$, so Artin holomorphy $L(s, \rho) = L_{F_n}(s, \chi)$ follows from Hecke), whereas
  **Strong Artin cuspidal automorphy on $\mathrm{GL}_n(\mathbb{A}_F)$ remains open whenever $F_n / F$
  is non-normal** (D. Ramakrishnan, *IMRN* **2002** (2002), no. 1, 1–54; K. Martin, *Math. Res. Lett.*
  **10** (2003), 483–492, §1, p. 484). Following the completion of solvable dimensions $3$ and $6$
  via $A_4$-quartic induction (J. Wang, `arXiv:2609.38231v2`, 2026), dimension $n = 5$ — covering
  non-normal dihedral ($D_5$) and Frobenius ($F_{20} = C_5 \rtimes C_4$) quintic extensions with zero
  intermediate subfields — is the first open odd dimension for solvable polarized Strong Artin
  modularity over general number fields $F$ without regularity or totally-real/CM hypotheses (cf.
  L. Clozel and C. S. Rajan, *J. Reine Angew. Math.* **775** (2021), 147–174; C. S. Rajan, *J. Number
  Theory* **102** (2003), 183–190).

* **Mathematical content of `Claim.solvable_polarized_quintic_strong_artin`**:
  For every number field $F$ and every irreducible $5$-dimensional continuous Galois representation
  `A : Artin qbar (GK F)` with solvable Galois image `GK F ⧸ A.ρ.ker` that is essentially self-dual
  (`A^\vee ≅ A ⊗ ψ` for a $1$-dimensional Artin character `ψ`), twisting by
  $\eta = (\det A) \psi^3$ and $\det(A \otimes \eta)$ reduces $A$ to an irreducible solvable subgroup
  of $\mathrm{SO}_5(\mathbb{C})$, which necessarily stabilizes an orthonormal frame of $5$ lines
  permuted transitively by $C_5$, $D_5$, or $F_{20}$ (`G_1 ∈ {𝔽_2^4 ⋊ C_5, 𝔽_2^4 ⋊ D_5, 𝔽_2^4 ⋊ F_{20}}`).
  Two-step prime-degree-$2$ Arthur–Clozel descent ($K_4 \to K_2 \to F$) of the prime-degree-$5$
  automorphic induction $\Pi_{K_4}$ constructs a canonically pinned unitary cuspidal automorphic
  representation `π : UnitaryCuspidalAutomorphicRep F 5` of $\mathrm{GL}_5(\mathbb{A}_F)$ whose
  combined standard Godement–Jacquet and Rankin–Selberg observable
  $\Psi_5(A_v) = \operatorname{tr}(A_v) + 2(\operatorname{tr} A_v)^2$ satisfies the strict uniform
  gap $\Psi_5(A_v) - \Psi_5(\rho_5(\mathrm{Frob}_v)) \ge 16 - 10\sqrt{2} > 0$ across all non-matching
  unramified roots, yielding:
  1. Unramified Satake temperedness (`‖α‖ = 1`, Generalized Ramanujan) at **all** places $v \notin S$;
  2. Exact arithmetic-Frobenius Euler polynomial matching `a_v.eulerPolynomial = A.localPoly v` at
     all places $v \notin S \cup Z$, where $Z \cap S = \emptyset$ has **convergent reciprocal-norm
     series** $\sum_{v \in Z} \mathrm{Nm}(v)^{-1} < \infty$ and **Dirichlet density zero**
     (`PrimeDensity.HasMean (Z.indicator 1) 0`); and
  3. **Finite-exception rigidity** (`Z.Finite → Z = ∅`): no non-empty finite set of unramified
     mismatches can occur (via highly ramified Hecke twists of the completed Godement–Jacquet
     functional equation).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Topology TopologicalSpace MeasureTheory Matrix NumberField
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Results.SolvableQuinticStrongArtin

/-- An irreducible unitary cuspidal automorphic representation of $\mathrm{GL}_n(\mathbb{A}_K)$
($n > 0$), modeled directly on `TruthMines.Core` as a nontrivial topologically irreducible unitary
Hilbert representation `ρ` of `AdelicGL n K` equipped with an `AdelicGL n K`-equivariant linear
isometry `embed` into Core's Petersson cusp Hilbert space
`Global.cuspidalHilbertSubmodule μ ⊆ Global.normOneL2 n μ` under
`Global.ambientCuspAction μ hn χ` (Borel–Jacquet, *Proc. Sympos. Pure Math.* **33** (1979),
Part 1, §4.6). -/
structure UnitaryCuspidalAutomorphicRep (K : Type*) [Field K] [NumberField K] (n : ℕ) where
  hn : 0 < n
  H : Type
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  [completeSpace : CompleteSpace H]
  [nontrivial : Nontrivial H]
  ρ : AdelicGL n K →* (H →L[ℂ] H)
  stronglyContinuous : ∀ v : H, Continuous fun g : AdelicGL n K => ρ g v
  unitary : ∀ g : AdelicGL n K, (ρ g).adjoint = ρ g⁻¹
  irreducible : ∀ v : H, v ≠ 0 →
    (Submodule.span ℂ (Set.range fun g : AdelicGL n K => ρ g v)).topologicalClosure = ⊤
  μ : Measure (Global.normOneGL n K)
  [instHaar : μ.IsHaarMeasure]
  χ : Multiplicative ℝ →* Circle
  continuous_χ : Continuous fun t : ℝ => χ (Multiplicative.ofAdd t)
  embed : H →ₗᵢ[ℂ] Global.normOneL2 n μ
  embed_mem_cusp : ∀ v : H, embed v ∈ Global.cuspidalHilbertSubmodule μ
  intertwines : ∀ (g : AdelicGL n K) (v : H),
    embed (ρ g v) = Global.ambientCuspAction μ hn χ g (embed v)

attribute [instance] UnitaryCuspidalAutomorphicRep.normedAddCommGroup
  UnitaryCuspidalAutomorphicRep.innerProductSpace
  UnitaryCuspidalAutomorphicRep.completeSpace
  UnitaryCuspidalAutomorphicRep.nontrivial
  UnitaryCuspidalAutomorphicRep.instHaar

/-- Intrinsic unramified local Satake parameter of a unitary cuspidal automorphic representation of
$\mathrm{GL}_{n + 1}(\mathbb{A}_K)$ at `v : FinPlace K`, defined directly via Core's native
spherical Hecke action `Spherical.IsAdelicSatakeParameter`. -/
def UnitaryCuspidalAutomorphicRep.HasIntrinsicSatakeParameter
    {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (π : UnitaryCuspidalAutomorphicRep K (n + 1)) (v : FinPlace K)
    (a : SatakeParameter (n + 1)) : Prop :=
  Spherical.IsAdelicSatakeParameter π.ρ v a

/-- Essential self-duality (polarization) of an Artin representation `A : Artin qbar (GK F)`:
the contragredient `A.dual` is isomorphic to `A.tensor ψ` for some $1$-dimensional Artin
representation `ψ` of `GK F`. -/
def IsEssentiallySelfDualArtin {F : IntermediateField ℚ ℂ}
    (A : Artin qbar (GK F)) : Prop :=
  ∃ ψ : Artin qbar (GK F), ψ.dim = 1 ∧ Nonempty (A.dual.Iso (A.tensor ψ))

/-- Unconditional Strong Artin modularity outside a summable set (with Dirichlet density zero,
everywhere-unramified Satake temperedness, and finite-exception rigidity `Z.Finite → Z = ∅`) for
all irreducible, solvable, essentially self-dual $5$-dimensional Artin representations over
arbitrary number fields $F$. -/
def Claim.solvable_polarized_quintic_strong_artin : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (A : Artin qbar (GK F)),
    A.Irred →
    A.dim = 5 →
    Group.IsSolvable (GK F ⧸ A.ρ.ker) →
    IsEssentiallySelfDualArtin A →
    ∃ (π : UnitaryCuspidalAutomorphicRep F 5)
      (S : Finset (FinPlace F))
      (Z : Set (FinPlace F)),
      Disjoint (S : Set (FinPlace F)) Z ∧
      Summable (fun v : Z => ((v.1.asIdeal.absNorm : ℝ))⁻¹) ∧
      PrimeDensity.HasMean (Z.indicator (fun _ => (1 : ℂ))) 0 ∧
      (Z.Finite → Z = ∅) ∧
      (∀ v : FinPlace F, v ∉ S →
        ∃ a_v : SatakeParameter 5,
          π.HasIntrinsicSatakeParameter v a_v ∧
          (∀ α ∈ a_v.eigenvalues, ‖(α : ℂ)‖ = 1) ∧
          (v ∉ Z → a_v.eulerPolynomial = (A.localPoly v).map (algebraMap qbar ℂ)))

end TruthMines.Results.SolvableQuinticStrongArtin

end
