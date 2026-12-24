module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular
public import TruthMines.Core.NumberTheory.Automorphic.MirabolicSubgroup
public import TruthMines.Core.NumberTheory.Automorphic.ParabolicPattern

/-!
# Pointwise Plancherel Energy Ratio and `L¹`-Descent No-Go Theorems for Jacquet–Liu's Half-Rank Converse Operator `S(n)`

In *A remark on a converse theorem of Cogdell and Piatetski-Shapiro* (*J. Reine Angew. Math.*
**760** (2020), 195–212, Theorem 2.4; distinct from the *p*-adic local converse papers of
Jacquet–Liu, *Amer. J. Math.* **140** (2018), 1399–1422, and Chai, *Invent. Math.* **218** (2019),
711–775), Hervé Jacquet and Baiying Liu analyze the twisted Rankin–Selberg projection identities
`ℰ(n, m)` (`0 ≤ m ≤ n - 2`) of Cogdell and Piatetski-Shapiro (*Publ. Math. IHÉS* **79** (1994),
157–214; *J. Reine Angew. Math.* **507** (1999), 165–188). Forming the mirabolic and first-column
Whittaker sums `U_ξ` (over `U_n \ P_n`) and `V_ξ` (over `U_n \ R_n`), whose difference `U_ξ - V_ξ`
is left-invariant under the `(1, n - 2, 1)` standard parabolic subgroup `S_n`, Jacquet and Liu prove
that for every `n > 3` the system `⋀_{m=0}^{n-3} ℰ(n, m)` collapses to the single center-unipotent
vanishing condition

`S(n) : ∫_{F \ 𝔸_F} (U_ξ - V_ξ)((I_n + z E_{1, n}) g) dz = 0` (`∀ g, ξ`).

While the global half-rank (`⌊n / 2⌋`) converse problem is known for `n ≤ 4` and remains open for
`n ≥ 5`, at `n = 5` (`⌊5 / 2⌋ = 2 = n - 3`) and `n = 6` (`⌊6 / 2⌋ = 3 = n - 3`) all half-rank
projection identities `⋀_{m=0}^{⌊n/2⌋} ℰ(n, m)` are logically equivalent to `S(n)` alone.

This package does **not** prove or refute Jacquet's global half-rank converse conjecture. Instead,
it establishes exact representation-theoretic Plancherel identities and quantitative `L¹` /
total-variation divergence no-go theorems for the Jacquet–Liu operators `U`, `V`, `U - V`, and the
`S(n)` center-unipotent average `F₀` on generic and Harish-Chandra cuspidal Whittaker models of
`GL_n(F)` over finite fields `F = 𝔽_q` (cf. Chufeng Nien, *Amer. J. Math.* **136** (2014), 653–674;
S. I. Gelfand, *Mat. Sb.* **83(125)** (1970), 481–506) and their depth-zero inflations to `GL_n(𝒪)`
over arbitrary local rings `𝒪` with finite residue field:

1. `Claim.plancherel_energy_ratio`: For every finite field `F` of size `q`, every `n ≥ 4`, every
   nontrivial `ψ : AddChar F ℂˣ`, every `ω₁ ω₂ : Fˣ →* ℂˣ`, and **every** nonzero `GL_n(F)`-invariant
   subrepresentation `V₁ ≤ 𝒲(GL_n(F), ψ; ω₁)`, the Hilbert–Schmidt energy ratio of `F₀` to `U - V`
   summed across any orthogonal decomposition of `𝒲(GL_n(F), ψ⁻¹; ω₂)` is strictly independent of
   `V₁` and equals `(q^(n - 3) - 1) / (q^(n - 2) - 1)` when `ω₂ = ω₁⁻¹`, and
   `(q^(n - 2) - 1) / (q^(n - 1) - 1)` when `ω₂ ≠ ω₁⁻¹`.
2. `Claim.pi1_dependent_l1_divergence_nogo`: Even allowing coefficients and bilateral `GL_n(F)`
   translates tailored arbitrarily to a fixed nonzero generic subrepresentation `V₁`, any finite
   linear identity recovering `U - V` from `F₀` across `V₁ × 𝒲(GL_n(F), ψ⁻¹; ω₁⁻¹)` must have
   `L¹` / total-variation norm at least `√((q^(n - 2) - 1) / (q^(n - 3) - 1)) > √q`; furthermore,
   on every pair `(V₁, V₂)` of irreducible Harish-Chandra cuspidal subrepresentations, `V₁` has
   dimension `∏_{j=1}^{n-1} (q^j - 1)` and the mirabolic `S(n)` average `F₀^U` retains strictly
   `(q^(n - 2) - 1) / (q^(n - 1) - 1) < 1 / q` of the Hilbert–Schmidt energy of `U`.
3. `Claim.single_sn_invariant_forgetting_refutation`: For every finite field `F`, every `n ≥ 5`,
   every nontrivial `ψ`, and every `ω₁`, forgetting the paired `U_ξ - V_ξ` structure leaves a
   nonzero two-place matrix-coefficient function `f : GL_n(F) × GL_n(F) → ℂ` that is diagonally
   left-invariant under the full `(1, n - 2, 1)` parabolic subgroup `S_n(F)`, satisfies `S(n)`, and
   vanishes under all mirabolic step Fourier projections `ℙ^n_m` for `0 ≤ m ≤ ⌊n / 2⌋` (indeed up to
   `m ≤ n - 2`).
4. `Claim.depth_zero_local_ring_l1_nogo`: Over any local commutative ring `𝒪` with finite residue
   field `k` of size `q`, inflating along `GL_n(𝒪) → GL_n(k)` transfers the exact `L¹` lower bound
   `√((q^(n - 2) - 1) / (q^(n - 3) - 1)) > √q` to depth-zero (`ker(GL_n(𝒪) → GL_n(k))`-invariant)
   generic representations of `GL_n(𝒪)`.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Classical
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic

namespace TruthMines.Results.HalfRankConversePlancherel

/-- A matrix lies in the first-column mirabolic condition (`R_n(R)` in Jacquet–Liu 2020, §2.1) if
every minimal-index column coincides with the corresponding column of the identity matrix (vacuous
for `n = 0`, and fixing column `0` to `e₀` for `n ≥ 1`). -/
def IsFirstColMirabolicMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ ⦃j : Fin n⦄, (∀ k : Fin n, j ≤ k) → ∀ i : Fin n,
    A i j = (1 : Matrix (Fin n) (Fin n) R) i j

/-- The first-column mirabolic subgroup `R_n(R) ≤ GL_n(R)` of invertible matrices whose first column
coincides with the first column of `1`. -/
def firstColMirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (Gn n R) where
  carrier := {g | IsFirstColMirabolicMatrix g.val}
  one_mem' := fun _ _ _ => rfl
  mul_mem' {a b} ha hb := by
    intro j hj i
    rw [Units.val_mul, Matrix.mul_apply]
    have hcol : ∀ k : Fin n, a.val i k * b.val k j = a.val i k * (1 : Matrix (Fin n) (Fin n) R) k j :=
      fun k => by rw [hb hj k]
    simp_rw [hcol, ← Matrix.mul_apply, Matrix.mul_one]
    exact ha hj i
  inv_mem' {g} hg := by
    intro j hj i
    have h1 : ((g⁻¹).val * (1 : Matrix (Fin n) (Fin n) R)) i j = (g⁻¹).val i j := by
      rw [Matrix.mul_one]
    rw [← h1, Matrix.mul_apply]
    have hcol : ∀ k : Fin n,
        (g⁻¹).val i k * (1 : Matrix (Fin n) (Fin n) R) k j = (g⁻¹).val i k * g.val k j :=
      fun k => by rw [hg hj k]
    simp_rw [hcol, ← Matrix.mul_apply]
    exact congrFun (congrFun g.inv_val i) j

/-- Jacquet–Liu's standard `(1, n - 2, 1)` parabolic subgroup `S_n(R) ≤ GL_n(R)` (Jacquet–Liu 2020,
§2.1, p. 196): invertible matrices stabilizing both the first standard basis line `R · e₀`
(`Z_n(R) · R_n(R)`) and the last standard dual line `e_{n-1}ᵀ · R` (`Z_n(R) · P_n(R)`). -/
def jacquetLiuParabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (Gn n R) :=
  ((Gn.scalar n).range ⊔ firstColMirabolicSubgroup n R) ⊓
    ((Gn.scalar n).range ⊔ mirabolicSubgroup n R)

/-- Center element `I_n + z E_{0, n-1}` of the maximal upper unipotent subgroup `U_n(R)` (`n ≥ 2`),
over which Jacquet–Liu's condition `S(n)` integrates. -/
def unipotentCenterElem {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (z : R) : Gn n R where
  val := 1 + Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ z
  inv := 1 + Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (-z)
  val_inv := by
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [add_mul, one_mul, mul_add, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hne, add_zero, add_assoc,
      ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [add_mul, one_mul, mul_add, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hne, add_zero, add_assoc,
      ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]

/-- Block step function defining Jacquet–Liu's unipotent radical `Y_{n, m} ≤ U_n` of the standard
`(n - m - 1, 1, …, 1)` parabolic subgroup (`0 ≤ m ≤ n - 2`; `Y_{n, 0} = N_{n-1, 1}` and
`Y_{n, n-2} = U_n`). -/
def mirabolicStepBlockFn (n m : ℕ) (i : Fin n) : ℕ :=
  if i.val < n - 1 - m then 0 else i.val - (n - 2 - m)

/-- Root pattern of Jacquet–Liu's unipotent subgroup `Y_{n, m} ≤ U_n`. -/
def mirabolicStepPattern (n m : ℕ) : Pattern n :=
  Pattern.ofLT (mirabolicStepBlockFn n m)

/-- Inclusion of `Y_{n, m}(R) = (mirabolicStepPattern n m).grp R` into `U_n(R) = Gn.N n R`. -/
def mirabolicStepInclusion {n m : ℕ} (R : Type*) [CommRing R] :
    (mirabolicStepPattern n m).grp R →* Gn.N n R :=
  Subgroup.inclusion fun g hg i j hij =>
    hg fun hlt => by
      change mirabolicStepBlockFn n m i < mirabolicStepBlockFn n m j at hlt
      dsimp [mirabolicStepBlockFn] at hlt
      have hij_lt : ¬ i < j := hij
      have hij_val : j.val ≤ i.val := Nat.le_of_not_lt fun h => hij_lt (Fin.lt_def.mpr h)
      split_ifs at hlt <;> omega

/-- Standard generic Whittaker character `ψ_{U_n}(u) = ψ(∑_{i=0}^{n-2} u_{i, i+1})` on `Gn.N n R`. -/
def whittakerChar {n : ℕ} {R : Type*} [CommRing R] (ψ : AddChar R ℂˣ) : Gn.N n R →* ℂˣ where
  toFun u := ψ (∑ i : Fin (n - 1), u.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
  map_one' := by
    have h0 : (∑ i : Fin (n - 1), (1 : Gn.N n R).val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      change (1 : Matrix (Fin n) (Fin n) R) ⟨i.val, _⟩ ⟨i.val + 1, _⟩ = 0
      exact Matrix.one_apply_ne fun h => by
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
    rw [h0, AddChar.map_zero_eq_one]
  map_mul' u v := by
    have hm :
        (∑ i : Fin (n - 1), (u * v).val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) =
          (∑ i : Fin (n - 1), u.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) +
          (∑ i : Fin (n - 1), v.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      let rIdx : Fin n := ⟨i.val, by omega⟩
      let cIdx : Fin n := ⟨i.val + 1, by omega⟩
      have hlt : (Pattern.full n).lt rIdx cIdx :=
        Fin.lt_def.mpr (by dsimp [rIdx, cIdx]; omega)
      change (u.val.val * v.val.val) rIdx cIdx = u.val rIdx cIdx + v.val rIdx cIdx
      rw [u.property.mul_apply_of_lt v.property hlt]
      have hemp : (Pattern.full n).between rIdx cIdx = ∅ := by
        ext k
        simp only [Pattern.mem_between, Pattern.full_lt, Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        have hv1 : rIdx.val < k.val := h1
        have hv2 : k.val < cIdx.val := h2
        dsimp [rIdx, cIdx] at hv1 hv2
        omega
      rw [hemp, Finset.sum_empty, add_zero]
    rw [hm, AddChar.map_add_eq_mul]

/-- Right-regular translation `(R(h) W)(g) = W(g h)` on `ℂ`-valued functions on `GL_n(R)`. -/
def rightTranslate {n : ℕ} {R : Type*} [CommRing R] (h : Gn n R) (W : Gn n R → ℂ) : Gn n R → ℂ :=
  fun g => W (g * h)

/-- The Whittaker model space `𝒲(GL_n(F), ψ; ω)` with left `(U_n(F), ψ)`-equivariance and central
character `ω`. -/
def WhittakerCentralSpace (n : ℕ) {F : Type*} [Field F]
    (ψ : AddChar F ℂˣ) (ω : Fˣ →* ℂˣ) : Submodule ℂ (Gn n F → ℂ) where
  carrier := {W |
    (∀ (u : Gn.N n F) (g : Gn n F), W (u.val * g) = ((whittakerChar ψ u : ℂˣ) : ℂ) * W g) ∧
    (∀ (a : Fˣ) (g : Gn n F), W (Gn.scalar n a * g) = ((ω a : ℂˣ) : ℂ) * W g)}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  add_mem' {W₁ W₂} h₁ h₂ :=
    ⟨fun u g => by simp [h₁.1 u g, h₂.1 u g, mul_add],
     fun a g => by simp [h₁.2 a g, h₂.2 a g, mul_add]⟩
  smul_mem' c {W} h :=
    ⟨fun u g => by simp [h.1 u g, mul_left_comm],
     fun a g => by simp [h.2 a g, mul_left_comm]⟩

/-- `V` is a right-translation `GL_n(F)`-invariant subrepresentation of `𝒲(GL_n(F), ψ; ω)`. -/
def IsGLInvariantSubrep {n : ℕ} {F : Type*} [Field F]
    {ψ : AddChar F ℂˣ} {ω : Fˣ →* ℂˣ} (V : Submodule ℂ (Gn n F → ℂ)) : Prop :=
  V ≤ WhittakerCentralSpace n ψ ω ∧
    ∀ (h : Gn n F) ⦃W : Gn n F → ℂ⦄, W ∈ V → rightTranslate h W ∈ V

/-- `V` is an irreducible Harish-Chandra cuspidal subrepresentation of `𝒲(GL_n(F), ψ; ω)`: it is a
nonzero irreducible `GL_n(F)`-invariant subrepresentation whose Jacquet sums vanish along every
proper standard maximal-parabolic unipotent radical `N_{r, n-r}(F)` (`1 ≤ r < n`). -/
def IsIrreducibleCuspidalSubrep {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂˣ} {ω : Fˣ →* ℂˣ} (V : Submodule ℂ (Gn n F → ℂ)) : Prop :=
  IsGLInvariantSubrep (ψ := ψ) (ω := ω) V ∧
    V ≠ ⊥ ∧
    (∀ U : Submodule ℂ (Gn n F → ℂ),
      IsGLInvariantSubrep (ψ := ψ) (ω := ω) U → U ≤ V → U = ⊥ ∨ U = V) ∧
    ∀ r : ℕ, 1 ≤ r → r < n → ∀ W ∈ V, ∀ g : Gn n F,
      (∑ u : (maximalParabolicPattern n r).grp F, W (g * u.val)) = 0

/-- Canonical `GL_n(F)`-invariant Hermitian inner product `∑_{g ∈ GL_n(F)} conj(W₁(g)) W₂(g)`. -/
def whittakerInner {n : ℕ} {F : Type*} [Field F] [Fintype F] (W₁ W₂ : Gn n F → ℂ) : ℂ :=
  ∑ g : Gn n F, starRingEnd ℂ (W₁ g) * W₂ g

/-- `b : ι → (GL_n(F) → ℂ)` is an orthonormal basis of `V` with respect to `whittakerInner`. -/
def IsWhittakerONB {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (V : Submodule ℂ (Gn n F → ℂ)) {ι : Type*} [Fintype ι] (b : ι → Gn n F → ℂ) : Prop :=
  (∀ i : ι, b i ∈ V) ∧
    Submodule.span ℂ (Set.range b) = V ∧
    (∀ i : ι, whittakerInner (b i) (b i) = 1) ∧
    ∀ i j : ι, i ≠ j → whittakerInner (b i) (b j) = 0

/-- Finite orthogonal decomposition of `𝒲(GL_n(F), ψ; ω)` into `GL_n(F)`-invariant subspaces
equipped with orthonormal bases. -/
def IsOrthogonalGLDecomposition {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂˣ) (ω : Fˣ →* ℂˣ)
    {κ : Type*} [Fintype κ] (V : κ → Submodule ℂ (Gn n F → ℂ))
    {ι : κ → Type*} [∀ k, Fintype (ι k)] (b : ∀ k, ι k → Gn n F → ℂ) : Prop :=
  (∀ k : κ, IsGLInvariantSubrep (ψ := ψ) (ω := ω) (V k)) ∧
    (∀ k : κ, IsWhittakerONB (V k) (b k)) ∧
    (∀ k₁ k₂ : κ, k₁ ≠ k₂ → ∀ W₁ ∈ V k₁, ∀ W₂ ∈ V k₂, whittakerInner W₁ W₂ = 0) ∧
    (⨆ k : κ, V k) = WhittakerCentralSpace n ψ ω

/-- Jacquet–Liu mirabolic pairing `U(W₁, W₂) = |U_n(F)|⁻¹ ∑_{γ ∈ P_n(F)} W₁(γ) W₂(γ)
= ∑_{γ ∈ U_n(F) \ P_n(F)} W₁(γ) W₂(γ)` on `𝒲(ψ) × 𝒲(ψ⁻¹)`. -/
def mirabolicPairingU {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (W₁ W₂ : Gn n F → ℂ) : ℂ :=
  (Fintype.card (Gn.N n F) : ℂ)⁻¹ * ∑ γ : mirabolicSubgroup n F, W₁ γ.val * W₂ γ.val

/-- Jacquet–Liu first-column pairing `V(W₁, W₂) = |U_n(F)|⁻¹ ∑_{γ ∈ R_n(F)} W₁(γ) W₂(γ)
= ∑_{γ ∈ U_n(F) \ R_n(F)} W₁(γ) W₂(γ)` on `𝒲(ψ) × 𝒲(ψ⁻¹)`. -/
def firstColPairingV {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (W₁ W₂ : Gn n F → ℂ) : ℂ :=
  (Fintype.card (Gn.N n F) : ℂ)⁻¹ * ∑ γ : firstColMirabolicSubgroup n F, W₁ γ.val * W₂ γ.val

/-- Full converse difference `P_full(W₁, W₂) = U(W₁, W₂) - V(W₁, W₂)`. -/
def jacquetLiuDiff {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (W₁ W₂ : Gn n F → ℂ) : ℂ :=
  mirabolicPairingU W₁ W₂ - firstColPairingV W₁ W₂

/-- Jacquet–Liu `S(n)` center-unipotent average
`F₀(W₁, W₂) = |F|⁻¹ ∑_{z ∈ F} (U - V)(R(I_n + z E_{0, n-1}) W₁, W₂)`. -/
def jacquetLiuCenterAvg {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F] [Fintype F]
    (W₁ W₂ : Gn n F → ℂ) : ℂ :=
  (Fintype.card F : ℂ)⁻¹ *
    ∑ z : F, jacquetLiuDiff (rightTranslate (unipotentCenterElem hn z) W₁) W₂

/-- Mirabolic `S(n)` center-unipotent average
`F₀^U(W₁, W₂) = |F|⁻¹ ∑_{z ∈ F} U(R(I_n + z E_{0, n-1}) W₁, W₂)`. -/
def mirabolicCenterAvgU {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F] [Fintype F]
    (W₁ W₂ : Gn n F → ℂ) : ℂ :=
  (Fintype.card F : ℂ)⁻¹ *
    ∑ z : F, mirabolicPairingU (rightTranslate (unipotentCenterElem hn z) W₁) W₂

/-- Hilbert–Schmidt squared norm `∑_{i, j} ‖Φ(b₁ i, b₂ j)‖²` of a pairing `Φ` with respect to
orthonormal bases `b₁` and `b₂`. -/
def pairingEnergy {n : ℕ} {F : Type*} [Field F] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (Φ : (Gn n F → ℂ) → (Gn n F → ℂ) → ℂ)
    (b₁ : ι₁ → Gn n F → ℂ) (b₂ : ι₂ → Gn n F → ℂ) : ℝ :=
  ∑ i : ι₁, ∑ j : ι₂, ‖Φ (b₁ i) (b₂ j)‖ ^ 2

/-- Two-place matrix-coefficient space spanned by `(g₁, g₂) ↦ W₁(g₁) W₂(g₂)` for
`W₁ ∈ 𝒲(GL_n(F), ψ; ω₁)` and `W₂ ∈ 𝒲(GL_n(F), ψ⁻¹; ω₁⁻¹)` (modeling `F ↪ F × F` with diagonal
additive character `ψ_A(x₁, x₂) = ψ(x₁ - x₂)` vanishing on diagonal `F`). -/
def TwoPlaceWhittakerMatrixSpace (n : ℕ) {F : Type*} [Field F]
    (ψ : AddChar F ℂˣ) (ω₁ : Fˣ →* ℂˣ) : Submodule ℂ (Gn n F → Gn n F → ℂ) :=
  Submodule.span ℂ
    {f | ∃ W₁ ∈ WhittakerCentralSpace n ψ ω₁, ∃ W₂ ∈ WhittakerCentralSpace n ψ⁻¹ ω₁⁻¹,
      f = fun g₁ g₂ => W₁ g₁ * W₂ g₂}

/-- Jacquet–Liu mirabolic step Fourier projection `ℙ^n_m(f)` (`0 ≤ m ≤ n - 2`) along `Y_{n, m}(F)`
in the diagonal two-place model `Δ(Y_{n, m}(F)) \ (Y_{n, m}(F) × Y_{n, m}(F))`. -/
def mirabolicStepFourierProj {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂˣ) (m : ℕ) (f : Gn n F → Gn n F → ℂ) (g₁ g₂ : Gn n F) : ℂ :=
  (Fintype.card ((mirabolicStepPattern n m).grp F) : ℂ)⁻¹ *
    ∑ y : (mirabolicStepPattern n m).grp F,
      (((whittakerChar ψ (mirabolicStepInclusion F y))⁻¹ : ℂˣ) : ℂ) * f (y.val * g₁) g₂

/-- Depth-zero inflation `W ∘ Gn.map (IsLocalRing.residue O)` of a residue-field function on
`GL_n(k)` to `GL_n(O)` over a local commutative ring `O` (`k = IsLocalRing.ResidueField O`). -/
def inflateResidueFn {n : ℕ} {O : Type*} [CommRing O] [IsLocalRing O]
    (W : Gn n (IsLocalRing.ResidueField O) → ℂ) : Gn n O → ℂ :=
  fun g => W (Gn.map (IsLocalRing.residue O) g)

/-- **Pointwise-in-`Π₁` Universal Plancherel Energy Ratio Theorem**: for every finite field `F` of
size `q`, every rank `n ≥ 4`, every nontrivial additive character `ψ`, every `ω₁ ω₂ : Fˣ →* ℂˣ`,
every nonzero `GL_n(F)`-invariant subrepresentation `V₁ ≤ 𝒲(GL_n(F), ψ; ω₁)`, and every orthogonal
decomposition of `𝒲(GL_n(F), ψ⁻¹; ω₂)` into `GL_n(F)`-invariant subspaces (with unconditional
non-vacuity of `𝒲(GL_n(F), ψ; ω₁)`), the total Plancherel Hilbert–Schmidt energy of `U - V` is
strictly positive and the `S(n)`-to-`(U - V)` energy ratio equals `(q^(n - 3) - 1) / (q^(n - 2) - 1)`
when `ω₂ = ω₁⁻¹` and `(q^(n - 2) - 1) / (q^(n - 1) - 1)` when `ω₂ ≠ ω₁⁻¹`, independently of `V₁`. -/
def Claim.plancherel_energy_ratio : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (F : Type) [Field F] [Fintype F]
    (ψ : AddChar F ℂˣ), ψ ≠ 1 →
    ∀ (ω₁ ω₂ : Fˣ →* ℂˣ),
      WhittakerCentralSpace n ψ ω₁ ≠ ⊥ ∧
      ∀ (V₁ : Submodule ℂ (Gn n F → ℂ)) {ι₁ : Type} [Fintype ι₁] (b₁ : ι₁ → Gn n F → ℂ)
        {κ : Type} [Fintype κ] (V₂ : κ → Submodule ℂ (Gn n F → ℂ))
        {ι₂ : κ → Type} [∀ k, Fintype (ι₂ k)] (b₂ : ∀ k, ι₂ k → Gn n F → ℂ),
        IsGLInvariantSubrep (ψ := ψ) (ω := ω₁) V₁ →
        V₁ ≠ ⊥ →
        IsWhittakerONB V₁ b₁ →
        IsOrthogonalGLDecomposition ψ⁻¹ ω₂ V₂ b₂ →
        let q : ℝ := Fintype.card F
        let hn2 : 2 ≤ n := by omega
        let E_full : ℝ := ∑ k : κ, pairingEnergy jacquetLiuDiff b₁ (b₂ k)
        let E_zero : ℝ := ∑ k : κ, pairingEnergy (jacquetLiuCenterAvg hn2) b₁ (b₂ k)
        0 < E_full ∧
          (ω₂ = ω₁⁻¹ → E_zero / E_full = (q ^ (n - 3) - 1) / (q ^ (n - 2) - 1)) ∧
          (ω₂ ≠ ω₁⁻¹ → E_zero / E_full = (q ^ (n - 2) - 1) / (q ^ (n - 1) - 1))

/-- **`Π₁`-Dependent `L¹` / Total-Variation Divergence No-Go & Supercuspidal Mirabolic Energy-Drop
Theorem**:
1. For every finite field `F` of size `q`, every `n ≥ 4`, every nontrivial `ψ`, every `ω₁`, and
   **every** fixed nonzero `GL_n(F)`-invariant subrepresentation `V₁ ≤ 𝒲(GL_n(F), ψ; ω₁)`, any
   finite linear identity recovering `U - V` from bilateral `GL_n(F)`-translates of `F₀` across
   `V₁ × 𝒲(GL_n(F), ψ⁻¹; ω₁⁻¹)` must have `L¹` norm `∑ i, ‖c i‖ ≥ √((q^(n - 2) - 1) / (q^(n - 3) - 1)) > √q`.
2. Every irreducible Harish-Chandra cuspidal subrepresentation `V₁` has dimension
   `∏_{j=1}^{n-1} (q^j - 1)`, and on every pair `(V₁, V₂)` of irreducible Harish-Chandra cuspidal
   subrepresentations, the mirabolic `S(n)` average `F₀^U` retains strictly
   `(q^(n - 2) - 1) / (q^(n - 1) - 1) < 1 / q` of the Hilbert–Schmidt energy of `U` (together with a
   concrete non-vacuity witness at `n = 4, F = 𝔽₂`). -/
def Claim.pi1_dependent_l1_divergence_nogo : Prop :=
  (∀ (n : ℕ) (hn : 4 ≤ n) (F : Type) [Field F] [Fintype F]
    (ψ : AddChar F ℂˣ), ψ ≠ 1 →
    ∀ (ω₁ : Fˣ →* ℂˣ) (V₁ : Submodule ℂ (Gn n F → ℂ)),
      IsGLInvariantSubrep (ψ := ψ) (ω := ω₁) V₁ →
      V₁ ≠ ⊥ →
      let q : ℝ := Fintype.card F
      let hn2 : 2 ≤ n := by omega
      Real.sqrt q < Real.sqrt ((q ^ (n - 2) - 1) / (q ^ (n - 3) - 1)) ∧
        ∀ {I : Type} [Fintype I] (c : I → ℂ) (h₁ h₂ : I → Gn n F),
          (∀ W₁ ∈ V₁, ∀ W₂ ∈ WhittakerCentralSpace n ψ⁻¹ ω₁⁻¹,
            jacquetLiuDiff W₁ W₂ =
              ∑ i : I, c i * jacquetLiuCenterAvg hn2
                (rightTranslate (h₁ i) W₁) (rightTranslate (h₂ i) W₂)) →
          Real.sqrt ((q ^ (n - 2) - 1) / (q ^ (n - 3) - 1)) ≤ ∑ i : I, ‖c i‖) ∧
  (∀ (n : ℕ) (hn : 4 ≤ n) (F : Type) [Field F] [Fintype F]
    (ψ : AddChar F ℂˣ), ψ ≠ 1 →
    ∀ (ω₁ ω₂ : Fˣ →* ℂˣ) (V₁ V₂ : Submodule ℂ (Gn n F → ℂ))
      {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
      (b₁ : ι₁ → Gn n F → ℂ) (b₂ : ι₂ → Gn n F → ℂ),
      IsIrreducibleCuspidalSubrep (ψ := ψ) (ω := ω₁) V₁ →
      IsIrreducibleCuspidalSubrep (ψ := ψ⁻¹) (ω := ω₂) V₂ →
      IsWhittakerONB V₁ b₁ →
      IsWhittakerONB V₂ b₂ →
      let qNat : ℕ := Fintype.card F
      let q : ℝ := qNat
      let hn2 : 2 ≤ n := by omega
      Module.finrank ℂ V₁ = (∏ j : Fin (n - 1), (qNat ^ (j.val + 1) - 1)) ∧
        0 < pairingEnergy mirabolicPairingU b₁ b₂ ∧
        pairingEnergy (mirabolicCenterAvgU hn2) b₁ b₂ / pairingEnergy mirabolicPairingU b₁ b₂ =
          (q ^ (n - 2) - 1) / (q ^ (n - 1) - 1) ∧
        (q ^ (n - 2) - 1) / (q ^ (n - 1) - 1) < 1 / q) ∧
  (∃ (F₀ : Type) (_ : Field F₀) (_ : Fintype F₀)
      (ψ₀ : AddChar F₀ ℂˣ) (ω₀ : F₀ˣ →* ℂˣ) (V₀ : Submodule ℂ (Gn 4 F₀ → ℂ)),
    Fintype.card F₀ = 2 ∧ ψ₀ ≠ 1 ∧ IsIrreducibleCuspidalSubrep (ψ := ψ₀) (ω := ω₀) V₀)

/-- **Refutation of Forgetting `f = U_ξ - V_ξ` as a Single `S_n(F)`-Invariant Function (`n ≥ 5`)**:
for every finite field `F`, every rank `n ≥ 5`, every nontrivial `ψ`, and every `ω₁`, there exists a
nonzero two-place matrix-coefficient function `f ∈ TwoPlaceWhittakerMatrixSpace n ψ ω₁` that is
diagonally left-invariant under the entire `(1, n - 2, 1)` parabolic subgroup `S_n(F)`, satisfies
Jacquet–Liu's center-unipotent vanishing `S(n)`, and is annihilated by all half-rank mirabolic step
Fourier projections `ℙ^n_m` for `0 ≤ m ≤ ⌊n / 2⌋` (indeed for all `m ≤ n - 2`). -/
def Claim.single_sn_invariant_forgetting_refutation : Prop :=
  ∀ (n : ℕ) (hn : 5 ≤ n) (F : Type) [Field F] [Fintype F]
    (ψ : AddChar F ℂˣ), ψ ≠ 1 →
    ∀ (ω₁ : Fˣ →* ℂˣ),
      let hn2 : 2 ≤ n := by omega
      ∃ f ∈ TwoPlaceWhittakerMatrixSpace n ψ ω₁,
        f ≠ 0 ∧
        (∀ s : jacquetLiuParabolicSubgroup n F, ∀ g₁ g₂ : Gn n F,
          f (s.val * g₁) (s.val * g₂) = f g₁ g₂) ∧
        (∀ g₁ g₂ : Gn n F,
          (∑ z : F, f (unipotentCenterElem hn2 z * g₁) g₂) = 0) ∧
        (∀ m : ℕ, m ≤ n / 2 → mirabolicStepFourierProj ψ m f = 0) ∧
        ∀ m : ℕ, m ≤ n - 2 → mirabolicStepFourierProj ψ m f = 0

/-- **Depth-Zero Local Ring / Parahoric `L¹`-Descent Consequence**: over any local commutative ring
`O` (such as the valuation ring `𝒪_K` of a non-archimedean local field) with finite residue field
`k = IsLocalRing.ResidueField O` of cardinality `q`, the reduction homomorphism
`Gn.map (IsLocalRing.residue O) : GL_n(O) →* GL_n(k)` is surjective, depth-zero inflation
`inflateResidueFn` is `GL_n(O)`-equivariant and injective, and any finite linear combination of
bilateral `GL_n(O)`-translates recovering the `(U - V)` pairing from the `S(n)` average `F₀` on any
nonzero `GL_n(k)`-invariant subrepresentation `V₁` must have `L¹` norm at least
`√((q^(n - 2) - 1) / (q^(n - 3) - 1)) > √q`. -/
def Claim.depth_zero_local_ring_l1_nogo : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (O : Type) [CommRing O] [IsLocalRing O]
    [Fintype (IsLocalRing.ResidueField O)]
    (ψ : AddChar (IsLocalRing.ResidueField O) ℂˣ), ψ ≠ 1 →
    ∀ (ω₁ : (IsLocalRing.ResidueField O)ˣ →* ℂˣ)
      (V₁ : Submodule ℂ (Gn n (IsLocalRing.ResidueField O) → ℂ)),
      IsGLInvariantSubrep (ψ := ψ) (ω := ω₁) V₁ →
      V₁ ≠ ⊥ →
      let q : ℝ := Fintype.card (IsLocalRing.ResidueField O)
      let hn2 : 2 ≤ n := by omega
      let π : Gn n O →* Gn n (IsLocalRing.ResidueField O) := Gn.map (IsLocalRing.residue O)
      Function.Surjective π ∧
        Function.Injective (inflateResidueFn (n := n) (O := O)) ∧
        (∀ (h : Gn n O) (W : Gn n (IsLocalRing.ResidueField O) → ℂ),
          rightTranslate h (inflateResidueFn W) = inflateResidueFn (rightTranslate (π h) W)) ∧
        Real.sqrt q < Real.sqrt ((q ^ (n - 2) - 1) / (q ^ (n - 3) - 1)) ∧
        ∀ {I : Type} [Fintype I] (c : I → ℂ) (h₁ h₂ : I → Gn n O),
          (∀ W₁ ∈ V₁, ∀ W₂ ∈ WhittakerCentralSpace n ψ⁻¹ ω₁⁻¹,
            jacquetLiuDiff W₁ W₂ =
              ∑ i : I, c i * jacquetLiuCenterAvg hn2
                (rightTranslate (π (h₁ i)) W₁) (rightTranslate (π (h₂ i)) W₂)) →
          Real.sqrt ((q ^ (n - 2) - 1) / (q ^ (n - 3) - 1)) ≤ ∑ i : I, ‖c i‖

end TruthMines.Results.HalfRankConversePlancherel
